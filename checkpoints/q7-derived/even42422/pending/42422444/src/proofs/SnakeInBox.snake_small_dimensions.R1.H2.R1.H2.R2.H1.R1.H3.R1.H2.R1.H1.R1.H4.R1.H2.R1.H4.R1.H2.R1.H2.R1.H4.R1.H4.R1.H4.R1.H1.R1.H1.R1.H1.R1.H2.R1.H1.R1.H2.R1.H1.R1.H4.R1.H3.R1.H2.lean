import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s39042 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 7674737344151785357360) (lf 57349)) (node (lf 88859811084653856798556166) (lf 900822184887795752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 1103478675124649996) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 855771900063236116) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7379382255801213173892) (lf 116557561364520) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486540) (lf 123156845821996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 1103512763877933126) (lf 16040714443) (lf 16040714443)) (node (lf 13651140118577370775602) (lf 891802890870751254) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1543675923) (lf 1008916276754251848) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261784) (lf 8412670166292385923136) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909905947) (lf 6494001586253917896712) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 999883785980543002) (lf 3227907) (lf 3227907))) (node (node (lf 156136825372692) (lf 7527046284777389129752) (lf 156136825372692) (lf 156136825372692)) (node (lf 106115557171361) (lf 136353133035596) (lf 106115557171361) (lf 106115557171361)) (node (lf 12986944728738600517712) (lf 891789696731103244) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522861) (lf 936849888569327652) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335429) (lf 3375481) (lf 108863999901766) (lf 1335429)) (node (lf 57727649128457) (lf 981896874993221672) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 1044916485665652756) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 7674593213570546450452) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552868493) (lf 1008900880973791243) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 9371810782835944980538) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 6493920521460625080328) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264484952) (lf 104459510726678) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 117108257235091) (lf 981901276328181844) (lf 117108257235091) (lf 117108257235091)) (node (lf 846779546229620890) (lf 9150620994035402981440) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867210) (lf 7010555456314998652936) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293453) (lf 909820593955225642) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 7822284261949826400280) (lf 14966841503) (lf 14966841503)) (node (lf 1728707) (lf 126458065109076) (lf 1728707) (lf 1728707)) (node (lf 1153045214430625952) (lf 1044923083876270092) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3211583) (lf 765703202024013862) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 909831584239665214) (lf 2483134469)) (node (lf 102816082649251) (lf 15033172008) (lf 102816082649251) (lf 102816082649251)) (node (lf 59928820162635) (lf 1103492970386636836) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 1044936278552674324) (lf 1941613) (lf 1941613))) (node (node (lf 1302673) (lf 954865381221548043) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 116560715481146) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 891787497707847688) (lf 1728659) (lf 1728659)) (node (lf 2105581) (lf 765699907918315546) (lf 2105581) (lf 2105581))) (node (node (lf 48929945346057) (lf 1144034160575987723) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732696719070832476190) (lf 8412724213885960978504) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832853205) (lf 8781505937789120135176) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 999903581619077182) (lf 3490073) (lf 3490073))) (node (node (lf 2617548835) (lf 9150503878454858579992) (lf 2617548835) (lf 2617548835)) (node (lf 14295834757) (lf 125359358771296) (lf 14295834757) (lf 14295834757)) (node (lf 1603340847951945826) (lf 1044936278015803404) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3342663) (lf 7674737338654227218470) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 981868287690473483) (lf 999913472794493008) (lf 1122439)) (node (lf 11068532857727317475340) (lf 7822320301741961707564) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465227) (lf 101166881923120) (lf 5436465227) (lf 5436465227)) (node (lf 16040911023) (lf 1071938082557329428) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 918839886428602432) (lf 5435957261) (lf 5435957261)) (node (lf 20669939732) (lf 136351925076026) (lf 20669939732) (lf 20669939732)) (node (lf 1818822) (lf 891800696276959240) (lf 1818822) (lf 1818822)) (node (lf 141304358887615) (lf 7453277323980437848090) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3959676955) (lf 1117019160754192486) (lf 3959676955) (lf 3959676955)) (node (lf 17114325151) (lf 8412670172889455689804) (lf 17114325151) (lf 17114325151)) (node (lf 15101321435) (lf 666609712141336588) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 7305658340891777351716) (lf 3227943) (lf 3227943))) (node (node (lf 3020234789) (lf 126454038577176) (lf 3020234789) (lf 3020234789)) (node (lf 12027736542807803314182) (lf 1103463281693196296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029808365607) (lf 747678904554274836) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227993) (lf 7674755355251759988778) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548869) (lf 3457381) (lf 909823887658270768) (lf 548869)) (node (lf 15503515811) (lf 12482723880) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745161) (lf 1103509461450686476) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500754985) (lf 87970863054868) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1138699) (lf 125353654517800) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 9371972904725949218860) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1103509466953613406) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 792724797103849494) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 13422911560) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 8265123235300205346880) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357895706) (lf 7453232278088559411208) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 792723705108496420) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 9150359763266782461976) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 8412697198885266473044) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401323098192) (lf 6272586616372495335436) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309873) (lf 7453340379872779288612) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3473785) (lf 999910180299456586) (lf 1597575)) (node (lf 10920940892388331913224) (lf 1117004865827602472) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12175202411205714526218) (lf 134705744510998) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040960171) (lf 7453250299084138692628) (lf 16040960171) (lf 16040960171))) (node (node (lf 7527046280383705464964) (lf 11543830572) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 109963645616186) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 7453151213295266594824) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956185273) (lf 936857579513495574) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 116558434312338) (lf 14228185172) (lf 116558434312338) (lf 116558434312338)) (node (lf 12953559213) (lf 8265060189303468556360) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 792708307113869320) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 909823892490108976) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454623) (lf 9371810764144247308312) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 139652204838996) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 828753600296828940) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 792724799788285990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122437) (lf 3506559) (lf 909835982286176326) (lf 1122437)) (node (lf 6862972516324592599178) (lf 1144039658134208552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124504285601153036) (lf 134702523793446) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1941733) (lf 7453376399873705295892) (lf 1941733) (lf 1941733))) (node (node (lf 1433739) (lf 1035930178205564986) (lf 1433739) (lf 1433739)) (node (lf 105564995960976) (lf 8412697184591615311930) (lf 105564995960976) (lf 105564995960976)) (node (lf 1531274456747122770) (lf 720660611901636616) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 2007261) (lf 936836693758705690) (lf 2007261) (lf 2007261))) (node (node (lf 1261056275853246472) (lf 15033171979) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 140200686117051) (lf 9371954905720602493000) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832804045) (lf 8560181037701221892104) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 936859783905542218) (lf 3244315) (lf 3244315))) (node (node (lf 6644097059) (lf 8412670144302153367576) (lf 6644097059) (lf 6644097059)) (node (lf 15369609349) (lf 9371981940512506298464) (lf 15369609349) (lf 15369609349)) (node (lf 1603340847951945764) (lf 7674737324360576057356) (lf 1603340847951945764) (lf 1603340847951945764)) (node (lf 3391821) (lf 909818390100131878) (lf 3391821) (lf 3391821)))) (node (node (node (lf 22541666230281) (lf 10200743947) (lf 1071978764487606360) (lf 22541666230281)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1103496269726875696) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452463) (lf 84668301131798) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731940489) (lf 981890277923356683) (lf 9731940489) (lf 9731940489)) (node (lf 12416606375) (lf 8265042170506912530496) (lf 12416606375) (lf 12416606375)) (node (lf 53332287332377) (lf 1044923083607834632) (lf 53332287332377) (lf 53332287332377)) (node (lf 140754602934462) (lf 101165405241370) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 6107389979) (lf 16644137080) (lf 6107389979) (lf 6107389979)) (node (lf 21475369022) (lf 8265123241897275113548) (lf 21475369022) (lf 21475369022)) (node (lf 17114603743) (lf 6124985642184786214924) (lf 17114603743) (lf 17114603743)) (node (lf 3408169) (lf 6494019616045590200356) (lf 3408169) (lf 3408169))) (node (node (lf 6778298373) (lf 9372062965723380514840) (lf 6778298373) (lf 6778298373)) (node (lf 13893181639) (lf 1103473177297993736) (lf 13893181639) (lf 13893181639)) (node (lf 131407277777095) (lf 81369766215700) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 999892582073565226) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3244399) (lf 936845485422542896) (lf 548875)) (node (lf 22542605918217) (lf 954868679756480552) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 1103478675661520916) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731139051561) (lf 828752501322055700) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 614411) (lf 1138728) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 139649520484396) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 6124949611188743929864) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040053) (lf 909820588183601174) (lf 2040053) (lf 2040053))) (node (node (lf 945853788618653843) (lf 981896878281670732) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 103916399583387) (lf 9371927879724791709760) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350171) (lf 8560036922513145774088) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 1044925284241702948) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 8043618169236979400728) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595545760) (lf 8412724220483030745172) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490593) (lf 738678309214519308) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473717) (lf 7674755351953225105444) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1044949475108126800) (lf 1335443)) (node (lf 10994520702001000833034) (lf 14227767336) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13893214411) (lf 134703731703882) (lf 13893214411) (lf 13893214411)) (node (lf 16040878251) (lf 792714904183635988) (lf 16040878251) (lf 16040878251))) (node (node (lf 385041) (lf 1144008871808172043) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 8265060181606887161914) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 8559955857719852957704) (lf 1728595) (lf 1728595)) (node (lf 1153058410180968632) (lf 111056580591638) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10256524826167014998022) (lf 1144030862041055243) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356244511) (lf 8412670170690432434248) (lf 35738356244511) (lf 35738356244511)) (node (lf 761947) (lf 909828288926007304) (lf 761947) (lf 761947)) (node (lf 3162391) (lf 111063023747146) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454609) (lf 8265042148516679974936) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369576643) (lf 123159932829786) (lf 15369576643) (lf 15369576643)) (node (lf 1892579) (lf 7453250294686092181516) (lf 1892579) (lf 1892579)) (node (lf 3506497) (lf 909828290939273254) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 83571943735320) (lf 999907975236354118) (lf 11074183301)) (node (lf 59926672416811) (lf 7527109346167288709164) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980237) (lf 1103496269055787046) (lf 13758980237) (lf 13758980237)) (node (lf 15906676909) (lf 8560181044298291658772) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 1116994970222804999) (lf 1695879) (lf 1695879)) (node (lf 417827) (lf 123157785346106) (lf 417827) (lf 417827)) (node (lf 1531274456747122708) (lf 7453178234893030866952) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 1810621) (lf 7305649328194964455450) (lf 1810621) (lf 1810621))) (node (node (lf 101715631349897) (lf 15301640203) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200686117039) (lf 9371972920119112007752) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701915) (lf 8191264170624869285896) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440925) (lf 1071967772726902858) (lf 3440925) (lf 3440925))) (node (node (lf 15235063971) (lf 8412697165899917639704) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878649868420) (lf 126459138850916) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 15906709733) (lf 909804096448970764) (lf 15906709733) (lf 15906709733)) (node (lf 3244369) (lf 999890383050309670) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79790579942186610048679940) (lf 94567328481320) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318390243469) (lf 8412670155297269645356) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 134703731900490) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 91270202834966) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 1026926277485690944) (lf 10805715081) (lf 10805715081)) (node (lf 12752191666) (lf 8043699256020504772672) (lf 12752191666) (lf 12752191666)) (node (lf 66526963769417) (lf 828752500516749320) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249067201) (lf 8191210137324945391642) (lf 17249067201) (lf 17249067201))) (node (node (lf 120409073868947) (lf 774702701744554008) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421873) (lf 123158993305676) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967070927) (lf 7010429357724455305228) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 828759099465662500) (lf 3195179) (lf 3195179))) (node (node (lf 94569074278532) (lf 954857684640038952) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503843527) (lf 1103490769484300296) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526567) (lf 7453178241490100633620) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211615) (lf 909828291610361904) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 909831590682116158) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 12885426216) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027399305) (lf 1103496267847827476) (lf 14027399305) (lf 14027399305)) (node (lf 136904835915977) (lf 8560027921910960783380) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1663115) (lf 139647305891880) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 7822284280641524072506) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502259728) (lf 630578720528236552) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 96762929217558) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704458261) (lf 13691347020) (lf 5704458261) (lf 5704458261)) (node (lf 102816351084699) (lf 9150593972437638709312) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 7305676339897124077576) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 909818394931970086) (lf 3326217) (lf 3326217))) (node (node (lf 12819112095) (lf 102264782405656) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 8486529211176512684116) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 891800696545394700) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391803) (lf 1044925280483475492) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3441021) (lf 7674737351848366751806) (lf 1089541)) (node (lf 11745468587) (lf 1026940568519524392) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 1103478676735262756) (lf 14698537163) (lf 14698537163)) (node (lf 130857723248810) (lf 909828289731313684) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 647215) (lf 918836583665713159) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 9371864826031473524794) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 747672307484508168) (lf 14295916739) (lf 14295916739)) (node (lf 1007725) (lf 130849266401302) (lf 1007725) (lf 1007725))) (node (node (lf 1252017190627065862) (lf 1026940568519524363) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 69823216705567) (lf 8265123239698251857992) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 7305766411889671651336) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 891817190561988670) (lf 3293463) (lf 3293463))) (node (node (lf 1008911880453079184) (lf 7822338305145354944536) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14295867593) (lf 136354072559706) (lf 14295867593) (lf 14295867593)) (node (lf 1859747) (lf 792710506137124876) (lf 1859747) (lf 1859747)) (node (lf 3211591) (lf 1044936279760633894) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 954846692946640920) (lf 8560226109981379395658) (lf 73735)) (node (lf 59926672416805) (lf 7527136367765052981292) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 1103490771766001706) (lf 130306155323533) (lf 130306155323533)) (node (lf 1648386740299874350) (lf 936830092259754004) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7600842271574581133446) (lf 1144016568389681159) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 9150611983537613340730) (lf 1466515) (lf 1466515)) (node (lf 14967005383) (lf 738678308946083848) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902529118) (lf 747682206444732442) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101165338624136) (lf 1144039659006836836) (lf 101165338624136) (lf 101165338624136)) (node (lf 17114325179) (lf 139651399532616) (lf 17114325179) (lf 17114325179)) (node (lf 12913153249393756454942) (lf 8781587002582412951560) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227941) (lf 130852622024792) (lf 3227941) (lf 3227941))) (node (node (lf 12013887651) (lf 123155503644696) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 136354877866086) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 999876089399148556) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 792726998811541546) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605869320014209030) (lf 109960491499560) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103915460010125) (lf 8412697176895033917484) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 1103492972131467326) (lf 14966989007) (lf 14966989007)) (node (lf 1007667) (lf 114359947362326) (lf 1007667) (lf 1007667))) (node (node (lf 14027071633) (lf 1144019867797536832) (lf 14027071633) (lf 14027071633)) (node (lf 12953526425) (lf 112163071557696) (lf 12953526425) (lf 12953526425)) (node (lf 12691792317210304249880) (lf 7674584199774221926408) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1157564758855778496) (lf 7674755346455666966554) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 981886983751221386) (lf 1026904284635398168) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 141300197744825) (lf 9150611993433217990732) (lf 141300197744825) (lf 141300197744825)) (node (lf 17114587295) (lf 666609716570521612) (lf 17114587295) (lf 17114587295)) (node (lf 3391789) (lf 792723700276658212) (lf 3391789) (lf 3391789))) (node (node (lf 1026915284114751620) (lf 11543085096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 1103509461182251016) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071984270166999206) (lf 747685509006147604) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3342687) (lf 7305766433879904206896) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 891809489148756016) (lf 90117)) (node (lf 10847144907794660253702) (lf 954865381221548072) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57730333810761) (lf 101164466003980) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 891800697082265620) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 900799099506311300) (lf 119852807553035) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 9371954890327439704108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 1103509465611436106) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 909817289648668694) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 13422362631) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 116561118134336) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 828753600028393480) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 1044919782925336602) (lf 3252619) (lf 3252619))) (node (node (lf 156136825372684) (lf 7822194189957278826520) (lf 156136825372684) (lf 156136825372684)) (node (lf 106115557105825) (lf 139651667968076) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401457348696) (lf 909804095509020684) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178801) (lf 101166076330020) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597573) (lf 3408249) (lf 1044943977549987910) (lf 1597573)) (node (lf 10920940892388331929636) (lf 1008918473160097832) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 50033081294923) (lf 1103512760522489876) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117020816129425608) (lf 747678907909849108) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552835717) (lf 1008900883859898412) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 7822320309438543102010) (lf 16040468655) (lf 16040468655)) (node (lf 123709085524113) (lf 828743704423596040) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307161192) (lf 999903577189629974) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108257235077) (lf 1008922873824018516) (lf 117108257235077) (lf 117108257235077)) (node (lf 855786745484361882) (lf 136352327729216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867162) (lf 7305703361494888349704) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326221) (lf 93469226500138) (lf 3326221) (lf 3326221))) (node (node (lf 999903581619609754) (lf 8265006119719660945432) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1859779) (lf 9150621005030519259220) (lf 1859779) (lf 1859779)) (node (lf 1859683) (lf 6493992581253686394892) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 828759099599880230) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 936853182003937342) (lf 9463472261)) (node (lf 11745452195) (lf 1035953265466703912) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 134701180977188) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 1071957876316946452) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433745) (lf 981886979388424203) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 9150539925943575281722) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 909801896485765128) (lf 14698569923) (lf 14698569923)) (node (lf 2105565) (lf 101165808435226) (lf 2105565) (lf 2105565))) (node (node (lf 48929945329673) (lf 1026943867054456843) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575611) (lf 8486511190180933402696) (lf 12953575611) (lf 12953575611)) (node (lf 14832853197) (lf 7453376393276635529224) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 909835987118014534) (lf 3522841) (lf 3522841))) (node (node (lf 2885984291) (lf 9371864807339775852568) (lf 2885984291) (lf 2885984291)) (node (lf 15369576581) (lf 9150612004428334268512) (lf 15369576581) (lf 15369576581)) (node (lf 13134568226422340206628) (lf 7453340366678639755276) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3162443) (lf 891803991590617126) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 1008889888475185176) (lf 1044949469739286608) (lf 1368199)) (node (lf 11068532859376786243596) (lf 109962706092076) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465223) (lf 1103486374122078256) (lf 5436465223) (lf 5436465223)) (node (lf 17114718415) (lf 8560289130689348747284) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473609) (lf 954868683179196480) (lf 3288473609) (lf 3288473609)) (node (lf 169328146415636) (lf 139650460008506) (lf 169328146415636) (lf 169328146415636)) (node (lf 14899888326) (lf 909815094786473992) (lf 14899888326) (lf 14899888326)) (node (lf 140203773386943) (lf 792718202718519322) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6107160603) (lf 1144040758518464614) (lf 6107160603) (lf 6107160603)) (node (lf 9371810785588751483038) (lf 116561923440716) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025195727) (lf 5682263784414951669772) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 7453232293481722200100) (lf 3260711) (lf 3260711))) (node (node (lf 55528357437477) (lf 9371981900930087698456) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736546106405347334) (lf 134699301388296) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029808136231) (lf 101165002047508) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277145) (lf 909820589123387434) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286727) (lf 3506533) (lf 8191264192615101841456) (lf 286727)) (node (lf 15503581351) (lf 1116994970222805032) (lf 15503581351) (lf 15503581351)) (node (lf 14027399367) (lf 87970863341588) (lf 14027399367) (lf 14027399367)) (node (lf 57731273269289) (lf 1044923084413141012) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 106507) (lf 126452897726504) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 126455380754476) (lf 3288719399) (lf 3288719399)) (node (lf 44535523156041) (lf 1103512766159634536) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859763) (lf 101166210138134) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 954875276826345483) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957843482) (lf 8412697187890150195264) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 7674593206973476683784) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 891802896910827556) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 7379535382582227583000) (lf 2080595991) (lf 2080595991)) (node (lf 141300197630113) (lf 119860995244116) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212065) (lf 7453178237092054122508) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375413) (lf 855774095059959844) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3506553) (lf 1044946176573243466) (lf 1204363)) (node (lf 1400875) (lf 1144026463994478632) (lf 1400875) (lf 1400875)) (node (lf 12175256455500821782538) (lf 1103509462390210586) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15906660555) (lf 765693306419363860) (lf 15906660555) (lf 15906660555))) (node (node (lf 918828891447050372) (lf 11543085067) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819226791) (lf 9150485882748046737466) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 7674512142180183867400) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140754200461544) (lf 108857557303318) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 954846693886673028) (lf 14227767307) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565801365676) (lf 8412634141893413404744) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510321755) (lf 8560081958509419560968) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 96767761383472) (lf 3260687) (lf 3260687))) (node (node (lf 106113677861009) (lf 7527172385566955733016) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161633475) (lf 9372062998708729348180) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 7305658327697637818380) (lf 1876195) (lf 1876195)) (node (lf 3375425) (lf 8560081975002093977638) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 8560199086184591867974) (lf 10000375941)) (node (lf 1417261) (lf 15435874344) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 101166210834470) (lf 14027432139) (lf 14027432139)) (node (lf 1941709) (lf 7674737328758622568468) (lf 1941709) (lf 1941709))) (node (node (lf 1695883) (lf 12482723847) (lf 1695883) (lf 1695883)) (node (lf 105564995944592) (lf 119859250413626) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544200349672429731860) (lf 6051225685288554807304) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007229) (lf 87971265708058) (lf 2007229) (lf 2007229))) (node (node (lf 88520954912905) (lf 1117015861950873696) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575599) (lf 8486529204579442917448) (lf 12953575599) (lf 12953575599)) (node (lf 1008927827197329612) (lf 8781541966586139164680) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3277083) (lf 111061412544586) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 116558433779736) (lf 11208532131) (lf 11208532131)) (node (lf 15369674885) (lf 136354475212896) (lf 15369674885) (lf 15369674885)) (node (lf 15638241507) (lf 891789697939456012) (lf 15638241507) (lf 15638241507)) (node (lf 3457357) (lf 8560199068592405823526) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852274697) (lf 10201686040) (lf 1071984262045827160) (lf 40133852274697)) (node (lf 103915460059301) (lf 9150503889449974857772) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 134701986283568) (lf 6375989323) (lf 6375989323)) (node (lf 1144045712428351662) (lf 999883785980035094) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805715085) (lf 981890281211904064) (lf 10805715085) (lf 10805715085)) (node (lf 12819308711) (lf 109964048269376) (lf 12819308711) (lf 12819308711)) (node (lf 66526426865737) (lf 6125057697579801018376) (lf 66526426865737) (lf 66526426865737)) (node (lf 140203706269886) (lf 1044936278955327514) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 50031738740763) (lf 17046757502) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028272) (lf 8412697194487219961932) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321375) (lf 6272559594774731063308) (lf 15101321375) (lf 15101321375)) (node (lf 3424553) (lf 7305676355290286866468) (lf 3424553) (lf 3424553))) (node (node (lf 88255274378863047984037892) (lf 837764092583575592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486189767) (lf 1103478674856214536) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777063) (lf 1044916484389912596) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 1044928579018358826) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 999895880608448560) (lf 286739)) (node (lf 57727112241189) (lf 981890277923356712) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 792714906532446228) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 7453223277486374420500) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155211) (lf 136348502523944) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 9372062976718496792620) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 7010393326728413020168) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007269) (lf 93464394285078) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 1008918473160097803) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 8412724209487914467392) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439179) (lf 8781397851398063046664) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227913) (lf 792724804620124198) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 8264979098121896673304) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595480224) (lf 123159530176596) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709890896033) (lf 747685508469276684) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506485) (lf 909817290588504100) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3375485) (lf 1071971072872398928) (lf 1597587)) (node (lf 10994520702000933650442) (lf 1117009263874179112) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410282221763) (lf 134705744969832) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040681643) (lf 8560081965106489327636) (lf 16040681643) (lf 16040681643))) (node (node (lf 647185) (lf 864793387331960843) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 8412634134196832010298) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 8781316786604770230280) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 114355115524118) (lf 1040507) (lf 1040507))) (node (node (lf 10256524826167014998022) (lf 1144030862913814612) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956091) (lf 116561655005256) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 936849886690279432) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 114361558630480) (lf 3211543) (lf 3211543))) (node (node (lf 864779649745617040) (lf 109961363914776) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 14295867587) (lf 9150593986731289870426) (lf 14295867587) (lf 14295867587)) (node (lf 15504007363) (lf 765688908372852748) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 936849888703545382) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1220741) (lf 774702708119928856) (lf 1044943972181147718) (lf 1220741)) (node (lf 24741897609229) (lf 8043618180232095678508) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832771277) (lf 134701315194918) (lf 14832771277) (lf 14832771277)) (node (lf 15906480301) (lf 7674755343157132083220) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433759) (lf 1116994971229945914) (lf 1433759) (lf 1433759)) (node (lf 417811) (lf 9150593969139103825978) (lf 417811) (lf 417811)) (node (lf 14295916693) (lf 7674539163777948139528) (lf 14295916693) (lf 14295916693)) (node (lf 1153055660864929980) (lf 7453223280784909303834) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 828750302635262088) (lf 15301959780) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 140200686117023) (lf 126457259802696) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034719) (lf 8781559980984648679432) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490077) (lf 114359947427920) (lf 3490077) (lf 3490077))) (node (node (lf 11476983971) (lf 119856968712216) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276696379524) (lf 9371981942711529554020) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 15638241445) (lf 8781559983183671934988) (lf 15638241445) (lf 15638241445)) (node (lf 3342673) (lf 1044926379995103270) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 102263909990440) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577765) (lf 116559775957036) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 114361558327376) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 12349341718) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 1035933476740448320) (lf 11879456905) (lf 11879456905)) (node (lf 12349489318) (lf 8265060184905422045248) (lf 12349489318) (lf 12349489318)) (node (lf 53332287234073) (lf 7010501413119470108680) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018081) (lf 7453376403172240179226) (lf 17249018081) (lf 17249018081))) (node (node (lf 837756402512576650) (lf 837753097467265048) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691421857) (lf 9150593979034708475980) (lf 106115691421857) (lf 106115691421857)) (node (lf 17114587355) (lf 7305577262904345001996) (lf 17114587355) (lf 17114587355)) (node (lf 3244331) (lf 7010555471708161441828) (lf 3244331) (lf 3244331))) (node (node (lf 125355869642914) (lf 981879282806915112) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486430125394151096454) (lf 1103492968507588616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 693635712381304852) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244383) (lf 936849889374634032) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1044939579503476798) (lf 1106053)) (node (lf 26940786647049) (lf 981894675969933352) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638012041) (lf 134700107235348) (lf 15638012041) (lf 15638012041)) (node (lf 136904835899593) (lf 6494001592850987663380) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 900814488306286603) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 8265006138411358617658) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 720657313366704136) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800679) (lf 111063023042582) (lf 8523800679) (lf 8523800679))) (node (node (lf 5704458261) (lf 1117004866834595916) (lf 5704458261) (lf 5704458261)) (node (lf 855787295844221098) (lf 9371954901322555981888) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245066907) (lf 7453250292487068925960) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 91270203244582) (lf 3178765) (lf 3178765))) (node (node (lf 14966595743) (lf 9150422813661565763608) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 125358553464916) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564941984) (lf 909815095054909452) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440955) (lf 1071946878650351652) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3473789) (lf 891817185730150462) (lf 872488965)) (node (lf 102815948431523) (lf 14630469672) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698504387) (lf 792723702625468452) (lf 14698504387) (lf 14698504387)) (node (lf 130857723052202) (lf 936849887495585812) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 81605370723245044590002182) (lf 918836583665713163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 8043735281518988918842) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916691) (lf 792708304429301768) (lf 14295916691) (lf 14295916691)) (node (lf 893021) (lf 1044957166320730134) (lf 893021) (lf 893021))) (node (node (lf 1253401) (lf 14630469643) (lf 1253401) (lf 1253401)) (node (lf 11732417495893935505438) (lf 8412697192288196706376) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 761941) (lf 7453340364479616499720) (lf 761941) (lf 761941)) (node (lf 3326231) (lf 909831589071503422) (lf 3326231) (lf 3326231))) (node (node (lf 8265006124671624741008) (lf 8265060162915189489688) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15369609417) (lf 139652607492186) (lf 15369609417) (lf 15369609417)) (node (lf 1876069) (lf 909828289194442764) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 1071957877524906022) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 954846689523597323) (lf 999910174259609674) (lf 188423)) (node (lf 59926672416781) (lf 8412580083304722071596) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832738445) (lf 1103492970789290026) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538181550126) (lf 8560226080294565445652) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187857) (lf 1144016568994218042) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 9371972912422530613306) (lf 12550824099) (lf 12550824099)) (node (lf 14899888326) (lf 747685508200841224) (lf 14899888326) (lf 14899888326)) (node (lf 14093884496544902529086) (lf 7453250302382673575962) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101165808427144) (lf 15436144742) (lf 101165808427144) (lf 101165808427144)) (node (lf 140200551866543) (lf 9372062992111659581512) (lf 140200551866543) (lf 140200551866543)) (node (lf 12913288357932669026334) (lf 999873890375893000) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3309861) (lf 1071984265401319528) (lf 3309861) (lf 3309861))) (node (node (lf 15235113123) (lf 9150593950447406153752) (lf 15235113123) (lf 15235113123)) (node (lf 56629748359235) (lf 139653412798566) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029942616135) (lf 1044912086343942156) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 909828291207708714) (lf 3490133) (lf 3490133)))) (node (node (node (lf 110511187370117) (lf 112159246352424) (lf 110511187370117) (lf 110511187370117)) (node (lf 6936768500368374268044) (lf 119858310889516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 1103509464806129726) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 10738139158) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 954873081225707592) (lf 14027202705) (lf 14027202705)) (node (lf 16711688377) (lf 9150503900445091135552) (lf 16711688377) (lf 16711688377)) (node (lf 12691900407449987481624) (lf 738665111585325064) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3162371) (lf 909811793030365210) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 10200875032) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691323553) (lf 9371972922318135263308) (lf 106115691323553) (lf 106115691323553)) (node (lf 9371954918371161129118) (lf 8191020978444014092300) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440941) (lf 8560081973902582349860) (lf 3440941) (lf 3440941))) (node (node (lf 125355869642884) (lf 1116987273641295912) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453641) (lf 1103463281961631756) (lf 44535120453641) (lf 44535120453641)) (node (lf 1044962122311188646) (lf 765699907515662356) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3408225) (lf 7453340386469849055280) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 8560181059691454447664) (lf 155653)) (node (lf 10847144907794593103878) (lf 981886979388424232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 1103490769752735756) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273498665) (lf 909815095591780372) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 900803497552822404) (lf 123154362794024) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 125355869110316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 1103509466014089296) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 90165859352598) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 13422878792) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 9150539929242110165056) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 7010510420318724866056) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3318163) (lf 1071941381092212762) (lf 3318163) (lf 3318163))) (node (node (lf 1279072873453092876) (lf 8412490000317058220056) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115288670369) (lf 9372062994310682837068) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457348688) (lf 76971719704588) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211569) (lf 1044936279626416164) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3424633) (lf 936859785516154954) (lf 1204359)) (node (lf 10920940888539839889416) (lf 1026932871938015272) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 50032947060803) (lf 16442982422) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080093896) (lf 8560036929110215540756) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 774698310208405636) (lf 1026915282369413164) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452199) (lf 8265042167208377647162) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322191048) (lf 7010429355525432049672) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206716307161176) (lf 1044939574134423574) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 83572884127876) (lf 1026937269984591883) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953559227) (lf 139650862661696) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253801626) (lf 7453277314084833198088) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162383) (lf 101166882226224) (lf 3162383) (lf 3162383))) (node (node (lf 106113677910169) (lf 8412580072309605793816) (lf 106113677910169) (lf 106113677910169)) (node (lf 13624729795) (lf 9371981933915436531796) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 7453223273088327909388) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 7305703377987562766374) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 999903577189843006) (lf 10000343173)) (node (lf 12550791339) (lf 15301640232) (lf 12550791339) (lf 12550791339)) (node (lf 59928551710733) (lf 1103509463061299236) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693613) (lf 7453340371076686266388) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695889) (lf 981886982677020730) (lf 1695889) (lf 1695889)) (node (lf 105564995961004) (lf 9371900854828492554298) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569875) (lf 936823494652641288) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 891800697484918810) (lf 2105533) (lf 2105533))) (node (node (lf 1261056275853262868) (lf 1026943869671735392) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691405487) (lf 123158724870216) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305045) (lf 7674737322161552801800) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 108862389289030) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 8043735262827291246616) (lf 2886000675) (lf 2886000675)) (node (lf 15369674957) (lf 9371972933313251541088) (lf 15369674957) (lf 15369674957)) (node (lf 1603338648727339044) (lf 855760900920426508) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3195211) (lf 8560181054193896308774) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 1026904286984699928) (lf 1071971067906162768) (lf 1630343)) (node (lf 97318390292645) (lf 7822338316140471222316) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 1103490772168654896) (lf 6376005711) (lf 6376005711)) (node (lf 17114718383) (lf 855768595756695574) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957257) (lf 954868679756480523) (lf 5435957257) (lf 5435957257)) (node (lf 20669825044) (lf 9372062984415078187066) (lf 20669825044) (lf 20669825044)) (node (lf 53332287332425) (lf 936836692550746120) (lf 53332287332425) (lf 53332287332425)) (node (lf 140754603065566) (lf 909828290133966874) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 3959644179) (lf 16644104312) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 9150539935839179931724) (lf 1581121) (lf 1581121)) (node (lf 140202833862875) (lf 720657313635139596) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309863) (lf 747687704002871332) (lf 3309863) (lf 3309863))) (node (node (lf 6778331173) (lf 136349643374616) (lf 6778331173) (lf 6778331173)) (node (lf 12027736546106338197510) (lf 134700912934920) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608643271) (lf 855765297221779476) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359067) (lf 8560199070791429079082) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3539301) (lf 8560199074089963962416) (lf 155659)) (node (lf 1035923583015338118) (lf 1144016568389681192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 1103472078591655956) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 6125057704176870785044) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 221195) (lf 126453166161960) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 9371981911925203976236) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412365) (lf 5460866824533992112136) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 891803990382395414) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 954875280517398604) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 119859653066816) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825607806998102042) (lf 747672310840082440) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3383707) (lf 909817295420342308) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 7527109335172172431384) (lf 4228112411) (lf 4228112411)) (node (lf 7121298999747529801888) (lf 9150566961834990714964) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490641) (lf 693631314334793740) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 7674737337554715590692) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3539321) (lf 114361558040656) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 1008922871206674472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 90170691903524) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906463915) (lf 828759098391920660) (lf 15906463915) (lf 15906463915))) (node (node (lf 139275) (lf 11543863340) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 7822338323837052616762) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 666607517547266056) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140754200461496) (lf 1044943972181000214) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 116558232961156) (lf 1117009264881107028) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 112163608428616) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 8781442887394336833544) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 1044931881311469616) (lf 3293455) (lf 3293455))) (node (node (lf 123705863905425) (lf 7822320290746845429784) (lf 123705863905425) (lf 123705863905425)) (node (lf 13758963907) (lf 8412724223781565628506) (lf 13758963907) (lf 13758963907)) (node (lf 15369789635) (lf 7453232280287582666764) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 855785095410728998) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 83571943604235) (lf 936857580050448454) (lf 11074117765)) (node (lf 26941055131685) (lf 16643981352) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 1103490771497566246) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 891794095985967124) (lf 1941677) (lf 1941677))) (node (node (lf 1302663) (lf 12482723851) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 9150566947541339553850) (lf 1466419) (lf 1466419)) (node (lf 1531272257522515988) (lf 6125012661583527231496) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1941725) (lf 1044923084815794202) (lf 1941725) (lf 1941725))) (node (node (lf 101715631349909) (lf 1035953267949748324) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575583) (lf 125357748158536) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 7674755336560062316552) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 999910178688843850) (lf 3375389) (lf 3375389))) (node (node (lf 11476967587) (lf 9150539907251877609496) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964864194) (lf 139653010145376) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 128108474425509) (lf 8191246158425383026700) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178833) (lf 936839987864404006) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40134926016521) (lf 1116976279532273688) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460059277) (lf 9371864818334892130348) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 1103509463866605616) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 1044919782924828694) (lf 1007735) (lf 1007735))) (node (node (lf 11879456909) (lf 1008911876090232843) (lf 11879456909) (lf 11879456909)) (node (lf 12819259559) (lf 9150485886046581620800) (lf 12819259559) (lf 12819259559)) (node (lf 48933972287513) (lf 6272631650169745866760) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249067257) (lf 7453340374375221149722) (lf 17249067257) (lf 17249067257))) (node (node (lf 85232590957989897410068490) (lf 17046683659) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369008) (lf 119860458373196) (lf 21475369008) (lf 21475369008)) (node (lf 140202833862863) (lf 6493920523659648335884) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457321) (lf 7453250307880231714852) (lf 3457321) (lf 3457321))) (node (node (lf 125905692565667) (lf 864785690750451752) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503794375) (lf 101164197568520) (lf 15503794375) (lf 15503794375)) (node (lf 128108608413863) (lf 720660612706942996) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539291) (lf 1071950177185234986) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3309935) (lf 1044931877553242160) (lf 548883)) (node (lf 26940786663433) (lf 1008911876090232872) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 1103486372243030036) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835916005) (lf 7674584206371291693076) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1269899) (lf 136348770959400) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 7379562422871689527354) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 7305541231908302716936) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007253) (lf 1044928579017981974) (lf 2007253) (lf 2007253))) (node (node (lf 172051) (lf 13691314252) (lf 172051) (lf 172051)) (node (lf 105015911276699) (lf 8486511185782886891584) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439131) (lf 6494019600652427411464) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260681) (lf 101166211137574) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 8412553050711841521688) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933327044768) (lf 9150593983432754987092) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 765699906978791436) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522869) (lf 936838888352776228) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3391869) (lf 127555697705048) (lf 1597603)) (node (lf 96218878664867) (lf 1144030862041055272) (lf 96218878664867) (lf 96218878664867)) (node (lf 13758980291) (lf 1103473179177041956) (lf 13758980291) (lf 13758980291)) (node (lf 15235375275) (lf 855785094202769428) (lf 15235375275) (lf 15235375275))) (node (node (lf 253963) (lf 864793392365174842) (lf 253963) (lf 253963)) (node (lf 35737416605737) (lf 112162668904506) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 87970057207816) (lf 1745107) (lf 1745107)) (node (lf 1007707) (lf 122052099637270) (lf 1007707) (lf 1007707))) (node (node (lf 1252013892092182534) (lf 1008926169741606923) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 69823350956079) (lf 9150539933640156676168) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321741) (lf 101164197281800) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 12349341784) (lf 3227927) (lf 3227927))) (node (node (lf 1008894837821472912) (lf 9150485864056349065240) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369609411) (lf 125358956118106) (lf 15369609411) (lf 15369609411)) (node (lf 15504007331) (lf 7305703363693911605260) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 101166210547750) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 837753097467133963) (lf 8560289158177139441734) (lf 1351813)) (node (lf 59926403964965) (lf 8412553061706957799468) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906513101) (lf 1103509463195516966) (lf 15906513101) (lf 15906513101)) (node (lf 1957999) (lf 909808494495481876) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 1116994970222805003) (lf 1695903) (lf 1695903)) (node (lf 1532083) (lf 9371954898024021098554) (lf 1532083) (lf 1532083)) (node (lf 14832803989) (lf 693629115311538184) (lf 14832803989) (lf 14832803989)) (node (lf 2089087) (lf 828753601236353050) (lf 2089087) (lf 2089087))) (node (node (lf 87971199090824) (lf 1117018061242564708) (lf 87971199090824) (lf 87971199090824)) (node (lf 12819325103) (lf 9371981927318366765128) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701855) (lf 936823495189987336) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522845) (lf 1044949473497514064) (lf 3522845) (lf 3522845))) (node (node (lf 12013854883) (lf 9371927857734559154200) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964814980) (lf 136354743648356) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 15906676901) (lf 936825694213242892) (lf 15906676901) (lf 15906676901)) (node (lf 3375445) (lf 7305703380186586021930) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605864921497911300) (lf 105562176487464) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 9150539918246993887276) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 134705745166440) (lf 14027448523) (lf 14027448523)) (node (lf 1007715) (lf 108862389141526) (lf 1007715) (lf 1007715))) (node (node (lf 14026940553) (lf 12885426187) (lf 14026940553) (lf 14026940553)) (node (lf 12752191654) (lf 8412634137495366893632) (lf 12752191654) (lf 12752191654)) (node (lf 66526963769369) (lf 7305649318299359805448) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018049) (lf 891797394520850458) (lf 17249018049) (lf 17249018049))) (node (node (lf 981871590588432522) (lf 918817891967893528) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389105) (lf 9371954907919625748556) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070879) (lf 7453151215494289850380) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 7305703376888051138596) (lf 3260715) (lf 3260715))) (node (node (lf 1026915284114751620) (lf 1008900880973791272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 134699301928968) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 8559982885914686996500) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 101166881636400) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 909835988728627270) (lf 1138821)) (node (lf 57727649128485) (lf 13422362664) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 1103503964429336596) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 828753600833699860) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5167751181) (lf 900814492802809900) (lf 5167751181) (lf 5167751181)) (node (lf 11879702699) (lf 105565599039546) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 6051198663690790535176) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 12348751894) (lf 2039929) (lf 2039929))) (node (node (lf 172037) (lf 981901276059746388) (lf 172037) (lf 172037)) (node (lf 855787295844221082) (lf 125357211287616) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245001371) (lf 765686709349597192) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 1044926383753330726) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 9371783742546483036184) (lf 12819095707) (lf 12819095707)) (node (lf 1630403) (lf 9150611997831264501844) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005126304) (lf 936836692819181580) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506491) (lf 828755801064947750) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 8560181067388035842110) (lf 1409359877)) (node (lf 11611234467) (lf 1144034160575987752) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 101166076616740) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129757540335786) (lf 101165002588180) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1187979) (lf 918836587893719098) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681310224) (lf 8265096210403906191418) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1794259) (lf 101164196741128) (lf 1794259) (lf 1794259)) (node (lf 208915397443676) (lf 738678310154043418) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 13745439023113) (lf 14630871130) (lf 13745439023113) (lf 13745439023113)) (node (lf 96114251527134608856825886) (lf 119860189937736) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 761933) (lf 7674701293364533772296) (lf 761933) (lf 761933)) (node (lf 3408153) (lf 936853186835775550) (lf 3408153) (lf 3408153))) (node (node (lf 1008911880453030032) (lf 8412634115505134338072) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13758963845) (lf 9372063002007264231514) (lf 13758963845) (lf 13758963845)) (node (lf 59930162520101) (lf 936849886958714892) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260743) (lf 7453340380972290916390) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 954846693215076376) (lf 1044946171204403274) (lf 319495)) (node (lf 59926403915789) (lf 105564659515436) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 1103509463463952426) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 999880487445659668) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140957193) (lf 1144016569262653498) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 126456320278586) (lf 12550824083) (lf 12550824083)) (node (lf 1818834) (lf 792721504474628104) (lf 1818834) (lf 1818834)) (node (lf 14093884496544902398014) (lf 765696604954247194) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 828750302635262088) (lf 15435874315) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 140200551866527) (lf 8043735291414593568844) (lf 140200551866527) (lf 140200551866527)) (node (lf 12913288357932668928030) (lf 1044909887320686600) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162407) (lf 6494001601647080685604) (lf 3162407) (lf 3162407))) (node (node (lf 8338730055520019054755) (lf 125354526933016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027628456416746422278) (lf 139654620758136) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029942616103) (lf 1071933684510818316) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 1044936280029069354) (lf 3539285) (lf 3539285)))) (node (node (node (lf 110511187435657) (lf 116557292929064) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488486564) (lf 8412724198492798189612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 1103503967784779846) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 127554087092246) (lf 811059) (lf 811059))) (node (node (lf 7674638256168252833928) (lf 981894678989979720) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622809) (lf 8043735284817523802176) (lf 16711622809) (lf 16711622809)) (node (lf 12691900407449987383320) (lf 8560027915313891016712) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3187075) (lf 8560199061995336056858) (lf 3187075) (lf 3187075))) (node (node (lf 1812111373) (lf 7084324427007554584600) (lf 1812111373) (lf 1812111373)) (node (lf 141300197744817) (lf 126457528238156) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843297) (lf 8559955859918876213260) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 891813892295540772) (lf 3457325) (lf 3457325))) (node (node (lf 1368103) (lf 1144008871808172072) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 666609718919331852) (lf 57730333745223) (lf 57730333745223)) (node (lf 1071983720075411622) (lf 792721505279934484) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440993) (lf 855780692129726512) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 7674755358550294872112) (lf 286725)) (node (lf 11745419427) (lf 1008908577555300392) (lf 11745419427) (lf 11745419427)) (node (lf 57729796874249) (lf 1103492968776024076) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 936836693356052500) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 900803498022609030) (lf 123151745089547) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1433647) (lf 9150611975841031946284) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 134705744511064) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 1044925280483049494) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 13422362635) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 9371900858127027437632) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961242) (lf 7305658325498614562824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 747687708834709540) (lf 3350935) (lf 3350935))) (node (node (lf 156136825323532) (lf 94568200896536) (lf 156136825323532) (lf 156136825323532)) (node (lf 141300197695665) (lf 8265123246295321624660) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457315920) (lf 1044912086343401484) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244337) (lf 7305766427282834440228) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3449251) (lf 111063023157322) (lf 1335431)) (node (lf 10920940892388331929608) (lf 13690830888) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 99739700883462732043010058) (lf 134701985955862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080077512) (lf 828755799856988180) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 918813498284261508) (lf 1035922481624170540) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819226795) (lf 8412616119798322495546) (lf 12819226795) (lf 12819226795)) (node (lf 8265082710607389065360) (lf 7305577260705321746440) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 206716307046488) (lf 909835981346619414) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 954846693886673028) (lf 1026937272601968724) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107373) (lf 7822338331533634011208) (lf 12685107373) (lf 12685107373)) (node (lf 990912328639266970) (lf 7674638242969750470664) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211535) (lf 891809493980594224) (lf 3211535) (lf 3211535))) (node (node (lf 123705863954585) (lf 105563317338136) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161600707) (lf 136353669906516) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 738667310608580620) (lf 6778806339) (lf 6778806339)) (node (lf 3309887) (lf 7453277330577507614758) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 1044939574134636606) (lf 11074084997)) (node (lf 12550758563) (lf 1117018059967332392) (lf 12550758563) (lf 12550758563)) (node (lf 59928820162573) (lf 1103478676869480486) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 855765298966937620) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302667) (lf 1026922978950807610) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 8265123232001670463546) (lf 97318457409680) (lf 97318457409680)) (node (lf 1744981) (lf 74772696449032) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 909815095994433562) (lf 2007277) (lf 2007277))) (node (node (lf 1261056275853262856) (lf 15033491552) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115691405471) (lf 9150593976835685220424) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305037) (lf 891787498916200456) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 1044943975939375174) (lf 3195163) (lf 3195163))) (node (node (lf 3422871587) (lf 8265096191712208519192) (lf 3422871587) (lf 3422871587)) (node (lf 14295867525) (lf 126458870415456) (lf 14295867525) (lf 14295867525)) (node (lf 1603340847750594596) (lf 7453376395475658784780) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3244363) (lf 7674755353052736733222) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 10201653272) (lf 1044957166320730200) (lf 1122313)) (node (lf 103915728511147) (lf 8043699245025388494892) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449747535) (lf 1103492971191943216) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452495) (lf 909811792090447894) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436219409) (lf 954868683447631936) (lf 5436219409) (lf 5436219409)) (node (lf 12819308723) (lf 7822320312737077985344) (lf 12819308723) (lf 12819308723)) (node (lf 66526963769429) (lf 87970057748488) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754603065534) (lf 936849887898239002) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 6107127827) (lf 16643981323) (lf 6107127827) (lf 6107127827)) (node (lf 175926223028272) (lf 9371900864724097204300) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 6051198665889813790732) (lf 15101321423) (lf 15101321423)) (node (lf 3326247) (lf 8560036937906308562980) (lf 3326247) (lf 3326247))) (node (node (lf 6778363941) (lf 139648178307096) (lf 6778363941) (lf 6778363941)) (node (lf 13490512067) (lf 1103472077786349576) (lf 13490512067) (lf 13490512067)) (node (lf 128108608643239) (lf 909808493555531796) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391835) (lf 936842186887659562) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3162479) (lf 8781560002974881234992) (lf 286731)) (node (lf 26940786663461) (lf 918839882200645672) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512009) (lf 1103473178103300116) (lf 13490512009) (lf 13490512009)) (node (lf 66527500738601) (lf 6493992585651732906004) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 352267) (lf 1105960) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 136350985551916) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 720652915320127496) (lf 53331750395977) (lf 53331750395977)) (node (lf 134155586912434) (lf 909818389160312854) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 14161240211) (lf 981896874993221643) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 9150566950839874437184) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350219) (lf 8191102041038283653128) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 90170691616804) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 7822257240352062128152) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545776) (lf 9371927890719907987540) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025113761) (lf 8559982881516640485388) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424565) (lf 891802892078989348) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3187075) (lf 999913478834339920) (lf 1597579)) (node (lf 10994466657705893576714) (lf 1026937269984591912) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 134703463268422) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878283) (lf 7453277320681902964756) (lf 16040878283) (lf 16040878283))) (node (node (lf 253969) (lf 1116987274916986924) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 8043699252721969889338) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229187940496) (lf 8191020976244990836744) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905574121656) (lf 936859778536783894) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 116558434312324) (lf 1144030862645379156) (lf 116558434312324) (lf 116558434312324)) (node (lf 35738356244527) (lf 8265096218100487585864) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869901) (lf 891813890416492552) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 108864000491590) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454617) (lf 8043681219631762702360) (lf 123708011454617) (lf 123708011454617)) (node (lf 14295834819) (lf 8486511200076538052698) (lf 14295834819) (lf 14295834819)) (node (lf 15369789603) (lf 747674509863337996) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 891813892429758502) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155205) (lf 9060024331) (lf 8560226107782356140102) (lf 1155205)) (node (lf 26941055131661) (lf 17046683688) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738507) (lf 1103492970520854566) (lf 14832738507) (lf 14832738507)) (node (lf 15906676941) (lf 8191246162823429537812) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 12483387450) (lf 1433735) (lf 1433735)) (node (lf 483379) (lf 9371927876426256826426) (lf 483379) (lf 483379)) (node (lf 1531274456545771540) (lf 7305604282303086018568) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1941693) (lf 6493992588950267789338) (lf 1941693) (lf 1941693))) (node (node (lf 101715094446217) (lf 15301927012) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114341567) (lf 9150611991234194735176) (lf 17114341567) (lf 17114341567)) (node (lf 53332690034767) (lf 909801897425715208) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391773) (lf 1044946174962630730) (lf 3391773) (lf 3391773))) (node (node (lf 12013838499) (lf 9371900836136794882072) (lf 12013838499) (lf 12013838499)) (node (lf 954875284611940484) (lf 9372063005305799114848) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 15369789605) (lf 7674755338759085572108) (lf 15369789605) (lf 15369789605)) (node (lf 3211601) (lf 8560226090190170095654) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40134926082057) (lf 1143997877296545816) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915728511141) (lf 8043735273822407524396) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 1103512762401538096) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 90170691190806) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 1008911878976176192) (lf 14026940557) (lf 14026940557)) (node (lf 104465954128038) (lf 7822338327135587500096) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526426865689) (lf 6493992579054663139336) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249067233) (lf 855768597501820954) (lf 17249067233) (lf 17249067233))) (node (node (lf 120409073901723) (lf 1144050654123114616) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691421881) (lf 8412724216084984234060) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202833862815) (lf 828743704692031500) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162411) (lf 765702102512386084) (lf 3162411) (lf 3162411))) (node (node (lf 125905692565637) (lf 918828887084204072) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 1103486371437723656) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526599) (lf 828747003763834900) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162463) (lf 891813893100847152) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548899) (lf 3342703) (lf 1071953475720118320) (lf 548899)) (node (lf 57727649128487) (lf 1026926274868150312) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638077641) (lf 1103492969312894996) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659657) (lf 738671708655091732) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1400971) (lf 139646432772107) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 7527136375461634375738) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502292496) (lf 7453115184498247565320) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523817079) (lf 909823886718533654) (lf 8523817079) (lf 8523817079))) (node (node (lf 204821) (lf 13690830859) (lf 204821) (lf 204821)) (node (lf 105015911211163) (lf 123158187999296) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 7010528434717234380808) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 891803996422455334) (lf 3293449) (lf 3293449))) (node (node (lf 10805829787) (lf 8486340027006813945880) (lf 10805829787) (lf 10805829787)) (node (lf 9445602263833815416992) (lf 9371954912317672259668) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214564942032) (lf 101165808320524) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359035) (lf 999889283538681892) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 130854232637528) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 1008926169741606952) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698520779) (lf 1103475378200330276) (lf 14698520779) (lf 14698520779)) (node (lf 130857723248842) (lf 891813891221798932) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 647199) (lf 900822189384204346) (lf 647199) (lf 647199)) (node (lf 26941055115281) (lf 9150503897146556252218) (lf 26941055115281) (lf 26941055115281)) (node (lf 14698586323) (lf 738665108095549448) (lf 14698586323) (lf 14698586323)) (node (lf 1007675) (lf 127550328864790) (lf 1007675) (lf 1007675))) (node (node (lf 1252017190694215686) (lf 1008926172627337306) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 69823350956063) (lf 9371900862525073948744) (lf 69823350956063) (lf 69823350956063)) (node (lf 794717) (lf 1044936277747367944) (lf 794717) (lf 794717)) (node (lf 3277079) (lf 127555698163816) (lf 3277079) (lf 3277079))) (node (node (lf 1008911880453079192) (lf 9371846792941266337816) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15369674947) (lf 126458467762266) (lf 15369674947) (lf 15369674947)) (node (lf 1859779) (lf 7453277316283856453644) (lf 1859779) (lf 1859779)) (node (lf 3162439) (lf 999900283486847014) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 900803497418096664) (lf 936859779073704010) (lf 1105927)) (node (lf 26941055082509) (lf 102266124582956) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432077) (lf 1103478677137915946) (lf 14027432077) (lf 14027432077)) (node (lf 1648378493358686254) (lf 8560199058696801173524) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695919) (lf 1116994971498381370) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 125356808634426) (lf 1466531) (lf 1466531)) (node (lf 1098999269653364884) (lf 8559982879317617229832) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826438225983) (lf 7453232287984164061210) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101165808427156) (lf 1144039658134208523) (lf 101165808427156) (lf 101165808427156)) (node (lf 12819325087) (lf 136352864600136) (lf 12819325087) (lf 12819325087)) (node (lf 69825364451407) (lf 8560226073697495678984) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195173) (lf 127554087092312) (lf 3195173) (lf 3195173))) (node (node (lf 15235080355) (lf 8412724187497681911832) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964864132) (lf 139653278580836) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 9003074085041039229092) (lf 8781587004781436207116) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391829) (lf 7453277332776530870314) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605869319544422404) (lf 105562444922920) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577741) (lf 9371900847131911159852) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1103490773108179006) (lf 14027448519) (lf 14027448519)) (node (lf 1007699) (lf 111061412429846) (lf 1007699) (lf 1007699))) (node (node (lf 11879587985) (lf 1116998270033264704) (lf 11879587985) (lf 11879587985)) (node (lf 12752142502) (lf 8486421113790339317824) (lf 12752142502) (lf 12752142502)) (node (lf 66526426767385) (lf 7453223270889304653832) (lf 66526426767385) (lf 66526426767385)) (node (lf 17248821441) (lf 8560181047596826542106) (lf 17248821441) (lf 17248821441))) (node (node (lf 981886983952621706) (lf 981868287690604568) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691389089) (lf 125358016593996) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114587343) (lf 7674512144379207122956) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 7453277329477995986980) (lf 3309867) (lf 3309867))) (node (node (lf 125355399856260) (lf 1026915279751708712) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852103) (lf 1103503963624030216) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071984270166999238) (lf 738678309751390228) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3318163) (lf 1044936280431722544) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 936857586492899398) (lf 1204357)) (node (lf 57727112224777) (lf 954875276826345512) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 1103509461987557396) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136355080093924) (lf 7453232284685629177876) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000834017446539126980612) (lf 954857684640038923) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 9150449853951027707962) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 6124985639985762959368) (lf 123709085556937) (lf 123709085556937)) (node (lf 66528440295513) (lf 909831583300042774) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 696341) (lf 981901273039798283) (lf 696341) (lf 696341)) (node (lf 855787295844155546) (lf 126456722931776) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 120410684874907) (lf 828759097586614280) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 891806195445710890) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 7527136356769936703512) (lf 14966579355) (lf 14966579355)) (node (lf 1663171) (lf 9371972926716181774420) (lf 1663171) (lf 1663171)) (node (lf 1153045214564843680) (lf 87970326183948) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522875) (lf 7453250308979743342630) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 7674755366246876266558) (lf 2483101701)) (node (lf 12550774955) (lf 1026943867054456872) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 1103490771363348516) (lf 1679437) (lf 1679437)) (node (lf 130857051963562) (lf 999900282278887444) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187975) (lf 954865384644313146) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 8412670162993851039802) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728707) (lf 855758700152012808) (lf 1728707) (lf 1728707)) (node (lf 2105589) (lf 747685509408800794) (lf 2105589) (lf 2105589))) (node (node (lf 48929945346069) (lf 1117012563415990362) (lf 48929945346069) (lf 48929945346069)) (node (lf 11732696719620923834398) (lf 9371927884122838220872) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101305051) (lf 855758701897170952) (lf 15101305051) (lf 15101305051)) (node (lf 3424537) (lf 104464342777918) (lf 3424537) (lf 3424537))) (node (node (lf 1335331) (lf 112160387203096) (lf 1335331) (lf 1335331)) (node (lf 15369674953) (lf 8486529217773582450784) (lf 15369674953) (lf 15369674953)) (node (lf 59930430971941) (lf 101164465717260) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293511) (lf 855775194571587622) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 981868290710913048) (lf 1071967769371279434) (lf 581639)) (node (lf 11068262641749675245580) (lf 9150449846254446313516) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 134702523875376) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1044916484390453268) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 918839882200645643) (lf 3288473613) (lf 3288473613)) (node (lf 20669939748) (lf 9150620990736868098106) (lf 20669939748) (lf 20669939748)) (node (lf 1720518) (lf 101165808287752) (lf 1720518) (lf 1720518)) (node (lf 14093884496544365527102) (lf 7305703371390492999706) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 15436177510) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 8265096220299510841420) (lf 17114325167) (lf 17114325167)) (node (lf 12913288357382577569822) (lf 8781695088973470040072) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211559) (lf 828753601907441700) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 9371972893730832941080) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1103458883646619656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 87970862514196) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178841) (lf 7453340383171314171946) (lf 3178841) (lf 3178841)))) (node (node (node (lf 684626317392527492) (lf 116553870016523) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707655931444491223180) (lf 8486511174787770613804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 1103509465343000646) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 792723697592205334) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 981894679258415176) (lf 1204243) (lf 1204243)) (node (lf 136902151184537) (lf 8265096213702441074752) (lf 136902151184537) (lf 136902151184537)) (node (lf 1794139) (lf 6272640657369000624136) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 936833390794637338) (lf 3195139) (lf 3195139))) (node (node (lf 156132396138508) (lf 7379472332187444281368) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115557171377) (lf 9371981929517390020684) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018385) (lf 8781316788803793485836) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506477) (lf 909828290805055524) (lf 3506477) (lf 3506477))) (node (node (lf 10846892702916925472774) (lf 864793387331960872) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 48933166964745) (lf 1103472078054785036) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 101165808386068) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 7453376415266868084784) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p39042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47f606080d3058d47ee8ca87d0a3f3088420087bb80b21eea8fbc725017547d612582baa3e70c141a041fb83f608023b2c1ff0eca1fdc39c8138a3e30cb417b51ef80b2084401f8070a3db0c1419d51eba32a1e1a8acd1590e1d47a60c480c101a61b5c19f83650591450602c91790fee1d940ff8013000e45028bcc0590e2e1ce48bc47a590261e928f3c0c123cb034c16451e384960b0a8f0c38504e20b2a8a8c0190176454437f51df8fee1dda8eec1cd05011f063d487c0a3b70dd41645169a2d202ea8ecc1cd03e11c9e39380baa13702ec24c909b0e49475e8d9836ca3ab0dd417b51d385d60e4a8e8d1950e3d04c60828130845b0c1411651cf85420d8a8e6c08f0459472e8d382230eda20a2883c2b506d91dae883876aa3930ccc1b351c7908a1e6641b8798a38b204c3ba51c38ba607da8e0c0ed235d46fe07b82c88e471f4c3d48722a37b036c16451bb81da09c416151b9853e0b228dbc09301da09c48a251b5835e16828d9c8250f5d1c1638287d2a36315ec24184dea35f09c416351ad8d4646ae35e8823106e20d28d4c7910edb20643b6511d896613bc296911c8e171c2c3ed51a78d2e1a8a8a3d1470ee51f9e41b87e6904b209c412472d8e5a02ea3ebc8370fad436e16782e08edf1dbc86d82b8a34b0b3c16f51a381d644c2420c8431082445a8d0c47b01b11d76074875ca33f072c0f8519782a2465a894c151225146461679190a33b174c0fa519b905e1dba8ccc81f0ec1465e1bb80f10365465640f8712a317017410a918aa3270a3c8b7413380b604ca8b7c05b22dd464616f910306111e5e4218796a31f0b7c8bad1150d451c768ba871ca31b1dc48bad1750575434e02290d2a31700f4038513390621c72386d13305751b7638686dca3131c3488b470381761ca43818761040545ee047805d038a45ec11791878ebe46164188770a30701748bd51698e4a20bc38d516581be095c15d475d81264592383c7c10e0b02ec383872e8dfb1d743b286fd0e0a1c3c3df9168a3031ca405d47bb81761c9439486fd0e061c3c3dd9169a2d201d28bfc81f0f7545f63b287f70f7d45ee0e28200a2f301c40028130a163011c85851778e3a45d64188784a2e7026423a80d8a2e3207c39a516f81761ca48b6c7030e6a04e28b5c47909c51e263828788a2d300241ef5131812644c28b3c82f0e61459602180a4a2c7016c8a6407f827601fa8b0c40b07a1457e20a84dea277017489d80baa27b44f43ae515d831604c28adc2ab05e5456637e87310265455e417875ca2ab018403f474790621d1a3dbc82f0f6d454e05d87290e061eec1ee515190621c9a8a7c37b06c544ee89d872ca29b04148a5c0bb22931ca48a3c7030e6a04ca8a2c04d0149450e39b88130ec545060988071227f1cc489ec82f0e1d44ee0ff91398e0a1d9289bc04300fd07ee3b280bb0e0a1cb20f9c1f3004207ea0bbc09502ed44d60e281fea26702ec3c1882f0e4944c602580a4810b0184042512f8d2e1b6c83a86a0a25b0a84850512b804600d40f8509180924242386c8410e1a20ce41986bca25303c403f417b812a05ea893c3d909bd41de34b9076a24b03541b1512385f20b5c1785103a2061e5a356c6950d5944860ea81d70d1d447e34886190d55447626587db0d4a1c2e385882aa23714dc2c1511982d2060288bc69722114456411878d906e1e32384c8250e121ebc1b3511385660d9a885c6bd0b0a442c41a51118d221bd417d86aca21f430c01b510d8fae442e41b87faa2131acc36e478f8f1e0da4883c7090f5d4416420910390861e2a880c2e1218b1af4862878e903b207434050ff8ea21f6641387d88fcb1f94421874c8e831c2c3a050fd8fd620043ce50fb90861f9287cc75121ef209c3c750f5854e0922879c581095f209441387fc894b129406284aea1e3007c01983cea1df073c0e68320a1db07341358248a1d7136408850e980c203cc03f50e78212049284bc3a5212d43965bb8b810c022df2871cadd0c122822870d0e11aaa0fe46a350e18806355c1fe8d44a1bf049401881f6a1bb0aec3ae90db905e1e0a86cc3270641435e37890d586521b4a201c40307ee3522869c06101e2052c040400180120014000846307ee0f7409987bd21a3204c39b50cf80ca11f4866c3f32197179434750c98196034401b50c78d7a201c862c8271071430e0e781d10d1d43060a68124a17f2a3c85ec32715c142ee24380d8a173151c22e50b78d12137285ac5510b0942ce078806102a201fa3f7c82f0fdd06f605f80cd037106de0de80c1036d297e52f8327153d42c6030841d01051ac634886b0a15f1a4435650ad8b1e42ae23c84aca1530b24853c0d30371429603080f30105428e030841b0105428607b909f870a0b2284ec4930f6e426e41787cca1330a8c3355097813211f421e50958b2a164c369508981320e7c844509388ee0194205839d07e5424603080f50832020a847c19b0b1e11e42bd508d80c211dc20983f2a117018407a84190101422622584750879421e0e98248a10b1a8c2e18823100b20dc40250838d7a1df440c883aa103151c369507f8d1a0674178507d8a56141a83dc49d0946036283cc6970d6617ec2fe85ff0caa41de35186db20eb2084839c843108141c608781748977184c27886a6897312e425d8036a0df1a94836c67305bd) (ReplayFast.packedGroup 6 0x493416c82f6a1c3155c39a90e11e7644dc8b4c21519c5451e11987a1a30a1e8289bc1c50516486c3af918504660c1476350e1838a0a2c8708d3b042a486c3af9139230a1c5c117824b23463914930918aa1c3071414590e1042a33446618305031a04141198773225f45c409c50e1838a0a2c90d875f22724614119822f060a092c6688e672346038c0c89179027a37c239ad0e11e52438439a8f3aa1c3010c85982f48aaf3b5c7de8f9f1f4e0c14149818d0aae36b412782310ee645c47478731820a04e22abced71f7a3e7c7d387311a12155c74747319f7a1cc47d34341832a0d0286fc193228d1dbe144876ea19f022c8b441fb80ba07ea381c05d0e051b7635986dca19b019486650a9812247e283ec46924451bf602f86fca0ef0e94867422d811e08b2421c6b3231120fe3599076907b17fc870483b80a2437a41bc0f7215120d6079913690630194916482f88c6481a413c08b2419207e148917a903b1adc8c8481980a207c240bc6b3225d100e202840280eb016403a407180b201c203bc05900ed01ce02c807280f3016403c450d8d6a1432284c6b50a11141635a850483ff01740ff409f8116027a117c08f045d05b6046816c87c3017c1f043df80be0f7a214c09108510f7602f83dc87cb017c1f243e380be0f8a102c05d0409080602e820084070174101413980b604e209ac05b026904de02d8136884f0244213442b812210aa119c08f046510b6048842c8db31acc36c43078d6e0c1a285c6b50a15141e35a8506902b1ad483e430d8d6e0c32185c6b706150c2635b83088db71acc36d46df8d661b7a118c08f0461204e413881c8e7f209c39f4807904e201a407c83710691f2641b87c88ef320dc3bc474f906e1d3a00cc81f00311f8640f87e08eb3207c3ac4801905e47da37dc82f0df51f0e417880e8f6b20bc3e147b38f6a1eca3cfc7b50f3d1e563da87948f031ed43c047558f6a1d523a1c7b50e851ffe40087fe8fd720043f547db90021f6a3a9c8010ea51f2e40c87ca90132064404468190861a023d4c7a9102d1fe63d487f88fa71ea43e947f78fee20523adc7f70eb51fd640987f48fc7204c3f146ff90621bfa3abc8310ead1af641f86bc907320f435e4835906a1af240dc83b0d791c0641c86bc8d03206c34040198e02006237fc6ff00311bee37d8018a4d70c140c682930675486e02e921aa2bb041402d915ca1830144860526981d2010c8aa51978332465a87ac09721e9439e02890e6a1db025c876526780aa428a856c0f9215910f604c843c8157024c05540a9812602a22ebc6930bad0836031820c8493025c1245087812e421a355c6910d55135e34a84d687e701941f9408180c20202043c061010d029e04980a6814b024c052408380c2020a357c6910d5d41c604a907082eb02540ba4173812a05ca0bcc09502f1499602390a4a16303d485852638dde1b4a3b7c76f045d49860a19040a4bf32a40be8c96a4bb16dc01b525b88ae12a2389c713103e1e1c15e52598f221df640c877ca4af38e48c5c0e32315116622c9094a4ab03ac04980a7014a06cc92a8653065209f292ac0eb0126029c05281b50366194c13c86f72101494e329827ca49f093c6dd47859b3605f47024771845e1dc4418878505720d940d94da5849e09346d25129a252370c9278f89008e49468599018a49f0a2c04681c5049e08bc3b888310f0a037c10782baa25301840219129203144d612591a28ecb01740e0820f0ec91d860e2808f00ba0a348b68d8b049e08bc3b9881f0ec244d41079159a2b2011c769516d83220714047805d051a0c148b647358e621cd40218f2121663f6a39ac735243901fe02180e900c201fa90ecec723db010c8acc06122523b9239ac1c5011e0a3418282330ee6207c39a804301d2018403f81311d3648cc73b4131831a017409847318e623b5a8a2c05b228d1cc602180e900c201fc747810500b606347cf830501d20a348a387308f47174c1e84777820a062c3a5c0e300ba45648c54737811a1d2a398c08f012608cc11881c3049645147b14557a49606340718059060a023c14681310e621cdc39a882f1026207c38785570eea1e8c11882b523d9155e02c808f22f21fdc3bb921d04650d068b781390aae1ce43d38340a49b012c092524b82823f228b6c105046645b43b9474b82da1d2c1195249a282491e0a08fe2a48b15ec8e2c4bd0a4d1d2e8e2874a8f4f1fdc3d352438d861b441c743959fe20854698438d872a1b141c6524183224502874c04721d11d164178744a47f0a0c91ec0ed059148ee01983d4a473072c0fb472b87da137a05dc0bb0e56204c3fa8558a1170124845523780c2011c041523581d606ca919c043216548c639580baa45f011c859522d81f611dc06c522b81f648a623c80d8a2d345a404f522785460b228a4c059017601648a452258f6e1c3a911c05901221c1c90252218bb2424a90fc43f095148760038070a4370a4489a52198f721f1641887c4a42f025c14e80d88e4b016405d8725105e1c3c03a800703f548563e68498a427018c14f80d8a423031406b82c6a41f08548a0520d8076027a905c0c5059148268ca8772a3f3038c23491f8a40b118402c839b2409481e02c920587f60f7a394c7290175480e3e68494a403121427147298e52465403a472f8e5e02ea8ffc24b058d)) (q (ReplayFast.packedGroup 6 0x854107929b02a233dc6548cc302060ae422c8d4c8ee3009c0f8445981d606645f99287009a116215cc18b041e085467b928706ee066402e8289011e0ae46a982af05ce457419090d106c648c437184651aa10ae602e8289011e119c8a5427f8916071413f80e305721dc49048d9a8ee30ae413f848b0ee203e47a680e3038a495c904c24f23193d3607182890eee1c3c03880790076373c2028dd08eef07149274771857209fc071848b038a0a242ab87770ee204ec0a68dbb049e00ec9044771833207143b88f4d24af360c0a08dd09e9b07140cc877124f6360a3bbc2b904fe122c7a6813b1c92093c6ba87771b0539260e28289103e08bc2ec8773232a39227a6c55703320ae413f848b038a1dc46ba921b22721c5c8c5813d1b051dc60718289011e093c3b842b9857209fc7a691459cee05047a54f4d857209fc245929d1e1a013407182891cee062c0828f4b1e9a092c92b80ef228a3d2292bce770152451422b8f48a28b04140c58405204f3fec03c4f4d838a45123b7cf4908ce11947a886e31e990ae613f80e3091607140478557033203ac15c813b24ae409c8d1824b03660d943b750279c72050c81352a1a18607e294ad13d2435495e09d929aa2f345e409e81431d6145e66f381411ca9394e2428e13873a0fca15cc19901c6071414491791c2601349438e5324ae468c12582b9045e0d943b9919500f231c60758c71204e11642029024a4af45e4729929522721c5c92b4e539c26013407580e3038a0a240a692950ebe44e48c28717045e462c03c824b1caa101405484571ca54a560e2828903fd3926071918b00f2395420283ff1ca6424c7244e13a53a3dfc94e814d1c261ddc741517983324a6c0e2828918e245e494a8e38a53b038c144824d24c14a6e075929783320ddc0d95295a3164a06387924fa2ae07fa13fc48b038a0a249279281252a09fc06f8c971b760714144922f1b4a4a0a13fc1c505124a5c09d80f104fe4a4e0239154a503493c940807f19c54a3689b8772a503155c0cc924f027601fc5f9917924fb32a4661813f1a9d493e92780df24fa366c64b9281245e36ea940c0df04f636946dd8151130d49f692780e7015e036c2458289251a338c7a4927d1e1a4a048c1876321a24a4c73b5281a1623d3c2ef9280a4fb0714144824d045e1dcc798917124d2053c702927d1ced4a3606d848b251a4a6c026929d253f092c052529d8aae122c94680af038a0a24117877322e24a646984459814e11640dc529997e606648fb8ca902064a6294dc1c5051233dc1269282a53304cc661528d8aae066407380db00864a34869814b014e465c0da849f20494a36946848b038a0a24117877322e202bc93481511c723a6c93ec1030265493e24581c5051249f49279295a52a366a927c1c50512493c94bcc97252b093c9415293820a04ca927c27f245e493c0e28289250708bc9418772a5230abc947c48501b109fe0e28da5231909ee13f86cf04f549f624581c524fa338c8c6928d84961d72945c1f103a218f2940cf43082648da93ec48b24fa4a02370c2af0dc20d8a944c39d081a0f4a943c04d01d609e4052528181d64a04125824d19ee013405252858c961b4a941d19903fd4a060e2918d8512463293ec48b246649f293fd0c70b8d49f674d927ba436450c8ae52799d5e424c753448b89163c6293bc5d307a549d622b80a6a1cf20ec87381250b9a49ce085868e85730a2404782b90ede1e1c003919500e149c62e981f2a4df10147e4526d873a0f4a930c1c3007e4826117920900e149563268280a28b45141174fcb811e09340e1876e89170a242ab8fcb1b5a093c06f92611a123ec4245814d24a9122e1bb8dad007601640cc808f1d1e062c7e4814122ba1ccc86891330e2a48c404f8073091606cc07c8fc6a4c3438492ac17d1c3d493614481c3231b463411752498d7a48363d983689f97155c0cc920d2492387c7d8924d1ec6013462782e724663a3c684813d01c600f4110915d1f96434438a807307ea3f242028fc7245a174c22b83d0a49b086c7d892331a11492662791f71f6148362ab920d1f6148b61d1922387421a3a906c199189e47dc7478e1f24663424071813d007a481e038913fa27e45728fcc6ed215d47de0a69178a3231bbc2b486e4a31301c47fdc70f22ce04ca3b0d2331f611cd63ac87728aaf155c39a87611dc23f5c6db8f291ff607140be8e2f05260c141198773233207fc87083951a4a05341088f7722db439c17b50e181e2052c3b2c04522a91d863b08f210ec23b1c2ab81c505161cd43b28773233207fc10b8215041e1dd43d2876105ea338c79d926b06ca1e147a78f0d029e011441d83010c3602123b2c22f21c2093c6c547618aae1d8476d87351b623f7c0c682f51d2204143b28d1b042a037c145818d020a1d949248d1aa2531d8c86881388ecb0a2c91787651ed91d862ab81c505161cd417a91291dda362c733824f0ec208bc6688773042a44de8cc921aa253071414590e10ee645c48cc81ff042a44dc8948d3aa26f0854107818d226e1cc46615137a45e45b474150e1846608bc182824f1b851cd62ab87351ff63b840c68fd7060a0a4c0e282330ee645c43988e968e6b1cd42ab90e11db6346c0718215051644da8bdc4ad08b212a28bcc04b24a944de7ef818d1d22450409d813d1c52) (q (ReplayFast.packedGroup 6 0xdd48db8f7e9ddb0a44776870f038a466c117824b1f123ffc8148e389fff03b48984f899dda1c3c14881c5233608bc12580ed05420dd41614eed81da0a848f7923d06ea46bc7bf4e459c8a3bb47c481911ccd3e2619e8e4504fe16547c48ffea2b33be42028efa9fff3ffc10c8efd04223b4c14881c51cce45648ff822e9fff3ffc6c54f8981da3b1c7c482111da647847724f899fae1c3c8f78f88a2f708447c4d1b71da50dfe1bf86d29d3f1bbc2b486e89c8b0cf42ca8e9f042209fc8bd91f71f1240646e18e451e7547fe12592709c8b05f4722916d829a45b28fbc5950522071418282330ee645c40989199232a09fc19e8e9f042245ec8f6cd83007601cc7588205080a0ffc2ec9278a2f745ec8c4d1b71f1145ee148914d838a0c14119877322e204c48db8e829fff00ec7ff4e9f84fe165474f833ca1bf192c31e5029807a3ffa74fc291038a437c74f830504661dcc8ca91ef00e23a0c01d9028a1bf45ec1489140a05346dc6c1433d8b2a09fc19e902921be3342873c6630dc9437e07982a121be0b2215cc0f30571437e1ba8ee4a053439c8148fa71a6140a68148f631e62026c15c8784a05347b414881c52052360c6dd82a106ea462215cc045057140a68fb8fa71d36024c03082a10522071402e914d034240a486f91ff045d4536148808f00ba036422f914ca1bf041486f51f7831639da89dc291038a023c89d51eda32e360c02190b31d35465e1bd82a1052207148c4d15d0e660b0c8c2824b045d0cf613f833d21cf03cc07b8ce2867b165419e8eed21ce33428acc77322e204da873cec723da362c733819121ce43846f850e78522071408081330e664614117825322b10cf62ca833d0eea0a440e290bb9e760c14119877322e204c473b47a585460b1a3bac291038a05f48b487751c8a011492847758522071418282330ee645c409890e11bcd0cf613f859505220714873918922d20a440e2912d21760a440e2808f00ba1d74125822f230a1c9c16481c505221d74125822f0eea1e9413b90bb06ca3cec22f8291060a0cf436a918d9e5218ea8c4c595052207148b48595052207148968291038a1d74021824b045e1dcc8b890b3203204c474d517b831a062c74f50e78b2a0a440e2827f21ce45a669d830504661dcc8b881311985439e14881c521ce44b678c8dc2a1cf0a8c3ae82770c7542ee0c68f3a9d5f04c47574f19860a08cc6c18ed78ee6387e8b881309b5b0dec15091be8b2b3b5c2ca8dad04fe05f478c8e1f01ee3ec41c2814d0366034c8504fc78b1e06e27dec36524d53e7e37886e69ec70a8462dc37b0591165678c87611a1209fc7d88f9f1dae313c1c285931f8e03942ca912d1f7916568db8f6303860a4c18282330ee6465462d459381da20dc16585950b2609d413b86d298b746dc7b1803f00e6316c9378fc6a01f15243694ff186f60a848dd4c5b87ea03b4627838505920b2c06b827518b51d8676b87611fe23c62806c2d506413e9e1ba8fa69fe3438470f817d1b593e9e15082c88ec31d8478c4347868e03626dbc1a11b6d1cd60e1822f0e6a07aa794c66b1dc316c431e42b78c9a0a0a13fc27f056e3fc274bc055079d0ade13f82b71fb5392691683d28917121c2454e2f8516177432b4db7855e42ea692c5ab0c790ade13f82b71dc9155e82f847320b5122e3718c3084ff155c13f848b1f4e3ca47708db7232e349406e803b02fa38bc74b818b201a39240a09008a01b0534633821104323ddc806805121cd325e16783068917122c13f8557192e3b6c6c58ec7038a093c06f919719a208548c64c97891609fc2ab82b71b623c848cb8d1b192e491c7484c97a32e346c10a80df1d221d2e01d920689173b5c2458f9e84ff155c64b827f1f4e34943a58f28a01700d40fb50078f5a0d9a7ffd29500e13f5e8ab921a9c9304148c4474b9dc202347eb8291038a319c7248e971c5e062c082813d007a1d2c93d821104323ddc8069287082e316c23b847b1ffe403c2f18133228608127a6c477094d316e075917a8e9703ac148805d0126401c072874b00e61c3c4008f4d08c601947ff474ba00e1014804427f992e155c13f8f9f18b6346c3a58e291c923c827fdcffb23dd39260cc91f68e973b6c0818e91031604f43a5427fa016325c72480eb22d209fa904c3790da509fe72480eb04fd480e1ce83cea0572004397870f0f82480a13fc27f1d8d39268058c97241239248155235880a01e2724c13b2016325c13f8cd11d8e4a740a68ed31c92013494f502ba016325c8159209842a0adc668520380ea00241ee502b8aae09fc94b8ec6a017122c76b4c97992e49a40a88f289e9b11947a681a120153d3622f846701b20abc8074c97992e369693481511e41354e4009202992f010c15b90b31d8d30c6157866a872b44e40ff42b9829e455215bc48b0aae09fc1078215042e0adc15c8c3119c63c347988f4f008e1e140a790e6857308540e28289192e43841ca82b9045e330c3b98d4d831604148974c97992e33de6dd817d1c71325e8cb925e8573093c6d2922f192d0ade10b8215041e0adc6718f0d1e9e03a493342b7833203ac15c8377056e32a609d81b2857303ac10b820f072a3dfc933902a856f03ac0cc8215038a0ddc15b82b908b305340d942b786ee066414480af056e08bc3b99171246a054494c42b986ee) (ReplayFast.packedGroup 6 0x3a4674882e09d4716bc2d680369d3714dc6d24e918ce61a92747c4b70a413a0e25e85229cd70c9c3694d8b8a5a362a733d1b306d1399608f81849c8b1e5c3a64e1f847e18e2702c833059e1e5c1864df1a3561a826f3c23f0635370e167830c9b6346ac3524da5811a022c0c14d9b904a1a926c5c4b30a15360e02e87bf22fe44e48c0800f0401354604980eb01b1350600f81f09a77150c2934d31809e029a696c05103ed346e696818b1a3534b66968e6503263bc2696c191031a06547354d2581f23f1a68dc18f031a3a8a67bc3df19c7489403a4c7198e2348414d8d2c99a3066c07c92289987459c38d4ca98d2607da63cc5b10c6d31c6147828d1a81207e02180a68eeb15c425e85208b3f146c83845998b3e1b0c2cc476181e61d7602490a28b2b06440994593897a14fc2b08520867b041c13fc19702e502c63248d24815b05cc0bb810f0a4101fe126924c80d302b40348e9100fe491c68d407f9e423f6c02490b280d302b413f833d00fe02c403480e501ba164c7a48f311d8e165440f8f3a8b2b0a443ae4593a2f2495c1488de6816316547638595015a09fc2c987611a6201fc06d80b101591d8615c8ce28b27164c67145958ec216543ba4835833206ea2cac0ad0b2a09fa3c2c0fb058d1cde01f807480ff1cdc056914500fd1d2e2dc925c8bdf17bc347473780fe02b439b8e6702823bea39bc27f015a0cf439b80f723ca03dc6544737852207141bd838518e240621a0c0d3036501fe1a08ce304fe01fc05640b182761d9203fc07f027602c203fcec700fe1e122c9c13b00c220d43c24341867a0a440e280ad027609fc07b859321c2334463c81b30522071402e808f031206640cd8d3b19863544182810506821cda2c9d27d0e9604ec2c98ee498f30dec69d8c71860a451c7de476f8ad2165a3b0c27f015a1654698827f015a1654772827f015a1d2e2ca807f19ed165609d859381ee1dba1d3c3a9074e1a3a1edc7c107b90cf605687611a12492c74740b181e61d92056c27f0b2a0cf405880ad07b6346c07280dd1e423f846d88edb0b2646dc7b645938b261d2a3bbd13d04011d2e10881c11fbe3a44098c131228607fa1edc0ad1e42165419e80db015a0f6c6d880e11fc21ddc13f8f630e951dde7ed922f02a23db40438213083a3f923a5c0ad1db60cf405885951d223f7c0988739227207fc0e08f6d245e0bd21edc0ad24663f6a056c33d015e02c42ca827f038a1d2c06e80ad1d8e362c8bd877707b637c23bbd17b1cce040490d9143026502b619e874b01ba02c406d859504fe02b46cd87771b86465c6c14777838a3c622c9c37b08b30a8473b40ad867a1d2c07280b101b6165413f80ad0b26381463c804b06f606648d184590eee09d41388f7f0e1e00fc63880768b2708446d291a304e23dfc6208f91070a164a702c0ad067a16540e280b12176379e0e283dba346092c94140ad867a1d2c13f83db015936968db8f0c87b703941ed8c799e923cc440fc2a106ea39da1edc0db1ec50e2e91683ce815b0cf43a580e50b2a071405680b100ba09fc1c58f3b1c0a3d241828103007a08cc3b99195233200648db83991e1a084403b918307ea0f6c2ec8dbb1e850e2e3a58595067a02c413f838b042245348c4438b867a1d2c07280ad0162165413f881f18f238e4081803d1b4a40621c1c38b07061b4a6d2c1c500ba0c141198773232a466400c807723060e641fa83db0bb236ec80e475d838a0c143ae4c798162039440f80ad1b4a040c01e8de7070a31e42c94de7838a017418282330ee646548b89199003201dc098918307320fd41ed85d91d4e36ee23b83f29b4b49ec6f3481f838a40fc18282330ee645c4757474b867a16543a58cd101b648746c580e11df23b1c772922f02a2021c7698413083a094c7798efd0bbe084c40f474b867a165413f874b1b4a3cc46d280db232e3a6a6d2c375054246f23bad0e11a611d2e2ca833d01621d2a3b7c38523ca06ca3a5c1c521761dd46d281c50e961dba6d2c1c50ede48cc896476f838a45a23aed28d04651d2e6dd875d049608bc3b990191c3e3a6a19ec59504fe0cf43b78da50e963f6a714c4b30a091d2e3a58e831c511d2e3a582111eda0dd415091bb1b6205f476d474b9db63a44722874b1b613a0e1ba8f2101ee11660cc84589c8b3a44082818b06ea0a848dd8ffb1ed9369619e8fdb067a16543b7827f1b4a08447b68e4522da3c82722cf6d236e36c476d817d1c51369676d8fdf031a0a5c8a08e9098b7070494091ee8edf0cf413f8d1b1fb63b6c15c8e291b4a05f46d8433d8b2a09fc0e28291067a3914150876f18b6362c01d8ee506ea39dc8ac80730e1e466c7a74e7781f60b2262dc76f0542316c1088ed31dca0dd48dd4c5b8ede3b9407682a106ea46ec76982a10522478c930476f85421dbc79880f718b51dbe3b7818b1cee0dd43b7818b1dda084474182a101ee0b0c12581c5052208bc3b99199232a47b2741ce831efe3fc47984e8386ea0a848dd8e828edf0a440e2805d1dda08643b78f5101ee3cc27c4c40d07e53d4615082c906f63cc23b7c76f06ea0a84047872d23be3d3e7a7822e8edf1dbc7d34f4f84960b123b7c0fb01ee03141508f4f1e921dbc23384631ea23d0c2f4866a9ba7119c6e94eed9dda0a443bb870f00e249ec01d8d829ddb0a847768211247a)))) (q (q (ReplayFast.packedGroup 6 0x4df464e813f196d4df610a81431c1d4dce9ba93729977033c05f8061004a006c108820f26ea04ac1648cbb027e32826f0c01b004a4dec9bc8de0a6f7018c78d5379a6ea04aa9b7c0d1017e4dba6f0c06300c24de465c81431bc14de60318061028204fc64f537785f64da29bac065120312d426f48fb91f613b4274890091f7248c27988faa6e72214274887ca6e3178c107888aa6df186c256536d9cee404a9b5c5b10bf54da68d7936781a2033403290af0dda4d962bd9363897a137a739cdff027a39ca894d12904094d863d9884a9a57083c695535f8f1a0b823fed0f70ff94d7610b8ceea6b7033c05f82c8a6b30d249abc32507254c3e08b930ea6ab018c0308e0b1bf2086464d4e339c66328410c8e1aa6a74acc86d535186b24d3e16a82f6a69b08541088f70a6970854428534980ca018c9a3c5a90bf54d1600d802703ed4d0e2f18d22a683034405f84aca67f018c1a782f4a67b1c543de83fb07ba002403946358c6618d42fb508d874e423237ec6fd04014cee344868d03b94ce616a9337864e0c7299ac1c126670a641005331808603a4040532fa1920fca996c48507e54cae2d8863ea6531144993c39f0879146e28d817aa64b140c0b6473183161cc2991c05b03261cb23bac291040904e60c88138885f150c2178774a63f03a404153199cce1a9a4afc6992322257c98c931d86b23a7a98cc65d15b9257e74f9191055e1a64990895f06c2256c33180d925b22edc98c832d0ad21bbc33986710cda05a4184879d0f3e1d4c3f586bd0a1619042109323263a4c7c5be53238d32151c98e8b7ca64319748c8531f894216746a890b8a63b11140c1531b81f2166a98cd2db262a4b6625e92d8a62f17bc84953158a6214ec5c54fff864a3ffa989c117023e2722988c061035e0552987c11f10b14c36031820d005a0362985c823100a1702984c7e503054c1e19286d2a60b12d434752f98c864be286ac6f721a94c0e31086aaa60319f417152ff8ce219cc95b52fd869e4aaa97dc4bd0a420f5c27152f98c1a170297bc19922f54bd634b86a09fbf16ac0588fdf0c6d3ef62eb80551f794bce2d582390c714bc601b84b909ae04840d952ef8a56154428252ed87620f0c01b52eb830e43fc267523b803e48ea974c64503c60ad413140ab809e02aa973c099012e3b82972c6f50d554b8e2d483ed0bf54b8606e803b219d4b7e38090f705bd1dde3bb80748d5b1bd435652dda312160a96dc4b525b315a426e52d7835e0e5a96ac49f0b414b3604c80970162024c017801d0c964b32969c7db09914b46335863e9d8314fc76052cf90461e3486d52cd88ba127c1e952cb85c24b263ca882d0d494b1e29e853112214b160498097050209ec328929ca2a3170c212c8090f21108e211842522a14b0e29f81b4a18b43148d252c190464afe3c691a4a57b07840f388889d83026404a85650a49365604b8ec11b2a05f46fd4d958126025c6ca4ea78a66139c41c87010fb63a9a95dc4e9257312cc26552b1813202542a092b090bb045c08f885ca56f132c95ac2e125671e543ee52b1896e149a957c02d03e14ab601d8070a5571bc437452a9859209ea953c3290126007404b802d21ae32a414152a5903620242e04ec1812e025476052a38502032405e82c8a53f16a4347529d803a00b40fb529b8d6e203a94cc60f11214a5e723817d1b894a562b4859aa51b0b3c8805287807601cc8e88826a5071c2c2654ed39da61c0293ecf91099149ee0be8d9ea4f338f4774817d1b7d49be15281d3041949ae14f925ea4cf12d426e84df09063e220edc78d101e097417241d983b2076c3475261811e0a24396525f8396083237dc05d03821bea7c4c39d1f114976048846b1001495e1108fb88abb15fc2ae5251833a0c5c0b9524f81ee49360cc80d8a49703dc923c19b01b148ce23b84a8a4530a74132921d839a09228ffc0f1252541be1b487ad0f5e1e34412906ea3ef18345a951ed8c0e18045a64841908220828f2d17b01b2025419051e19af205046b051bd8c7e192c21e51bb827a050c74c51af80ca13826ebc4850dc9374e07c80eb1aed338e67183e29b9f374c6eb846d1b9d374e2308dd2a32f014409551898ffe20e28bdc097054e03628bcd09722db192c31c5169820204146b151598f5a0da28a6c05b2295451e12781c52399451602a91c2a27b015401b51318386094c8e6512d8dde1b92876c2c10652194c0508280a1770a240e1824d045d428e23885db07bd1c7638e809ea07f035c062820d0042020a1ebc47d07ad40a618b90f4a03b14cc2c087fb05971f5c26840a981da02a2162c2cb01860b1280cd0f70f5d3ffe1a182d506353fee2d285c29fe31bd43694fe5820e05ca094c12f003e04a27f0c61b0d553f7e15490ec9fb71bd417f90ae87af0e941f943cd879a008c1eb4fc7809e11447dec39f079d3e463ed88389eff154429585829edb150425b84d69ec719f42e04f518fae20142e0867b09913d3e29c844886170ccc1854f438a861a5c2d584370a423d0c31b4f498dee165a7a1c6550a9a1b6279dc5451e6312d426b4593886e164a790c79b1e3343dc86d4f0d847e436277ec5ab0c6d3be6196831c9de7150c21b85209de31d4c41c4eed8b5e00da772c5510a113b6e3f48ed38fb2132a763c6970d493abe15383629d4f209426586710d49) (q (ReplayFast.packedGroup 6 0xc4469c8d19052e0714119491d80c20194660802900360f3c0318d07017e02340be8c951f8e115c0528d431a8a09b413a84611a4634540739162917f01840328113019a00949d988bf02ea333a45fc06100ca044c9d993b5192a2fc405f801b014e0294670845b0ca60194270887d123a05a445f83270da60e242c881bc99c301840328ce0a76b0184032937302fa333a9d9c0651eda13842a685610376248e49184f112590c3e0668025061d4ec60308065198203340128191031634e4667830f861e05ca9c4c029003615149c44d1585160a4468a53af84ae027a9d6c55927571fe439d4cb3993e178c65944cd8fae13321c3d35b06ff0e1c1bf47058e0a125a385c70b0d4d4ea634484e2a74f1e5417241c983924e962a691aea7471a8c88a82e0a743038c10a828b10024534387800500e14e7e37b86d30702166a964c06525924e6e9cd83ff273b0fec816539ba0424e66202901ea72f01940309395107a4e5c1fb8d56a72b0ffc9ca539780ca018441e8d5ca72b0fec2009062a72707140fd45c9884a17228c1c29123054e4606880bf09513e3e06880bf1f1d3d861088c5a9b574db4071806500c63d846d5803f04ae209c8e88070a6db0acc10a8e709ea74db4830458d8b2216347a9538f9082469a9c6c025003604929c4c547079d4b2603280611a5e34d41fb8d32a09b095c38641c9a09a072295cc65d0dcd41369ba8025003604b27e0c02900361a5434983d29f1f11542544f8d819e02fc1634e4f8a5a4ae2725d2c921b53886014801b07a6193c1e74e1584223e02442c8851f29380e1fa862699cb19cc1704caf80ca018c7e18ce51f8132ae7c784051f1912462488405080e414a248d04d0812413a0e4c1c900ca018465384911c961014726449180ca072472791f100ca163c70141c9839210041ff8e5f039212441fa8cab26820fec6578ec51c2932be0318e21110b08444424cab83920ffc1fd8e5d1cb2163c70441c980c232bc0e4938d037507262488061195e07249c483f5268232aa9c4c061271205520e4c1c9271a218c27b894aa71b01849c48c9a8393018465641c78392071c34053898b1e32ae65683f7195521ee3de917f21a246040068132892315f443d83f501a202fc2568490a6ff16a42eb50f38d12137a695cd2b1a21124624881bb00c24e246aa487ba1e617fc248937f07fe21ec2c0c6a710561ffc29b8580a7170a5c8a0487ba6fe0ffc879887b09220fd40dd80d1017e018c01384ad1f9a4e2c7ca821111254e2e2e98d2ca6ff06ec9c4849107ea4dfa9c4c4f109ca4dd4496537f81a202fc0329388a1e712441fa80d1017e0194879937f08124e26256904ca6ff0fd406880bf00ca12b482750f387fe100424883f501a202fc256906290f712441fa80d1017e21ec8798401095a396a93bc78d05c943ce24883f501a202fc03290f290f712441fa80d1017e019443d90f3895a392a43ec5491e6121ee24883f507fe4d0443e887b0376189a43dc0631c4217fc0dd83c50ba63854108889310f61a9c29a90f290fb0ffc1fa934100c6388480e8e15042221f28f8c3f526814076014801b24ed21f680e887c89230194030937f092234bc20290209d8b174c9a2491b9d8a05f46cc449192361014248813b23e2033405f81b4a707019473a813d1c05124648d937f09220fd4014801b2706219c9ba83d3080e101403290530ba6019403180611d563f0c72681551f1e04048f7870f22ce165481d837703794e1e34b86d8a70b10dc31b5383923610149bf886700ca05347a2491ba6fe123c0dd806500c24e0c27884e509e6246c496886d19c215240a68f30a7074dfc03080651a8d4dfe0dd83f707f22594353882b0ffe4dfc9aa8928a7031c1c1f2537f891e24549bf81bb07ea0f14313537f87f20fdc1fd80611ab94df61999116a6f30e6c21353778316458a9b9c0cd004a05d29b7c82326d31e3416f536783ca4692967d2cf0d4d332664d8c8f991e05f466453658f1e436a9aac5330b0533de00b800719ed47ae38787b707b9215e32890d690a307dc2c3c6510da506ee888885726aa161c42880cd017e06ec067937b042a0b247954851819a02fc0dd80250036214473d813d23d54d5642b8587019a02fc03091110376339a9a4c11b195947c603283fb1e8947ae9bc8e0890af46bc17e93668b0f223c88885870912033405f806500c6018400d8027269206ec42b841f23e2079430d81f723d63c1a9a4c06105fa06f40ad51f189120194030841f0c36253a8f5c1e5017e033c164806123d633bc73f8f7102820bf443351eb819a02fc030821519e20bf473cc1bb19b139c6032806300c2341c6f0cf6104363e92672c06500c601841fb84051a0d161e9b482fd0b0d32ee03284de996f083c1088d2891f7109416f488ba3d60aea42bc85726ea23ea2c3c58710cd215e431885726ea139442c487581a2033403293648b0f03349bb80bf0376161c43a937311160184012801b19ca32d49b7813f26f24d52445c063028239c473c821926de39f243ac06526f621d47a98f4526de3d5c9a485df0432222a43ac06119cd161e9bb80cd017e06ec030801b004e07dc6f08cb71e1e339c0318211110a21d42c38e7b0ff6200c09e878d0f660b841b482cd23e132de06680bf0376378400d802703ee033c030802526e632ec9ba812b0592) (ReplayFast.packedGroup 6 0x8c0924757847e09f2390d121053e083237fc28d01ce426a37dc269009e02922c6c1b521aa06ca19ac6430b8109de34c85a526161a8a0e4c5e32665015e1fa81c904ee015c19a83ff07f63acc9a0805704ee072419a83ff07f63acc9d28eb50b1e39ea19ac0610226331c1fb8cc5066a46bc030858f19690cee38f875903d50c3e29684b30991071e36c90750d4906f60898f3a837746242c441318a3a05d202bc1c904ee044c031813107fe0fec09e81bb00ae4e5c7e681bd26224d6c80880e3042a0a2c7628c5b1f2906f61fa81bb04ee04c41fd83ff00ae4e240e4833b274a41840de85a1038e1c8480841c780c63f3409e934a837b09dc1fd83ff0b19015e0dd81c9026204f413b803d07fe0404089806300c2015c1878155109a4e940de8f3b0ad2158442c886f10be12cc359852d09921f5487d85050a0e11a41cd818b02661ccc39d86ff0f820f9434d81c71e3506f61fa8fc1067607240898dc70eae3e3c9c4939f03790c3e6a281ba837b09dc20083fb039200f41ff80cf00c6419c7e88dd920b63d4c045839b23161c3c37d8ec51f2d06ee9d28277061e04c41ff81c9027a0fec19d811300c206ec436815523e206f40318fcd070a404410a88928b034e940dd430f87ea034405f84ad026209dc20083fb07fe0fd4032939709c215349ba858100c63f3480e888482630724089830f02620cd61fa80290036246c9ba83ce826309dc18783f710c64e5c0e4833b02260fd49c48131066a1bcc2d0859700c6018468580d1019e00a400d8f3b0ad240741e98cf90c2a42843358d2726e2356219ac1131e76047c496413187ea09dc18783f700c2218c0318d0b272e072409f83fd02260334032802509d64ecc2708f3b0ad2153442c901d125e4c4467c938f234e238c0ba81c1066a20b466981310f66083c1b6486383920c3c08988631a8a0fd406880bf094e246e03284e110fa15340dd892309ca13ac4a54863827e044c1fa806500c20554270854d10c615843ab93731235218e43181bb09e221b248dc061191d0c3e0308ce7123a0cec13b81c900c236646aa84631b02246c6678191061e34fa667c10100c2015c8a5808b0122326468a8d4e9237018406780e719c10c3e1fa8061199e4e240e4811303163354187891a999f0cec13b8d9900c235540e48101123a118c6674d8180c6018468680cf051633868508d28999f033405f81b900c601846868057070a0ddc6948d3f0516039c0c8914b05f2213248ec06119ce04ec06680bf123a06d2657c68d05ed24761fa81c902260cec0308ce717ea4e246578389070224743694caf80c204ec6738cab819a02fc0d9491b923624767988e20923701845fa891d0da50cee96483f501a202fc25680610676351466f475781a202fc92d433ba592366413b83ff1e690c46080813285ff064c099427785fe0194188827707ea4e6c6a29340862309dc17f81c900ca1c8419d91bb200610142049001200a01941888db501ba01940318fa51d8a05f46678f751dbe338462d433b84ee072417f806501c6360409e875706760c44657821505163b1462d8caa8677019405f801b0676029a3abcd81020204f4071811307ea0334032806300ae1d5c2488dc7123610247e2904b0516462c38791670b2a40f41bb8d251d02415248dc13d01c60334032806300ae3f0c48d90490516462c1bb870f1a4a3a048284dc78052006c6d5c44b21123db41e747579b0204f40718721007a0fd40328dab195e08548c5870f0e22459c89987571d8a32ac6e38dc9080a372a6e3c1c10052006c6e68257087e07ac2dd83d09b57044c06880bf0052006c6d584a71e760f3a6d5cdab1d8a333a6d5c44b087e04f4071803d00e21c3c388916722663b146d5828b1b9a42b46e34dcd80ca009c04f817d275e092c1278e751da240a47b54dc780ca015c6e68dc71d03064c92e4d8181c600f403283f500c6006c0138e8d1d560854202814308123aa40388ead0e2244cc1888d81272210fc04f824b04ae46747404e7580ca3a047c38e71820216526ccd1f11a8b163c8d7491b81c601940318eab1f8640ec3d1c21505164902390c38526b50e1e0c8938a8677115c248427785fe07240328f2f1a8a3c9c19d8277017e006c05342779f1a09dc0328c2f08b60e1a19dc0651b32037473a810100c63c5c0899383007a033c06680bf004a246c0b983030f463ce40c882970b2a450439c82110f4e3c2c19d83650586092c13287211e3d1e8e01280cd02e60c0c06780bf00ca0dd49288f1f23c61c8603180651e2e071414880dd07ea00a400d91cd0ee6477c8ca872100e247bc41382191e1610fc3d18f469a8b07240328e750202018c78b811305fe4e0c066802523160a2c387919b22ce165479c8d451b32246c92881731e3e0c0c8a34d4583920bfc03281132706018c78b918b0e2e1e24145821501c602fc00d91f50149350e2a1845c9a2b02fc00d8451014d3386032802505160a5c1488ff924a23f52667d36d00ca39c445fc2111ee91dc600d8770862302fc00d927485ff019403081c91a5e351c030806519820fd406680bf0052006c09f88bf098e139427583cf19c20c442a381b9036a0bfc4a543119c4201840328bf106221b4c1c481bd123b16448d7431180c20194660810100c6341c0668025276204cc3999185123a333c0b9830f0606))) (q (ReplayFast.packedGroup 6 0xb6c16e8036a8eb16bc0ee547386920e42a38c2a90dcd51be18d86310d1d51b61668697259551ae1dc84ac837713cc0dd5087a10e141aa34c6150d5d519e16682dea8cb078416f5463823e511aa30c2d506b20c72a2fc2d506b20c6aa08c6b528215176407945b8f5a0db2a2cd44b030d515e01b82db117d515612b82e4983b307433686792595514e8d39451a10a208c33e936891f719cc47d544fa5861a9aa26c1131e61512e3a8875521ee1af433c82e0a89310947fd54478a6e0602a1ac1e1286927d60f381e513e9511687b9300a88716d4347544183ce07944fd543f8a6e14c45d9543d80de0522a1cc689287150ee16a940da81a041c1905439841217f2a1bc68b063550d634b93b0a8670b547fc54319eda0e7c02983d0983b36c43808673183950be35281df258550b611d828296ff1a5c34c8b7ea857078451f5151a2a20b92a14c2d506aa0c6a5b9c53d0a6e2dcaa12c5372849509e0898f6ca84b14f45b754238a6e14f45ba4ef9a22e057c77c542183ce5022a0fc5310a6e2e1a384c7090d45507616a8322a5a71914407480ba5a6202aa0dc6d102ea0c824f6c1e703ca27b2a0cc52d0a722daa753c11f1d4d505e08d84caa0db1e548365415900e1ebaa09c05507a55046259927ca81f046c982540d85aa0c849dd8174a7d714ec9f5540b8d0617daa04c1e1145d501e411811724ed4ad695a84d0a7d31c0487b93e8a7a34f44405540583ca27f2a01c53910353bb62eb83c91dd9444e1969112a803109417253ff8d661a5c6d853fd85aa0bca9fdc7b3220d4fe628f868ea7ef406417253f582be06029f9c3ed09b54f1e34c93c6a7e3139c6d853ef835e166a9d3d3a70d794fb625884daa7d74f8c5e253e983ce0b929f3c48101b14f9619282d506860c729f1c4e727c3047c98253df8a7614dc29e8b5ea7bb013405353db8a7a2bba9e9c80b101a1e543ed93d305c54f662739304a7af11d42cb5305a5fe4c129eac4bd09c50dae3aa87b3064e436418d815f065a060c1b5809b05660a029e9c67f099d4f463ed84d0a22b445435053cf823e4bfc9d853cd83be0b7a9e5c15f1d054f2604d8284a78f180435153c58f261e543ed86bd0cee133a13bc64304ed4f0e1ac86e8a783047c9dfd087099d4ef6024841ea41b4834425500d82ea40329ddc2d527730d5c18d53b7a1b24ed618d819d02e94ece86385c29487184c3038a42a7634b0c35253af889616626cdc79b0d2e366a9d2c3291fe14e6e19e859aa72f1bb4374539582d2370a9c8c0f501054e2608990daa70700cc011812aa6e71a4437986d2a6e312fc01b536f85660db28ebd1d70d494db61ac86eaa6971bc43725341823e478a99ed103192d4cce35b928ca64b1f6c40551e3a1b644548d34847a3c6211a98fc4c1006d4c4627384eb16894c1635282cb8596208a97ac67f09954bce07c84aca5d74dbc35352ab86924aaa8ddc6b3237533964078701104643dc67286a2a59b047c1724f919f22133a964c35705e14b0e93b8822a57700dc16e849189821a3a201c49108054a5e3448110a52b1304088527b8aa24e3a93ac05503ed496e80c836ca49f039c6a9524186da46cc351511d823244728fbc02303ed47ce0cb83929fe31a447f844af895e1a9a8f8cdc322064692420c8410d4947be24f8596a3db38d472186d71c7d478e41291a69847047c5d34c1da1ee0b8260acc1d182a1b5c61151bd832e03628ddc80f1046469a8cec6b3101e208c97a4b4f89ca139c5a75189853a0b228b1c8230d41452e87c82e4a28f134495982e4a233139408f8e08a16b041c096509b832e06e2843c67f05c1381635b8e04a0fb46ac35350618a764baa7a1c64b1e8509de3008276a0b7039499e5051897a13722aec4650ab9412614991f2a07b039483e4db581ee36d23eac1970fa91d5e3268756a03b01049d750038a5a4aea7efc6cf1fbd40060c793249ff31a549824fe58c0247da7eac0fb24653f0e150924e9f831bbc94a4ee58a563b92116c293045910b6236842c9f2b14ac85a492d80aa24b242fc19f10bd04c60cf81308df703b437d4f8f854642827c6c64d25e53e1e2a392cc9ed703bc0534d2583363492413c0dd104d38863788e209dfb192477e451b833e146a7a9c6ed0d553ce637990ae9e5f010c98f4f27833e167a78fc6ed0dcd3c5e15290869e1719244a8864d1156079c0458641011e22ac130877f0ea6369276fc6c10dc93b462f186fc9d8b02340478dc29d5b0aa406c4eab8d661ad44a04ea9904a1a8a746c6150d553a0616a82ee9ceb0d243734e21869e1b9a6f0c60503c619147fd4dcd8c0a078c3228dcb844a3fec40287689b9300c400f81f69b8f00c41919121097a05d26dac385037136662d586490bad36068de863899ef1a3417946fd99ee1bf23bac1c50ee9356625e857309b535162b98e829a2b1bbc3744ce180a204b2667d2971ddd331693d8eca991f151426b483d8b5217da248c4911079316e07982c8880712446ab84031ab912469ca849096972d3c8f68b4a8a37043c28d494ba28604da497c1c1052e07fa40fc0e9103d24b613285d3039a07d2491c4b70a4524760cf8fe49237038423390ce91c714c488c48bf8d1e48b4449c5b5006d22162f4932c90df043c28f817a90c7378410a88be90bf11fc28e857a909b192c2db84350c6d1f5696181748eb3) (q (ReplayFast.packedGroup 6 0x205aad4c1a52b4f0d341c655a5897a3d0aad1c4c109bd5686298880eab3f14f48dd559d80aa5402acdc6f30d55334e07180e719a556660da81b30a8e0e0a8a7c199229d565e26c81d88e5301643945595812e024c13d8870ab2717b47c4559183260c42ac7c0f10b41563604b82a501b1562e234839b07b911360778475089a029c011843cab1316ac31c557daafa1eb2491c5411245561e1969488ab0b038c03a55838b62387aac0c53327b143e687c8180a20b441486d5361a6c25432abfc4210c6d55f63cc957b859e0c22abcc4f52ab5431e86383349ab301946ac55778a761342340c6b7059e1a02941d2830d41379e1938de6aaeb387c11f94369c3f193470f557385ee55c634684deaadf17d44d851ef8a8e47ba82dc46320b541260c69048a8e71bc4a39541f8a76507a3abc3270ead407606f901c9fab10447ea4e838a7e3a0aa9dc6512a7554d63599534aadb1bcca5e44238122108a8f4c29b23d1371e16d8dc690f7016c43d517da2fa080a3b1c7630e2a01c40038200a6ef02349bb545b808e443aa2ac25b28a9496e92d90da84b71ae412d81db28b5515640787010f5a43dca2a836caad70b0415f80d8aad314bc38046698cd21b9aab3c11f21b5559602983ceaac703e48d0556191c6557e87c90daa8e31b9c1549471063e04340ba4e679cce1a8aaaec2cf2ab7045c96550ff8a6212cc08c84cb21fe238aaacc38f2aaf0a8c925555586a60d4406c5473864a51caa5cd4b92a19554e71e8d35027a3a72aa8c0490109553e31c8f170bf95536a9282c6aa97025404c8526aa93137ca8784dcaa8f41d4248554589ba550e34682f0aa830b3c199878eaa7f35343a449118a5a14e448854118a5a5042a9ec68b05e154be25984ce9f3706841b14f8b9f1654bc7cd553b8b5e07b42eb55399f3235741088fd29d0715847414e739ce6337aa9bc2cf2a6154d635a86b7159d54ce3399108913b025404b832090a7214c438806f1139540604c95009edf068418e4db39b4e3f646dc82531ef1369e6d3824d04ae36ca6d3cda7049e3dbaa98c333061154be36b8f96aa5b1534741552b817a03241615529a0ea525aa93d2450a49549614e82a30c71548e14e8248a9cf16ac2eb805529cd52ae0e794aa9a8300c46a055219f92353c10a9008aa030e7c01b4aa5aa022a942758abcaa03139ca80551daa3a3822a8fc4e7131d547673d813d19cd546e1d5843caa330cb43c7c78f05bd545e69a8ff5042a3ed2a8ac6550c71544e17982f12a230aac106550f89060fcaa86c33306d153cea798e46aa1741d43475509807a01caa83c64704c54d361ce932e837714d40dd4d1f9a3e33c49a68f5eaa0b0784a81c2b504bd54062788aa2a9ff07848d254fd83421382a7dc0c301820d8aa7bc3f9080e34baa73c5ab0c7a47642eb507585ae41d29d0c063019e539a68fd4f71a3d419e83590470dae419a83ac2d9006d129e23c84a693630ab410649ad936226b427a8b2e936313bc27389b0968f1a5c83a4b219fd6411c1828f0295bf1b6436f869b15be0ccc59041c78d2e071a02ec05d27412cd629a848f0b1126d65a389b5166a2e52a7bc21b041e340a7fbcd371fee08547dc54e9a5da51fe26094e896b72d6ca7b947ea9f3137427084bf07e52bb68d28ac493b7276c5768b0509ca2c624edc9db09d6139c5744b5b96b62eac2728bcea9ef13ac2738b48a9e753cc75054f586660c1aa79c13d1a7d347e7d1934d1a3d53c6029812aa4e7042493954ef83320d8a423c8471f46086468f54eda34a0ccc99e54eba582469aa74c2d90d1d539e066836305e9211e10b82211a050d1e4239386868b0d141a3515194c613b44c34a6183ce45424bfca6109d613bc4bf4a6194c213dc4c145c98b920b7a9dec41f277a4552a29c1e728a5539618082f28edf1dbc53546038c062f62a71c60d0c1e2872a70c6971775537e3078a18a9bb0d2474f476f83c628a2391c6ef0edd125e3918496a9b715a49e147818f02098aa6cd3610db5535e379911ea8e30d6ca38831a8937128424d80d8a9ab139c5cd54d3859a440247dc1132201224e47d85c28b6716cc44954d18cfe141a77cc4b3104620843f390731df2141a420c69710814a8602a92a0a99f108428254cd897a34eaa65c68b0bed53262bb86e4a98f13d44e5470d81ce0a3c38652b3a566133aa50d4a10f155316511852f146d50160f39404a98717fc35554c18ce22052a5fc4e902364bd638091010fb24bd2a5ec2fd215d1e063c0880ca9770da4a5cd01905c152de3c6873ca96b1bb478f84870dd152ce0108031025552c62bb83e909c14a3e032928ea95f17fc7a954ad81e2021a8d8d1b109b952ae02a81f0a953186c7a950758d4a41d436d4b3589e62cd2a53c2a91f3d529602b8904a9474fec35e54a1a1f6141aa4fc48f166506ee24781baa93b0bf4357549b859a4f32a4cc2eb0635525e25e868ea92b16a4a4654938236400aa48c3ed083d503e277940ea91f0be4178548d87da17daa45c507291315343745487a8f21412a42c4f11665520e0108035079d4a7e349929e968f2d1c4da548189ce13ac27789b0968f13a42768b46a8ff2e5c2788b3693b7276c57f547d856a0d9a573cbb309662e524edc4f115cd26d64ed89b509ca2732a3dd477063551e62a692aa9e83025404b831e9e7b3d042bf8f3ca8ef) (ReplayFast.packedGroup 6 0x1ac436092e68c23025404b941d0bfe4b9406380bd003a00b417e81f71926348443b88c710e618440f288b729ae39e243bc01d005a07dc04b8095066623c468b88769a43007401681f7012e02544ac88dd1132345e0f2952a9927007401681f7012e024c6498d1719e6094caca8cf3019202f410e82c91a41565606480bd05925652a95cccb060a33b2a57c097012a0c9418f4d19a95e25a264ac9690126032405e801d012e00b42ff92e503ee33d49548093192a025c68c82532a5621c410e8d229ddb193c776565d8c1e079496191a6acb70f5c6dd845cacb314dc29d8abc9a7700cc2618d3b2b921482b2bc53715fd09a6193826905420c840ce80d8ac9f1aecb0dc60f2c355936298853b15752b1e2988537158d58e629b853116110b762d58033047e0b7470f80b121b212040b8843cac6b025c04c80b0ac5b08fc193875729b30a0c07680a6a8570c6434753698ae61b928afc33329b2543208ac2d3022a0b826dac3332afa5432618c6930d2a4a246324be3890230c2519d1d1104d22060cc82f0846f2f8cb1681130d0a28cc11b815922be31d211bc2372c9e2204b1c8db49c074da433e85c49103220451986930d221a14b2684de973b03940718c689103593c5f18151110204ecb168bf9185231b401e810101c6380a519d64f17c658b451981512c922fe401e962d17c6593c11b8881027630a40808b9d190a0394701c073184b1c3c8b38134973b1a1426e84df09064bca440c2372c9e2f8cb16868507ea137c26e8483146605444408bf9080a4bcc6424b01820204d2519c6930d22249e3138c7491031a4c3488e0289f7118c1f142378d0a13742a684df090615a4b278be32c6a06b40d381af2c5a1a4c34386cb0d221a5408f823709f6249c5ce8b9f01b253ac9c78abf065a50aa27dd62d17c6593c0d781a7035a58d434284dd0ad2137c241854d023e08dc34a84fb112619145808a33110227c2580c695175128ce322854d271e52d419686cb0d2a29cc7618ac089f758b45f1868509be047c348857d02761a4c27d87df022a459c09a8c292c9a189a11bc6930d221a5411b8b9d03ca28ca11bcc250d261a1c3658695110207944938b01173e03649c7832d066608dc55f48818d0e1b2c34a8881142228d406c938f065a0ccc5018237846e0c6aa15c2450635402e02a900b07a527d64fa942b14f9508633e82de984b50843498695184a27c2b2ac6930d22187aa10c6930d2a5082b29c4110c4d593e5f181132c9e0552b28c40f09bd593eb1686930d221a1461984df082a189ab24c6930d22189a612c1e514e12f8eb24813f184a2f8c078964aac9b0fb430f4be3ac92050c09f8be2ac9701248aa56498d2a047c4e55647a44a562a8d5d1ab278d458e3229162ac8b08fc7ff55639d3e46443918fc106a20d4cab15643838259061458200965f047c597509da13a562ab1fc45107a903a620f80e92c7b115c6984bc3834e15ac2cd4b4f973a2d3c5e1563b89d658ea598cb41169e2cc2b1dc4f1172158e6342819b09b958de27384ef13b158d63428cbaac5b047cb1656338e5657c2074c0ef01d2107ab18c68509bd58be34986912be158b634986952c5a2e6c34886950c1e2e9ab16c695146158ae0d685a0ac5317e42fe83ed0c4d589e32685b10c7152d60f294ea9fe315247f85473869252d49cb8f1f064a1bc4a39555986323c9ca375473aab251cab12c65d0c71588e29d9100ac4334ecb0fc91d0a41458e0f388929ea33d448b1481d82d22072b0ec0531e61586e0f28892ac33197471056178ca2175aaa3d547006d555e2439556ac2b15e43745613890e11fc63c4f6f833e3dba7d5c65d0bf13d9e25e951a9a573d9c6958cfc9ecf3d9c10a82111ef53d9e7b3821b1f553aee0c5818f1d75330602c8cc0ac230b441704cc180b6017c660560f843a083c688523180b2038c1449230a8a71a5c3229452ac1b12dcadd560b8d2a150436956098aa24e1ab03c53f02e9581636686d10501580e52a81e513d5580625a84dcabff014c79d55fd85fa05629fcd3f906413b0e326823f063e0c6c345810d026218f26cbcec31b2d437612b80df21b957ee083810b0a4557e604b82a92ac5080e14b82029da311c476855f7870a489aa60c0dd00e91b662a8907321f6530436c55f58de25554374531ba636165a761c17d1d8557c6af995f1149957ceaf98a450c02292aaf9c6090c1e2f42af8cbd50c0a2f62af7c61117a922be4aa81e7115d0cee020825706764072aeac03f2ba957b61108078abd700fc03955e980a6350409255e7887e0f423b1c2150ec55796890820cabc70be40ad55e18cc2090c31c55df83b20922056c19d062e02b2aeec47f264d576e27f8174abb3076487a55d78d3a189aaeac21b00e1574e1cd846907bd574601d8072ab9f030406a84a8ab9b15142d055c3803e570aae5d0db14ad57260cf8172ab8f440c1844d89811e02346c455c58b9e56d2ae1c03307a1570684885a0ab7f1bcc2d04f3d9e7a3cfa0fdc011002e07eaadec2a324164262ac4c6492b1156ee21b8d3aa8a314fc2b28522a7af158c9eb8520912751443378892a8a3514435155b9823e56de29d93049117038c4458074892b118424a55b580aa07e296ec53725b956ce21086552b6308ac31d55af8dca15ccad6c47f087956ae34684dc9fe3192c7f848178caa))))) (q (q (q (ReplayFast.packedGroup 6 0x72c8a2514984ca0b1a824c105011a06248a44e2f80ca020406c917b050e0aac1508d6b1ad235b40e2904904021d9c3d48e2e8aab0a6410c845f090611dc23e865b1af635dc6ba840701ca46a42aa8498ace30394394566f8a323602930c08124c24a469738d70a4c30a3414d8d6d1afe03ec23d9212a2530fd470950498102177c2ee8d73252235fa007cd7f08ce039c2ec82871ac2016c0c8800f1ad20a946b5904924c1003e0c8805b001e46048b7919900260812007c00d001e44a2b36c1c52cd708148a18730acd335fc06b80c308ce11c42398d771ae635ec1f783ed0b6236042b084acaccf0a2412682baaccb2fec23184651ae63b3c6bd56638be61a3ab30d2e71ad11ef63de90d1026d597e20a85ed207e0fcab1fc06101e60362b11c08f0526460289ed22d22790e5610781c1051612046ba93a9072a562aaf3cd6d0436039c147926f057609346b555b781e2374c64693a9043600fca5c559586ea35baa95c40f01050e561ca87be883b10740435527870a35baa66d481191952e60728074a90301248598d6ea7530fdc6bc47f7a53235a4073881122fe1fdc238805f26ba1764937925f1ad60aac93093939ae24dae0c88d60a6bb0fec995c47107c54b9e1758d6ea5a3103c65c52bd811e4e4a858c217041e08546be8d67191a4a648588d76a53334ac6468d6f245e3592695c0e7053208541fd8ed08eef17743bb8d2aa50f35ec8fdc1931ac11dde001800f0eed46a604884610e4943f66b090d9a3c245021fcc28f0bb60fe423183e30f7e41263fb8656a00f45fc1f14ff7991a3dde1ff8d789eeb3c84abd46e18dc236dc2cb4f73881a22124dac9b5135b26b4a4084f709e2271a7b4c6450c8629b27aec4ef09ea2e426cbcd971bfd3b6e110821b1f313b3e26c912095272a4c54184e714ed377e0a081431bbd34261938d089d7b047c5824e79823e273a719d07505e1260e08b811f1305389634992389b47008c1f94d958e6646141164d9381ba4a1a6c8c04b0259352e02786930d2a352a6a9c0530259352e1cf963e9a570a6410c87249a430394202849923f601ca68cc2931aa5345e937926b0505343e18082f090f7453443d8cf1802a0f72109c2131f0a3ee41088d368427343c10c821319e1343e7af821f1a05342686c819d063534160d3859899ff069c2cd4cf3908e3fda676c19f0a2205da666cccd1e0e086466c4ccd843e084c66d4ccb89663b6c2824cb18af60b0c06c455f9c66157c65882151c49331608681728abf157c10b8c9e912b34ac6658895198a34ac665889519dd285e4f68a16999734ac10e821f04263402662c21719d509863238260997301240414c95889e143caee4c93804200d41e94081ac6a0202488c11f2c4524366628e08918b1904973489989de046cadb40818102254a42ec6b50d6e2312429c911124214bc4864081a53202044b442c38196031c04c80952a4d020606580c90132025c2ff80810d563d4c360866b0c7502062ff949d192a031c2ff8081256212d47a991b08103226405e80c90592226464a801d0056049c42e8ccb058602f406381b9005a17fc04081f119264b122afc2190442386a040c01d017a0204049809704f6326c4298cb90abd332e06380bd03723652161c3ed058532e6129824f1c1d32562ff959b12d13246192889c92c70d3c74f49618c9a4b9a4aad0fd0a15229604c809726551c1e29b9248884f0b3ca5c42c3884e032405e89691132255416182c925890b0e4488899017a0324161821f0442016404c80930112007404b802d012a07c44528f711eee3b3c7ba8da31ed2083417584690736100406e85d91cfe3dcc1ef818b05261c1a4aac6c5298523ce08b8dfc9193364475e817d1bed229e08b8df6914b032405e801d005a0b0c0f88894913317fc97248958432088410f8f5c90ef14dc35b945c90e745fcac5487185aa22723f8c5df1a951e8604b809505aa4362358c17d1b25109eb1a84268bef46a48d2455f8126025c6b58d67049a35b2213c4270bfe25a405e801d293a4552213c097012a157c21383592839109e2af85f7192a1ac42ed85df0daa0324049801d012e00b404a820d03ee33ac67f8ccd1922344c0e18253084e341482487a10459109e36a86e31972109c68746b18192007404b802d012a17fc4a6896111924b94479820d111a07dc0f291a5199633b4675878d060a085c803455f8bee032406385ff0abe1ac44b0896311924b941b188f30666032400e802d041a22340fb8d05042633ca358c55f0bee32542ff85df0d62181444a80c9018e00b49728363041a226443988771a091ac606480c7005a25544ac88c725ca0d8c4788333041a34122afc5f7192a032400e8097005a025416a90d903f2157c2ef86b1114a4af41068cea8d6332542ef801d005a07e42fb8605019200b4106887103ce33aa2afc01d005a025c04a82d521b207e47ff80c9017a253445381e7041a2234161935d19d5109e04a8ccd03160264684839b08d200bc00e85030abe1fcc3f8917f0f8a0f7421383f52bcd184606580c90132025c96845f79a42345c2ff8611275217da308c5ff1a324dac30882eb0196032404c80970bfe3ca436086b112d134869588099005e007404a94cd07a9345e68c85ff1a2e25a2308cd190c2225a268bc0cb018e566c2bd4c938d8a1aaa308c5ff0c22) (q (ReplayFast.packedGroup 6 0x20c4241847d1aee35ec6ba8407235208040c78195038a358c6b88d6b062e48a40e08d66a2fb100437e50a180da32348be90a0a07f01b46468219043e35a49358d669b47020c81f8da2a44b35b46b39149853a45228a1c2c70496427a1cac2e9074d07266b98d692286359c1ca8d7f1a560724646514385160f8494c8d7f090235d49d48d6529023234ac587bf0f8244e438c9142a2a735fc2408d75090e35ec9d4839b0122017c1f0845f03a635ac14491fb22a543f66b689eb041a072c0e98d671ad6087403f44999d9e35ec23283e124d6359c01f90fd090a15546be8407043e01d438c87d3093215fc6bc45558aaa01da87ed67500224c32767c01109063b3c14f967526193b3e6bc840509062fec6b68ecf1ac24784b3e870f22ce08341558137032235c285dc0112cea484a858c28b232a4664b3b4ed19ac2064487e494b88e235e414789eb07fe252c6b5808f10f635a48588ed090f735e41ff82eb1ae235848f0819110f5252e14789eb129649bc8588d689faf0ffc6b984771f113dce01f828f13d63b4403a8d690e1e018c8cd8011051e42ec7688d6b2b1a35a24a5c3ff1da2252a3decd7d0f7a35b46b2847b0022520407c8c8d1ee608546b482ad0bd64c327b9cd7901f227ac23d92252a4e35ac387919b1fae35a41568f72aa4f5204646847b140e0ffc6b985e91f114896a408c8d002257e403280571ae6478403c92252b1618cc6ba4f738022018c2f5958d24be35ac85d8d669cef0e747b947bd9afa11ec5fd80fb0546105c25483e31ade03ec73b837f0ca60b1a1f1c4a90a8e12b2057d1e11ac202044f58d6d07c235dc0088067040620c46b98401016602bc3de90a107c6018c2ef8d68a147549c6b24203991a35848f089eb1ada0a7c6b482a11ae208641518d7f0bba02bc10150a18022036c1f08d77010227ac6b690a11afe20c406c8d7308ea428c1cd8d74a65f193414252918f6e562a8f4c17b1ac5428e20090a2a25f03ec8504d83800e00b400e802f013202046ba8d7d08d235cc2f48411265d0f961748d6e83f7178c8588d8303f60f92003c0072b451d8e23b8d768b2b0434087966288270c5c6b540079ac24a4407f800708be120c23e84771af635d46bb819301220f848b74007803e44bc0038d7708264e446464413882635b44f58033225e0fcc2ec92911af247842ca90d10e2a1d8c6b485ed1afa1024af64413800e35dc019912f07e600940158011082603ec41890a1242e59a2003c033225e0fcc2ec929107c235e40368c8d2cf216548f084051ada1ce486891e922721c546b48073000e0812b3ccd792522165439c90d123c244e420287152cfa59dc6b4512f87ea44bc8688715081e3234b3c8d6923d235b48f0967d93d657b4b3dd5931af947a6018801108260a7c8f45679881e323489790d10e2a1ce489c83f5252259dcb3c8d6d0166104ab3cc3f52522450c10c840d1af9450e8a18074acef08548b49143800e07fa897cd65290232342cacd6101fe478409a44139ac2016c94880ff006659dc151829f05420a746bf8d691ae235ac0c8808f225e46041f08d77228610446be85dd0eea44e42098739191a47842ca514387e6176409c91430ee959de012802b00220364b3ac0f71ac947a68f48d7f0bea0832b32c48308fa35ec2818d74abab10246bc47258e4a1ddc2ec936f9f1235f2948d36f25220b645fd829b052635fc6b58631092153362f8868ea6df35a41488d6b053235fc5fd863128fd1ea62bf84651a4115560eb81d32b2611f431f42018bba0a6410c82010ece1f4c3d48554a3d3119c238846d1aee35cc6ba809910614686233829b230145a610a9584839335a40e08d7303921d9c3e084710bc60f8c84893a91aed428615191a0a13f0a541174d178bb2427c6b4829f05920b1c1948d170ca2187c17d8d6ea13f178c6bf8f8f9ade3e3c6b2494ba4de35a2101c94b04051e162028d7880231e146bb801108ca35ec0cd8d64802335943c28d7707c200446b481892902065c0cc8c8d1ac2358c8b48d71011a0a5c8f0914c87c303941f04785acea1e146b881991ac91e166b091e1031204dc0088d6901a61ce489c8785042a35b4497cd6f214235923c2c0111ad20624069938b125e486c0718d671ad635b413287848eef086414c8776a093112c2544bfd8e1e281e8f0807893d7038c1f0d4cd1ac90ade14782bc83ab038caea401180da004203bc5ed041900466b08c8d23c235940cc8d71033635ec0cb8d630022075403b8d7f22ba11cc14d873920921e9c07191e883ab35940cc8d71032e358c0088bfd03aa072c0e98d671ad60c8c1828973034e069450389ff0a6e061c3aa87530d7a1ec412a89eb26de09ea008c06d191a4784008406da9023592008c18901a63234008925f041a49bc6b382b71ad6086c6bf808f052a35b46b0806d1cee35dc6b2966501ca065c8b4914c802335841f08d7d0bd635fc2f68d7308e20044646406d991a35bc10d8d6d070a3592008cd731afe17640c481370e761f041f183e500da004400a914d05364a421f0cc8d0182034c1108d6f1ada427c6b2407781a608342f58d7d2ade35cc2ec81891af20ff46b081370e7643443e0871507c20f8c004846300ee35dcb3ad09119190ade6b3821f043635f415b8d6ca3d347a46b642b78182034c2f587a5059249bc19482b6ace7) (ReplayFast.packedGroup 6 0x1fa0fac1911ae2064c2458d7a80ff01648154039802e35a40e2846300da32341fd80af002e35a4145821503fe1d9c8ab870f22d200241ed401780da323405789eb03ea0a1c1568d7f054a35ac00b8d77007235cc233808f10f635ba01cc1f501ae564c01c80af002e35dc0368c8d1afa08842038a1c807307d41568d7f015e005c6bb82a51ad6023c1558d71050e03244f5806d191a0fd41008d6700fe0fd423389eb00da323410181cb00c6001c01c8339806e0ec40fb407f80da3234057822107be35f200bc1f5015e01b4646807f002e088420b8d7c802f0a1c1568d7f054a35ac1558d7107ea035c4f5806d191a0e8c5fe808f13d601b464680590022466c3da87c3100219640ca818d1aca1b5419c8d7b1ac6163c2bd823310be13fc00b842d1ae90e8e1568d7f08e2102c6b94201807e086c03a87170f12599a03fc1f5054a35ac05789eb00da32341008d7d04420e8c03f8d668747018c00381cb2b3a072c0fa82a5055a0324031800700aa00dc1d1863e84032fec1008d730bda36ec1d483e524450f7e0368c8d043659cc6b3420180da323410081f5055a35fc057894b1add080e9b58728840307d415682a501ae179c50384210c7d07d603180af13d601b46468059002207d46bb91731aea02441018d73040211a41cd822104361ef46b38d6f1afe497c175828f0bb235c46b081912701080e0fa8d7700c6004423b80d9005e02046be85ed082236ea100c1f51aee018c057806d191a00441008d7b08f2036404087bd1afe080c1fa8f731ace229492f420380da32347bb8878840301b46468f7708d202440fa8d7700c602bc4f5806d191a08043de8d7f051e47ec3dd87290bb200fc92f8d66840302bc0368c8d0022020406c847b1afe176c14791fb215107d603180af056600440fa8d7d0102036487e806d191a35f420380af044208046b983eb1439080605783f90cbe35fa0fac0af00da32341008d7308c60f7c2ec85eb1afe0a3c1f081f50436359c3fb865683eb27ac0368c8d040600e4004803f105e359c3df85d303961e248fa81f487c301b4646870f0f6e4d721efc2011ae602bc159806d191a004492f8d67007e086c10187170f12579c1069153261908062aa85ed0022121498640af80da32346b680af1afa0f7c1f18d77040235a414f85ed093108061f18d771ada0f7c03280110e5a080423384611afe35d4151809901b108063b184551ad60a44047806d191a0f8c6bb83e11ada080402c87a723011d8e6b78d6d1f4e4e4a396c4551ad60714148806d191a0f8c6bb83e11ada0f7c02c80d708be120c2428d7b1afe47ec047872d23be450a22ac06d191a1154108922488ab0f8c6bb83e11ada0f7c032820100221d8c90b845508be120c23e84851ace35ec6ba8d7f01224cd414c91390f491d8e1f18d7707c235b41ef8065040202bc6be80111ad6023c1489183233244e43ba876301b2117c2418d7b0f4b4c8c6b0476381321d8c44647759ad6023c1f0806d191a016415182a11afe35c49c991a08ec717942f4863e88ab45246b643e39ada00440578d7d07be11dc22a8d6907c6019490b8d6b038a1ef46bf8201058a092c3ba875f230a427a22ac29f0bda4c321f1c0af1afa0f7c23b841107c611547ea43df815e35f43d2883107be105c25483e308ab11543b143df925e02bc6be88310f4a0f7c503cd750f73105c82443df9ae602bc41887bd1afe11c4100839b140e0f7c3dc918505920b1414e824b1ad6071484f4a0780da3fda497d1b91ad120c66b98d7708c601b464683fb07c21e941008059214620c46b582c9054235c49c990072c4520c6008935b242d1e9e8cc87748f4b035c497476397f60dfc6b7420387f652e2100c0af1afa08049138d7f040635a42f18d730bb23e2406b82c88403080c6b485d9015e35f410087a5058e35fc06b85e30eb73e246b94201815e35f4100875b081a35ca3adc0af1a2e35f219fc03f057f591c03a4201815e0afc6be833f040107ae10881c1007e52e40f5875b0e2d0cfe05785d9040635a44188d7700220f5c3b18483067e12146bf433f9af635d4230809107c20d940368c8d00b20a64aca8d710dae065439687a7067d1d8e032876301b120c62ec8d7d00221ef46bf85e31ae611dc41884110ec700bc1f942038bb202bc6be8011053e4c3410182019a2e35ca057c06d191a020405785d9207e08046b490bb24d644a46b3803f040635cc2ed84011afe01d4240870f252235d2101c29f00da323424c8762840302bc04080110bba177c6bf8d7305464a3a057cd6f040202bc06791da815f01b464680631ad208640578d71052e3b42100c08100da32340038bfb0402086410f8d691ace35bc0e582e9227908067c78d7f010201b4646801119c635a4100921701b235ac101918322ae1c3c503806d2baa3232671d0a11f1e02042ff80112426117c1f88d732996338c6bb847508f249846ba8d7b00da3234048840123f602bc3dd4ce38102001c5fd83e119c6359c8bec1cb22794286040806d191a00448508d6921760a7c9358d672252338c6b98831093235da894c06d015e3232671c06d191a100401f845f19c542867c78d7f010201b464680110532080490b80d91ad6080c8c191570e1e42846b9847122f94286894806d140e3232100c299010201b4646801101ae117c850917d1ae6))) (q (ReplayFast.packedGroup 6 0xfbc26f43e38d8a1b445e143e180a2011c0ac42bd857a53821efc2e90412124489e43dba0363f741828eea87b306b42cc43a38cda41f2177c53b05dd0e661f684e085df046476942bd92be2ec215bc0330eb108ce04c8063055a4f9a102c09908fe491a101cb6d0c862ed20ffc325072107eeaa981fb1bc6050c65e41fb828204fc65141c9936218e20b5c06322f904e629d811f26a6134205ac25f24b20b7a057c64d047e18f203fc3b3006e16e4123806d886e437a02ec53b0a6e2e5201cc68b05dd004e157924c8023041c0ba400f96963f945ab400d8cd6120431e4007886200163258c788007359400780f71ada000c1468d7105165982001c00f2cea000c0028d69016e358400780db00da32346b6821521b1001600780af000a35cc0368c8d08ca119c6bd8d7f0bea3b3a002c00f08c602ba001c0051ad24b9c0014005800a001c6b381c12502001c6b3806d191a00fc002800f01b64784038400780da32348f08005001e036c0098d6d000e0d94389800500b9001e0098d6d000a000c6b0800f018601b46468011001a00e40c581931ac635ec6b28dd300ba1c3c8ab80071ae634ac6bf86e306c6486c2094007801e35840c98d7b017e02f40038bfb09b201541ce910e80bb003c6b28dd301b601b4646878500f100e60098d6d1ac201b402e8c8c801b358400780db00da323405a9140800b003c0368c8d042a59d46b640039ae2003c0028d6900fe02bc003808f1ad6074c0488d75001e02fcace8d67001a000c6b0806d0912004c6b680fd00721c3c8b38138807301b4646821b001e036c06280752b6e00e203fc07f001e02be6e98d6480ff35840c8806d191a016400780db10021c3c06280bf017a001c5fd8489002635b407e8d6f05d245f46b3803f043656dc39480399ae6101cb3d4013acea003a002cd611ae2064400780db018a01b4646805900724e2c7b08219042a359c6be8d6d01f635dc03f8801230245343879199000a004c039820507f617643ad407f811e24b46b5403980da4784646401784ca0b12007c0391ae6003c00b8483250d005e0b58d77007235cc032806d191a02bc00b8d69042a27ac00881c91ae245ec6b5807f0bb2460c8ab870f1af2478491a407f839235c4007807f007235cc032806d191a02bc00b8d69042a00446b0818b0326358c6bd80951b6e35fc717936e83934dac007c1fb1ad6025c0b58d7700fe00e46b98065015e005c6b4828b00da32344f5805900220e740e49181012235d423e917b01b235c41548d7f001e00e46b980911aea11f400b8d691f1225742ee8d7c839307ec6b5809702d635dc01c8d7300ca02bc00881c903fe0fcc8bd80d91ae20aa400741ffa33201b46468059015e27ac03f80171ad20a2c01c8d7308fa35d404887270e8e08542418d7b24ba1e0c15e836503f635ac00882331ae2080c36a8eaf06060c5c0ff8d63002659940b64203815e005c6b4828b13d601b4646805900fe00e46b9847d1aea024439787f902d635dc24182031af508ce05780171ad20a2c4f5806d191a016403f80391ae611f46ba80910e5e1fe42418d7b02d635dc2428d7f0dae080e2ae8d7883f701fc05780171ad201b4646821513d644ea0e4c06d191a02bc00b8d6907ea42c20b5c07f007235cc03280af002e35a4145806d191a08544f5801108ee05ac3de808101b20aa46b581c924424af20e4c16b007235cc032847700221ef404080d9055e4e4a0b5c0391ae611dc032806d191a02bc00b8d69042a0044101939322f635ac0b591370f8d05ae0fd80391ae611dc0b585d907e60e640e48d7500fe487c214416b839235d401c8d7308ee004403281fb04064e4c8bd8d6b002e35a40e2807f015e0a2c0368c8d042a001c8c1875f230a1f141198303095210fc21584ff02d647a2101c1c91aea024415b80af002e35a414589eb039235d4048806d191a01fc6bf80391ae611dc10a8725040635f42ec8fd71af10ade03f80af002e35a4145806d191a08544f58702840707246ba80911afe00e46b9847700fe02bc00b8d69051601b4646821513d600442ee8e2f27261c0a0fdc1c91aea02446bf80391ae611dc03f80af002e35a4145806d191a08544f5801107ea104485887251afa1e1c40885dd1c5e0adc32d83371ae107266bf80af002e35a4145806d191a08544f581c91da235c20e4c0391ae611dc03f806d191a02bc00b8d69042a004471787b91af901fe01c8d7300fe35dc0e4909280ff01fc6bd80af002e35a414589eb00da323410a8ed11ae200e46b9806508ce11846bf8d75013236da0e4c011007235cc03281c91afe11b46ba917308be02bc00b8d69051627ac0368c8d042a3b446b8917b2cd1072603f8d7b015e005c6b4828b13d601b464682151da235c401c8d7300ca360c6db407f815e005c6b4828b13d601b464682151da235c401c8d7300ca0044232847308d635dc6bf8d75055e45ca01cc039016e01fa01cc0171ad200e46bb81c9015e0a2c0368c8d042a27ac7bb86fc83eb11d43dc41c98bc6177c3de8d7e80ff02bc00b8d69051627ac03f8d7f08e207ea03fc0391aee02bc00b8d69051601b4646821513d61ef42ef8401215235d43198d6b2306455c5fe403987b202bc00b8d69051601b4646821513d6004469581c907f6118c6bf86fd0bb200e46b58097055203646b081f5109e) (q (ReplayFast.packedGroup 6 0x22345b74975860239cc4de89c3138226348a18974a29f12f4ae187a6a2931b441939105097a3db45c2c72f286210349b14afb956e2bec2138b84a20b12f4368954b0d960f2c1db910523d2009c2d795289fbf16aca3f49eb933e270c4f591a91381359636891491aca3f7ca9d83b7229e47a625e954b23c33cc48efd3751ba5453e8a48d65220b0f2c1db86d1097a552c3658f6d271a16aca944fdf9aca3db425e83270da21b148a48d65077e453caa586cb22c20f2c2e583b720a221d4a944d79877e12f435583b70c2a55226b2d1490d8a3f7c7f0843f1af20ca419391491fbe1aec8828d650d8a1b443658fe123c2477c09c8b92a3c304e458151df82721aeca4f85ab0b1235144018879175135963628fe1087e1b443658d791aca2e4c59984f323b752f44e54d659fc2359457585ab023e35142138b589acb13942768d649af312f436886c51af1359625e94bd1aca2762882c6c51fc212f43658ac1155216ac08f868f059a0b843c987db09a213b4a5e89989fbf12f41938fdf220a2b0457084e71aca2b42882cfdf22920c9c19486d10d961b148828ba7164616ac08f8d45084e2f72882c32923b6139c828854d0ac215cc58b8bcd023e44149be51db897a0c9c19486d10d961b1458185ab1a8a2ea426e91b986661534906937c9af3158487e8d789fbf452421f832706521b4436586c52372476c5d38b03158216ac7ef8d450bfe1a9c6be8ba8a3b71aec193813927c22b82317c62f0a4146e68dc9149097a1b44aa586cb0b560f0c1d895b9125254a28dcc32715c204e45d351a9866621026a2c4bd0ae63514374868f033a33128cdd5cf02e51676741856104fe16727efc5ab0d9e175c7de8fdea3332e6c9f08bd4a3074fac5cf514986520c9c321914920a215cc56b8b1d17ae2e6c8bec333059e047ca5d5169a19a137a8a4c4bd229215cc26e51498d8a1b441938f6d22c241442a69148a2c33a0c2b0939aa29f15cc9b4865d25f5452632183271eda044c8a48f6d02260ca48a78b1ca2a716e4a94514f864e109c56b51498c861aec56d8bc521b61e4c3a987ff030e111c2c24dd78aee375a3d3c7a70a4d374e0908123006d34ee07c8dd289330b6424c4ccb8a5a332a219c4331a753b0e1938ec2a287183ca5a513b8436583a89bc08f246144a607c95f6a21f038caf650fd8a7e4f5a732c53b1cc9437629b8182a1b3085492b4d7f88d24de26b9c0fb1ae5128e37b8d7e87b3128c1ec50bb8afa0af27d5c5b11f5542c62da95e0a1530744ae250a381ba5742850c03b2981427e150914ea10b04fcac8508380c65632826c2f92b5140fe37991ee8ccf1bbc3334e8f8a823a3a6c4c08b1b1103be077963ca0570d6ca38501b80c2516a56fd38715bd1c36233870ca00f14ec9e74dc783a6371a7fbc351294d3f9629f941a9fbb151c96a4fd785ae510a7eac53b27c53e9e9d683109d5b18dc31e84851d593e3e0f981f7039a58127bbc0eb1a613d362058f4c9ee70a7c9254f6b80a604927b0c47520913d4606f904c86fb06748bd437186e20df43694f138de6165a783c39d22c13bc629a84e71ea13bae27a84af2235201e3808df1100e19bc97c488daa1a46cc44647bb8de21eea76bcdf10d4219d49854ed3a4de0c6a768cde1282a441a767c20903b938be2a392629c5304649414de38ca639aa2c3c6930b0d374e23d80129b073a7c00991909aff15149f74d7da36654326bdc6190d5d35e698d84a90b2d17360e885cd1a5935de08f95769ac3047c29d81808b8716848488154884b170c2128d609aeb05a45dd4d7388f612b26b8c20f21b935be7958d25202135b608f8b0684c7027429e908304c535ae31e86371ad30aa43354d67896e35962b084dc9ac7091c0ee4d61859e0b8a695d4011ff5345e37694bc99c70bc417982ab2bc9336e2e886208f771eec3744cbd873a137a646c4211c512ff61a182d505e12fee1a487bb25552f0e0f2892e87f30cb41fc4b4b8ae64142521c573140f12f4779492f90361af44048795125d27ae4c8960d1319252e32281e7100a1e34497d4210b85051e02d8059028d24b636884d7114b044c213488d89ea3b1a43dc4f527fd21e63d9950c909f4b047634831960a52f44d0482f90964422408c53327e11fde29994be8f8f13c476347c3822e0b922e4c2cf0b911efe21b96208f7b03dcacc46678ada199c37246018c021a648c747bb8de20e441c795570dcd1ee688b88450f321f9ca6883088f4f05cc0bc819f0a411e96029938307a50d0606183408f0f00c401a94831dda0f4a3c2c6f7260d1e0e0e28ed704591e0605e80c703711dd638086750b811d9e08593708ec7159c2cc875f88ee13823adc327047e0b749db47598c9a4e92397d61f23891cb677888e28097012c7b54727820e065c0ba472581d61c4e02580a68e0752dc86d46fd836e3cd2371c6470c8629e2301c63d05061204994400f801e180c3068a428c07180c5ea465b8c964e1232cc03504920aa4426465783ca0fac172463f8b7201b22f3c5e70c7e33741088f128c7f086c1078cda8bcf3c2466c82151e0d177e02380848b8b1e042e1455d8c9a08fc19382828aab20143c693010b8512667ff834308bf49bc17b445585aa4b22216c675210910ae08b925a882712d47988901024604841f79075117d0fe6115830687d710942e243e5897e) (ReplayFast.packedGroup 6 0xc9c36886dd238a12f42918d4510ea244241bcd45179e2b9429b82cf0d6e23ec7b648118da212f436e85230a9a47142ca8329064e35142b8824b102220dc43d88a510ea26ec4888f6d022612f426f86b30a6e24b446888d5133613cc407870122162aac92487ad108a43dc1df83ed066e0db456f82e515b2079438649bb9eda044c2138ad292233db425e86d100a60e7caa586cb1221229636884bd106e0c9c2b885950a4615343599099114a3db243dcb1914be1acc29b870121ee4e247b6483786520c9c2ca8d451375204635983290ae2204454d88370e021f6443d8b0315ff047c268487b8652204454d887b09ce2c0a54dc81115362a8e193832915392a6ea13887b059e14dc3598571220124468a991e890f70ca44088b169087448417b4811902214dc36884bd0dba148c2a6884326c24df2421c32715a1204636884bd0dba148c2a683270ae2210c1998ad1097a1b4436e85230ae246ec2a686b3101e208c42186970f8e21ec40886dd097a137c19986d1238a12f419386cb074a24441eb8aa313163f5c8f44911864e0fb456083bf2be51b76193857102be41442a6891d175643ac88289110dba4ffc7b68ac109ce2b42488c329064e15c4828891d175643ac0af854d0a3a441448886b3101e21149c386970d9e3db46d8865509ce2a64ad88e0492231acc54d82cf12222bfa882c329064e14dc29d910515ff3db457f5105a20a4df48e39536a20b3db4b2c50eb864e414448e8d4521d614dc29d8f6d172d43ae1939051123a16546a290eb15aa3db457a50eb864e414448e815f065235142b886b721d620e43a98f6d1ac22c1a875c6b70ae243140ef815f1c0a08ac41c87530306517404d908d856609ea5d5c32720a224740af85951a8a15c48468bcf15ca14dc35b88390ea63db46b08baaa11b0c9c828891d0a9a057c2ca83290ae2423236ec3330d6620cc36e87970ce654c2846cf6d2119426696e8ad2a11b1acc02e880f0e0220cc41c884521ee1e5c3a9907715a6518c5615077a0ee0ccca999530a0ef3af486d4e4995ca2eac6bcc6b715e5330e757827a970b045c4f249c19986027a4bac6cb13811656193899f1a8a0ca419389750d8a1b442ca84bd1e621aac6bc8b8492eb1b144ba86aa9acb382c64d82211bf925d6194832712e92bee3458ce292eb25d436886cb0d8a12f4219842f20a215d457d91c5133e21d4aa58d6520ee137a6b2c595078e41d257dccc522d12bce29d811f251925d6362899f0772165241bc53b2cad1656a5e8595134e272c4cc917d13cd16560db8129022e20dc2ca8e08906f2f3458b87fd884e2b422cac11709d22b045d48427160515c636290510ae216543fe911f21321aaa3fec59520a215842a683271a8a1ff46b284bd0652392441b897515f61cac5bf908d21d62bbc2738af2a1d717fc351882120e64df45ba508d955a139c558497595f625d47ea8aef229e2ab24bacaf312ea2ac241bc59520a215841938d45097a1b44aa588372a7621d44d586cb0b56525a4d5c2d925d925d68d48b74906f165425e84df07da12f426f8e490b2a41442b083271a8a1ff46b284bd06521b44365806507ce42344d583d52476013c6a98a2721ca20dc0aa8974a1cb09ec9378894935716541f380651c92359487290510aea15c42b083271a8a12f4368954b06521b2c40f91052a5241d42dc8ce3006e0c040a790eb00fa147465889ab047209ea882c07b036e0c0479b508d9b92430cace87a69c931b2c194832720a215d48b086d1097a4414724844b23893926692891d198a39241808155211a137a882c6cb064e41442ba9161097a1b44aa586cf2b7610dc66281731a8600c4012826d014218ec6db89b105ed426625e8f8909bd39266628ce2964f2f2c2748ba693772c8c5ee8ae122fa2e9a4d5c6cf04ce426431d4595897a165426f83270ffa41444d586c5297a15846b295bb220a2dc45b184e7170126ae2ba86cb198a05cca4b83a7003e543c2d48e488b2b41442ba84bd064e0ca436586c5135633140b984df292e0e9ca8785950bca0bcc355830093730f5c26f49ab897a56ec82885610ffa35948fa89ab16be2c9c27989b8935726ec59484e9135526ee27284ed137547d61938d650ffa44128b0c4bd0b6256ec662949695f72d9408f8afaa29f3b1c5bacb751faa2d9a6cdcd9b2a6d4526365966305ed44165b181391569351625e86d10d961b142b993690c5e3512763cd7d1d8d39ceaaf8d609c97047c4d04af5958a3f54572498f823e045c4c749eb823e2b024dec40d0bad267e2b09050911b15349e547fd897a1b44aa583270d961b143fe83b9086622349ba8f310d56137c1e3872f20ea41da446c7fd10fa22344de86cb0da20c9c3fe83b90866267c25e93631ed604244e0d66305e5223619386d10ffa0ee4219842f111926f636586d1064e1ff41dc8433133e0ca4180499f897a3cc48f489010e5e3f5c1eb488d87e64d8a3fec3270da226f47b686c522c20f041d791490d5644146b283290ffa47a401384bd0da2552c36591528ffb3db408984ff1ed657ec083854d0ae62bec44686bb0ffa1a5c4e089eb21b60b3c3c5907326fa2bccabc899e93d7263427a8ab093831aec3fe869713d64ec472585bf1dd62ac23fec9c316ea2ae427a85830ffa436a4ded105064e1b44a18914e911b26f457a8ab316f6)))) (q (q (ReplayFast.packedGroup 6 0x234281846b01764ddc02c8cc68aaf3ac42ab937684670a3409d8dd91b7e05340a880031b0a32648ae80e321a24ddc38a846b08e6462c6e88ddd046636ba24fc49f0b1e03bc6cf449f8b1e058409c86d10d8a092c79a858f027639ec8ae873321a244cc38a85c3029e339c41390a3087e0fd424bd0f11aa5108e8ad8e3282c304e4193824b2bfe3cecb00858f02c23cec0a796010b1e3cd20b0c6cb02c2108c480442b81ba4ab2211c121096a0194849839d084622fc2ad80811ead108e0ad813b05ce10ac6e9912103b2108a215c09705d2108e73d8f3f1e461e0c78d4161923a3b2a09cc571064e0ca436886cb0d8a092c09c86d502c257fc79d8125271a0adc018802b0212041c2118e69092e10ac765449780b657fc25a85970b423bfc2b5856706824bc46a883632496036c0788d8d1dde3b8c66a828d032200ec0c48efb264e10fc1dc90cf1236118c7828ef50bde0fca211c1611e7657fc0928109271a04e436a85710da21b1412584230856125c24f855b896a3fe42f284de893f165c2b38f891201125e194824b0ae2058479d938d08460d0436286d102721b54aff81250856165c2b3856b1aa20c9c1b1874700620adc01592f101e2492c0468109096a15f43558497093e156c993843f07720f1431883f3001e33048239063202a376c6ae906b051a00ec48d46318b623fe224fc70509bd125e06d86d50d9e108424b8f290c623fe224bc4210e8e023424b8dd51b0a32646ed8db91b8a373c02d84070dfd125e24f80b918e220dc2218497104d20de821828d2021156e8048d4f20be415c82e822100b21c3224fc7470ab6118424f4747831a062c750449f9d663554832818b08da127a382c6cb0bde19aa2adc08d093e3554663844300b61c1224fc08d00b200ec8c0818922e21cc4759442ba11e5802211cf3b2bfe0494084802b096a1b4436586c50b3616842b59089211603bc480909324e616a4783843f09360a1c73d8f4b19ce367c02d818b08464b820b3c117023e27120b0c3270ae205842b58177025204e436a83290da21b14367816729f60d8c75781b3055e1684486844d0c75059e193857102c215ac0bb8567025204e436a83290da21b2c36286cf0496059c2d0858d01b603c407580f7199e10ac4c78333022e392a215cdf31bd238c472c8cad0006063402d828d0076062472a82ef104e353438f42ef887e4c9a0c4c44315e9059e193857102ee04a484780ef1219058609483290da21b1441b85970b362a6c0cc816101de333a0b0c329027220dc36286d10b2e166c1a08a9b01aa06642b88161031242dcad584e102521b5436782f702ce0bbc72e817d1bb2113431b42ef8ae21b5c7308eb902fa04045808ddd0e661134136874720be3fb41829000831356ac27086d51e023bbc36b8f0505ee059e2fa866a82c304a40b081171be5058636886c50b362a6cad584e1033206242cb81290d9e058408b8e471cba0c1436b8e2b1cc20bdc0e9956e82c3045c7238de902c204140b1d53f02d9058672e8de90dae140c7308e550c66425c21a844d1c56127cb2d82930bb217d4b368e22827315f42b8832706521b4436286cf027220dc2cb859b153606240cc961509c256ac85b8161022e58040948df31bd239740b18acf2c9a2b1428193051caa2b9484b8435089a566c81f965b02cb17b417b416382d21cc49d5855a82c327544ce8ff91222273a09cc1630da21b1409c85a1064e15c42b581770ad20ca4765808d02d205940b08b1113aa045c70490db02521e4c25a95ff0e82422407781251cf605247a58d9f02120374211842b15be45ba0b1c6d10d8a04e42d08571064e15a4a9a856b02ee0ca4367824b11b2236c4ce88dd159e045c2988ecb1c12059c0b18129096a57fc844908b01de04947a58ce71b3e042406e803b08462ae41778f2b04ce44bc31d42ef85de2b7e143828d06c63cfa55cc8dd11b6236455c90cf050e126a211c6cb08d211b47a293171eb10bbe211844505a2440209cc571064e15a4a9a856b02ee153419486d10d961b14367824b0682163c2c6836301b603c407580f7027223644ce8acf022e2b540b18adf1e7639646568ccf000638c4562803b051a12cc1778ccb088e2bd623090ce95bf15a419383290ad60d041b181292bfe049401881091ff20bdc48085f304192b5629881810ea21d3487b90fb210d04e62b5856906820d8c2b38ad510f6558409c8b8e95ab57fc79d812502123cec08982cf0afa558417b89012b261aac5de82bd25952a6e98d81b30b35273623b83a70332566c17b84110bda0fca4ddc29f05ed26a607a841c925b17947c44911823e229247dc6e911ab1c8c69d8fc091a30da43d687af0f1a209474848a5a6a6393a43bc2cf02d2436c19695c6906f1b4436586c50d9e4c6c2cd81970b19204629d811f2896358236ed0f921b5165608b811f139915c64cf859506520c9c6a28571097a1b4436e85230a9a204441b8e491a8a12f443b8ad51af22e5a43bcaf50d6e14dc40787fb10463a9c5838ac5223621dc8628b5b0e562e9451a8699043a1a8a43dc1171cf120de40886d1097a1b74291859506520c9c2b8883710f6351425e8f6d02260adc7b5810909be22944688ad50d6e436c167878d22021eb4a11836907720cb48a4950e91a314dc60e84f526662672452cb1b135214dc27a8c1c90f7) (q (ReplayFast.packedGroup 6 0x6b4a5e8103005e054409b8a5f038e56e454c41c7819257fc79d8901029a0e7413a41378d9e0ca4193857102720f8c03486c50da2165c2d087230ace06b4a5e8103005e05442a6817702760a5409b822d1082071c19686551f1a08e4b138422845b20c45878ebd114905460bb8d5101b2081404088b511d623dc47c90b9258e05a48ce88e11dfe110477d410380c6019406784df06c632ba017c13907c61b1436880690b2e16843918567035a0ca4193857102ee08b414a826f297a153409d86cf005e054415883631aa2036410290b910a60c1c19981031c8d0c1e4b793e112650ac611c813907c601a436887230d8a165c2b385a1035a52f41168329064e15c40bb829504de00bc18384d9070e1b3c158909f05460bdc345863885630a1c06486d10d8a16840a883e302ee06b409d82b10dc21164198846b093e0c147158e931a3a3f9c1ca8fa0893f39a466a8ed919a6483a235cee3060a3f6222cceef2086391c7508ffd1a7e0e547df42b18d8a1b442cb84d90b420544a5e85670e4604ec36582b1065a0b9c1b4868f0f5a1ebc3c68799104a116424f846b1d8e1a943398d750611127e6b78ee31d32405c6948fa908ce062c07284070eed11ae2ff82cf05be44ec5264459925a35747e98f031d6e397c8319015072b039401e8215240d0e1e0648571064e05dc36582e90556420c10383952cc604441f992ed08450c1e0648139045a1b14a5e86d100d216840d685970ace0c9c2b883e302ee1b2c87984df28fe1a3425f838705ee420c103829f041600dc21181ef060d108eaf8861f16410e1e09c90f30da201a439183e3064e0ca43678eaf055e18e2183c04f04f500be09c83e30d8a1b4403485970b421c8c2b381ad06520c9c2b88177052a09bc0ac802f008609e626f9543055633da021c04300460f9c0414043864e0ca413c83e100f6010ca87820b05ea427c661402f835a0d8c06c954305ea025c017808109be597c5904295835a57fc79d9375120205341ce827906c6036417a80970102564c590422d82721b14a5e86d100d216840d685970ace1c8c1f18327065208b4089814d274209bcaff8901073a09e41b180d905e2235ca3688dc84f3032413ad075084509be1948327029a4e84137909f06c63abc15582f305b23644670827a84df0534365953d05ea51fc841812d1b22338400e8f7304f508b609c86c50ae20c9c36880690e4616842cb83e302ee0ca479d822d04670c9c4f5422d827637cc6f48e59011a062c8ae917121a208b484f83631c620a1c15780e726ee119c730422d9bd2016c09d8e47045a32b40a88e3c845b1c54072905b2342393473080651cee397c04084072aae443c71841d5823e2b12081c3332a1a3bbc8218ea11a7e1eb43d5808d02061d1c072879920e61b7c88484670ce6453414a830682c301542e99288826f2c445838d6d114901a6193857102720f8c0bb80691dd204dc193857102720f8c0bb80691d9605848949191213d05860348139064e15c41f18177026e099c76e8eef052609d46c48d8d01f604ec1948d25029a05448d78f011be639a427090b71a363354738805b0aae03748b881611df5070e0968158826f0c9c2b8813907c605dc0348ee31dd204dc146828b1dde0bac76c4137864e15c409c83e302ee01a409b8cd502a23b2a09bc3270ae204e41f1817700d239a4771813b0652038c09b8eef05d63b6410a8ecb228234940c98f00826f0c9c2b8813907c605dc0348e6900b604ec194832d03223b2c09b81ad1a4a45c48d78f0109c256ac85b847705ee155c8418efb1dba11acb11416188d64602034c1d500d204e436286d1093e33fc8d7931b027615f42b883290496138485b855702c2099c13a826f05920a1c1169091038508b638290408387057c68d82790fe6070c116915d1d6a361466380dd0ab508b6399873b230a1fe411683872089075603481390d8a1b4424f8cff235e4c6c09d857d0ae20ca427090b70aae11640b0d013201208cc74c406982721b14368849f19fe46bc2cd931b02be05842be8571064e0ca436581d52b56138485b86ff08ee155c97b92230f060d8c15580688f0711dc8c88d830102417420888848dff46bc09d84e108ee4bdc13c86ff1d6a063c23583870fea44dc3c146ff827646bc270847725ee09e414485710496062c8ae87330e7646143fc83870dfe05a411846ff8dfe11b48348d3b003a00ac490812d023e397237fc28926ee037c0778dd884f33fa47498233831e1e8a0eac1390da21b1424f859b027615f42b8824b0466113413682790dfe063438287f303aa3fa43d18e928fe73e5c74287a38a0611ac9d6915c83ab04ec0e1822d0ee646548b881d522ba1e0e66381511d391c167f18f931d62070c6ca915c8dff4114820818f0a0611ac2ac87f322e24574750423382721b14368849f19fe46bc98d813b0afa15c41199045031e3a8427090b722ba155c39d90410ff20e1e281846b0ab108ce09c86c50da2127c67f859b263608cc1c395448aaf1b143678704870f037c146818d056604e436286d1093e33fc8d7859b263604ec2be85710d9e05340a884e1216e11dc2ab86ff0ab60e1c382d173074a425c8f782390c7219846dd4387aa423ac46a783871f911bfe75a8d5b0f463f422abc0df051a0634159908304f6072cab791790aae156c0be8e5c8ab7) (ReplayFast.packedGroup 6 0x59e0b48166872b0ca436886c504d509b6021842700d109ae2cd8a9b033256ac68742679e76044c2138f3b02264b6c118d0db0f261d4c4718bba82a31b2c36281512bfe3cec118802b024905462b886c50d961b4419485c30ad21534021815113ce35d41ca8bba82a315c4021806902a2062608b842682a3272c4e982cf02d2559c881953080870c9c36286cb0da20ca402194bd0b8615a457186b3064e1b1402194bd0d961b44017959b02a208c44c785710652170c2b3964d0bfe1b3c0c4826b04ce09b42c6841d08ba28244cc8ab50ab63f8456b86431785107636294bd0d961b44118898f0252566c20e89a91412266445388f30436326a2e1c597083a166a2c6c571064e1b1402194bd0d9600bc0a88231264e170c34682d905ae137c03283a5006e0ef42c645c380861b5419483270ad63abc01786c5297a1b2cacd815104620bdc93786190b1b26642adcac109da2aa20c4c6d5008615c40c4858d0b8613842b39327086a1b14194802f00863ce427085670ad652f4365959b02a208c4094857109be43cc3468d810ab606cc05f832906823544370455b8da21b142d089a90ab51b8619383290d961b3c1a087bd06c619ac13d83df05ed170eacd840d074a0f5c4429626846352f4acd84b52bfe3cec9ba82308b1b010c36294bd064e2662118c4dd09be0adc206856720ea43320c4c0432b361b14a5e8151064e0ca436886cf04960624118455b9bbe326a20ecd252b5613844e68a9a84631b3c31d41898daa06242cb85a10ace0d0479441898daa11ec79480cf01860a1c1a082a3055a10740c481292bfe24044968136831326644798c9b1bf637e410a81c52436461c8e64151864e233a021c327119e010c36886c502a2170c1948327031208c42b481030da21b140a885a10b1a57fc480855b026d163636586d10d8a05442d08d53098251fc26f855b8b62424a1d4c033004604b214acea3026d010e194830100850546118856903120c9c19481030652010c0a881ad060109be3459296845b2ad43218ad682a3062419482310ace036469283270ae21b4411684df21e61a3425f8151047236020a8c6e102a108b6193823103120ca40d9856701b2010c0a68d250ae205dc36886cf04de0ea411c8295212e18ec370822c8823187c44a426f846213640c485670ae21b2c347841104de4c9c1d283d7077a41d2208c2310312159c06c82390cc2589a137c6cf1d5908c6193818906521b4436586c50b2e4c6c2cd91af2b5642dc270847701b2360c26e922328fe08c417b8eaf055e102c1f985f90952189c1e4803703da4cea118c20b081636ea0c4c04306521b44362856b19fe0c02021c6d10d8a010c2b5859b2b562202021c043064e0ca436886cb0d8a2a6c2b493a1031212d4aff8f3b056e04dc83a90f312ea338a0c4c6c50da20ca4021802f153615a4193857102ee1b2c367824b0252263c6f7808d04de328c02c84110b4238ec2c680e5080a53ec07580f71c6a000c716818d051a00ec0c48e390ab609ac71382310ee646540fd80728ab738b402c824b1c2209ec10d86330e1a390a208c327131e04a42c78dfe84df04a4193898f1bfe1b4436586cf01e21632021c32706521b4436583e30dfe10440e1855b0d1a0b64ad584df0e0a15a42b3826f01b2010c0ac41c38036009403081c28e0b055c0ad804502591bfe36886c5035a168407a815a8ab70bc417982ab06c623548c84411896a57fc79d9375024204dc2d98afa826f3fe409c907480d301a419483270ae23cec089813715390e9e15e93a282cb543c8794139873a2402034c329160601a436886c50b36165c19486cb02722a6c0cc84e12b56343cacd83a7082205946dd41398d8a52f419483270ae200bc586824b0272156c52f8ebd0dbf238c3a890f72acd156e2758a95093f05a4235c11f1ce504e6034813888b3198463c4423aa764bb209cc6c50da2165c20584e080d315c419383290a9a01a45868139153226840b48395822e2b5209cca9d096614b409c42b182d20ac2034c56906522c94194857100d22c321c3c20b05e901a62988aa30d8a52f42a68329070e12c433f84b309be2c140b487b9065a0e5428484210652239c36294bd160a2a8c193856b0ad2040c034854d0d9e108c186879f10964e1c32a863b0c6e31e411c83a920f636ea211c4210ace15a4115863b045a3ca21cac3290d8a52f45828aa300d215343f687eb0f3e21246e1938704561954b139092870f2a8c36294bd0ae20c9c2b495350a9a0ca43678387160a1a5c16781690a0e1fa43f687eb10261e7c42485a31b864e1c1159514870f2a8c2a6813982d204e2183c53102d212cc158d4a121b504e6283811f1e321fa2034c6c50ae20c9c2b4854d0652092ca5e82b1060e01a4196813915390cc60b485310f7104e688b88450f3255ec09c816915f90c1e5508b111ada09d2158ca5f161e3af413ac16915a901a636886c50b4215ac2b48567035a09bc1948327020652f42b881770a9a1b3c03480d904ea036411c822d086a0a5431c8655055a19841a382f72be20f2483a42958d121a2c87985b10b7204441f983bd006d09d62b886cf264e08e4116c63d0c761a2c0a8c2ad05ed04e608f8137a1b61e4c3a988e3161901a604088b52682239a017c571064e0ca436886c50d9e092c09c83e300d2165c2d087230ace))) (q (ReplayFast.packedGroup 6 0x1424a448b968eef08ac5a486e90a9a0e542844773823a002c86d878b0f2e0b3c184832d2a6e43ec01786c5077e0eec5af8b750966522a383c00b059e1adc08e802f0ae20ca4362870716262d045d6853102d2436c880878b0f2643ec3cb8753061254dc0c2832d178a1ba42a685070a1212cc2228b9107722dba383c02f06522c5c005811d005e15c486d87930f2a1d4c41693c70e0e238c5d74707823a002c86d878b0f2e00bc2b8870702d22ec2383c2cf2a6e0cc45e64277a03a45dc8b2400b864e00bc568832704ee15c408e802f158e1c1c00584e715811c1e13b8571064e00bc563811d06524f6454c45bf873a543a14ac149028a06040c3858901ca00fc3988447138109de194832704ee2a7213dcf3112020e746e942778ae20c9c0178ac7023a09dc005c00b031b0db48eb87ad0ce64d7a005c8d1065a0c9c362827b00164ec417286970f261ffc88d854d0dd22b8a005cc1d11a20a342df821d052a1a9433982e10f261d4c3ff8181030e3a6c88d8589031a11942238f5100160cea14ac82310561d3c3c687ff030e58442c48447067509ee468828d183a0c9c12586a7289e208c415874f0ffe06040c3911b0b12063402080df08ca111c46590ce84ef15c4193802f158e13c413b885d116e1ddc1dc83bf056622f4463864328b909de3688f31064e13d42788277024200bc9ba80530ae22b1c08e827b05660db43d687af0f1a209417082e50cf219cc40786a30b7e0a541d786fe852b014c14a427b8da23cc419384f509e209dc090802f26ea014c2b88ac7023a1b2c3b983690f5a1ebc3a7878d104a061c17082e5013619e433981df0e0e1a8c13d85bf0f060a5614a8aa68f070ebc6e996012b2e240213bc4b513160ee41df898d132a09dc39589968eef15c4193802f158e025c049808110ba22dc13d83b9077e077c45e88c70c8624ba3b9c32d0da23cc436587348e8f190c55a473f865a1cd609184b5120204dc1ce868b1086374a396c54d2c01110627a86b702d2238c39687510e9a1d54412873f21f61e5c40186a50d4e051c0a4911b0b1219c4339840701ca154c2a7850b06120c3404884411a311c8e2738e4e8e3b197463c470d8332585237fd075006e16e47fc42338c1a190c403411d82261b44798811c846355ec186832d07b608c4284411d8652047408f8b02846315342a886e9160d047608986d11e62047c5188571005e044c119811d0da23cc408f823117262e2c2b8802f0d9e1bfc0f28b9a8dff46943ca882d0dfe12c4338872b0d46183c3048b988dff46943c590fb02d247c4115941f102a142c2a68421216e18f2370c6990c121a8a2c6c61726fd08c608f86d1022604747988233005e15c42c68ba917262e2c19982308b870ccc13a458da9621b4479885710d9658d42d5947f12520eec99392ed047a02c220ec6170839099e3fd87ad04ce0da22adcf831fea083c7da441d8d9654ec2d494e8823b047c08e43f98c4a3662198c6c50cba1b9c1fc962684cf561c2c1411d8ae21b440898f3117160cc4119841d023a15c401786d102263cc4a0f824b02d2099c5998169060e0cbc30686130ab646943c9878d0ea61ffc3d690dd166a0db406f871c8ab705a4183832f065a3b1c16786c50ab61fec2c1854d0dd22ea22adc7990e6a0c32133c2cf0d4e4bac411882d03be1d3c3cc87b321ba0c341b6809b04cd107636881131e6208cc0178571083a047c0b48b86883b047c1198571005e1b440898f31283e0cc45978307065a366c16786c5170e2e5c374854d145a184c35392eb104607943cc87e717220c3428483db84560e5621080b086630cc436881131e6200bc59784eb005e2e4a198c6d102263cc42739484860f55f41b442338da2044c79882328463154419841c78da251320a8c481087901a62b584dc808732940a08de4805f010c017857d0ae20c9c19486d10d8a054409d83e302ee01a42638f3b25b64dd4b008901073a159c118926721260fcc2d083f50772103c0e381ad09f21c4c1b180d90fbe1f8c04b808122ce1c541838d8f2146335a183c7311d4a0c1474a423182a21b1403496010ace24041ce8f3b02424dd496d95ff096a0c9c2b883e302ee52f402183290d961b3c1f68fd7006e540404b80bd01920204794836322921a2c118858f09520f14b1482e904db42440ad42318da21b142d0814d05ea01dc1ed406982a20f8c36886c50d9e01a42b486e923221c8c7e0835f263646bc85b95f922e618f2081c17d1b0d01a611881510d8a52f402180690ae20ca413681030a9a54343d687ab0f1a1e64839937d20ee05a41ca4103808601a4136833306520c9c0a883e302061b14a5e82310ae21b442cb931b09ba138485b84bf08ee0c1c20e83948aaf0d8caa2441d82d236d21cac11f17190c1e34b840b1b76457c13a8655010203642ff820b0bf109d61b491b3234d09b6118811f175108c62b88043046215342b4826d177614c40b490db0f1643ec28384b3175109ae106926f053e09ea133c22b211908c62b8815107c61b1402180690da21b3c2cb931b235e138485b84770aae099c213823084cf1ba48bd863c82a3010c034802f0ae20ca436886c502a2099c20e839504d615342b4827513aa0c1c4e7427584ea13bc24f8bbc84eb09d45c74395872a15a443d441d8ae201a4021815104ce09b42ca91b90729) (q (ReplayFast.packedGroup 6 0xa4411747f58c9a16e411e86388fe70504813437986f253ea3eec327047e49523ecc53b023e4e9a3e3c61b0d5d0c8e0ba83228f8714f429b8b708f7b018c01b820d098a4a7a3dcc48113624c9c26294cc8f4718d4937479f882a597c2f680351b46030c1064315833a0c5466244ad8182035425647838d2a403a0b2c165216d1dde02483d48e87119c92747078dce555c374470381f612b236ecd7f2432562a2e2c23f2b1116fe32282b503c6171228dc53927a20cd226bc51b123a33b426b45718ae22de43238a868ae319143218a6a883b19143218a6887e307949b3860528910cc624093268613159468a41c785b2044208ec23d0b720772017cd9907761892005c02f001615c40e38703064e0474569943f0da20cc42df811306110cc65d981690d8a131c08f95670f161e4c87d87970ea60cc208ec00b0ae2071c5dc811d02d2002c0e390bc823b047408f802f001615c40e3943f064e35843a890f70fb254bcab38acc852b1544884411d805e002c2b881c7287e047419383290d960a541f88acd14161ad436e899b0602045c38382e122021e4c3a0841d15560efc1dc8ad90c862ada383c4b5059a338a36ec327038e002c46b811d0da21b721f8c1c7001615c45dc87030e7e05a400581c7023a1b4436283071b6a0cb41f889e912de1b7622087071e610fc6374854d289a2b5214ac00b174e071e3628329064e15c4017811d0da2071c1f886dd0496507c14a91db093e047c25982952566047c17294bd036e04a44b981e5132a3f8488c898a852b1ad408b873f15821fdca4984e90fba1f5c3a187550f2a1fec14a87c28e7f045cab046dd8d8a1b4408e81c70ae22e2c1f88571005e1b1408e8329297a047c36286d1038e06dc09486dc8e5b139470446dd9c1213a44e943f18ae200bc36286d1064e04740e3941f17621b1436881c715a21b140b4872d0dba045c1f8472d8966047c95995668e071c0c2b8832916191c0e005870306522c8a381c6c50da20ca408e8703038e2c0a381c329064e127c54e41c78d5652f40e3450789d243fa0e3c4b51e62137cb0082b7081a543a09bc19f02ed0476194800b026e2c8c2b88327026e002c3818acd0d6a00bc56988d711a6141c0e3943f023a266c3968ae50e7e1e4c3ca87530ffe1af40c38f7f1f2a13cc2238aab07722ada396c507038e1b14396873f85c20b34318472d8f1a1eb41b4832d25711c0e0058571026e2ee40e395608b7f55845d94507838e00bc0058571026e50fc12590bf0d8a436c3c5879321f61e5c3a9833102d22ee2198d57b2a6e511c1968bcf17662b9ca4541c7801604dc08f81c7174d0c267988b94826f0c2409b83312ac10fc6a5e89c68663045c08f86d102263cc436291da826f0c2401783270da21b1409b833102263cc44f5433195a21aac30a8a0915ae079417287930fb61ffc727911b0e5a2b0209bc02f064e2b4436283090a621ad488f832715525294272813715810c262b88329161a00bc2b8832706622ec408b86c5223e14dc18483f103ca0b943c98741167a1076279943c87e3281450d90db084e13cc20e43098d8a0fc42798309140a436c213841d8f1a099c51e43f18d8a447c7468b3a861313cc037830902921c0c56443318d8a15c4a5e897706623a344e84331864e264416781e5234a1e3c3c583330f2e0cc44ea43098d8a3a3209bc6c5297a1b4436584b51e62137c355813702260adc1f894d3219904de36294bd0da21b2c25a8f3109be1aac15b80530bca2314a85411d8da21b2c209400b883a04dc005811d061213c4967861306522862184c41d026e002c08e802f0ae20ca458481690612184c50a430991de2c244a3963907ea1a7436886cb0d8a16fc39f830913b613dc20989a286130b3c36290db0ee61e2c33890fb0f2e141cac383088e7f2c5434c869d0e7e1dce88a90da8e7f0fd44ed84b50e6b137c1ce8dd707e516fe8f18b1a888324042df9600883b04dc00582cf023a00bc2b886c50d9e436c3c590fb0f2e107422091e3274619c434c82bd0a6205a41848dc30a0e142c196822b0a9a10843748ee1179111063628571023a002c09b841d005e184c520441da1b61e343d68795105a1e4c3ff875309e21f1ca23836922360cb42a686e91ae908c627586a6826f002c08e8571083a04dc22082308e0f4dd41d783c102421bfa220d0db0f1a1eb43c987ff0ea60b3c35b86d10d961b1429b83692a1a238c880832d088223f447f8b3f0dd215342c184f51e621cd44d74441877e0ee41014231823a10742b8802f283e4f6400590db0f261d4c4718b8a826f107408e802f0ae20ca4b1c823127b22bac581811d0016436c3ca882d0f161e5c0178571065258e416786b722021b4436583c11e620ee49ba8137161623c42208169134a1cfc18441378c864f1c4708af70b6204da382c1570e0a00c426081090e56544a118c02f0ae20ca4b1c841d001604743628231077e2baa118d3d921b61e2c3cb90fb059e2bf40b48230883b00bc19487070ee62ba4194802f001623bc4a3811d083a2c5434c82cf06524e8c3048a148ee71c1c0178947001604742b890db0f2a20b43b98169167224dc20e8baf0dc228da3b9c773005e15c45d84773823a002c86d878b0f2e0b3c184832d2a6e370c3c9875321f61c1c35b802f0d8a14c488081850eee0efc3b984451b16) (ReplayFast.packedGroup 6 0x1496325843700da18ec2d8848a815b3bcc34480ac819f1acc0678b58815b150c21b806d015a1492067cb4b019d17e6347859780361d2a2c0c541096e1594377931b21fa3a3c824859688231974ac141c38aca44b2093c5432509033e35a8b3c819b197437240bf8ae64e5a032c64d0da5018e2d8865d1dbe18e2030c0f72311015e10485f8805303ec909401b803600a402b82fb1e7100a62c0801b911e529400d806105f2015a00dc867005201940319375003614a44a3892909d2046c9ec88d3114a24fa032c0291ab221d4032406380ae018c432406191de00a400d8529128e4dd40e1885927c621b200dd3750035009e1078be8804b342c67c820f1a4d006e8d7802900ae033c05f8063004a006c0668127261e104443a86f1069e009c17b80610d0e0dfc32682c68823015c99f8874819b015c03182f919ee32ea032c06527a9009e00d8027019a07c2068c64d0c71018603180610bfa034464f820f19410346108821b1c35033602b83290036009c6548850805323dc02b82f910ce00a447b805705f2033400d8025024a045c06885fd070a37da068c01b00ae0be40128125017e018c03080d10822029c32990d517c2084460744118036015c17c8025024a0344326841090cb0b543b8c34305ed104602b832900c64354142868723a9034602b8329017e018c030801b0d9a151c0538285070a37e41088c9a819b006c47b805705f200a40138ca903ee19441df90d50a52219c4b2940f125100a606780bf00c6018416387711a3e1dc4014896500c6018406780bf058e22542ff88a922c6253a014c06300c2033c05f82c70ee2104402b86f70d2600a436983810bcd00a6067805701a203340148025004e14fcb038547087a4f9412480b08823190406780bf058e015c012801b004e07c420881af024a24442fe8117261e21b41df961b10c924460f088a88bfb018c0308e0d193a0854707441180c6018406780bf058e009c00d81f10bcd015e02b8411111e01844888cfb0bfa4d6c6944911926e223c10a935b122124de208888f019e018c9bd8f65237e17f47d44411882232ac49b4057804e529400d81f700ae10444ba88f6926f529402b8973082223dc013898b12ee24da4c5d35b111e018c03085e692ef34b44bac61b060124464b9888f00c624440a08f7904223ea2488c0631cfe08447444905999a3c4467482111e39015e44780cf017e018c03082c9112a4d1447b8057120a018405f841101a20194180841f2b3624424b9c41110cd25be30d959a92d713fc21e495b8ac24bea49bc061122b377c65a813f19351046208888e8bfb018c030821b041e3432208c027003623dc48a81f70bfa0bf406780bf00c601841648410922b23dc17e89650bfa256ca52888f0dc2208c3eb878d077e0eec49489150a724f022fec8f7126e0bf4032806312ca17f42d8907912d524de031832d05ee1a3465d49338d6a55a2490c5a50cad246e329828492230eec25548ff8dde1b9a47ed13f214523ee3218ef091f3190c2d290c691ef019403188f199ee137a477c13b00c2009400d9375025607ea2fec06500c616c432e85fc8cb7196c3448ef291d7086c68648e7848e0c8218cc68f0632577a470c32506923d045fd48dd8c6e18f415495de91b74f1417086790cfe3e4246cc5af0396175a46ac443104d233e005932e9197011404148c79b3a05f470348c5812a46f22cdc6f70b3522de45b94e3169a184c52248b796ae57bc52648b597964c445c948a780160a122f9c3d3079e193c9bf410380c2011c0e58e250206020c05e80c324be229c2f9839d2a8d229e0e580470206020c05e8e2500c221ea28cc51908fe546a440c327063521ee26f90f30d1a210a42ec2b5151d210e911954690831bbc334483d8d1e1ee626287b88f7b1cac25f931e8f73130c01b47a389ce28c22f8c4e1097a15ea19cc3bf03ed040e081804722aa030c19c925e8207106c0818081008e38940e580610be252743d195f08be3011c19cc1cb00c2106c0818081081e0ce442192ed0be23894a3f4339839620f40fb4135963a537c5914103808e072c0fb8339026a1ee404a80931bd6040c73647b98f72072c0238e2500c24bb44d885f128fd1ee60238e2503960184420820d019207dc3d1c5cf29d113eeaa184de826b0ce4207909107ea011c71281cb00c204d472d9063209e04fc58081f70e760eec3e0958b20b20264a8089ab0f4504d60e58047026a49bc4d8958903ed04d61fa85d90f7204d439d87c109f504d642085f10672011c71281cb00c21cc409a91ff027607dc580885d1be904d67058f57020204fc09a47b9908217c41058339081e011c71281cb00c23d1c8298e5101e248bc0fb83b10baa0eec3dc863d0132120421e89ab0f7921761d8809525da043ca8547b9876204fc04b863313564bb4a85904b05e2043c2308db71dee3aec82a85030afe3e9a3d1c7a30f72562219cd0e10672053c79b4339881e43847a390911eaa118c0238e2503960184874915524d23cb405e80c301b6368492f808b067203fc16c8107021639f476694cd0316464c7ad48419082210a424c04703ed210e02392389083103c41e48378b42066c2cb44598b5611646b548318dde23ea40ac0af0902387a409c04d03ed201e0d680fc9007559c5cd47f995ae2c749be8bd6845f190c70241c5838a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a446c8057090a4d1a1efc4cd0bfe4dfc2d486930d3e0204895805513d20f3c50583df175e580234fc4cd0bfe4dfc6a08081099a1a4c2ff85a926fe01541da89e907be0cb434e8b79078a077c01b80570caa1a7c5a3906f160d1a7e34f8b5b162a276a45ac4f111692de604085ff26fe01544f482f916f207c25e7d1df191d2ef625a806897671a4c7ef4baf834215ea0e4d26f0391120634980810bfe16aca3f84230d1e0f0ca7391d91ece120431c4bab841a26c47c64b9983e223649714b07a00e2c1a5cbd3dd05012e561e58b9193d23fe25c3c68b170d2e3604085ff139b0ed44e64b87a956175a2d6c5ad02c92de646c82f296eb031406a81b896df16a4349808128fe05aca7243df85e20f7c17b4acf86c22b3a4ebc9d709ce27225a4c2d516912d7e29f86d296933b4c17b4b418a7a2d8251cd4ff14712cfe5388fd514f92ceeaa195e49673055c0ad804527212cbe0d795cc8e5f12dc2a0872e96571a242904b29818203142bd4b1b8d2a12dc3474b19ac3a00da589c69509722a9a587c5210d921a3a1afc35f01b12b9e1aa835701b1204e13e88130501183e25b8afc899b1a74af88ae70c1e1a7445b83ed099a240451844cd95ce183c58c869d116e2c4c5278697161e25ec27784cc96331a7445b8ae70c1e29044b28ad99faa28c2420c97715b203622a7c6671082153a58ad20d0db5133608d86a52596208c33f84cc96234bf42438e2095cf1a7457395f0802706b40094ae78d3a22dc57383ed0b122c4c58889dd17ae2ed434b911d12022e6a589c3ed0ad21382588c56127a92c3e45b8589810217fc39583ed0d1213842fd856b0ace082c06c897700fa5242131c64704c50ac629882b08a9f1bbc2a789770b1107fe1a181fe96170b641794b09a34a40648e4474b8dde1d2a582c2090bf516061a7858095fb1a549504ae78d3a2b9c45b4af793d2210a573c94f0d3a57c44b2c3ed1201253e5cd853b17821a74273919892070c9caba48bf897e22fa1a2c34514d523162778e28914b1bdc96b4867929e2d323fbc65f0cc203622b7c2812186204a2a9c349064a4bf471095591ffd153e2b78cfe884b4c24285432f865e154c7ed8909169a26cc2a7811705f60d3c71092e511c21eec2ff8aa90652298c0f384250b4a219a2a9c32f0fee229429b8531168a2cf44628552914b0cbc5ab8b4d0a9e033c710865d23562d4a2c0c2f90f75153e197894f06520cbc37887f70c821e0c573432f8fee16044528f530bfe1fdc376832f019e2d3450e854f1785160629b8531168a160459e48a596ae2d3419788b722c61efe4b98a628b1358ac06c432f95d60cbc37694bd0fee033c4528aa9169a2d144d985370e7e0b3c08b8b3d220212dc2a08f6d0f7e2592197c32f114a16245548b4512062d2c59e490392121fdc06781692c02240c2a6854915ce2cb441c910b0ea61fac86e84430a11241e16793a292071a54418c41308811d2e41886e4865f22945548b4d16ae2d144d984f5116e0cba2c4c5370a622d2c59c45538a8a1bbc25b8f6d28a215949cd454f8c82253c4b283270f050cbe353882b105a1ffc3d98af70d761d2c4b28a43120e240c5a28b3d0b064c641b685890aa6153c197924e95ef1a9c41180cf20fa568457b853714862ce257bc53d0a6e2ca257ac0c3214d2ba632e86ea8367031406a81b295cf1d2c4b28b2a95cb15dc06c4adf99b23c3c0a08e6e959f15bc374484186be2102447c437111d25d691f827c914b4b6c3fbc8a50fee0d244ba94af05f62b3a4bac97516652b660d885a0918b1594955401b8036231243dc01b10f520f600d883c8f73006c3dc48e180362382418c01b1061210e00d88428f7b006c3de427b803609ea37fc01b0dfd1c1e00d870695a7006c75644238036108a4d5c01b13552b3e00d947286fb006c1be47bb80361eea209c01b0825081600d82048f0f006c3c343df80360f7a3b3c01b0ecd16ce00d85b2958f006c89e4ab98036567255bc01b225d004e00d80129557006c7194269803609a2553c01b2a152a8e00d8ea29543006c6584a9b80364aea54cc01b2be92a5600d95f894d7006ca3d4a5f803655aa51bc01b2aa928b600d95569437006ca804a0b803654a21a2c01b0689126e00d849a93d3006c83a49d5803651da4e8c01b28ad273600d8eec917f006c45f49c780364bb24e2c01b25ed270600d9216935f006c92549a5803645ea4d1c01b23c9268600d8fc2933b006c6a8499b803633424cbc01b1b6d264600d922a81b3006c06c4977803641ea01bc01b006d12e600d84b8928f19144a347f796662bac4ba86ed0d2222944bb853b169a2d1408f87f710d925ce19389728fef033c3fb84e9129e25941338327024e1f5c8018b3c9317151c428c01b0ad221424bbc8a512ea1bb4a6d497596ae25d498e88a492eb3f545a24973847e517a4b2c6431659253e3228a62928f079c3ec493f822e4d92452cb4b114924de19680be91533b0445449298ca6435a488d27d0ce236c247dc57325f923de32993a4915314fc454480b8a7223ec337867110160cd2477c4d92bbd234e2d8954e9153006cab148a5966621d4554488f8c961c7243ac49f167921b6a5e89b290cf19745a9486582d202740c24859aa3614648734851906246423a5c643169917f611f9437015d01fe00d83c700fd149629283172b75) (q (ReplayFast.packedGroup 6 0x198ca644acd8d6a1adc5664de9930e295c5398a810a0e29ea6f2c6b50d6e2b22219c6b50d6e2b2a161c4330a860b0c01b4ddf89ce2e7a6eecba909ce2f326eccb7109ce2d8a6eac249001918463088842886b10d486f4dd388fe18ea593cb2713c92b6e35b8ada9ba31074542864716ed37166e289869b9f19145ea4dc58c8a2772022c045214936fe72984029b77159c2cc4db9886a02c26c6cd8d07a536de0cf84e09b630274a8346b18d6233226d7c5ab0c922b4a45fc491117e00da6d1c3d7265a3bf24c4d3271ad525fe4bf8a7509da2622464c03307a5123e520848f144d1ac646482110d61366e6c38d9a9b4336844ec43d180aa0f426d0c48f137d367e2a290d49a273ed40a08e8a8bbb59c439480dd1b79176e2ee8d070bb6344a6ceca1b0161366e810939d1a69003600686389b2b03dcaa642a98552092265bc6390c7602642cb48eb91d632dc67d82151ef123ae7d488eb1ec91fc602983d28bbb17743f84d8f8a2a1a3a6c6c39d0805362606180d3036936168ce8a34880310046c24d879b0e34cc1fb8d2e9b0f0ffc9cc47838c9e1e0a6c2cd3720620fec8114d83aa220bca6c0c769045122d698888b5166535fe5518b909af314f45324a678a7a14c45334af18a7a14c45784b898a7614c45c44d7582d22ed26b8c1131ec64e8a3bac6a31046209440287749adf025c6b6c0932545358629f92629ab719ec2674d59812e024c1414d518d3a18926a7c0e500e535367978761050915962b2868e9a8b0d744d94d2d822e34b41724d3b8d4e4fec4164d2d84360522693c2151e49349629b907c9a3b047c08b89ca95cb15e45724d1b82be511a2d6c5a90b59202e273880a885b19b42164787805a1e1a1d5c47f0755346630b94949a2b185c9714b2f8dee2cba02bc5b500ad17f619385fc9a0b15ac68244338a8610ca5a8c32f16a12b3e3778ace862f0c5caac428b851635c2685c6950825180e301863886d714dc1b54743851e1d0a134c09304d133fe069902a885b1ae4216478780421e1a1d5c3ab2cdd01fe958807e99f31934b164ce78a86588266cc6b72189335e32494e694d73d0453545a78b4e17022b2c68d0aca514266ad22d00a60f524e7c68f245a134cab249a389d613dc4e748b58d3a22d21aec4eb09ee272a1adc35d06b6268a51bcf9f0aee28da64dc6c10d8a09f2138cc9b149d02a613880a886ef15a474f83770b31334e793868e971b14f45c64cd18dee46d2667c4bd0ac24fca666c6f7035e3f72665c5311441330629d8cc0998f06bc0ae4cc58a7a2892661c53b0a6e2e4a660c53d16c532ee1f6872b0d1a3dbc27046b19bf21ac475f4cb5a8322d842978b88968314ec5a04ba5974a13bc4f14cb1974a139c5e449d79eba275a655c53b0a7a2d9a652c53b27b5288e29e853714450d161928344993f14ec64f462f8a7e18ba5cbcb9704f9327629d811f256931c629e8b2c8e5f1cbc7b64bcf8a7a14c45b645658aca2f3a5f4d2db149d2f3e18a8d14973313dc27889d8880353dc6998401203d2e362988b6a8db71a5c36d4b078d26193c7174911960e24425b7c12900052c1e33b84c893b714fc3d349c989ee13ac4e4462f8d12159431781c293575624058869f8cc610f2304d26f18e1133651886091741120652f81b106520e4a0b5c16b099a02041e183b1077627a42ff86490901181e260954882d7181c2668693010205ac25a85ef9fae07c61db869e82d713342d481f10bfe05ac3248fbd0e3905ae04081f1099a1a4c2d4947f0bfe0f241da8b8d13d205ac7d544858ca243521efd637298e2e4a0f8c3df090a07c22c4c4b9179d1216266869301020efc25a95ff0c0e16a458a41f1899a121430481f117422f6c35985890c82194454581e10fb1162635986070c12133404085ff07762df42c4953b135612062408d988b132a2c0f086470fb107c624284cd03e216243288613099a2dbc59989b316b2298c277811b2869162626685ff0b5212140f8861316de2ccc4d98b5909de046c34b85ee83e30f7c26686490b121a4c04085ff26fe01540f8953b160d17bea1785d6890b276c26685d50bde13344ed84850c0e0eec2404b47a8fe354a2f7c4850c0e133404082d7135512162668b470baa12145a384cd010217fc2f7842307da568a2f7c0551731121664e95b9146107c62ff85a900aa1a4c040912b295647640f883cf11b2015c242934705ee0abc79480130bde13649d74b47899a02045a38be8993f14f450f4be997d2327650e84eb14612fa626685ff26fe193c3208a27149e28c429c93fe87bf0f7c30384cd077e2fa264dc60917b51e8e64d87a31481326e3048c99978e139c5d04bfb8b9e210a5f4c3df17d218245e38fd517412fa65fd8be898e3083414f827c983b1a645ed4be997d228c25fdcbfb0c122e842998bc697f729042998a3097d34f8c5204b798186035c25546078c0e28743048b528c0f184c3038a4a87bf13341ef8b6f81022d1e2ff83ed268e08245d989c6962b0edc55343df87be13342ff85a92c2e07bca9d869301022c1e43d83ef176600da1efc4cd0b521a4c04089db22560f7c25a8055154d0f7e1ef89db0d3a350426685a90d2602042ff864929ce52ac7de844f02d62dbc17982f706df0dbc90449db899a17fc6cc469f8b520f2c58943df899a192426685ff26fe01541ef81f1090b) (ReplayFast.packedGroup 6 0x16acb1a8d9909a216341e183b113d21ac42ce86d113863a94186861093871a4c3248d9909a216744b189c28b3b1bdc2ce86d293871924268858d0d3a059c2d586931b321ac44c480d7001a49bc17c83c32c6a0ec44f48417081a05ac2948dbb0b1651fc26d8a05096254d4462cb91174a1a647418b67118a270a741d1ad1ca7191c5484b91a34e46ec4118e8714ae28063c695668d631bdc501853f0b3b0e0471344d185f20d740b3c167070716ac1e59635076e2e42184cd1d09a107ae37b8e710f09059e18485ab065219243498a031d4a092c37b8d990b76059c1bb83830ec20fd42c684171f0640b469a860903d63ed21c1c6490dee1a4c1bb83290b56280c30186fb18c2125c878817924f10dde19482851eee0e5a186c6f7069e38845888acf09023a320b3c6490d260c242d5832914063a94b1a8167044f51fc4e3416785f219243498309065216ac5018603045643542948c611b3205ac6a683770df60e1411386a710461e643eb8a01059e4b3c0b3830c844f0acc87881791b321a74312816b0d4e208c41487d70eda0e0c0fe82e9044e4a7c25884c9166601bc4e5438382521ac21bbc3290dee0b9e1428f77009e0e4c173838a86131bdcb1a8e830da20c941bb834f1c422c4456783091ca6199442043779d060c9436883770c921a4c37b8d9902d6278c2ce841b1c4e0e0c506459d9d060c9457f86d10dee1672741c3770c921a4c37b85ab2c6a280c3698e7115fe1eee1a787ba9ce30d0c0ff8b6b9b2a490a1bbc6f71b321a741bb86d1064a0e0471389f18cc216768788e83233616721bbc6490d26366434e8a0313e2198420b837715ff192434e8d990cc216342d5816b1312035c0068f1715fd19862d586490c4a520c738865f0cc24c9c124863c93e3192434986f70da6280c0b585ab1b321a7416a834327ca154c4f8858d136e2bfe3508afe93e316ac6cc86490c4a43c494f82f72c0e17ac06a8f670c6d278e64f86a713c6208c3eb89f08a5714ac51088230fae20945b5430f95960c3c56046a18c4a262420d921111d50b2e08f92ff05961a826c2c67720f9199e0d785988387199c32e871d03864c9a079c0f3050928367c18d3504363fd24f1d1bb20fa1adc506485390a63ae20fdd02d03f6278a4c0c117130135de193823f0c0528ce519842a887b08f43fa80b10cbe10f2639c6d10509318667c8c4b809e157261ec53d0891244635388230fae28844884aff8d4e208c3eb8d771461244664f89111b0927c635d8aff13e2191c50f4c03997203c40ab4a699d5a29a25f6cc61187a300c6258bed1d6231ca75cc52910a13aa63368ea89d6b2a042788a629d671324743919d17513ac612b81ea9ca719242d5948321e239c43328e5304923672756ca81166a298a6a2d26f040e25d22f4c5e9212e3bf259bc54d0a1e0d1c32a8efc9567279c2778ba886bb35141ae84ef166509061208344940b36646b18e72936f49bca4c4817902e56224d1c9a3166e13bc4db4a038dee2d7a500ca031402281452ac4eb061d27de559864714a9107620e89f693df1a5c35991a7235a208c4fb92d30c8627ba4fbc9f70c8e2892738d5891dfa092406b932694af39c452b4ea784323ea2752c23d0c05217642e8a4c9c97373c7148e4b29a917962f290f29d47438420f4ea1812e024c05e80c925513a6632e95889d2b49a487482809d27012485995c099a716c46698ae8945341c426e49fb945202744fd4e9190c6341c1078d22947f25e47758a3e90bb21745914e8f9a1205d2031c0632bb22ba2746c6650cc60362054c04d01513a2627a951e8a5714aca624e8796c6191c5394e718c8e2ad2334ce7114890d4637883510cd1264e27789929cf72df43218bd09cdf193432e871d1cde435a0f1c1e3276525de4bb85a09cf3190c5b14e73938e1892738c643144d28864fc8647144d0ae67e98f992a72083c15c90148a5714ac29a8a2099fb3a1c0a08cfc9be31a846f888230d6e19dc3eb84c9140519d620d88ea866b1a8c8d688230d6a19d435b8de5100a0cd45574e6f8a1e4d2a5bfcb7f151d39b67fb921c9c5338a45e04e69893642e272ec23f2819396e2a38f8710a12e8e06c8ae506c2068a41cc2b3279119ee41c881b0fb620242e3867b0b4a133c5d14e558c7a18dc332921c996f26ac1cf80b08d3f32dc34f863c96cb29d404e8b6480971c9402585a09ca7008c01086650cc6092421e863c9b4305dc0ce819f0dd12dfe3238b808ecf1d9c26e4b719782190c5b849e39b4226ca0ddd19d1be21a645bf89e316aa06ec5e44b7b9ed22dea32cc5970cb200da724d2b11c91394633793b29c9b121c6b54a6f8a7614c453747458e8a05b2725ce290c8a139c5394b8f95ae191452b49958c861af24c6c98d0c8626525bdcb7b0c8e2a225b5c70112222e3a371c6e316d52966321864514b139262cb8b1a9c8f16ac0ee8d9c885f10bc21b8d6a9c87159c4c44e3987ae394c31b4e33814600da6e7cdcf151d38a63228a809c4f105c2d04e1b8cda3b5a706ce0517a9196632c84349c0f030c062866a969f040c2004b31966258ec5a74b8f8d661ad45c74b6196c2190c3228a649c0b190c5c04df3a9b209f25b0ca710c8e2d82154c64b21be0aa431b49bf937e190c4ee4d3fa08634fc1fd903a96d314c429b8b688f4f00cc2a0843b0f4d37be2f586389bd7))) (q (ReplayFast.packedGroup 6 0xec41808a0b29fa2ecc0ba8d9686130c340ae82a72c6a05ac34e81bb07860ec41808aaa83771a749ef89b50d4e208c3eb8eb30cee06ec1848e86861b16acb1a8d990c921a4c34e830d07f210341e183b113d21a3c27083238916146431b430d861a07ac1e183b12c6a27a42d586490d262ecca4b82f724de1a7a186c2a70b5658d46cc864902ba1a4c6a884e3081a0f0c1d889e91766210c27082f71416354c0aa8b290336081c5ba930c854f02ac2d596351b3219240ae85bb0d3a07ac1fa84e3082e0b141538301061a0cb4191835925b23ae465b926f17da347c510924913fe284c24f8a1086470a9cb1a81eb07860ec44f48d99082e16ac324815d0d26525c4c481b31b750c3634e81eb02ba0a9c180963507860ec455542a7ac6a07ac1e183b113d205741628d99082e19242d584e301561a4c403830d06560c8c15383611ac21bbc746868f10b218da153c5ab0c920a9c4c480d722490a9eb1a83c3076227a42d58693107a19d4a7782ab054e51d2191c0ab0c9216ac0f584e31b32105c0ae82c5100e58d4308963503d60f0c1d889e91b3210342d586490d260c8a33ac5ab0c9200c46a984e302a90c8ea4b8e4309c10c3632485ab03d658d41e183b113d21a4c191835906aa0c340064611959e1bbc74686e6864707ac6cc83c3082e58d41d889e90b5658d43498bb31a0a525c4218247064516764318e9119e915d610482f68a571a2457d450f8d46469c60e44e38836175a268c2f9035e1c121f7d12305ea550cab784de87470f2c1db8d7e83f712d41db9548808b06bc0fd804502b50e8617c8bfc87130dec17a438185ae3b3a1bfc8bf006e1a341f784e286e71894b0b4371896a46c215bc4b51e620adcaa442e782b2137c024934c844f14fc4ad41fb835e055a0aed6350b5605741db8b9482cf1a4ca4b415d83f6059cb1a8d990c921a4c34e815d0ec2089c1e183b113d20b9c2a5837f06e10b9e0ae869d02ce07ec6cc8761044e19242c682e6844f26d424b82f902b105760b385ab1b321924349815d0a96089c194828521ae34c40628b29131217a4270422782ba1a740b381fb1b321924113858d07860ec434996350b5627a41b9864907020d3c4d58f1705ed0e064c480d7001a3c5c17982f907bd0dce7ff830d848e210a113c9b521e21984826817527c905760fd81670b5658d4324869d02ba0ca4142881f1eee013c11395e31369089e349822682bb1a740b381fb1b320b9c30b89b5290643c424b82f902b90b9e2d596350d261a741738624844f0ec450541fb844e0ca40fd83c32c6a0ec44f486490b561a4c6f9823d1085089e0fd83c32c6a0ec44f4864902ce1a4c113830d0712152c1b8c37105e10c3611381fb078658d41d889e907020dcc11381fb1b32106c32481670d260e8c2a586d30de20c321c4c6932c6a16ac5054381844e36640fd841b0c9216342d5838d06960d0c1a783a11ba9089e0fd83c32c6a0ec432481670b561a4c113837f1416152a113c1670c921a4c1d1854b044e0e241c086d2844f0e8c05581fb2c6a366420d841701fa089c362832515fe38845888da10cca2e8a113c1670746152c32481fb0b1a36642d5816b0d261a7411386d300621bc40e486a70d4214aa1d1c3a303f50e862d5864902d60e821d1c6932c6a16ac173c3b10786282a113cd9903f6106c324858d0b5658d40b5869d138e089c17383930de20e864f188eb1e2e0dde103800c85cf07ec6cc816b069e0bac33a89e2844f0f0cb1a83b113d219242c685ab136e28120fdcd9905ce19241948d4d044e059c24b84a502b207ea1a6c5eb1df90c360b58a0d0a561a9a173c22721e2520c0b385ab1b321924349869d092e02ac0f584a505ce0ddc186834d06e2548cac485eb05e90dde87885ab0d26198416a93e50d1e41fc0ba434d8d2619246cc85ab061a0d940ae9551069a362412495891b6617ac4c195171c62396470b8e2b01ce3f2a1a6d6352b4e0e3407e90f50fee56220aec6930c9236642d5830d02ba06ac3ae815882bb0e340ae90f500923672186c2d506864f94740868f0bd6147c31b42e78156125c11390f102ce16ac32486c31ce2152c17395251b2a0b1c060817312190b9e32485ab0d8636647389483248643d431e9589192a144c73b84da858336dc0bd4227844e0ca4324869305820dfc142804f079e0e8465e42c1844e059c87882f929e2192434986c30a960b9c1c282c11a620c34b1a84dd09be143c2ba8dae861b152c28a890c85cf0ca417342278c921a4c113836f06fe36640f582f92aa21a740b385ab02d64f7c1868661069a28841d18df0869b16ac34988eb05d2525a186c2d527ca1a3c66984b10d4e208c3eb8eb2844f059c2d586490d26152c11384bd11ba325426e422785aa363c9f241eb8d3a0fe20b3c38302ce192434986f70b5658d46cc84d103d60ca486a830d06ee280c3b082c11d4a180c11386170bd2125c66389a3069a06a484a858b06f61fdc8f68d87023e2cca1a6c6f707220d343b189a4844f1a4c34e82270c4907ae268869d0c921a4c37b85ab1b3207ac2ce86110c2e27c2308c6490d261bdc36996350d3a18941e183b11c4e27a41b9c37305e1167634986490b56134434e816703d658d46cc816b0da214fc330858d081a1eec29f85290da21bdc4c49535242222941cb858b27da2312268c6490d26) (q (ReplayFast.packedGroup 6 0x10e4595441d82d62d8c55a8b8312be047c48341bb8c0e05ac0a980632376469c41687b30c5e0b5435886eb03761072375cde722261d5a358caef023e5974507462f82d6469c41687b30c0e054c1878aef26822a5a2f7c6450bde29622b2c695096e18bc2b246758b622a9a330c6432b3d181e0b5853d0c861802301c4ff212d18063ba866f0cda4a922f7d50d14a108ce278823289a3197406695dd18f108ce321823283b7076c0c342339c3608ca022c1af09a22ce40228cd10da222922aad1a7104620142aa8d711ed917a608f85868b8314ec6bc458799ca19b433c93a28aab469c8dd88231296299a2a9c691244514962dc8d628a3312dc3d344a38066181a1c0c5b507010eae34483aa886b16dc21a44978a5a3be2240c0bd09011096298842484b71aec12d437f8aa64f92056c52501590806071820084d303b4134415382d6054a18bc72105ed054e0a98063062e0ca4251866906fe288c28c9645092e206c8d688090cde170228cd2fd0a9a22242c08a3e8947054c710831700c6128cb22961b045a19740f282cf0c0239ea251c153062e0ca40318963284a591425185190cda41f44a98bc10b0213d44ee4519a35a1adc56b44a396e24bf42a689530b023bac4df44978d6e282222cc4eb059510f676186e8862f018c18b8dd12c36458c4fc431782a6018c1bf8317148a018c6e8942515ae3364216c1e115090c5e97e8e21064a21c47ff93e50b020c5c34a89d702524c4c60d437f92c6054a0f8c65d11fd054e0b581f102a607fcb0d8a4e869b586c51541ff8c862e0a0f8c15300c62f5a0a9c06303e2054c0ff839106fe190c1a686688723469c410907310461f9c3cc878d284a46ec5b88641045a436c0898f6d040635d4b048dc32b663b920a9cc6102a50dfe8dd961b14450abe9ef86431bb20b2c5b141f182a60574157806306fe07c468e965c86ff018c5a086970d6646b41aec9bf281e2e6a157c6f702a60ca403181af055e07fc251854d271e0cb417c839083ff0c340ff81f1069b450c55a430da34e208c3c68b412376200c11641f18cd207c2157c6f7035e070a0ffc64303e3586c64f91ba83870be40ff415d8d2a19346cf415380c6054c0ae8b7b02d6458cb0d89fc82cf10b472891ac82bb054c0b38063038605aca29815d228607c452882d506865974a47898083e3190cb0d41c39ba205aca2989f9234e208c0f281bd0aa9059e0a9806302d6059cb0d81bb96c2047cb2e415380c62f5c0318a8502d6469c411878d0d2e1acc0dd8dd102a646b40f88cc48377070c0dd41f183c206f417241c3a34e208c3c686970d662d048d68b6103c24b320ddca25145e14e44f74167993e27ba0aeca2313dd054ea12880e81570abc1c9406382ba02ac03181531d421a4c2d483cb076e070c21e81f082a702ac031815d02a619442c685a921e21974b12871d1f1a3f1c0058167050a482c99341678cba4da425e85730d862ba4928852282a70d7405580630ca216a40ae961702a6002c0b386030bd208e426f84e10d1a14641a6867482cf05ac328858d0d3a002c4cf905116b61be459b858682a705ac031816702a61a9c41187d70619059e05585a900c619442c690f102a653c434e815d06020d740b395250592030407b80ed02e6365a0b3c4bd001619441428fc713b61bf20a9c15d0d3a02ac2d480632c2e054c2f495710ca216342d494832c2e1a4c4e7845900161be42a5858682a7057405580630b5219442c681532a4a0b2407b96170ec243c46a9815482a7267c0b3815d0d3a02ac37c816b00c619442c685a9290643c475096170d26002c6a682850b0e3ddc6c8804f02a60dfc1748b372b7206ea0b3c0ab0b52059a1aec0ab00c619442c6869305aa312c1c541eb8d264ac425b85ee83874ac425b8aa680c70e0c05580630c2e3662031c69d092e057405580630c92070c25289b5058a0c04aa8902d141a123c50e4063892e02ac324858d06ba057434e849701561924180858d2aa20b146cc85a902d61a4c4888d1f0bda17ac469806305aa07aca4b8ca51a7629ba0f5c6a710461f5c6c28eb280c71a4c34e86bb1d0e288435388230f1a1e643eb84c9096219fc94f946505aa198452b8a5d03d61a842b980628d43394c5364497815619242c684972906366434e84590d6222d435046b1a90619242d486930cba589438e839f2b5e1b14358866121ea15cc37546b185aa0d6466994608d4305ac05586a710561ffc41187d70f1a4f7c324858d12223acc33f946514d11166b1a86490d26070c4cf85e909c221ecb09856b2bba012422c80d9035a055234fc4c1236119d62708f9b05ed18466a286088bcf1954abf43f98c8e2db20fdc3bf03f502ae05583bf03f602aa187d50d15690a9e5c5822b272907aea7a83330456205a055c0ab02ba1a74153800b0ca23664b1a85ab176607aa153c0ab0d3a0a9a186c16b18c23474967830e86130d645a441eb86122d2c0f54309976616acb1a8d9900161a4c37c85870a96525c16b8e72854f2ecc2d596351b32002c328899f03d73a9473941bb8bce28d207ec33315b902ae0ae86930d3a19246cc96350b5602ac153830d036e04a40dd81eb09c60f0c1d88417058a0c044f480fd0d1e0bc41b083591d1a18dc4378d9683771a740ae82a7061a04a40db80ab0b5658d46cc816b0d260c240dd840d0786) (ReplayFast.packedGroup 6 0x341a4f8c221042a3f12145d0051a4608647d2420f83820a2c107964093db27b450b81e114b527be26f84e1097a2ca214ec283050a0a7462d49e3883655424efd40914e1276e049809908b9059e0b58166939f050467449c389b243324dac1df19b1253e349894e911b14dc35e875525ba22340c049a987be166e2b0853f0b35268e26c90c284cb09940f94993904620843f3907306190dde9378377039126260948dfe85ff459c3db846f19e20bfa4bec989132625f248ac9152a39264e15a8986931b29cc15a8b0293130ad44d349819a720fdc69e4977a20e298a030c0610b3125c606b920a808753cc0218143027e32fa4adc087135203c4adf4959842e34a2464c01f119103ce93480f3010d254e04380f52b1d253e3279080929b0a8478f491988f619aa488c6491149241e52282b51509098e15a82628c03354c30048ff80160b5ca9d81ed0ca2185430882f285cf544c16c868d05cd231e4638ec891f32674142431ba4de544418d48f78d260ed41e485cb15ed2316a9d803703de273245ec9e919c5179e0f685e689730f2c25c44138826499a45dc54311ed16267bf910d1c9d0ede1db858891730b6494a47758a8a25da022c1af008909ee2a2827a80bb1dd402e48a58b560032444c3c500c521be2d5943290b3186ca4e484d88fa2b4a41ec1cb0391207e2d58b1b0a320f2c4f448178bae015442148078b623c5c6f74803876a0f244f447bbabe2187c7bd47af864e5182136c2c5116e189c7bd4045808a09b459747a7823e29d23bac3b916e510be322842e8aaf55b406580c9018e026404a94bd23f21b0c362924510e2155a3b1c1e703ca27e23a1c64513f11cd63488b3b05e91cbe0f381e512e11c860b4957a8cf75104702867a8dfb158c26d46eb8a7223e22dbc2d51bcd05962db81648dcb14f45c046e3864e3972358c53d16d110be359842e87df38841a783ee885f079c21746318fee45b2139c65304e606ea317c09701260a02303c4bf006d180660181588bfb066c8d845ef877211022f4cdc919c1179e1c082d703a604722e1c84d006d170634688428b7b01241e945658fee001a2b1ce4d0c6d155611f87dd086a26845354525a3a24282268cd3714663702217c701288a4eca20ec64b085d0f66426916d048e00da1c8c627190d0d7e01a91f686bb3a244c98abc86b707cc0a9434d886e1cba0f1c64503c50cde3258327047e157405180a1086a024c4ea8a6b27720d6c74684310c750cd61a4843c861b58242f392ee815b10dc05785fd0d1202b2157c5310a6e2ec213ac6b30d6a28f20ddc1bb038e018c5bb422d85b614920e3c22d096a0d7c0dd8063055e509413a816b0b0e46ec1a68113038e2d2c186836d05660cd4542800b18c21934142827d258a379404d823d0d7a34943aa84f121ba2d440af83af009e00dc4f48110866b441c522430d82d62eb435a89011e6246b484b86cd0d321c745df41c7822612d44ac811713be2404b008f6d23620e740cd819f02aa071c02486fe860f1acc56d427586be018c0dd822d096a09d45a58dd118c2254c56b82031aea0cdcab083070d86044c19686e71b42240432e841c84eb0d7c116806303760abca12827517ae31840b581bb00c60e4213ac16b0c8e29f45bd91a70b8609d4411882b13ee0cb43a7878d0fce1ffc16a8631061a511c170818702be19fc2228447063a4bbc2c286d12a5a1b8a186c2d502263cc417882f70da226da157c22d1e76044c03181bb055e05ac2c3899f17190abe1168f3b02264b6c03181bb02d637445eb8c6123c62b5a116c4d1045a018c0dd835d168205ac4cf8555263a46442b493210dde0cd433194f907b21a644a682ae845b08b4268426985aa1baa116c16b00c606ec6e88b9b04d2047c116830d059e2f5c4af93a28aab46ec2f48b9e89a306ec031894e86bb05ac03181bb16824c4c2c3806303762d041ae435f82a6018c0dd8b1c861f002c19542af959e3a3437286e70ada0d7a0ddc2af03760c3a1a6c7ad0f5e3aa440741bb8376018c2b141bb855e06ec187c16b2c36288c30041bb861e190430381bb00c60d34361854103fe3684116891904065584089890109a212d420ec1c70e6a0e741e086fe869b06ec03181ff169608b419bc203289a5582187c2af0376181c0b58153234e2084415882d20e61ffc3d985ef061e150419b950d2286283a19bc697152e22e445d8ab1155e49041b496091efe3e5419b84f10e850c3e0b5830f289a478a187c8bd02d6469c411874f0d2e018c54b924105661aec320800b04fa0a1411e809b04f6061c08b898c855f181c0dd830f055e05acb0d834d0aca332c300434d8c0e06ec187834d055f018c2b1806302d61074351882310421e3411682af21b510764af8b82861f05ac34b81bb083a0c3c6308554861f05ac20e91bb0c0e06ec0a985bd234e20b43d9830e8b7b2bc454b942723c51076031841d0ac731846e8441d8c0e06ec0b591a7105a1ecc0a9830f234e208c3c688210d2e2a5c8f182afa34a044c2de86810962323a0ddc1bb27be05ac30081bb02d60aba0ddc60702d6054c0dd8ca522c61704134841d195614c429d92d916b909a616a8268883b469c41687b30a76543455641bb8c0e05ac03181bb083a0b541348dd122c6161c08f8a6484d3157467c8f0d1bce1d5c134801f033a05d4b0388150ac6)))) (q (q (ReplayFast.packedGroup 6 0xbdc2fa84e08007049c2d880391ffe591488880030bfe335c45b816f260e18a4a46416fa222591409380030bfe335c21c81f30d2a04a434a85951819000e192834327ca591425c8127000616c47ff824705aa32448888175002241c417b801f00661a3c58986c70b2a31e42f58c1e824f000cb0c80391ffe091416a8c912c8a4f941a18325222218b4319816f058e12dc36984b907261a4c06c8727040a07cc2b28153024d12de00182d50b621afc34793e52c321bdc210815f222212dc5ee8b8517722f2c2a88ad4896f12c42d882d502d63fe41578d1d07be1a9c41187d70fce132c2858b8a8873510425b416f9ffe18b400185b100720b549f280c102de1afc838868e82df03049f283250da61a1434a869302ea1cac46441278d2607cc34a85950a29000eb0c85b11ffe091416a8c912c8a4f941a19111163605c40b78003086e18cc09884390a3e036494f868f03e61afc0dd81270b2a04a428acc0d182a501425b4003897a4f940b782d50b622c6c01c8fff048a3244b228343064a4444290929f0d1e1b1c35f81f318f2584c3fb81270252070c1c986fb132211740dd8595181a305c60c8003096e110c3b741c382521b1c07b8a95133a03c422e81bb0b2a30346088be10006086c4fd41278356070a01cd3e505aa14cc28885150a2e00e42d88b0e8073196c36496450a66150419286c3024e0d0c29486cd1ffe091c16a9111063619ec17c81c300722daa33dc61f2be207cc09481bb0b2a3864610867b096d196e36496450a660dfc9f2851702e2145436186cd06860c9416a85ab253e3bf46b58e0724220e3c1c982f90fa914ce192834327ca591436184b90d920b54648817520e2007c0198675093112e68fe91f2896f291c0f08a86852b0ed403141199c8a3992067c4b702322d5c14a81bb03be31c406784b90a0f1af483691ac897304645ab82950376141c34a8b2d1212190c3238b4d14c607b40f785ab09722c52283c11916ae2ccc0b5811916ae0a540dd81df023e0b943ca882d1faa2d148d38b5912be1a8a14ac11916ae242414a8b330a76047c7ea8b450a8e12dc4288b59234e208c3c687d7277d12de08c816b16ad0a5614a83c51699104e99e90da85cf16ac1e48693064e02b411f8e1f015e36e453589d517c63c3468490710ce90a5608c8b570b760cbc0b58b59234e458c411882114c628948398b33052a2d1417386db222e19542a6815d0cb62bac6be8aa9064e0b5472e8f3a85cf04642dd832f16ae2d640b591a710462894599916314c60cb40ae85b710890a5608c85bb065e2d5c5ac816b234e2084839916314c60a5419685b714550a5608c8b570db6445c32a854d0aa2196c59e41198a0e2d6429984b7168a104c4d9886d02322bac3df8369022e0b9c55487ab297602b48398673052a2cf208cc86d023215243ac82e7882626cc08b84b7168a14dc1738b4d019e298c43393e8823321b420989b30a0e2d6425b8b4505ce033c59984e90232162459e8543109622ec433888c90972ccc299884a90db444459684b7168a2bac29a82e7169a190c29980cf2491104e299841316663f6c425caeb144a4562209c69112120bf4a5e86af0d86104a25bc4b70a660b9c5a6956d1366045c50e836903ca4fda299c32d0a662aa42db9111109626cc575811710e9212e16a82fd05e114ce2838b59066612de8888aea85cf0b9c1968533136612dc2838b5905e23f6c16a884595d60ccc55442e78a0e2d6429989b3096e2384a5e8fdb28d22bac50e8b5310da1a6c884884510961e343d9947d14c623fca8882e727fa044c86d8aa891c314cc4d984b70a0e52f417882f50d821a2ca34837690db15342838b590d861bcc5a2855125f62cf240fc6510b5608fc6bb806d18c114ce2998aa9103e2d142d5886c903f12dc79c4533896e3ce416784b7168a207c599811b09d214cc95a481f8f7e1ab457547bf8a0e28d225bc50716b20bec17e8aeb13661efc5548333096e0b3c599811b29751efe3df85a905fa26cc40f886d1689207e40f87be90eb287453189fd03c24fda3dfc2fb15d60bf44d98a1d0f7e298c15a81e114091efe328869100161efc5a286f310ea2d7c55482d5129e1d6a436c2d50a0e2d643489433292e2ccc59e811b106b13a42c447bf85fa26cc17d87bf0afa141c2d5865106ee128c1c194f113c638e448a957313de20d23dfc6510a0e1a44484953b0b562ecc6cc8817157238e434686fc8a0f141c554886d15d64c743df486d85f623823dfc6ed10da2d1408b8507155228743df82e50f261e343a987ad12ee28f668d87ae8f7f07843df42678a66046c274826714271e343eb8a12903f1854acd45079a2e26cc43a8b450a6e1bb425b8b3309d2141c59e95670f1a23ec1338aea896f21d45a2881f14c614dc08b956121b62cf43c984b70ea606040c3815f013a56ec596481f8606045cab08b3d0a82207c1978b59084e1d64575481f9212207a43acf3910ea0bec5754875aada26cc43a92db146b06245ac4875966628d45ac92d910e928d6ab68189136528ae5549143143928963eb878d142f14ec9e04a1385c219fca0b4a1183be4afa507c32d0b6d28360b59452940b045c9fb836c9407241c58e45758d1a15d24ffca7b056a28ea4fec977143927de193823f201927c60f781ed006d0c5e345831685170a2c4f88d49042e) (q (ReplayFast.packedGroup 6 0x2dc07f81071d163b5402d808d031602e46d4871301de3ecc03c81330e761f4c0598cb91a0502ce0778fb3016e1c4c7da80010afa039420280b280f311447d88461027e0fd4207840d1a063ee407280b30fa21f348ca880100f20a1c32d884681733a2c0838ed5073a04fc05c83f5081e23f468140b99d16041c76a818b0216042407f8fb5027e312409990d10e2a3c548698d03214610142048fb31f7211dc86640b3887e11443b78492802b10147da4001800202dc00a844b0bb900567d883150002102c7d784191a060fd409f80ef05de36a2000c31507ea04fc0008093013202046d48fb11f72106c2068d0305de3eba000ce8b1f663c542ac8fb7062a0fd409f80011f5e005420d8d030632416c27f90d122ba3b5428e8fb10dba0bbc21f8564802b3a2c00083151d463c52000c3151f66000478a801507ea04fc05c80b308ce118c230848d01b63eec7d78fb11f4610342078fb919e6340c88787170f1218a415d91351b5100067d983151e2a3a2c000846308c23ebc7d8840d081e026406d8cf31481000678a805301f600547d7800103160eba120c4431b5100562ac8fb70336014c7d98315027e02dc1ce840d081e120c7dc8d030102039406c828726ee3b54083833d2136090401b40019f6a3ecc18a83f5027e000400a870f07ba353c68143dda1c23c5200ac7b722ce0f7400a81328013002421445599f6611947da857f0a9a0c5478a8e8b0ab21c9436d8d028e4b0fd43924559832604fc8b387ef22ba156476a84ff0e4d1c9607284650afe485236dc40f09c1196e8e082128923189c45b8fb8875f42d476a4315875e3ebc7da86db1a06196c24890d101f604fc18a862c8cb70ebc7d780fb027e02dcab2839f1f620c4c6988da889231c5409f83ff20b6428c7d984571b510ebe02980fb189249b46a98109075e16a424843af873a368a18ac1071aa503ee089813f098e0c547d98fb501f63a2c32d87251a0603941d784f90fbe1f8c8b3871522ba428caf5914b02fd0ebe1d78faf073a135426983151f661c9468180e51f6a03ec745865b027e02dc624857f1e2a3edc0cd950f0e7a3b548ae90d10e2a428caf58da91ebe024c4d191e103691cf60298095020e274448e472581f61b6e05b88ca8cb702dc20288cb1a050ebe25a9126863304fc82d90d11e2a45743938ed481f70c5418c840d1f5e0ee41fa8fb51f66131c09f80b70e2636a41d7841b1a06416c18990d10fc63ec427c857f1f6e03ec316ced522ba3a2a18cc6af096a3ee41df9632862b0c5405b83190bbb11d42554319863210646818315016e3d347d78fb51f6204fc1898f150acb1c946d44319894a0c5605b83151f5e11dca3543159e2a3ed409f84570772112c6d48fb121a6340c189c3ff05df0e6c23491eb214504fe36d8f15027e438470e413f9f6a04fc745428988864272124c06f019d063e1ef8b26820b1cf40a440db88ce11947dd8a2d1f6d02de78a80c50182030c4ce80f71b523e8c05b8e1d01b604140b9c17d1da9036e0c7871f0182030c062899d1b5203c4681803b02e615947d980db11aa027c1778fb0831f02dc70e80c1018603144ce8da901e2340c32d91952146050c7da40b781e203dc0b980b71f6e0bcc3938ed5031e014c18a81cf0492470c679424985e60c540e780c1018603144ce8da9011603c4681803b01ee3e8c2b28fb3016e3edc232865b21421774388828d051e0a248998fad1f763e7418982490c66092c46a8fb0862b030406180c5133a36a404580f11a0600ec07b8fa30aca3ecc05b8fb708ca196c68f8f5f2142177412b8711051e0a248998fbb1f3a23543198fb082e705cc76a87711b5205f470e805305e605cc76a87711b5205f470e8109016e248c096417385e6030408682d502e50416179868b0d1a030c624824b049e0c6205bc5651f660c5405c80b708ce118c7dd8faf1cee3ed4745862d05e61a2c346865b01b6031406080c3017a31246818f15133a26bc6d48fa319e600ec3f9888b020a092c1278ed506330c647ce43158f56340c68983148f570bcc34680bd0092137c1ce89e8862b1eac6818f1505e6196c06280c1018626746d490a30e1e459c745915d062a3b523d5c0c5018602f47d687711b523c5407889af1f460a343d581911d151eae681803b1f46022c179865b01b61ca486c8d1f039e45123b8c0eb1e291dbe2308fb08db7344c68146d9a2fe4caa33dc1931d15196e2b28fb31f6a1014681862d81e23c52314cd93049e18cc7ce456581f23c52299cc1f0da5145e0b5938e8a2b0ef401b43538b5601b411e8f4307921ee20d9c3532c2904460d9834100360442265ca4f146225ec520883514750f6eab3878b21f61e5c6c583db1b8512e63d9875506da20e40c344b7aa4a2e5a1cac2e327a61e4c2e383258fb6356a163c1690db1070e11583950a1500e669f8039130105be7e69011042a3552093c5eb055a497a07dc51d2b5900e620283ff2071000e1928fff048e0b54001831b0ee1000e16a8343291e00e47ff824505aa3244b2293e506860c948888127000605bc36386950d7e1a4c63c84b903e6197c3fb815301f6070c1c940fb8df603ec22e416fac8a16c40018127058e07cc0a9800505aa1a3c0b793e4858f591416a83431dfa335c2f582f680074f9416a85b100061afc34781270d8231e40b7c3431e4e) (ReplayFast.packedGroup 6 0x3be2ef80f2818f26140f089788177031c02e81f3058a03bc5018a85163a29140f087bb04da30ec7bc8a8503c202ec4b287d9173502ee6e880bb17ae19741dc91911c9502ee54281e10d2e2c248e5870901762e3a077c0c700ba07cc3b180ef115a03ec31380cf1f0a31141808f991d6a13ac06d883114e503ee4498dd101f6208c93b83b901ff047c53940fb9ba2469c35186a71522257c1dc8e4a81df0174063916281b7151c0dd40c782d6017654782c510ba07cc21c826d00ba30ec6e78135018e1b9429d83b9174d031ea518a4c80bb0b140f9885d087230ec13687bb1b9e01745ea892f151e14a442e82c51ee20c044b48b23149a153c4a58bdd0ed21eb4584822328fa2b8405dc1fd065a4d3a02ec1f310ba10e4136805d17aa0b140f9885d087230ec6e7892e816f1bc473a40b3839e0bca054ce111c5a086c65140799b32040c02380a9081e175403c8097255e002c6b682f911e101e62ea85cf00f2271c05980b6817328dc9a540b7839a18e2059c3bb076201e44f885cf008e1a4c66b8a0b066102a603c804722aa02f455180c3020634541dd83b1138e17540e781cd114a1a4ca4b89aa80f3011c349840f00e700ac018887a808734747204015802a566c3578f53008627bc17e964a808700547a9959b09c20eec20f847913de12aa01ecd0d12b2357200ac03d0d561b1436086f5002a0cb426e95ab216e13042eb80730786467c17b4015802a1aac37a959b077e52740db8129007a566c2058f3d081e010c4ec40158d561bd400a86c1007a0efc35786c5293a0bac09484dd098201cc20782c500b501ce6b78422802b0efcacd86ab0dea52740db8129081e0052038d49d1a3900f66cc84d907ce1aac36286c10dea00f202dcd1d0abd0166063819f04de00da01ec6930786173c34794ab1ade27a200ac91512f5000678a8001087e01c400a840b1f66016c0598fb0800304fc0548d03002a0fd40008e1d007a01c42058fb301ca01cc38c87d300b612547d8401580f23ecc02d8fb100e2016473b8fbb08da02a46818fb5080a00547db857f01b5005605480151e2a000405b819b02b206d200ac0791f66016c7d8807100b239dc7dd846d0afa02a4681801501b501e674580b700e203bc6d4847700b63ec402c8e771f7611b403c80bb1f6d01e60548d0301ba000470e80b902e501660548d0300e202dc7dc80591f663a2c0778da900f2000470e81010152340c09f8c25214503be22b923280b33a2c09f80a91a063ee420380011c3a00f407280730e1e459c8ca8489010201c478a80b7062245740c98ed51f6e120c00d815900b102a6054807081b73c5402d8fb10002387409f803d01ca01cc38c87d3092610fc05940719f5e016c7d8839b08d201c406d87330f8a10a206dce8b0002387409f8b00817742b478a407181763ecc21f8faf1e2a02dc0388da901b6340c20c84e10b1e129a06dc05b1f6204fc1898fb480e301c405dc43f00b63ec478a80b388863ddc6d4407988123ed202cc0d31f66340c0728059016e02cc7d6819100f2036c4e096231f3901e609f8078816704fc4d0807999e625ea038c0ef1f65016e02d80bb1b51016e78a80011c3a05cc210807900e23edc28e805b033641c426f405b884201e40388fb7033602dc102847f013200041d2805b1daa1474838817502ee007c086824502b20d14088407980f202a605b92d080f33ed40008faf01663ecc1fb8faf1f6a000470e813f1f6603840be8ed51d1602a47db857f00f102a679384de80f3118c17f921480e3340c06e8fb51f62000470e8d03007a04fc03887a91f6501c605b847500e2112c255407188963ed40008e1d1a0600f409f807900e21c3c8b390851d1501e605b81f51ec233cc109840b01523ebc6d4807900b63b5205dc451016e34c205cc08b0002387409f80b70202064c8a6828700363c52059c39f009210646d5407988ea15f405b8f15032e006c143867b011611d404c8001016e01e406e80df1a063e8c55b89c1073e42242258f6d2b121dda03cc46f00be002405d405b800205f470e400989fe4222000c05b1f6600247d78fb52122340c1ff805b1f66424468180ef1b52014c09f90a30e1e1c548b387e30002131c09681070c5900067da80010afa04fc27c405b80123ebc7da813f016e0fdc02d87d1232a01e47d880b31b52428c07d8d0281671144389405b80123ebc02d80b91f6a0fdc231848900a600042be813f07ba340c07280b3092636a421f90a32aca0f5438a841f0fc6174c0dd84fc81f703ec3b240b99f6a0fdc231839f27063ec403c87d10172340c07dc14b1e2902e6000857d01ca02cc120849280f33ed41fb887280b73ebc7da83f708c600042be80b700b60e7c1d98fb11a6236a4070828880b7134c2638faf1f6a0fdc23180010afa04fc27c87df0fc21edc3e8958b1f62136c2b0847f2b5a4ca421f8da901c2124a004c00900f2340a004c05b000200247d9840b1e72354c05c83c5092102e62058477016e12a2004c0091b5200ec7da80010afa04fc05c843f08863ec484b8d2108ca15847db40b9827e3ed420290a30e321f4c06e80010afa124c23384611f763ec404c86291f46036c78a40099f6a04fc05b871301de114421f8fb31f62118403c8d0301ca101405987d10f9e46543e2800900e501e602980b72a55016e000857d027e))) (q (ReplayFast.packedGroup 6 0x39ac72e854b02120cda217ca3106e228ec259807f0d7200445208a190a6e055c08989f928aa418213ac371147600445208157022628c4ac08a4d013a01fc50c827512f615442c48ad509ca0b540af80cf1e1a21643a18a4486e300445208157022628c4ac08a4d0d22027403f831f0e8629142d58b46863f02b41a88668813b286413a897b002229040ab811311222824213956121b6293c51d878d0f5a0da4196809d1462560405f8a4c813b048c090851913d2392203fc011148214dc0ab811300fe4ccc504407f82ae044c0088a41143214dca2581870136511c0af837100fe27e4193823f1e1a157418f82cd03be546203fc157143209d44bd81210022290429b8113013a515451386b500fe28ea1b8c15702260044520853711b628c212cd5811fb629320abc1571eda10bc16a8371149a05ac0ab887d14761ad40088a410a6e06ec12c81df0a0d0dc621781570022444450c827512f60bf422a8f6d23f20dc2217c157085e3db451d442f885e293450481690e7e25ec88894bd14321bb46da8a4e885f00442178a231412055c520847909e2033c1df81bb0cd226d223cc011144605ac35b907d0d4e19a44118a1100c510be43e815684b319a43ad8a2082af055c526801115b229020abc1571fb611e40ab86f50902293c0088cc3146229044bd811b09d20054355911f148a17fc52585a50a3610bc51389f91176132a0abc0110902293c5188a19023e109c12c8a0912f60bf422a95fd02ae03c40dc44819462004452086ed222228641338d1712f511e623c8a310022290406784e5023e0bf471e44798022033c23c9111036d11e64bd8a31023600443968a4086a358d41a84073803e01ca0abc2fd02ad05962d8816488db0bf42ab44678a72133a0c6c6f7031904260848ce088cb16d458244598a5a54ba003c65f000d110e37b884086471a2419144238c9a3a921f1c6830a550ac617489b684f70fd44bf418d81821202008c99f031a28c40088be8831b004452786ef1476040498e8a088203047c25981690562561c7ba40119476040450c8011141205a41998f750226047c79d8a308023108c52683e710461e343eb80110a9a580450b8a30802328ec29882d5084629341f3816b2376208c3f38517068e0cb432a818d092e0c740088a30831b06344bd82d505ee1904298810111221b2c00583e31b8e02ec13d85ab0c6e32345184423aada25ec0808a1904eb045c12c4101820211644bd81af04ea108c51892db0b36293c51d85310885118e17c903488b344440c6442388461a740c6853b12f606bc2cd8a3b020209d408f84590886293a22cd4dd1d3e21dc50441018c821aec2318459148a19a43a1875902ba2934518816b281e25ec17c810088b3118c0b98a2108b2164c51d445988c6190437b8693260e116450444638a8a151c29f8a310cd228ec510826f2c8a282222cc173144209bc1e28a308887203c41183e70847444452642758d661ad452788a9147509660c6844304b228c413a8a0905aa566c2a284b51ff2137c211892c84eb109cab0827484b3110c12c8a09084e127c13aca4f25b228ea12cc443144a1eb41b4832d0a7609641728793133e3a7c3a982750302061c16a845884b314ec221836d06d20cb44cf8e9f04ea0b5412c944b1022061c22cc15f28aa4cdc4fc42598566077c12c84588887290429b813b06ca06dc2218a0905aa118c17287930f1a1d4c3d69447030e0da40af832d266e27e4a2a8c0b2bd230b2231c2d50a6e118c1b687ad0e9e1e34a23818705c2057c33c94551e1a27e2231c1df056609dc22cc75713f1110e0c684270e7e24fc5278937147509de29b825704b251620c6ca4d022e1164518816b0886286413b8a410a6e13d43538587259e513c0c6882d0c82096450481df13f20c9c25c4277949a09dc41191a70d46257c5274277943229343a7878d05ca0b8486d81df059a19cc50481bb0d46399c21f882d065a1ecc1b6828d04ee05fc0af933708c30f1405d4443949a045c22c8a3102d6118452783e723c6208c504874f27ca057c2318a4108863cea231c117288d11865268459146205ac97e854d1dd64b6c520445991322932221c1130276293409492db2bfe293c092810702d64f948f18a08888316a434986512a760aec16a88be8847159c3af8f12883f1b0c41844199e621b0c355440785aa052c3ad43e782d6469a008cbbd00223cea1eeccc308b22e4a1edc16912aa0c2a066cae70b6d02de32e80b701990ebe1ac82d528de167ca3043a58d26215a1c0cf2728550d460a5881e868b25f44bd433d848e0e02198c3b511890c660f282b51296360218acbdd06662c8a189c3011b050c461948064838f10fc0e342ff8de24d6200ac61b00290bbe2a38de285c7549491e42cb823e236a15dc0550bad0a2629e82878c8e1c02137c16907b509b6573941c848b501452481e11511031e39780c684830ecc58c42138a760b2a0fcc25d05c507d62ca8b6e8217147c83840cd8de21a4c32e8351021603320dac69d005e018a0cbc16b0d45064e1dd806282e71a4c242414b8b5602bc0f681ef05ba10ec01b413f8776033a022c2f9008904d6259899282671a54aff84b507720ecc33a84408223057c19693388217192474c88ef11a504062a38ccd124e435207dc02d012e007404c81f90c9a18f2079c54726e5) (q (ReplayFast.packedGroup 6 0x297c57281ab05fd05968ee828482a300d432685b9047a03ea0a7c89d039e00da09cc053024b012c09241078d9a07dc6ac40c7820e031a09bcd9b019d041e0298f6d120200ac16a80c70d160f2c1e38f3b0c9a1ac484b86370caa01541e08e391cee06ec38e8419159a38344198bcb17722f741638ae081f718e40a8863c818f00ac16b82d9001619340638d59027200da063c02b0d16031cb1a80fa818f00ac16b82d9074607da034c3612c2900ae7fc85ab0b72193400584b50d2a059401583c103ee35642fc402b976601a434a923b0d7e568c205802b003e00c425c84c10e56137402588b9018e041c5a589731b41041e36486830d961afc363819f0ac610746a5885f02ee15542d040c7976601a434a923b0d0600c4260872b009622e426e82d9018e40a4245916c818f1a0c36381c905ed01a6260804b117213740cf80691e763db479884d70d3e1b0c3688359075e1b9a034c4c100962eccad1840d018e01a426e923b1b92130439588b90c9600ac00f80310972067c16c810702aa527405d800b0c220bdc4d0851e820f00ac00f84c100661cac45e81072b360c02083c4c10e5606dc48a81090952347470540c7881e568a034c069009622e426084dd033e007c01580312b461cac25c840b081e103424c813719da267c47d851d018e0d2c5508107029e173c349947e829f00c491d95b50ca602846a14107869600c41068b0b06ea11e2063c04b1172130426e872b093204dc4cf95a3081a103c16c801f0062523c17b820d24de030c6c4829f122a04240838dc90952029487280c71e21041e019801f005600c43498d990b9e2bda034c04b1172130426e819f0d2a3cec7b684d706fe1a7a025c4c105b2007c0158031029e13f4ad1872b0972103c206810700d2566c18986f702520ee41df84d500963724221815306960bdc13584392be23e6467e89e4862713f4ad1840d020e566c260872b029e0b6401883131a1d041e27e801f0062053c08383390251041e27e95a3081a103c015801f006212e4260872b09ba053c08381290d2a0ee41df84d503760c5ca3f911109820b641f1848105ee57946c495f109f22792240c1a1069e0dbc3159244862f00c4260872b036e0c5ca88890502110c5e34a81b728fe130439582d905ee0bc418b830124de1aac64d81090902280c1a2876315bd13f60a784c10066007c0158bb30fe2570c34a85490cea0ada27ccf57139e39f20a7c033005600c48ef8501176600c400f81f72b461034a4e802b0062007c3de814f09f205346cc95f11e21053e018802b0066477c00f81df09fa053c17e82f9029a568c28087bd081a366428c851b00fd147e3298285102602844d2451b83be241228cc1df003e00c4106926f01860a7c05288cf017514065d988c889fb077c27cc2d9161600cc00f80310056477cad187670906564ca8983ed0be5136e349880317f50c8eb1a832289a712fc26f44ab8c220bda191c3230955132e1e183b113d21a4c1f686170b52119445f44ab87860ec44f483bb0d2616ac50588431356074c17b432387860ec44f483bb0d2612ac505868f108626ac32481cd0b1a26f419184e08957173c2e58d9880f31a4c1f68617077601cc1d883c308ca01e486489c7292202f425541e38b4a18140f140b996222a6405c866515c912e61f495a30c0e137a1cbd1d3072d12de37b87748953278430289dc839f073c0e68e8f21dd129e4b7955087a70f341e9804f1235125e0f286051a5512563028dca892712f483840a5814a029c0059252880b1014067449187fe033a1cac53903ca190c1ca448f9b92465a246c9a10e0d122686d8ad0890b0a8c4a644819e12337410f8f2c88f3225408444479c2a34ca15cc6bd24fe1e54a104293a34a2b420e2c5ab01a2229470384b682fb0ad403782290ed6441a04aceb70126376c04b8feb012a3c0c01590350e621ccc8c2817d1cbe0714175904716420a4c8988f9921823d5a0e2c0951e061cc439c91390e66461404b8feb005a3f4c90d82b91032092c0e2417d812a3c0c049817d1bb5108e2118036888b263c172442f8ce6065a192c53b023e07941728657064a1e4a173c97305cd0dc60f28108866f0ca43c143358c8614d45e1431f8b56154c6d142fb900a09d60f28e0284b313cc2768b9282af347c084414b941e0da2084c09d00fe055c17d81090d5a04a2084c07f1fb6027602889f90022290429b815702262934ac08a3102d6161c8b182751441014603f81570226014486d80031411014603f81570226004452080511462096409440518f2a20b4028809d0f2a1e4c03f8011148214dc0dd8a4d0dea042433486bd0d661adc52783351411042603f86f502ae044c0088a410a6e1d4c0c087ff065219441df960b019e28ec24781691f2a16145049479149d01460ab81130022290429b87930ea606040af81870f2a20b43ff878b21f601fc194809d144e01440848445088e16142a68923147605a42a885011412521c5274109944e077c87b8011148214dc448893319b228ec0a58a0880a3055c02881df0022290429b866903ee33648778a08813b1a5403f83290a9224a45278ff107ce293203fc07f02120274510874304eb0f14522409d813a01fc0ab8327047e0c7ca1d4109813a01fc3208157022600445208a312b022934348837104ea293c376842f064e) (ReplayFast.packedGroup 6 0xc4e35188230f1a469455d830b823e3f5417282bd22e909a6089841884c7046c509425380160bfa127c24f04a6095c62b424f986e093c61c426184c208541108fd284c33a9c80a425f997203c479b423187ee033a117c165109107c66888d490bc6357a05fce732c2d02d62e9861e812313b4067408f9bce08fc196836b105d022e3598262811336244cd402b811202fc0158823062e065c34c895d01221eb41188367065a07c4117816b0d4e19cc045808f016a077c0f08889110e139c43f4231862e060c048422f812202fc0158823062e065c33783e702d6022c11789570b7e225a117c091017e00ac41181970d3225740b586a7264209ac4a184e709e224944b2832e812302fc0158823032e1a644ae816b0d4e0f9c04888b12642228427384f1113e259444d4091811202fc0158823032e1a644ae80c7264202fc015882302d61a9c4a484e71255022605f802b10460d32015c091011202fc185822f12e60f9c16a802b126108be18580910f323b1406388c0812308bc04882310672227a118c0bf03be097c0c9816b011208c406740918122097e11788ab03ce2542048c779017e22240ef8090845f02243c680bf023310bc16f4091862e022c04788ab2a060422044c7991d8a233408c8091017e02240dd90a9286504660488317017e02241b2869d08c102460638088811b0d443ad4089904241cc3cc8089045e0464185890b1d8a2304056808d05ce2492046c0bf061605ac4109073023220b43d9891f0fce1e3405f808d0122097c0ef82df112619fc35d850a84bf0c5c13483128233098408c81df06161de418b808b011e227c12f82b510fd09863bc831701162544185889f25d221fa08cc74f011a022c08c8779062e022c04782612a0a21fa130c0bf00c61f9c04680911b160984521893a84c325b4048808d0fce362c05f80632b4a24ea117c22f061610fc3cc8779017e0224492806303be098444f8ec5080e2302130c08b011e0982117c7c90692190c21f8825017e05ac1e08931075e458c661822f12e6227a1e0c0bf02d619821d7c93125b224cc48f437583be06ea1a6c3e712d90b0603982c0862f0c5c05f869d12a20d340f2809c869b23d4046808f23e2000c4664317869a0c5c05f83e7032e257c4b6434d82120c5c05f894909761b84067807912b90c5e18b88f48693024404586431e9d0c2e3a7830a86271f9c3cc808d01220d24762831286931e6476288c0862f000c46688230f323b12189cd8b11850bfe11f82e703890466732889e817f0bfc47a8119017e22aa08cc11903c2042208cc11903070ad4084411992ce022c047825f0ef61dfc87b875305ca3a6c08b8375297a21a205fc0c70306259c08c86ed017e0bfc0478313036e04a418b891f10b6045c39f8dfb047e230218bc3e3126a23a413388608627259c68b8118830702fc0c183130a6214ec48f43138112259c08c81830a521d2c2a686ed017e1a4418983171bc62f3a18bc53111850c4e4b3808d01223b14189879d02261fac64784b10a1a045cab688608307259c08c86ed017e1a44044808d0122022c78583170a8a39ac3a5854d06921fb428488c31d8a1e743a9818286931d546d2431792ce04640468091062e1d3487d87970692362c284854d1d8a4e5c1ac88c08693046405f8ec5263a230a18bc92b061702340458e64823302fc046809101160d341a48949017e0bfc0468091011604644748317078104661d7808d0122022c04781190a620fbc212830b07b61e742588753030a044c647892a884b259c37986910112002c032894f0a8a2304203881e87df04641f1c08d0122022c18b43af817e3aac17f808d011e0f8c4748939075e0c9c461830b0f3643dc9b38882875f02fc32689670de61a4403280f30a8a243c1d7891e87c7259c37980bf1d561a44046809101160f8c1f7800b00ca151418b892487df14c4046808b132a1d540c143e387de1fb43aa800b011a022c73283e287df02340488d8b00160f8e32689670de61a4403280f30a8a242a1e0c2ff018e23921a4c0bf011a02440458349069b250421284b3018e24c21a4c08d01223a6c3a690fb1dca046649d80bf869a25b408c896725b20d245688359017d0d2606389670dda046417f83c1116623041338348878314dc78589670dda1a441938e6b28c214449e141198232509c18941198782023404583e325b204645c943e3869a0234045811912610f0674d874d0f2e3b121a6c2ff069a23d208cc1191d890ebe048808b0c86500c3e58c3c869b0d34359808d011e14dc74d874d0eaa1e5c18583af122e2654466835112a10ebe046808f069a3a6c3a68797061602b4466434d8c9a259c34882ff011a022c1d788ed0de614fc73588b31d8a1e743a98e6511ca3db41a6811311be14f40c243af8c9a1acc4b383af064e02b41a883c11226250c321853d0122022c40d87cb08910f0629f9372875f0ebc4cf8ad0875f0ccc4b38949127e55b443443758de62522025c04b1171096612c80ce86c3046c5c94349a97a2152117c08d011e242c11788c08673078443f43179b161f9473243139e423b1217fd11112cd0b1e2f589b0853f1a7405d426b82d6458a107c2f907dd073e2f1820e8193025c04c80c90196463201cc039019d05460a881f6839315bc13e419f80161bc495583490ae615e42bb8f4119fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4400188fb0daa003c1fa813f0d6a06ec15b818d03e50ade0dd81df0f1a1ac4139880f054746943a342738376077c12fc78d234a2b5a0d9c8370885041e4fa829281574b1494e82731ab1025604a804b29aa2f0204ac26b05f237a2007c00f1c41012e1098b9a801f003c011c1bb06be0f42007c04b2c321a7400780230652575c19786f10ca602ac1c28c751c5e35cc04a825f0e1a375c52f40ab8046194c02583290c5e02ac856847b01f22a62055c0230652194c317804b2c32575c1978581295a36fa044d41307a5012e04480230cc6012c0dd80ab253a297a055c02306521bc4055404b8cc6008c326808900961bc4194809514be02ae1a78392812b0ca4016801d020e276a044c6f10365012e37880230652012c15180aa809711ec011818d00460ca438192c50729008eb0c95d702d64bf44b180950096008c1ca86d1069a02247ab82b713590d361a78b1105f20d321cad2fd069e1bc42c080890725008e588816b2c32575c1ad83951c26008c197825f05f20ecc0428d8c872b0cbcaeb9619162205ac1f9825f05f2554419795d7162258641f9840284bf097c200404b86b6388415189631ae6025458896192bae0cbc025803507e60e52025ce2112c635cc04a8b112c32575c19780030096008c1f98e2105462c441cad1fd2c7e100a025c09511f61bc46d0804b0cb102564b1816b2bae0cbc1ca84f101290636194834f159e063406c802d003a041c9628273254d0ebe8d28a56874f330c9d341f18bb607c2133cd2719bd006e1938af516ea006c0dc8357063909862fb822483ff079c13341fb9dfa2ecc03183c9143500f6130803c83d70d6495c41738a8e05ca0cbc119104605ac40791bb0d6a2eea08cc16b032e1a648d381ff018e0e9c96d8119151a458c0fd8bd2823307fc1d392db018e05ac8d38a91023207fc1d392db02d6469c8b18bd6823307fc1d392db02d6469c1e2888903d6077c5dd81ff074e4b6c063816b234e14c408c86a1071904660ff83a725b6065c336816b234e0464143c28717050e9e0b591a7074e2f341d781ff02d61a9c2788965019d0ebe1d381ff018e05ac35381970d32469c5468bc904d613c45e983bf16a90e9e0ff80c702d61a9c0cb8699074e0ebc1078b9907c62d0c53f832304d62efa1f1d619074d0ebe1d381ff018e05ac35384f1019e0c8c1dc835a874f05ac0ff83a71112077c19183c5018e24045a585ad0d62425ca19838d0c8239521d3c1ff018e0a7a0ffc3a707c605ac35381ff075e22d20ffc3e302d61a9c0ff83a71696330c8d388b507ea0fb409f84e10a9a0fbc27383e717810fbe6618b9b07cf065c338869d013a586c0f2864102321fa4a67871c87c707fc0cb895f032e1a640b58c990d4d0e9e1d381ff832e1a640b591a717b605ac35391a703fe2ea427580ce87bf07bc1edc3c900c507fe1f684d300f207fc1ed800b1ab20fb4ab895a307be00dc104811c87bf0ef40dd43db80f2194c0dd41ff80f2258432681fe87830fb4b1841ff87be077c0b591a70782267c5dd83db0a5a0fb40cb86710d3a0274b0d84e109be04640ff854d0ace1fa41de85050f7a10840e6943921623ca21efc3af02d6469c5eb43af87da01e400583af0d2619440c98073076235bc4f843db82d6469c5d443c182d61a9c8d38ddc80f305ac35381970d32469c34e83c100f20f040b591a707b6267c5dd852d17510f6e1e081970d3205ac8d38bdb07820ebc0b586a7234e1a741ed864101922ea427580cf099602ea1edc1970cda1c0487b83c102d6065c33991a70d3a2a44a32809c8783065c4af83af02d61a9c34e88b5064602ea1d3c95f032d01e65ad8cb1152601e41358ddf074d0ebe1e082f9075e05ac35381970d32469c34e820f16b632c41f6872b09c2568c25e84bf2a8633dc5d78209219201ec6a9815887830ebc0b583df0d4d0ebe022816b234e258c55986a684170b541aa820b05ed0e9e5e2826b15050e56451826b1289046687b882502310e36283866d0cf2463a1b9c4f117250dae888836b0d160dca1b5c6510d0e435c378871d1cde37ac2279326805700ac3944019805600621b3c5d31f010d9608d9276824b57fc092435183ca190c1ca867d0cfe171c9928466838714c43cb90fb02d2070c6e1434da5e60e32133c645125d03be4ad86d101dd05f68888b0d17761bb451d826714f607841a689d3027e530c0be4267869a274c09f8a3b00de099c0638b8b09da041608d826302090d3668b8bba84cf0abc29d826717150c2e4ff8b0c84cf4b6c5dd413f977604fc5dc80cf04ce535c5db94a9176a28ec49e931d15960fc44c5820284cf099ca548bb484cf44445d8830b17162c34376826686173d4c2ff8a3b03ca2c342dd83b9018e2db416281f313fe30ec19a4267a15e099c17e89d2827f0c2c09f434997620c4e7ea8b8a86174bf40b5854d12c62ec4775820f13a504fe185813f1596033c1a690bb06260d2403181df06a10c4e85d820300c6077c1df816b06250d36565834d0646080a1a8d1a50f2a20b40cb434d96da2ec429a8cd903be018c1a4cbb52c3601fa09fc30b027e2b2c18b82cf02d6031c5c58fd5023e0e9a185c97306160c5e0b5833886170c5c067816b0326077c18583b917150c5e18b80cf06460a7a19cca7b22c62ed218bc0cf06464c740b58bb517622db440580c71715) (q (ReplayFast.packedGroup 6 0x1740dd86c7001a1b2c14286930d2201d421c8bfe80eb0104110805d03761a444fd405f80ba017c5f98d4b089601d202fc04100a6102c2ff80e900be017403acbe7001a2fac5ef82570d8e1b2c14286930d2a48ec3488d5303761e9c5f0405f80a6102c5f8839b08d201745f3800d17d610fc22b8bdf203a1c6c3da842880a70a64020c685008211dc8b5404180be014c020805d082e01d204bc21b2b0901d61fa800d18da311410d80e3007e01d43879167065e025c07c8c32812f27141be8c2909f24574615405f8d221a4c5fc861f0782014e02e86930d22189c5fc8c45190e014c13d404180ba010402f84171889017e020805f082e2fe202fc04107ea070404c85d9001a00fc02f8c6518fe31dc10d80e3051a01d438791572c8631342f58c8104020b2c62c8c7d012e0a944cd8c2e80bf00fc04c81c10082017c1fa85d9001a1a0c20b8c6d18f617eca05821b01c60a3461982ad00ea00ac07c870f19121edc10295d3190500ae0ca802a80bf105c6434041838201743498691019e08dc1c8805d001a1a4c34a827b17d62fbc5f8828d00be0f342258457087e2fcc5ef84690082037c12b90cf032a2f948568bf684f7033c00686930d961a4434a86c707fe31941e68457043610fc1428c0504ae28cc09d827a846f2f9c61f83ff188507060e086930d22594a0e0cc8700a71b2436586bf0d8e070402982370a65026604c805d2caa322463d819517f2311401f800d18da086c14680e3190e00ac8498c7e865f080462e402b87fe11bc01542cb832a11cc01542a78436149480e40dd801a038c06e8c0081331a0c36380990d261a4415384170c390a9e02e800d17f231b462280e3043600fc61990ad1336163c1fa8b7900ea10fc22b8711181244cc80e4219801a086410b8bea8547204c0f942a197ea1a4c6e48695046e33845f042998d261a4445b41c18d261a54205926c80bb015400686930d961a5436381f306be32a41ea845702c90036006805d0d0e4754179400d801a1a140e085ed09bd09961c2837b05e1070602e8265070a30cc348800d0d261a140e04265801a1a4c348868518ea070639588b680bb1a1c02e82a1137501768df800d0d261a441e09649116e30ca006c6930d22187c34986912be2003463a83851865003615186930d7e1a44af88971001a1234619400d8d221a4c8f3800d00ba1a0c34386c72b7a0ddc70f91cf05ed0036006962f0d2a00142878823144a2e82006c6930d2257c43418695000a1b1ca92800d054e18cc645926f18aa178c63f83d7081618cc64585e318fe0a6464283f50df630240708265188a07042078bf884cb1a4c13241c1838208449408736854f1a5400286830d8e1a142b18d6b240218da151c6830d8e026604b80990c79097e11c952524a9094e199924884670324129408f85aa023a0fdc1e5140907ae2d583df0232208483988230f1a58d4349800b176607ac0ef81ed069d07ae2d583df2c6a018c14a8353084501fe29d82ca80f34c4c86d4005800a01fc5cd800500f207ac0fd82139faa2b420fdc1191402208a03fc00500f20464411878d03d601fc0d8cb932ace2b4203fc11910461e3400781b126ce01fa0d8c1b1000a2b040f5c00f0d3a25cc05d41b1ab020464411878d0d3a003c00280bb12e601449b389ea82cf0464411878d234a2e3a002c005036a077c08c88230f1a0b948d289eb0232208c3c68005036a077c2d582df059a192441e835905ed00160d8800502ce197474c822b0b521a4c03c8cc30232208c3cc87d703d63c5c19b81fb05ae3f5c17b84b1065a325c55284c883f73c5c08c88230f1a07ec87a81df28ce0bda0f5c65d03d64db4362838128c106c6002865d0b8a1fd408c81b103f5059e32e8d18800b01e4002832f069a05ac0b3821300f209ac08c88230f3205ac6618b93046619742d88a7316c625cc068888f054e2b020b3c005065e01e434e834d19864662002c005037607cc08c88230f1a01e400281bb03be25cc0b382a304e5059e661816704bd001608c88230fce0fd436a888f027e01e432e80050842330c1f684e10e561534258850486ff025c04c90de86e70b6c473429383be0a4a19bc11910461e34539833715810dae539826b17350d3e16f82cd1085097e08c825f10450d362758372866f53fc08442b78232208c3c6816b00c6077c15b420f94de458c5c44079801e083c34e8079263a0cac58380ba80f34c7496c885302d6083c0dd81df056e1e544168078856f0ebc1c6420f9cb625cc0dd81190363208c3c681a983be02e68d289eb05c902de173808c81272074570402f83e611e2007c963005e1bc41a7843d0126003c01783a511f6031c2a540938de223ec0078da1005e0cdc21f869d0646024c09488b92c6a5864312833081270464414876d1c420d3c0b5800f0de200bc194824b02760be4891948f0b020bd41c7836b012607f416381030566077c11184d0805f3884332800f016e1a7405c802f24be0d3ca5582f6831b480c9a340b991f6003c03180b91cda44ac4d540b9801e1a4c1bf4095836206a42a3849b1cd208147a44043895e160a007c00f031a258c32580030de223ec6d0834f162205ac1d683b92c2a083c09488b90086025419480ab0172297c05081650a29010e007818d0772083c09496190d3a187c0b58042831b046471086651046) (ReplayFast.packedGroup 6 0x1a7417c807b00fa103c00884e1017a02ec0c996350c9247646a0928b08fe04c413640bd8c9a1e842db823f019a265c6e9401189c2153405e811910461e3400880e5234a0dc407140e5801a330c0028119104241cc41187e715a2137c8799571292e139c2588019032e2b14320830c81c7001416780e2802302f4008854d000a03941678ad715c6064c28b8103065a55ca072c54d017a004400280e38232208483988230f1a0b7c0ef81930ff1004608c8823100a05ac13a801080b30034018947f0d3e016485b40df80161e845738b48817b103c480408d85aa023200ec01d017a455204fd63501f607341db409d89d61c2c52a40958a860062037c0cf031a12949018b4e80d7131c08d83a680bf13cc067401980be2ee400c956d0129006600c89d280bf046402f809d1045017e07183c500be025400c81bb03de07b449e83b713a5017e1e281bb03be046441188250f1a0b7c33c8a7b05122db2028c327029d006600c80cf00a2017c1dc81bb03be501c08c405f80a222645c5405180be2c345dc8019019e0254028959b0c362ed2028c051012a017c008830b03f501465dc80950032033c4b78bb5012a1bcc028800d0b76045c00c813f012a017c58682030a8e378c2138aca80a3045c04a86f3003204fc359805f161a109c565809b2b3601445e785ff178500660378bb9022e02542be82bd09ee006403593b111a2475c352955d2ab6077c411882b05a20b4c0e3874f0f1a1d046968145067606440b1817e80d7017c586401989ee02542be82bd022e183408c8773104620ac402874f0f1a252c93b8741022a58440ef81e9038e051c0a4814500d6037c00c85a70d76061c0c0809f03161d1438d40df8e3e1d24413817f031605b204eca25171501be04a806f0276049404a8f3b00df042409d8129022e025437983f500de02742768b8a813b32b49988085010e52b44a9890d003e0304b034095812a2ec41578acb013a2ee47ea8b8b01be077c44480e3818e0c5a06fd1a501bb1e544168118813b2b2c167805f161a10cc0be950d0666094c21387ad0f1e1904089811f0f32077c1878b8b29ea08ac12a887d14f6080c1e58df2812b02745dd86b3012a2ee415780dd14f6037c5da81ff03ce19144a385ff274e09a45c540df81ba29ec02f8b0d013a2eec08481e1220e022c3d68b6d0f1a0f14172811f1715037602f8b0d018e2e2c51287ad0295027604a86d502fa2ee204ac095000a031c04a86d5027e001408c882b0ffe05ac5d8833909e22cd41e28b6c812b05ac04a8339001a017c34e86f9012a02740cb86411cd6080c5d885490625027600685291bc61ac204cc7a105aa02da04ac86f0691017e02f8bb1013244445dc800f17761acc08c882502d602540dd81df29d6000c557828914a5025604c911117720464411878d001e2eec04e8003012a0464411878d141a037204ec00d0a8e193c53d809d0f0a53fc56540dd94722b2204dc00d05dd0266063805f22222ee45d8931517160114a0789d2812b29e4529914313e5017e2be91111772003c5dd81191046000c04c809515960abc53d929b141a017c1e28bb4812f58d404b4099818e025204bcbb307961bfa04ad11106262ee203ac2630ff501b637b81b280bf0fe453d40418b7200c412382db06e601b49da403f8b7200c401087f507b20caa013c00d068e153441f832d0d2e1a8c411878d0ca61b4c2a38b9307ba047c17080cf09120b3418e8b49197628a2006c027001a1a14b284027801a1a4c34a8685009249b426f400d8d22027403a805f007e0104013809505421b1c00686cb0d2607cc4098021050237243488695173a088410a8c5118aa189c04b813b091e303c0a18c52812f0fd462a85d90d2a05846a58c4d189e481409687c1012e303a04ac0750d8e00343658693007e009c0f9881300420a046e4805f0bb20104348869518d22fac6238b9d043231b431383f51862352c6358c67012a481409687c11822025e38c9508812b003434986950276050c2478c1080eb01d40e68055195101d6348803f013a009e03a802717ce085461a40278436009a03ac00d17d630e41088c4680bf00fc00686930d22187caf88bf918da315410a809c807f003434986cb0d221b1c01f861f2be249bc5fc8c6d00be01d4622827d043627e203ac00d0d261b2c36381cb0545017e349824b03e600346368c45049a317202ec10900a71d8c216403fac6200fc02985ed17f2042410d805d188900fe02985d9008200346368c6917d617b42f58c6518de00fc6008c5f05d6318c613829b032240f402f403f801a31a4072805d187200fc1fd86c90d261b2c35f86910d2a1b1c04d8285017610e40028153048a10fc4ed807504ba093c8dd82a5198602541cb4075813e1b6438f405380ba00340298beb0d2230e410f809c80bf352c633405380be0884029405f821208745f3805d80aa3892029c6910139010602e80410bfe014c20580e880bb01d404c805f00ba0104029840b07ea003421f845701ba025c6328c39043e0cfa04bc0dd0442025c61f8bff00760afa04bc03f012e1c3c38887b5226640746028469073610a204cc05f00a60fd402e800d013210fc22584571882319c1538c0681330104029840b0bfe03a403ac6930d2a48ec02f805d001a1b2c34886c7050a354c0dd80751802304408f8b6480eb))) (q (ReplayFast.packedGroup 6 0x1a7404b8013000e151c99086492c6a132c5d981ab022a054c14a8803038200dc7238243026239dc0ec8efd19ee15d422580e529de1662098c2430a8e4c843248cf70aea13840d0818b06c504562e98013800e151c5d986492c6a16c46cc82bb076a0cc426d81c119ae082402b8465195e112c26c8cf71e9216640098300812f1924b1a84cb019e046441187e7176605ac2d885d9012e366415d83a319860d3403783b50662136c0e0811519ae47640df8209096200642108eb71fd63f4c28582912cd501be037813105d2063204bc0970ba6018a04bc0970bce58d447b41ab8bd608242e14097ac6a200c04b85d30b62049400c80050c9258d426580cf02d6054c40382f7013a0cb45d4927b1725025e1d98096834f00c412d41a59afa2afa0cdc54d032f281c00c41538b5658d40da829507b60cf40a941598fba444c2db40e78c9a09f41718282815b0ef4056843701ce1ee4673414d8232208c0b582fb021104ce667801881cf08f431f40df8266164c03b40a58a42006203bc16b041e065a028c0510d3a06ec05d835f018e504a028c00d0d3a02ec063805102aa01962f481ba80a31a74006816b0176031c382801100a2016630f8f5680a30f943bb401b800a006408c88251266065c65a852d2c9e287a006c69d001a06bc00d85910b1602ec021c00b00c9006e00681a7035a267c27090b7035e006c187804301561934569847d212e0364228825e808700340d7829e803700344cf81a7145256acb0084e1035a06bc08c882d0f66208c3eb869d0176006400580ab266e2b9c19683e906d2033c52a8b02801b0144123824f02d6006c00693fd0742082c22a820916ea06e4126805913dd003600d8051048e02940d28077001a0bcc67b95ab0e56153402180ce801b0dec0d28051048e093c0b5813b05da037c2318e9d1fea17942f685eb024a1384810800d206e423c774828f08e240b4073937681bf0824176834d049a033c06584b900f605641de81b280ef037c0b5948f22460bd4aa2957100ee120c12640df86960e1a052c01b00a2091c127816b15ea53bc17882f52a860b5c39580cf069a01deab8805980ee40d200dc051048e093c34e814d05f2006c05d8b7515ea0c3c3c08cc3023220ac3ff88230f1a0164828854d033626bc4ce824d265e160c149405980b21a342fe95aa80b31e0457a94ef00b2007c13f80211986065c3208019061e05ac17b80a50372066c27083ed0bea01dc067834d20ce397c781816903a9029607580f702ea0a1202cc3e513d2016417b8209006d006e17c829f05aa0be402883e5048e093c005801b01ee27bc1f6808880a3076c0528b7500a2037c07580f70fb9014602880a515ea083412780a515ea53bc0288b7504a6076c0058caf09ba066c4d7899d24ea4cba028c0a515ea076c1278021006200d416b81ab03a2072c09282f700a253ba0d5c2d7014a2bd45ba825303b6002c0dd8653095606644d088f8814b076c17c81ab03ee008416b82f304ca49bc91c80a5119d07de17c81db03ee0f8417c800b0376194c051860907120a120fbc2f903ee096e16c951283ef06941d08253049e00dc25f81f703760b0c8d8425383b6002c05541db848e330c127811910461d3c129854d20a2006435a825b167e460c2a88b93023e076a12dc11910461f5c135825b0aa229dc08f872284b7046441187d70f1a0972129c247023220ac3ff88230fae1e3412d825304bb285c5c9425384d6330c1298a7284b7330c08c882d0f6620ac3ff88230f1a2cfc12a8253145e441ca7f8b0300062afa12acb9313ea4b32129c4e70b05010e661816b069a010c1ee4247849e031cb0084b5033646c495882470c1e17bc0dd424f801e001406384b525b62bf43c081bb0a92342c2f7424d800a0d34067872b07da17c2123c5411a15061e0c3945528b1091603681f6830f1aec12d81870ea21d4c87b87b105ca09dc1b64237864e50a44ba421f8ca6151c071421d933e006210ccf530ad2464473b84e0840b32cc65342038d9a31ca100c32700c907ee96c8018801b003416041c9801a07220f4c00d083d079e006831083b300344e141c7801a205a0e0c00d0ce9019600680648367003466a4195801a48b20c9c00d219506460069284831700341b74181801a38ba0bfc00d11b905f6006884282eb0034563416d801a2a9a0b1c00d24c5054e0068a9a829f00349fc414b801a57920a3c00d20350516006947e827f00349114131801a0e2a092c00d292d04560068a0a81f7003493940f5801a39aa074c00d1b8d0396006939e81c7003486a40db801a448203ec00d03b101ce00690d680db00348614049801a1b4a023c00d0d1d007688d8bca80230464411878d0022038c00e804900da077c023922f2526469406180c1096e01cc4cc84f515a101ce7ff80c723b101b602480e30772054a024c0490326039400880e3003a003c0ef8047245e43a494980c1018a01b41a18fff26ae073437b807d09ba26a42bd406d8232208c3c684448093039400880e3003a49a4024804703ee43a49498f8f039a030c06280f500da3ffc1ae4049801a039400880e301b626649f2840f0092592c03990b3018226a40ba40e580220464411878d234a436c0ef819301c9036e27784f51726036c37b8e9281cb04240f2931281c71a74008830080fb003434485c08023) (q (ReplayFast.packedGroup 6 0x6d477e8009192a0e7c4b580c50cce04a4b25855f021106ee0de821f2be2034400281b5015606ea0dec005015a042406881b5092d06ee2d28a61002106d60de9111019906ce6de8ff304ae3e020d8d02f0a063b9a0d7c1a3021106b623a896a8357218c24888ea814b060404a82a90316029401895c88353053c0524019829e041c00c40cf87f6033a0d2c3fd019d068e30580ce83431024067419189ca033a0c6c4ff0a9505de27f817682f713fc0bd40198a4600620c5c5270031060621b801882f310ec00c41718a2600620b5c1710031059e261801882ab131400c41538a8200620a8c53f0031053e25e8018829b192411940b7ac6a02da0a3cfdb08d90516155814a827f58d417341358b520032013c54d004d04c65218018824b04942988018824b04c46b38124826314ec01141258a6e018a08ccf2f114d045609481b726263822089cdbf019d041e2b9801881ff17b468f40e58ca60602002c00517a90076002801c8127001404940df800a279206ec005062903660028b7281a700140fa40d1800a2f62066c005184502e60028b7e815b001470640ab800a373a051c00510b9027e0028570813b00142ca4097800a22ba044c005217d01ee002896880f3001454f4077800a2c8a032c0051701018e0028bca80c300145ee4059800a2b82028c0051585011600288d6804700145d3401382364cca008c005151d003616a8046800f151c0c84005800a031c0094005821200140678613000e01141138019013a008a002c013001a0efc002864d0022001c11980510f2a20b40b5850e80a306a40dd4045802206ec0ef800d0026193400380050466008c022850f10461e348d28212808b004c3268007001a001411980110376077c13890e30f46213a011c0130c9a001c0068005046600440dd81df099a00142878823257e2b02008c00d0776001c34e86250212033c309800d0b56004c32680071b320f140ef8005046610742878019104602743c681eb15d90036009800b0156053408c80c710461e34011800d037601940ef8dc906be0b94989804500f6051c25e8150801b004c063816b000e1a74006861f029a4c4c09480130d3a397c72089d7043e0c02006c0230232208c3eb878d0026031c0b5800b000e1a74006870500a20114008805880a3004c055814d022602b486d82e117120b3437193bf157d008e00980c700460ea43f840238026031c0118051001a1a74003862302d605340308b311ead0186005864d043e0554797804b0539014634e80070c46033c0b5814d02524c4c4e48e5e80973cbc932822e808b00340aa40278aa2065a009c0130232208c3c68109029a1a7405d8a85000653fc56b40138212004c0f08027008a0f1408c88230f1a469455a853d056d011601381090026078406e80b8804f004c08c8003004e0f1408481e110461e34172882d0f66047c8838b02804f004c08481e10232208c3c682e5004e0b7c33c882502d621bc66082872376047c74340278c9216ac00381b5107a4d42009c0070212004c0da8a8b078a077c37080ff2585004e00987c3002616ac5408fd5056e50cc5394013837644ac0ef85ab0c92001c084869d15161b84411878d05ca044c07f8117077e261c3128f6d0576027a007ca8b056a2c7a003c00f2642001c00982cd0232208c3c6837505bd004e00385b106fe009c00980ce804f0ef41d689e88027004c08c800705aa009c0078045043e012c0a68b9f034a2c0a025c16b09d60142022c013029a001c16a82d7004e0b3408c88230f1a16c4154843700ee059c170811f13bd009e00785470b620dfc00382d905ae0902007c00705b20b5c16a82cd0232208c3c680130b62042434e802706fe192c0258107055202ec32c8437001e00640228135078e0daa025c00700260184063816b029a1a74598804a80c31a343954051829a012a022c14d28ca2a22013c00705aa04644118013029a09ca00dc047102a02bca8d8327015e08fc0a740078036011403080070c9616c41bf812500323fe402384b10232004c02880270182033403140278036011403080510016192c2d8812500323fe402384b10232004c013823f00c70014410907310461f9c3c6814d23060c340d8402780c216c41bf800701b2192c00c80050232208483988230fce05ac009814d0d3a034487686550df2460c186802680c316c41bf80c301a608e431840518036011400585b1043e192c1bf8ff9000a049409f814500261a74028817900c60bdc104817d077a028c3138079093639a455c808901ce16c4023863509b2018203cc69d0ad60bc40d1800d0601018e2d88125028a087c028800b0c960dfc09f8ff906c653bc7cd91e700c608f40be83bd0111018e00585b1024a18f492a844d0b31014611f8d0913ed011600d85b100263fe409280470962014403185b106fe001408c88230f1a004c0a6869d01be02ec001804500f22e3a031c11910461e3412a40518c9616c400c80050232004c0a680968037018c02885b1024a3fe402385b10c9a004c00c84b10036001408c814d16e2025e4c98bd680a316c47fc811910461e34009814d0376077c0288045012d01460dd81df0232208c3c6814d00a2025e98982e480c7004c34e835b0175004e2d896350996004c03180971ff204fc74b409780260b3408c88230f1a4f3403140138792) (ReplayFast.packedGroup 6 0x9e00e81b6803f007c66185310439007e00f8b9b003a000c0848015004e04a44e58d1d009a2e4c0db805f1c110136001801d002a009c4e582491a3a04a43798219043a2ea4ab08ac1009a129c04d898d058a3282026c01d160602345b18a7303c2022a01dc2310b39009e001801505fa51a42518600803f007c5c98003043a1ad4acd85ff004e042473c8bc2804f000c10e86b52b3617fc0ff80030a8e1bcc0218a72803f009c001801d0afa2c0c5d481090dda0794a5e81b70252347460593a705ca061c6fb8e790f2629cc00f87531582238c0984027803a2c0c01d86411cf219145398027009a19cc028832d066616dc560405186e21e3a026c01d1606023c560833310f220ba00dc01d003500ee359803b0211006e68e801a8077000c0f28bc3274e17fc03840239e72000a00ed1110005006e0db8988803303eca7840139f9e033c7e24011832a064caa440058212079456b4003808a0014008800300c2004c0cf808080071b5400880030101004602c80230d6e004457940058032092c0928011019a4ccca2580590112006c00280e5147a018a00cc0cd024a0044999804c8023004405c8011003a008c00c801b00b201dc8be8060803b004405685ab00f6007400c8641007601440f681ef029e2ecc01b8179073a174c1d8806f0df9014600880ad0c8216ac00c807b00a216341d883c306ee27a408e817c80a30044056808d00b20b3c00e86410076018c0118191193900760088051003a0162028c011011a02b200ec0e10159000e001801a8023004400180590046127c04a814f0302062c0af846a802301dc00880ab004628943d68369065a16dc02c80dd093e04c2008c0230d76033400e8081002201642d582cf00a212cc0b481c30e9a1e2c0fc8184803b008c03d8641027e007402c4065a9da09445844051829e029200ec01d04de025200ec5ab0792559c137878b03021e5c31e822b047a370c0af80cb0316055401b4013803a258c00e86ef000a004c04d80808027027400e81fb01be014409281fb0d6a001400980791d3e0c3c19680e5160e02ac9244013824a00142a380130c820c3c0b14051aac2014200ec01d12e6020200ec0df0046046c002805921b61e4c3ff818f003a43fc0cd4005800a01060838009829e1372002c0090afa010406c80190d6e0b3c96f8045004602d419183710009002603d8063008a002403f88508013018c74f832d00ca07ec2978041036a002400887211c8a2192004c0632c320022049c11b0dbd01ce0228cc280830104026c08100b101064b98058803301ec05680b90b56013400c8059016e02bc20882dd05b605e405f4019809a02e4320801900e6054c02080228033024c026809708d6057c00c404d809a1e4c3ed8045004612cc35d80cd099d01360228023017202b4058826f00b101063788101020e4bf200fc01f064e000c184801a803f0c9c001801b28be08ec43882d502ea000c00d87af003e043c09a82448067053c94f401b80361f7411f83272852157416a8f0d2776193404c8971231a042c036927480370b54786823f064e50a432680c90036007c019816b0082029c06280d080831934064801b05aa3c3408785b7047e028457380bd0862480431d401b847e0c9c00d8041086a38ca00dc2d5047e193400d8597009a08da051c3c902f9027e16a88810476027c005933905ee0c6c1f681332b46576a04fc00b1ede34241ab839908bd025e02280228103000c16a80970176004408480770146078417287910f1a1db43be87ad1b6251f4032832d0c9e0bdc0fe82230bfe020204bc04501990206b1a85ab11b2071a02ec03105b643bc0e693b92bb5011e4868cc9080a231a022c383018e12d402286cd0d8614a40a9854900ba1aac2ff80971ba21d8c35a93b30b4602040234097808a151402e91110d8652f40db80c7096a2bf40a986b50a9214a41628dd114063c24a2e89ec81031a2c16a84df0c0605fa02ec0c700ba01142a480c7013e00140a986b50a520ae2022cf31008a04e40a394bd1202527420681e8808b3cc409c80d31e620484480839d0246031c05586ff000a020402280970b91034e0638f3102720e8405d407f8046024c03f40b18b56006ca4d881e812702b405c8093045608fc02c80b101a60544070c26f0045034e361818d01a60cb408386e881a7033420940b1818e02e2049c0b9015a1b4404985ab01cd024e05685ab0172024c02c82d50035024e05680b903de077c05884210b5601ec29486c3012605c40bc816c812746943c590fb0606034c2a686e9065a024a069c1690a1103464b5918c8197059c0bc818a816b0644a08402b83624092004c1bb0ca200ec015800902e60ca44b1814d1dfa0ec44b5403b82a2038a015c009093a03140dd81730ca20ca40da86f702ba079c2d580cb01a24bf433380b5038a138c93783c31a62166410183851b5a04bc0008e3f1c7638dc6518e111c7a38d4069821101c200ec14b802a81a315b423f8562816b06ec32885ab0196002424e80c50169032e06a80c501962132004c0d10c4a06bc00440b58cce02d49de40bf93e202fa0a6c6511ad20712004c963037654ec0b98651065206d437b815d03ce36645d5814d038a05449148239001235a448c863301aa121c0bb81bd0cce04a20dece571cc6140c6fa40098dee079c0a8815d02e6)))) (q (q (ReplayFast.packedGroup 6 0x11c01995a30036000403f86c5006e008c022802b041a188400e802121560094aa24011805200cc011802b005e00d4008402f81f6022c01782311fde00fc7be4029808e000403f86c50d8200dc025808d0052034c08181188097497c026402980fe1b0436280e10066006c000804b023a00a409b404b808a01fc36080010d8a00dc031804d01f60f3400d8023114e02840528056808f09e4019c037000217b40d3801b00fe1b14015802501ca035c7c44025a4de0aac0a282ed014e053caed83208037000401b80d52b2653f427d40018036042c08480010066099c00d8109004a00dc20a803ba9fa55ca012c01b021603540608023095a00ec0088cb9008e0092019c01b03320bd200dc04f003600dc20a88f08037013c06f804b0212347c1af807f0d821b1401980e10046011400d82f307c227a2019c04f01be012c019404f8056008c01b804f00c227bc65c404f806e0114025806302ad012e01582f527fa0372024c08d006d011e01b80fb0092014407f402f80fe1b143608037011a03ec0848047005e545c2f69020808f3fd4797804b1f060a1401fc763024100f602789b08077545c91b855a806b27bc85584e0805f08c40678d34804b10141188e131a5d008600e8021010600c4012953b00de04bca78808b0d82236401f4025804200d401689e9004a025c09240258076022c017801d0042020c0128109007a0a2c11881a5028d0096017803b0116008400e80830ba6009201dc02f003a008404185af006a00c401689f113d2077411a809b004900be01794830c9e16bc46c809706ed00be015801d005a00bc10382eb15ca02f2017c01d0042020c05d85d3004a04d404d401d803a008401d802f006a00b44f480470f3e0bca023c023005627ba01dc037003a0084017c0b5010900760228047003a18840108031008e015401785d3007602cc096815b02123474054403b808e174c01d822d018200ec03f82eb01d1015e0ad801a80ab011c01d80ed008a324c2e985d101160c9ca164049880a08c46974047808e0114a41404780de00c40a68021007600b455189cd0d8a01740a7800c807700d401d8031005a008402287871926072c4f8808b025a04bc01fc05b021100ee01a801d005e0304018802d004201143108aa3007e02c4015816d016a04ac0a7817b0076336ca4180e30092116c023403b803a00fc058803b094a04fc0718453009100fe00e80c5006a00ec1f989ee8077011401d8547290500ee017804529061284066401d82a60072019c1f302ad007603786c10d8a00cc06d807d00da030c00e808b08f100ce03786c5006e02ec019857506e60de2019c0c1092500be07580f7018a00fc01a8055110a01bc36286c102ca0fcc2fa802d006200842d980f1005e175c5c3803300ba00fc01a80c501d6015444283f300de1b0407b80f1007617d401786c502ca2e1c02b402f8d8a1b040b2802e80af032c17b405580aa031401a803f02a60fca02ac035018a00fc02b83f2807f03c407c80eb007e0554089805500dd055601f846480ab011436186c119261e1ca41805508b900fe01f803b13dd00960128108807f054c01d80c501860114649866b005a520c057803f129d054e04b814d808a324a01dc02b000602d40134025804a00ec4754055873e01542e780452b460f3c50d81cd22d9051e2488d56804b05bc2ce8491004900663d285cb003104fe3278620803b00744ba4115803a0452001c219000504d624280028267007411b40e7803a039a007c01d001d00fe00e803e826325bc001412fa93a000a077c0ef0005049618f8002824700741a240f381e6000a090c01d1405047600e8970821f00748df410d803a25f2085c01d23cd03eea34800281cb1cd400140e3803a0c3a070c01d1add037e3e3800281bb00748e740d9803a0d02069c01d18b5034600e95bc819b56fc00140cb803a53ea063d4d7000502fe00e8eae817b4e5c00140bb9ea6000a05cd303000502de78f8002816b0bf400140b38d52000a058c6ed000502be3798002815b007458140ab803a2be2053c01d06c5029600e81b8813b007458e409b803a0b2204cc01d134d025e30a8002811b1864001408b803a0b12044c01d1429020630d800280ff42bc001407b803a296a03cc01d162d01de00e8b2480e3007454e406f8d56000a031c5d320150186001839d0eba03147c48615008a16f200ac0150005017e0cb8b62802f007400b4059ab36000a027c1d706ed00de35780028023000c3578003003a004430d80371f02013c16289ed1fe61d8c483404f806e0044084804f0002106c223404f800600dc0088d7b0c9a002c026c01d0c2100de00180110c364a746e4835f00aa00dc0e580b2805747e40014011800600740089469215e1b04362802b1e5e012c14e8003003a0044a34802b215e1b04362804b1f023cbc79c902d058a27d40d98191008a29ca025c04b03e500ae022800300221abc8168d330922407c2f680011cee40cca3485d9009a05849368f81088e013c99a8dbd22ae1c3c2154011800640b402c83d700be34cc0d090311c26035424190af0d8606a401595db09820434008405f80b232e40628e1280b340b480f84911a663cbc001902d034a124469991f91b7a32e481887611fe6030c703862120660d9c0e7800124de2442028c04520150136799813b0046) (q (ReplayFast.packedGroup 6 0x264094810906e20164013836d1bee0acc0114007822e01640228007015a00642748cc30212004c04e81e5228d004e0848015002500660038078801f14ec0824007808a003c02c8cc3000e007c004c4e9006e16242a680088027011412c8cc30492041400f4007808a0164661800f0d662e4c084800700262a0471481e1002a09648a34007808a04245c98cc3000e01ac12c81e5002a2f02009c04500b204245c98cc3001e004c12c82490209004e320810900b200545e081e505ca1e343d687fd00160b540208159047e3c348db81c91a12124a007c045001e0164661813b017604245d48bcd09d2098c08287ad04920db400a8edb044200ba007c0bb00ed001e97a86770cf24ada002c045003d000600980050002001c01080290bb21954084808b0172562477e955124de0f5c007824901220064022802480334d0c680400f811604244c381e124e206ac0184007800a008400980810212001c4c380331da22772003c00500260424040805303e6022c0008021001e050c0038dd1077200640948e0e8033004c0408005004200040078143021217fc4908120801f0424040805303e6022c2ff800f024200640fe89e3081a00c200cc2251b9a12543b48dd124ee046c1dc8a72801f278c6774007800a004c084808100a607cc04580010bfe050c0a08e7f00a634ac0904001800a008400985ff0bb2195400380810212022c0f980531ef20434090801911d633ec007926f0c821b3c7428adf1ff6000409e880d1c2e1e548d18da72b95006601089e2801f0084475802b24de3e2c31d83ab15be03640a54007800a004c2ec800700420424014808b0172261c09181e10ba63de2003c021002600a42ec8655021202e412495891dfa554493783d71a1a178c6a340058026176432a80050066193401080290daa010c003899905aa16dc2e28e1f1e1a0d5c11f8041216e18ec6e48fe510bd001e01086d50c9a03243fa83030666001c04095891dfa16ac5d5955107ae137c01d868d097e053c05f80a3035a00e2003c021021227740f2803e800b042400980290caa006400782490102011400580430a52001402381890139001600980290bfe1acc0388ad7158200143758ab5006a001c5684047802617fc2d281e507d64692007c65500260064084869b0bb2003c038804703ca02740408efd07ae011426f80ad0126053a023c655003201c408480290bfe17648d282610f16178434084b1008e027404089b91df9011e8d2879110123fec32180ab008a02b42598095008500663fa864d004216dc2e28e1f06aa0c9c11f80410b9a204c74a810f1229003e0078021008a3472007c0210026003c0ef8045084e0104560800501025544048801919590106326823f0265003e022801f002617fc08482e50f221db411281fd0452550401085d90caa04a400780811dfa55441eb8204801f0b943c98753001e2b5c16a8f0d0a764fd2007c2e50f1a1eb43c88809002617fc35986551ff61bac35d8035001e011a018cceb0bc633d200bc0450019004e01881090082011401081a30bb21954ac48efd0c9216ac6cc926f002e0f5caa88fbd03e20a2c22585e30025010600a8031821200c43028040806301140188b9b004201644ee8cc3178213a401b82630dae4562020c059021200c435980451986078c32a8021008227641b08a8103ca49dc3d6804786d20cb4199890315a10106010810900621acc0228cc30d3619540f283351786190401a8dc5137e00fc11f808f0c7615440c0403f804255044cc4035806a007c01bc4e900ea4d5201ac54d0dae15441b4805f06ca1eb2018c109008a02b401881a30066008412480912aa23572019c021013100c6022805900f2008404c80ad09d2046c00a809d0c0a07947cc802f891e397a016c01501210006158800080570bac000402981660002012c0ad030629ca00eccad1c6208547114003800202d40018027004a007448a89e301750076000801d016202d44cc8045003e0404020401d803a4d42012c001016a04e200ec00101760bac05b82ad058e075c0e98031005a049c05e8003016a0114012810701d22b94a59817b003a0c8c01380e3001a039c4c18ded1bf637dc70083052c05009605880688047382c6b28dfd0206085c6fc4021816a0002007c01f0036007c08481e505ca1e4c3ed800e8037000c057812100361ad418381510401006e09082b3000614ec5eb842715ae0b5400d92490222204200dc0af0c8203d43ab8f0d1bce08fc6e4819d1fc9004600f836d0f5a1f5c007c45904390036094824b1a3a003c00680110116060c084801b03e6014c707401b82620924aa88ca08023003c68e81290306092c008400d801e3474125812902120ad40068011804e022c6fe400d801e042415a81e11a3a092c094800d03e6022c707400d8006092c68e810903c20b943c987db001e0ad4094808b1826007c0f0853b0fb2279c03285ab1332003425884ce801f026468e824b0252003c00881e105ca1e4c3a0801b049209640a4401b804e00540f98df68023003c01381291a3a02b404484e91c11003e08481291a3a092c0f082e50f22202400880c70262022c0f98e0f001e3784090401185ca1e4c3ed80ad0122393c10e40018036000403f86c5005600ccad18047002201240a5868d004a0bc2008c029004203ec0f980108043) (ReplayFast.packedGroup 4 0x400f81e5003a33ec01089e110764d2200fc00d002a004c5e8401981fa2f6a00ac015001b00840068007012e00044f0800d000e025c084800100320072008c045002100760228ba0801b0114006801f0212006401089dc801b0114084801f001a001a00dc09d0212001c02280ad001b17fc19240058ca603ca000c001000a006c04e40018006006c000813b00650006022801b015a047c084800d0ca200542ec81290046007400080768047011405680910131007673080d11c0e00f4043801c8037011401080030252007c084800d000a008c4ee801b178213a408a401b808a0014010800d021204a40018023003e047c00d80108047011400f811f002a008c4f3801981220062011c0150ca2001c01180ef0bb200040128e6101a200f400e40258ca21764048886b0016087436f82ff1331008e0138e09032202444ec400d8212011401180210019008e0228023002a007c045811f004204a401291511c61009600a810d005a0062011c021008a007c002811f00f604840458129130a004401388f2803309240074005800a047c08486051241004e0468007804201640228007002600344c34013808a001c43580bb13ce00640098129004e347470584271332005422081af13c1006600380988027001c002811f13ba28943d68045000e))) (q (ReplayFast.packedGroup 2 0x6404f8a8a8013000400e8001178e002c039800302360022005c0010041000e000800317b5001e00f8005801a0054011801b0002004c0108015001a001c08485ff00262f1c00e8bd102360c641a88a8b001600145be402180422782011c00d0002004c01089e1001a004c274801c803f003400a81090026) (q (ReplayFast.packedGroup 1 0xc010800f0039000e033800d0026000400e8021000204ec00480030daa001c08d80150036042400b800b0f5a1e34172821b0021002e0068369065a) (ReplayFast.packedGroup 0 0x1a004c0008003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39042 : (runProg 6 (evenMask 217) (s39042,get4 s39042 0) p39042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h56 h64 h75 h78 h84 h90 h91 h98 h107 h108 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39042 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,Z7713,(R u1 Z3 1)⟩,⟨Z940,(R Z5103 u84 84),Z940,Z940⟩,⟨Z1828,Z6058,Z1828,Z1828⟩,⟨Z2668,(R Z7073 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z189,(R Z4152 u84 84),Z189,Z189⟩,⟨Z1126,(R (R Z5295 u56 56) u120 120),Z1126,Z1126⟩,⟨(R u71 Z2019 71),Z6650,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7208 u75 75),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z4486,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5611,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2308,Z6807,Z2308,Z2308⟩,⟨Z3321,(R Z7392 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4773,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1644,(R (R Z5750 u56 56) u120 120),Z1644,Z1644⟩,⟨(R Z2475 u64 64),(R Z6910 u75 75),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3534,(R Z7526 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3858,(R (R Z7750 u28 28) u108 108),(R u65 Z22 65)⟩,⟨Z989,(R Z5140 u84 84),Z989,Z989⟩,⟨Z1871,Z6163,Z1871,Z1871⟩,⟨(R (R Z2715 u84 84) u120 120),Z7102,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z289,Z4227,Z289,Z289⟩,⟨(R u71 Z1163 71),Z5520,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,Z6737,Z2071,Z2071⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7261 u75 75) u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z470,Z4560,Z470,Z470⟩,⟨(R Z1498 u125 125),Z5645,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2342 u125 125),Z6830,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3378,(R Z7428 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z751 71),Z4828,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5780 u56 56) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2506 u108 108),(R Z6944 u16 16),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3608,(R Z7574 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R Z7783 u108 108),(R u1 Z41 1)⟩,⟨Z1060,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1060,Z1060⟩,⟨Z1927,Z6378,Z1927,Z1927⟩,⟨Z2772,(R Z7135 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z320 71),Z4383,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R (R Z5548 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6757 u75 75),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7295 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z555,Z4647,Z555,Z555⟩,⟨(R Z1579 u27 27),Z5687,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u126 Z2380 126),Z6855,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,(R Z7458 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z814 1),Z4857,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1753 98),(R (R Z5840 u56 56) u120 120),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R Z2581 u34 34) u58 58),(R Z6999 u28 28),(R (R Z2581 u34 34) u58 58),(R (R Z2581 u34 34) u58 58)⟩,⟨Z3651,Z7613,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4019,(R Z7843 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u30 30),Z5248,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1981 7),(R Z6495 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2864 117),(R Z7169 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4428,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5584 u56 56) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R Z6786 u16 16),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨Z3246,Z7347,Z3246,Z3246⟩⟩,⟨⟨(R u14 Z602 14),Z4704,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u91 Z1598 91),Z5711,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u107 Z2428 107),(R Z6884 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,Z7494,Z3501,Z3501⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z4895 u56 56) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1789 u43 43),Z5958,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2626,(R Z7040 u75 75),Z2626,Z2626⟩,⟨Z3727,Z7673,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R Z7719 u108 108),(R u1 Z7 1)⟩,⟨(R u91 Z958 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1838,Z6094,Z1838,Z1838⟩,⟨Z2675,(R (R Z7078 u16 16) u108 108),Z2675,Z2675⟩⟩,⟨⟨Z194,(R Z4168 u84 84),Z194,Z194⟩,⟨(R u7 Z1132 7),Z5302,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6702,Z2030,Z2030⟩,⟨(R u121 Z2961 121),(R Z7216 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4504 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),Z5625,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2319,Z6812,Z2319,Z2319⟩,⟨Z3333,(R Z7400 u16 16),Z3333,Z3333⟩⟩,⟨⟨Z705,Z4782,Z705,Z705⟩,⟨Z1651,Z5762,Z1651,Z1651⟩,⟨(R (R Z2480 u16 16) u64 64),Z6920,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3550,Z7533,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R Z7756 u28 28),(R u65 Z27 65)⟩,⟨(R Z996 u28 28),(R Z5146 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1894 u53 53),(R Z6226 u75 75),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2749 117),Z7112,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z296,(R (R Z4242 u56 56) u120 120),Z296,Z296⟩,⟨(R u71 Z1171 71),(R (R Z5529 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u120 120),Z6742,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3115,(R Z7273 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4578 u56 56) u120 120),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u126 Z1541 126),Z5656,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2348,(R Z6835 u108 108),Z2348,Z2348⟩,⟨Z3385,(R Z7438 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z794,Z4837,Z794,Z794⟩,⟨(R u65 Z1701 65),(R (R Z5787 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),(R Z6961 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z7584 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3885,(R Z7819 u108 108),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1070,(R Z5182 u84 84),Z1070,Z1070⟩,⟨(R Z1949 u34 34),(R Z6410 u28 28),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7152,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4404,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5560,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2157 u34 34) u58 58),(R Z6764 u16 16),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R u126 Z3205 126),(R Z7302 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4663 u56 56) u120 120),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1583,Z5692,Z1583,Z1583⟩,⟨(R u126 Z2391 126),Z6867,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,(R Z7474 u16 16),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z827 1),Z4862,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1757 98),Z5846,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2586 u34 34) u58 58),Z7017,(R (R Z2586 u34 34) u58 58),(R (R Z2586 u34 34) u58 58)⟩,⟨Z3672,(R Z7619 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4039 u56 56) u120 120),(R Z7850 u108 108),Z158⟩,⟨Z1105,(R (R Z5265 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z6514,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2869,(R (R Z7184 u75 75) u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z361 71),Z4439,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1369 91),Z5591,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2255,(R Z6791 u16 16),Z2255,Z2255⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R Z7358 u28 28) u108 108),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4724 u56 56) u120 120),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5725,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),Z6888,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3509,Z7501,Z3509,Z3509⟩⟩,⟨⟨(R u26 Z884 26),Z4903,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u107 Z1796 107),Z5978,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2645,(R (R Z7049 u75 75) u108 108),Z2645,Z2645⟩,⟨Z3737,(R Z7682 u108 108),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3821,(R Z7723 u108 108),(R u1 Z14 1)⟩,⟨Z973,(R Z5117 u84 84),Z973,Z973⟩,⟨Z1850,Z6126,Z1850,Z1850⟩,⟨Z2682,(R Z7085 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5311 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2048,Z6718,Z2048,Z2048⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7232 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z436 u75 75),Z4524,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1481,Z5631,Z1481,Z1481⟩,⟨Z2325,Z6816,Z2325,Z2325⟩,⟨Z3352,(R Z7409 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),Z4818,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1655,Z5768,Z1655,Z1655⟩,⟨Z2490,(R Z6932 u16 16),Z2490,Z2490⟩,⟨Z3568,Z7552,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R Z7761 u28 28),(R u65 Z31 65)⟩,⟨(R Z1047 u53 53),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1900 117),(R Z6326 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2758 117),(R Z7124 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z305 7),Z4251,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1177,Z5535,Z1177,Z1177⟩,⟨Z2083,Z6746,Z2083,Z2083⟩,⟨(R Z3123 u108 108),(R (R Z7279 u75 75) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z514 u27 27),Z4587,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1556,Z5666,Z1556,Z1556⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6842 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3422,(R (R Z7447 u16 16) u28 28),Z3422,Z3422⟩⟩,⟨⟨Z804,Z4842,Z804,Z804⟩,⟨(R u98 Z1741 98),(R (R Z5820 u56 56) u120 120),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6976,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3618,(R Z7591 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3978 u84 84),(R Z7827 u108 108),(R u65 Z69 65)⟩,⟨Z1080,Z5224,Z1080,Z1080⟩,⟨(R u98 Z1957 98),Z6430,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u126 Z2816 126),Z7156,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4413,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5569 u56 56) u120 120),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2162 u34 34) u58 58),Z6773,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R u126 Z3209 126),Z7313,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z589,(R (R Z4683 u56 56) u120 120),Z589,Z589⟩,⟨Z1588,Z5697,Z1588,Z1588⟩,⟨Z2404,Z6871,Z2404,Z2404⟩,⟨Z3454,(R Z7478 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z847 65),Z4877,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1761 98),(R (R Z5854 u56 56) u120 120),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u98 Z2598 98),(R Z7023 u108 108),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3691,(R Z7627 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z162,(R Z4124 u84 84),Z162,Z162⟩,⟨Z1114,Z5271,Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z6546 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R (R Z7189 u16 16) u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4448,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),Z5600,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2259,(R Z6796 u28 28),Z2259,Z2259⟩,⟨(R u126 Z3294 126),Z7367,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z644,(R Z4751 u84 84),Z644,Z644⟩,⟨Z1634,(R (R Z5735 u56 56) u120 120),Z1634,Z1634⟩,⟨(R u107 Z2438 107),Z6892,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3519,(R Z7512 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5063 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z6002,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2652,Z7062,Z2652,Z2652⟩,⟨Z3752,(R Z7691 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z7735 u28 28),(R u1 Z18 1)⟩,⟨Z980,(R (R (R Z5124 u56 56) u84 84) u120 120),Z980,Z980⟩,⟨(R u98 Z1857 98),Z6150,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2700,Z7093,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4188 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5511,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u56 56),(R Z6727 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),(R (R Z7244 u75 75) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4544 u56 56) u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1490,Z5636,Z1490,Z1490⟩,⟨Z2332,Z6822,Z2332,Z2332⟩,⟨Z3359,(R Z7417 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4823 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z5774,Z1659,Z1659⟩,⟨(R Z2502 u108 108),(R Z6939 u16 16),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3591,(R Z7562 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z7777,Z35⟩,⟨(R u117 Z1053 117),(R Z5166 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),Z6358,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7131 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4377,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,Z5541,Z1203,Z1203⟩,⟨(R u121 Z2117 121),(R Z6751 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3181 62),(R (R Z7289 u75 75) u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4627,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1569,Z5680,Z1569,Z1569⟩,⟨(R u62 Z2365 62),Z6849,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3428,(R Z7454 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R Z808 u78 78),Z4849,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u98 Z1749 98),(R (R Z5835 u56 56) u120 120),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6988 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3644,(R Z7595 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,Z7835,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1089,Z5236,Z1089,Z1089⟩,⟨Z1966,Z6466,Z1966,Z1966⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7163 u108 108),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4417,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5575,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u107 Z2226 107),(R Z6779 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3232 u64 64),(R Z7328 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4692,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u91 Z1592 91),(R (R Z5706 u56 56) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2423 u43 43),Z6877,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3491,(R (R Z7485 u16 16) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4886 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R (R Z5866 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2613,(R Z7031 u108 108),Z2613,Z2613⟩,⟨Z3710,(R Z7639 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z166,(R Z4144 u84 84),Z166,Z166⟩,⟨Z1119,Z5286,Z1119,Z1119⟩,⟨(R u71 Z2012 71),Z6578,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2944 57),(R (R Z7197 u16 16) u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4468,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1426 91),(R (R Z5605 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2264 u43 43),Z6801,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R Z3315 u120 120),Z7383,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4762 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1639,Z5741,Z1639,Z1639⟩,⟨(R u107 Z2446 107),(R Z6897 u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3528,(R Z7518 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1824,Z6022,Z1824,Z1824⟩,⟨(R Z2661 u123 123),(R Z7069 u16 16),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3757,Z7698,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R Z7714 u108 108),(R u1 Z4 1)⟩,⟨(R Z942 u27 27),(R Z5105 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1835,(R Z6063 u28 28),Z1835,Z1835⟩,⟨Z2669,(R Z7075 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R Z190 u84 84),(R Z4159 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,Z5297,Z1127,Z1127⟩,⟨(R u71 Z2021 71),Z6666,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),(R Z7209 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4501 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R (R Z5614 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2310,(R Z6808 u28 28),Z2310,Z2310⟩,⟨Z3322,(R Z7393 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4774,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1646,(R (R Z5751 u56 56) u120 120),Z1646,Z1646⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6911 u75 75),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3545,(R (R Z7527 u28 28) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7752 u28 28),(R u65 Z23 65)⟩,⟨(R Z992 u28 28),(R Z5141 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1873,Z6166,Z1873,Z1873⟩,⟨(R Z2716 u84 84),(R Z7103 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z292,Z4228,Z292,Z292⟩,⟨(R u71 Z1165 71),Z5522,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2074,(R Z6738 u28 28),Z2074,Z2074⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7262 u75 75),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z481,Z4562,Z481,Z481⟩,⟨(R Z1499 u125 125),(R (R Z5650 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2344 u125 125),Z6832,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3380,(R (R Z7430 u16 16) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z754 u75 75),Z4831,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5781,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2507,Z6948,Z2507,Z2507⟩,⟨Z3609,(R Z7578 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R Z7787 u108 108),(R u65 Z62 65)⟩,⟨(R u117 Z1062 117),(R Z5178 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,(R Z6386 u108 108),Z1928,Z1928⟩,⟨(R u62 Z2789 62),(R Z7136 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4391,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),Z5549,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2126 121),(R Z6758 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3202 126),(R (R Z7297 u16 16) u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z561,Z4651,Z561,Z561⟩,⟨(R u91 Z1580 91),Z5688,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2382 126),Z6863,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3439,(R Z7468 u16 16),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z817 1),Z4858,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1754 98),Z5841,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2582 u58 58),Z7003,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3661,(R Z7614 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4022,(R Z7844 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5255 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1984 7),Z6498,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2865 117),Z7170,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4430,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5585 u56 56) u120 120),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R Z6787 u16 16),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨Z3257,(R Z7349 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u14 Z603 14),Z4708,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1603,(R (R Z5714 u56 56) u120 120),Z1603,Z1603⟩,⟨Z2429,Z6885,Z2429,Z2429⟩,⟨Z3503,Z7495,Z3503,Z3503⟩⟩,⟨⟨Z877,Z4897,Z877,Z877⟩,⟨(R Z1790 u43 43),(R Z5962 u75 75),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2632,(R (R Z7043 u28 28) u75 75),Z2632,Z2632⟩,⟨Z3729,(R Z7674 u108 108),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3782,Z7720,(R u1 Z10 1)⟩,⟨(R u91 Z961 91),(R Z5113 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u98 Z1845 98),(R Z6111 u16 16),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2676,(R Z7080 u16 16),Z2676,Z2676⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2031,Z6710,Z2031,Z2031⟩,⟨(R u121 Z2962 121),(R (R Z7217 u28 28) u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4515,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u30 30),Z5626,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,Z6813,Z2320,Z2320⟩,⟨Z3337,(R Z7404 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),Z4814,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1652,(R (R Z5765 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2484,Z6926,Z2484,Z2484⟩,⟨Z3563,(R Z7535 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7757 u28 28),(R u65 Z28 65)⟩,⟨Z1023,(R Z5147 u84 84),Z1023,Z1023⟩,⟨(R Z1895 u53 53),Z6286,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2751 117),(R Z7114 u108 108),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4243 u56 56) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1172 71),Z5530,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),Z6743,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3118 u108 108) u123 123),(R (R Z7274 u75 75) u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4579 u56 56) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5657,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u62 Z2351 62),Z6837,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,(R (R Z7440 u16 16) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z801,Z4838,Z801,Z801⟩,⟨(R u65 Z1703 65),Z5788,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6964,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3614,Z7586,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7821,(R u65 Z66 65)⟩,⟨Z1076,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1076,Z1076⟩,⟨(R u98 Z1951 98),(R Z6411 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7153,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4409 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5563 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2159 u58 58),Z6765,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3206 126),(R (R Z7303 u16 16) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z583,Z4666,Z583,Z583⟩,⟨(R u91 Z1584 91),Z5693,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2396 u78 78),Z6868,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3446,(R (R Z7475 u16 16) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4865 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1758 98),(R (R Z5850 u56 56) u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u98 Z2589 98),(R Z7018 u108 108),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3675,Z7621,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4040 u56 56) u120 120),(R Z7851 u108 108),Z159⟩,⟨Z1107,Z5266,Z1107,Z1107⟩,⟨(R u7 Z1992 7),(R Z6518 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2876 u120 120),(R Z7185 u75 75),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4440,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1372 91),(R (R Z5595 u56 56) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2256,Z6793,Z2256,Z2256⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7360 u28 28),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨Z615,(R (R Z4726 u56 56) u120 120),Z615,Z615⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5726,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),Z6889,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3510,Z7505,Z3510,Z3510⟩⟩,⟨⟨Z887,(R Z5059 u84 84),Z887,Z887⟩,⟨Z1797,Z5986,Z1797,Z1797⟩,⟨Z2646,(R Z7051 u75 75),Z2646,Z2646⟩,⟨Z3739,(R Z7683 u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R Z7727 u108 108),(R u1 Z15 1)⟩,⟨Z974,(R Z5119 u84 84),Z974,Z974⟩,⟨Z1851,Z6127,Z1851,Z1851⟩,⟨Z2686,Z7089,Z2686,Z2686⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),Z5312,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,Z6722,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7234 u75 75) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z440,Z4527,Z440,Z440⟩,⟨Z1484,Z5632,Z1484,Z1484⟩,⟨Z2326,Z6817,Z2326,Z2326⟩,⟨Z3353,(R Z7412 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),Z4819,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1656,(R (R Z5771 u56 56) u120 120),Z1656,Z1656⟩,⟨Z2495,(R Z6933 u16 16),Z2495,Z2495⟩,⟨Z3569,(R Z7553 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R Z7762 u28 28),(R u65 Z32 65)⟩,⟨(R Z1049 u53 53),(R Z5155 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1902,(R Z6342 u16 16),Z1902,Z1902⟩,⟨(R u117 Z2761 117),Z7126,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z306 7),Z4371,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,Z5536,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6747,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7283 u75 75) u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4588,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1557,(R (R Z5669 u56 56) u120 120),Z1557,Z1557⟩,⟨(R u62 Z2360 62),(R Z6843 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,(R (R Z7448 u16 16) u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4846 u56 56) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u98 Z1743 98),Z5821,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u121 Z2547 121),(R Z6978 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7592 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3984,(R Z7828 u108 108),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1082,Z5227,Z1082,Z1082⟩,⟨(R u98 Z1961 98),(R Z6434 u108 108),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u126 Z2818 126),Z7158,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4414,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5570,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u98 Z2171 98),Z6774,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7314,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R Z593 u75 75),(R (R Z4684 u56 56) u120 120),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1589,(R (R Z5699 u56 56) u120 120),Z1589,Z1589⟩,⟨Z2405,Z6873,Z2405,Z2405⟩,⟨Z3456,(R (R Z7479 u16 16) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4880 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1762 98),Z5856,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u98 Z2602 98),Z7026,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3696,(R Z7628 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,(R Z4136 u84 84),Z163,Z163⟩,⟨Z1115,(R (R Z5274 u56 56) u120 120),Z1115,Z1115⟩,⟨(R u7 Z1997 7),(R Z6551 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R (R (R Z7192 u16 16) u28 28) u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4452,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z5601,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2260,Z6797,Z2260,Z2260⟩,⟨(R u126 Z3302 126),Z7377,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4754 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1635,Z5736,Z1635,Z1635⟩,⟨(R u107 Z2439 107),Z6894,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3521,Z7513,Z3521,Z3521⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5065 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1814,Z6006,Z1814,Z1814⟩,⟨Z2655,(R Z7064 u108 108),Z2655,Z2655⟩,⟨Z3753,(R Z7692 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R Z7739 u28 28),(R u65 Z19 65)⟩,⟨Z982,(R Z5130 u84 84),Z982,Z982⟩,⟨(R u98 Z1860 98),(R Z6154 u108 108),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2706,Z7096,Z2706,Z2706⟩⟩,⟨⟨Z247,Z4207,Z247,Z247⟩,⟨(R u7 Z1149 7),Z5514,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R Z6733 u16 16),Z2058,Z2058⟩,⟨(R u57 Z3029 57),(R (R Z7251 u28 28) u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u26 Z456 26),Z4546,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1495 u125 125),Z5637,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2334,Z6823,Z2334,Z2334⟩,⟨Z3372,(R (R Z7419 u16 16) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z740 71),Z4824,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R (R Z5776 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2503 u108 108),(R Z6940 u16 16),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3593,(R Z7563 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R Z7778 u108 108),(R u1 Z36 1)⟩,⟨Z1054,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1054,Z1054⟩,⟨(R u117 Z1914 117),Z6359,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7132 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4379,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),Z5543,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2119 121),(R Z6753 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3191 62),(R Z7290 u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z546,(R (R Z4639 u56 56) u120 120),Z546,Z546⟩,⟨(R Z1574 u27 27),Z5681,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6850,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3430,(R Z7455 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z809,Z4852,Z809,Z809⟩,⟨(R u98 Z1750 98),(R (R Z5836 u56 56) u120 120),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2560,(R Z6995 u28 28),Z2560,Z2560⟩,⟨Z3645,(R Z7596 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4011,(R Z7837 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1092,Z5241,Z1092,Z1092⟩,⟨(R u98 Z1968 98),Z6470,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2850 u56 56),Z7165,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z334,Z4418,Z334,Z334⟩,⟨(R u121 Z1279 121),Z5576,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6780 u16 16),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R Z3233 u64 64),Z7337,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z4698 u56 56) u120 120),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1594,Z5707,Z1594,Z1594⟩,⟨(R Z2424 u43 43),(R Z6878 u108 108),(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3495,(R Z7488 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z856 65),Z4887,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1768,(R (R Z5867 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2619,(R Z7032 u108 108),Z2619,Z2619⟩,⟨Z3713,(R Z7646 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z182,(R Z4146 u84 84),Z182,Z182⟩,⟨Z1123,(R (R Z5289 u56 56) u120 120),Z1123,Z1123⟩,⟨(R u71 Z2013 71),Z6594,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),(R (R (R Z7198 u16 16) u75 75) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4474,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1427 91),Z5606,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2265 u43 43),(R Z6802 u108 108),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3317,(R Z7384 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z651,(R (R (R Z4765 u56 56) u84 84) u120 120),Z651,Z651⟩,⟨Z1640,Z5742,Z1640,Z1640⟩,⟨Z2451,Z6898,Z2451,Z2451⟩,⟨Z3530,Z7520,Z3530,Z3530⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5071 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1825,Z6030,Z1825,Z1825⟩,⟨(R Z2663 u123 123),(R Z7070 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3759,Z7699,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,Z7716,(R u1 Z5 1)⟩,⟨(R Z943 u27 27),(R Z5107 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1836,Z6074,Z1836,Z1836⟩,⟨Z2670,(R Z7076 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R Z191 u84 84),(R Z4162 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1128,(R (R Z5300 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u71 Z2022 71),Z6682,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),(R (R Z7211 u75 75) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4502 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z5615,Z1461,Z1461⟩,⟨Z2316,Z6809,Z2316,Z2316⟩,⟨Z3326,(R Z7394 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4778,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1649,Z5752,Z1649,Z1649⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6913 u75 75) u108 108),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3546,(R Z7529 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7754 u28 28),(R u65 Z25 65)⟩,⟨(R Z994 u28 28),(R Z5142 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1876,(R (R Z6174 u16 16) u75 75),Z1876,Z1876⟩,⟨(R (R Z2717 u84 84) u120 120),Z7105,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4232,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1167 71),Z5525,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u120 120),Z6739,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7263 u75 75),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4567,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u126 Z1530 126),(R (R Z5651 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2345 u125 125),Z6833,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3382,(R (R Z7434 u16 16) u28 28),Z3382,Z3382⟩⟩,⟨⟨Z790,Z4832,Z790,Z790⟩,⟨(R u65 Z1698 65),Z5782,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z6953,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z7581,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R Z7791 u108 108),(R u65 Z63 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1934,Z6394,Z1934,Z1934⟩,⟨(R u62 Z2790 62),Z7139,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4392,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5550,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z6759 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),(R Z7300 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4652,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1581,(R (R Z5690 u56 56) u120 120),Z1581,Z1581⟩,⟨(R u126 Z2386 126),Z6864,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,(R (R Z7470 u16 16) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),Z4860,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1755 98),Z5842,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z7005 u108 108),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3663,Z7616,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4026,(R Z7845 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z5258,Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z6506,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2866 117),(R Z7179 u75 75),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4431,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5586,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2253,(R Z6788 u16 16),Z2253,Z2253⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7356 u28 28),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4722 u56 56) u120 120),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1606,Z5715,Z1606,Z1606⟩,⟨Z2430,(R Z6886 u16 16),Z2430,Z2430⟩,⟨Z3505,(R Z7497 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4901 u56 56) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1791 u43 43),(R Z5970 u16 16),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2642,(R Z7044 u75 75),Z2642,Z2642⟩,⟨Z3733,Z7676,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,Z7721,(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z5114 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 Z1847 98),Z6114,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2680,Z7082,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z5306,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2032,Z6713,Z2032,Z2032⟩,⟨(R u121 Z2963 121),(R Z7220 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4516,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),(R (R Z5629 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2321,(R Z6814 u108 108),Z2321,Z2321⟩,⟨Z3341,(R Z7405 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),Z4815,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1653,Z5766,Z1653,Z1653⟩,⟨Z2488,(R Z6928 u108 108),Z2488,Z2488⟩,⟨Z3564,Z7547,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R (R Z7759 u28 28) u108 108),(R u65 Z29 65)⟩,⟨Z1044,(R Z5150 u84 84),Z1044,Z1044⟩,⟨(R Z1897 u53 53),(R Z6295 u16 16),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2755 117),(R Z7118 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4244 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),Z5532,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u120 120),(R Z6744 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7276 u75 75),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4582,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1553,(R (R Z5660 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u62 Z2354 62),Z6838,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,(R Z7442 u16 16),Z3388,Z3388⟩⟩,⟨⟨Z802,Z4839,Z802,Z802⟩,⟨(R u98 Z1739 98),Z5817,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u121 Z2541 121),Z6965,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R Z7588 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R Z7823 u108 108),(R u65 Z67 65)⟩,⟨Z1077,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1077,Z1077⟩,⟨Z1954,Z6422,Z1954,Z1954⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7154 u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4411 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z5564,Z1235,Z1235⟩,⟨(R (R Z2160 u34 34) u58 58),Z6766,(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨(R u126 Z3207 126),(R Z7305 u16 16),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z584,Z4676,Z584,Z584⟩,⟨(R u91 Z1585 91),(R (R Z5695 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2401,Z6869,Z2401,Z2401⟩,⟨Z3451,(R Z7476 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z843 65),Z4866,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1759 98),(R (R Z5851 u56 56) u120 120),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2590,Z7019,Z2590,Z2590⟩,⟨Z3689,(R Z7623 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z160,Z4042,Z160,Z160⟩,⟨Z1110,Z5267,Z1110,Z1110⟩,⟨(R u7 Z1993 7),Z6526,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),(R Z7186 u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4443,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1378 91),Z5596,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2257,Z6794,Z2257,Z2257⟩,⟨(R u126 Z3291 126),Z7364,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z625,(R (R Z4727 u56 56) u120 120),Z625,Z625⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5729 u56 56) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2435,Z6890,Z2435,Z2435⟩,⟨Z3512,Z7506,Z3512,Z3512⟩⟩,⟨⟨Z897,(R Z5060 u84 84),Z897,Z897⟩,⟨(R u107 Z1799 107),(R Z5991 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2649,(R Z7053 u16 16),Z2649,Z2649⟩,⟨Z3741,(R Z7684 u108 108),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R Z7728 u108 108),(R u1 Z16 1)⟩,⟨Z976,(R Z5120 u84 84),Z976,Z976⟩,⟨Z1854,Z6134,Z1854,Z1854⟩,⟨Z2694,Z7090,Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z5509,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u56 56),Z6724,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7236 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z4542 u56 56) u120 120),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1485,Z5633,Z1485,Z1485⟩,⟨Z2328,Z6818,Z2328,Z2328⟩,⟨Z3355,(R (R Z7413 u16 16) u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),Z4820,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1657,Z5772,Z1657,Z1657⟩,⟨Z2500,(R Z6934 u16 16),Z2500,Z2500⟩,⟨Z3570,(R Z7557 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R (R Z7764 u28 28) u108 108),(R u65 Z33 65)⟩,⟨Z1050,(R Z5156 u84 84),Z1050,Z1050⟩,⟨(R u117 Z1903 117),Z6350,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2764 117),(R Z7128 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z308 7),Z4372,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1193,(R (R Z5539 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6749 u16 16) u75 75),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7287 u75 75) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4623,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1562,Z5670,Z1562,Z1562⟩,⟨(R u62 Z2362 62),(R (R Z6844 u28 28) u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,(R (R (R Z7449 u16 16) u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z806 u78 78),Z4847,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u98 Z1744 98),(R (R Z5825 u56 56) u120 120),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u121 Z2548 121),Z6985,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R (R Z7593 u28 28) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3995,Z7830,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1083,Z5229,Z1083,Z1083⟩,⟨(R u98 Z1962 98),Z6442,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2825,(R Z7159 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),Z4415,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5571,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u98 Z2180 98),(R Z6775 u108 108),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3211,(R Z7322 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z4688,(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R u91 Z1590 91),Z5701,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2411,(R Z6874 u108 108),Z2411,Z2411⟩,⟨Z3458,(R Z7481 u16 16),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z851 65),Z4882,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1763 98),(R (R Z5860 u56 56) u120 120),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u98 Z2605 98),(R Z7027 u108 108),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3707,Z7636,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z164,(R Z4138 u84 84),Z164,Z164⟩,⟨Z1116,Z5275,Z1116,Z1116⟩,⟨(R u71 Z2007 71),(R Z6562 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2942 57),(R (R Z7195 u16 16) u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4459 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z5602,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2261,Z6799,Z2261,Z2261⟩,⟨(R u126 Z3303 126),(R Z7379 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4757 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1637,Z5737,Z1637,Z1637⟩,⟨(R u107 Z2440 107),Z6895,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3522,Z7515,Z3522,Z3522⟩⟩,⟨⟨(R Z913 u84 84),(R Z5066 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,(R Z6014 u108 108),Z1818,Z1818⟩,⟨Z2658,Z7066,Z2658,Z2658⟩,⟨Z3754,(R (R Z7693 u28 28) u108 108),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R Z7748 u28 28),(R u65 Z20 65)⟩,⟨Z983,(R (R (R Z5135 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨Z1863,Z6158,Z1863,Z1863⟩,⟨(R Z2713 u120 120),(R Z7097 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4208,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1158 71),(R (R Z5518 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,Z6734,Z2061,Z2061⟩,⟨Z3071,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4558,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R Z1496 u125 125),(R (R Z5640 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2336,(R Z6825 u108 108),Z2336,Z2336⟩,⟨Z3373,(R Z7421 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),Z4825,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5777,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2504,(R Z6941 u16 16),Z2504,Z2504⟩,⟨Z3595,(R Z7568 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,Z7780,(R u1 Z37 1)⟩,⟨(R u117 Z1056 117),(R Z5171 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1919,(R Z6363 u28 28),Z1919,Z1919⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z7133 u28 28) u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4380,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),Z5544,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6754 u28 28) u75 75),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7293 u16 16),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4640 u56 56) u120 120),Z548,Z548⟩,⟨Z1577,(R (R Z5684 u56 56) u120 120),Z1577,Z1577⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6851,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3433,(R Z7456 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R Z810 u78 78),Z4853,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u98 Z1751 98),Z5837,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2567,(R Z6996 u28 28),Z2567,Z2567⟩,⟨Z3647,Z7599,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R Z7838 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1095,(R (R Z5244 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1974,Z6486,Z1974,Z1974⟩,⟨(R u117 Z2862 117),(R Z7167 u108 108),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4420,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R (R Z5578 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z6782 u16 16),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨(R Z3234 u64 64),(R Z7339 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4699 u56 56) u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1595,Z5709,Z1595,Z1595⟩,⟨(R Z2426 u43 43),(R Z6879 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3498,Z7490,Z3498,Z3498⟩⟩,⟨⟨Z859,(R (R Z4891 u56 56) u120 120),Z859,Z859⟩,⟨(R Z1787 u43 43),(R (R Z5872 u56 56) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2620,(R Z7033 u108 108),Z2620,Z2620⟩,⟨Z3715,(R Z7650 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z185,(R Z4150 u84 84),Z185,Z185⟩,⟨Z1124,Z5292,Z1124,Z1124⟩,⟨(R u71 Z2016 71),Z6642,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),(R (R Z7200 u16 16) u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z386,Z4482,Z386,Z386⟩,⟨(R u91 Z1430 91),Z5609,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2267 u43 43),Z6804,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3318,Z7386,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z657 14),Z4771,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1641,(R (R Z5744 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2454,Z6899,Z2454,Z2454⟩,⟨Z3531,(R Z7524 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z917,(R Z5072 u84 84),Z917,Z917⟩,⟨Z1826,Z6031,Z1826,Z1826⟩,⟨(R Z2665 u123 123),(R Z7071 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3760,(R Z7701 u108 108),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,Z7718,(R u1 Z6 1)⟩,⟨(R u91 Z954 91),(R Z5108 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1837,Z6078,Z1837,Z1837⟩,⟨Z2674,(R Z7077 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R Z192 u84 84),(R Z4163 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1129,Z5301,Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z6694 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R Z7213 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4503 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),Z5616,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2318,Z6811,Z2318,Z2318⟩,⟨Z3328,(R Z7398 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z4781 u56 56) u120 120),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1650,Z5761,Z1650,Z1650⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6915 u75 75),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3547,Z7532,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R (R Z7755 u28 28) u108 108),(R u65 Z26 65)⟩,⟨(R Z995 u28 28),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1893,(R Z6190 u75 75),Z1893,Z1893⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7108 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4236,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1169 71),Z5526,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2078,Z6741,Z2078,Z2078⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7272 u75 75),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4568,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u126 Z1535 126),Z5653,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2346 u125 125),Z6834,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3384,(R Z7437 u16 16),Z3384,Z3384⟩⟩,⟨⟨Z791,(R (R Z4835 u56 56) u120 120),Z791,Z791⟩,⟨(R u65 Z1700 65),(R (R Z5786 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),(R Z6955 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3611,Z7582,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R Z7792 u108 108),(R u65 Z64 65)⟩,⟨(R u117 Z1067 117),(R Z5181 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1940,Z6406,Z1940,Z1940⟩,⟨(R u62 Z2792 62),(R Z7141 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4400,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5559,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2136,(R (R Z6760 u75 75) u108 108),Z2136,Z2136⟩,⟨(R u126 Z3204 126),(R Z7301 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4662 u56 56) u120 120),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1582,Z5691,Z1582,Z1582⟩,⟨(R u126 Z2388 126),(R Z6865 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,(R Z7472 u16 16),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z825 1),Z4861,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1756 98),(R (R Z5844 u56 56) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R Z2585 u34 34) u58 58),Z7016,(R (R Z2585 u34 34) u58 58),(R (R Z2585 u34 34) u58 58)⟩,⟨Z3665,Z7618,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4038 u56 56) u120 120),(R Z7849 u108 108),Z141⟩,⟨Z1104,Z5260,Z1104,Z1104⟩,⟨(R u7 Z1987 7),Z6510,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2868,(R Z7182 u75 75),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z344 7),Z4432,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1368 91),Z5588,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2254,(R (R Z6789 u16 16) u108 108),Z2254,Z2254⟩,⟨(R (R Z3259 u123 123) u125 125),(R Z7357 u28 28),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4723 u56 56) u120 120),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5716,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),Z6887,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3506,Z7499,Z3506,Z3506⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4902 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u107 Z1793 107),Z5974,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2643,(R Z7047 u75 75),Z2643,Z2643⟩,⟨Z3735,(R Z7678 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3818,Z7722,(R u1 Z13 1)⟩,⟨Z971,(R Z5116 u84 84),Z971,Z971⟩,⟨(R u98 Z1848 98),Z6118,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2681,Z7084,Z2681,Z2681⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5310 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,(R Z6716 u16 16),Z2041,Z2041⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7221 u75 75),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4523,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1476,Z5630,Z1476,Z1476⟩,⟨Z2323,Z6815,Z2323,Z2323⟩,⟨Z3351,(R (R Z7407 u16 16) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),Z4816,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1654,Z5767,Z1654,Z1654⟩,⟨Z2489,Z6930,Z2489,Z2489⟩,⟨Z3566,(R Z7548 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R Z7760 u28 28),(R u65 Z30 65)⟩,⟨(R Z1046 u53 53),(R Z5151 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1899,(R Z6322 u16 16),Z1899,Z1899⟩,⟨(R u117 Z2757 117),Z7122,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4248,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),Z5534,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u120 120),Z6745,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z7278 u75 75),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4586,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1555,Z5665,Z1555,Z1555⟩,⟨(R u62 Z2356 62),(R Z6841 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,(R (R Z7446 u16 16) u28 28),Z3390,Z3390⟩⟩,⟨⟨Z803,Z4841,Z803,Z803⟩,⟨(R u98 Z1740 98),Z5818,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u121 Z2542 121),(R Z6967 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,(R Z7590 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z3903 u84 84),Z7825,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1079,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1079,Z1079⟩,⟨(R u98 Z1955 98),Z6426,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u126 Z2815 126),Z7155,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4412 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5565,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2161 u34 34) u58 58),Z6772,(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R u126 Z3208 126),Z7309,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z586,(R (R Z4682 u56 56) u120 120),Z586,Z586⟩,⟨(R u91 Z1586 91),Z5696,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2403,(R Z6870 u108 108),Z2403,Z2403⟩,⟨Z3452,(R Z7477 u16 16),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z845 65),Z4867,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1760 98),Z5852,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u98 Z2596 98),Z7022,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3690,Z7625,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z161,Z4046,Z161,Z161⟩,⟨Z1113,Z5269,Z1113,Z1113⟩,⟨(R u7 Z1995 7),Z6530,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R (R Z7188 u16 16) u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4444,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5598,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2258,Z6795,Z2258,Z2258⟩,⟨(R u126 Z3293 126),(R Z7366 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z641,Z4732,Z641,Z641⟩,⟨Z1633,Z5732,Z1633,Z1633⟩,⟨Z2437,(R Z6891 u28 28),Z2437,Z2437⟩,⟨Z3517,(R Z7508 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z909,(R Z5062 u84 84),Z909,Z909⟩,⟨(R u107 Z1805 107),Z5994,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2651,(R Z7058 u28 28),Z2651,Z2651⟩,⟨Z3750,(R Z7690 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R Z7729 u108 108),(R u1 Z17 1)⟩,⟨Z977,(R Z5121 u84 84),Z977,Z977⟩,⟨(R u98 Z1856 98),Z6146,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2695,(R Z7091 u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4187 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z5510,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2054 u56 56),Z6725,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3019 57),(R Z7242 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z4543 u56 56) u120 120),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1487,(R (R Z5635 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2330,Z6820,Z2330,Z2330⟩,⟨Z3357,(R Z7416 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z733 71),Z4821,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1658,Z5773,Z1658,Z1658⟩,⟨(R Z2501 u108 108),(R (R Z6936 u16 16) u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3589,(R Z7561 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R (R Z7765 u28 28) u108 108),(R u65 Z34 65)⟩,⟨Z1051,(R Z5165 u84 84),Z1051,Z1051⟩,⟨(R u117 Z1905 117),Z6354,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7130 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4376,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1194,Z5540,Z1194,Z1194⟩,⟨(R u121 Z2115 121),(R Z6750 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7288 u75 75) u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4624,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1563,Z5671,Z1563,Z1563⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6846 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3427,(R (R Z7451 u16 16) u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z807 u78 78),Z4848,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u98 Z1746 98),(R (R Z5829 u56 56) u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6986,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3642,(R Z7594 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z4002,(R Z7833 u108 108),Z88⟩,⟨Z1088,(R (R Z5232 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u98 Z1963 98),Z6450,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7161,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4416,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5574 u56 56) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2185 u108 108),Z6777,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3231,Z7326,Z3231,Z3231⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4691,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R u91 Z1591 91),(R (R Z5705 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2415,Z6876,Z2415,Z2415⟩,⟨Z3489,(R (R Z7484 u16 16) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z853 65),Z4883,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1764 98),(R (R Z5861 u56 56) u120 120),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2608,Z7030,Z2608,Z2608⟩,⟨Z3708,Z7637,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z165,(R Z4140 u84 84),Z165,Z165⟩,⟨Z1118,Z5276,Z1118,Z1118⟩,⟨(R u71 Z2010 71),Z6574,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2943 57),(R (R Z7196 u16 16) u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4464,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z5603,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2262,Z6800,Z2262,Z2262⟩,⟨(R u126 Z3306 126),Z7381,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4760 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1638,(R (R Z5740 u56 56) u120 120),Z1638,Z1638⟩,⟨(R u107 Z2444 107),Z6896,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3524,Z7516,Z3524,Z3524⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5067 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1823,Z6018,Z1823,Z1823⟩,⟨(R Z2660 u123 123),(R Z7068 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3756,(R Z7695 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7749 u28 28),(R u65 Z21 65)⟩,⟨Z986,(R Z5138 u84 84),Z986,Z986⟩,⟨(R Z1869 u108 108),Z6162,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7101,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z270,Z4215,Z270,Z270⟩,⟨(R u71 Z1161 71),Z5519,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,Z6735,Z2067,Z2067⟩,⟨Z3079,(R Z7259 u75 75),Z3079,Z3079⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4559,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R Z1497 u125 125),(R (R Z5644 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2339,(R Z6829 u28 28),Z2339,Z2339⟩,⟨Z3375,(R Z7427 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),Z4827,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5778,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2505 u108 108),(R (R Z6942 u16 16) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3596,Z7572,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7782,(R u1 Z38 1)⟩,⟨(R u117 Z1058 117),(R Z5172 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z6374,Z1924,Z1924⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7134 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4382,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,Z5545,Z1210,Z1210⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6755 u75 75),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3200 126),(R Z7294 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z550,Z4642,Z550,Z550⟩,⟨(R Z1578 u27 27),Z5686,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u126 Z2377 126),(R Z6852 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3434,(R (R Z7457 u16 16) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z811,(R (R Z4856 u56 56) u120 120),Z811,Z811⟩,⟨(R u98 Z1752 98),Z5838,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2573,(R (R Z6997 u28 28) u108 108),Z2573,Z2573⟩,⟨Z3649,(R Z7601 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4018,(R Z7839 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1097 u30 30),Z5245,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1977,(R Z6494 u28 28),Z1977,Z1977⟩,⟨(R u117 Z2863 117),(R Z7168 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4427,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5579,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R Z6783 u16 16) u28 28),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨(R Z3235 u64 64),Z7346,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4700 u56 56) u120 120),Z599,Z599⟩,⟨(R u91 Z1597 91),Z5710,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2427 u43 43),Z6883,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3500,(R Z7491 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z864,Z4893,Z864,Z864⟩,⟨Z1788,Z5954,Z1788,Z1788⟩,⟨Z2623,(R (R Z7038 u16 16) u75 75),Z2623,Z2623⟩,⟨Z3725,Z7654,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4151 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1125,Z5293,Z1125,Z1125⟩,⟨(R u71 Z2018 71),Z6646,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),(R Z7204 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,Z4484,Z387,Z387⟩,⟨Z1439,Z5610,Z1439,Z1439⟩,⟨Z2295,Z6806,Z2295,Z2295⟩,⟨Z3319,(R Z7388 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z4772,(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1643,Z5746,Z1643,Z1643⟩,⟨Z2459,Z6900,Z2459,Z2459⟩,⟨Z3533,(R Z7525 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R Z938 u27 27),(R Z5102 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1827,Z6046,Z1827,Z1827⟩,⟨Z2666,(R (R Z7072 u16 16) u28 28),Z2666,Z2666⟩,⟨Z3762,Z7712,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39042 ok39042)
