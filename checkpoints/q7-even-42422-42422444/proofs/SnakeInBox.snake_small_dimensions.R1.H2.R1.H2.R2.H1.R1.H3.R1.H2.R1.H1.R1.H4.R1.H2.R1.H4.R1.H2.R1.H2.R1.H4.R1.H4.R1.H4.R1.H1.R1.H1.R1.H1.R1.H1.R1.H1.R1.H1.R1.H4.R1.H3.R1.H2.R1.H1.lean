import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s19713 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117009263874179124) (lf 155653) (lf 155653)) (node (lf 12027664488512367419458) (lf 891795194289274902) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 13355992209000642732106) (lf 123154362794070)) (node (node (lf 139277) (lf 8486457149184428113996) (lf 139277) (lf 139277)) (node (lf 12396644407632502292496) (lf 7305703374689027883040) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 13872496543863466164312) (lf 15033171992)) (node (node (lf 2214846487) (lf 125352782102614) (lf 2214846487) (lf 2214846487)) (node (lf 136354476007636) (lf 8781695105466144456742) (lf 136354476007636) (lf 136354476007636)) (lf 3195163) (lf 119857237147676)) (node (node (lf 59926672416805) (lf 7674521151578461880332) (lf 59926672416805) (lf 59926672416805)) (lf 6913040483) (lf 3506533) (lf 1053936877918748716))) (node (node (node (lf 873787397950718084) (lf 1117015860944044084) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58829979623499) (lf 6494001593950499291158) (lf 58829979623499) (lf 58829979623499)) (lf 15906676909) (lf 94560953106456)) (node (node (lf 936845490254913676) (lf 8634085144969901506636) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 14295916739) (lf 8560226086891635212320) (lf 14295916739) (lf 14295916739)) (lf 9445854496202495295672) (lf 1008892084880736284)) (node (node (lf 123156108116112) (lf 1053962168028708954) (lf 123156108116112) (lf 123156108116112)) (node (lf 6241869901) (lf 999907981276201030) (lf 6241869901) (lf 6241869901)) (lf 3457325) (lf 94566456066088)) (node (node (lf 7449468967) (lf 5903633724897170210836) (lf 7449468967) (lf 7449468967)) (lf 13134604255219359170596) (lf 3187075) (lf 8634031084182186917932))) (node (node (node (lf 4899282961) (lf 704576) (lf 4899282961) (lf 4899282961)) (node (lf 14027432139) (lf 8191246163922941165590) (lf 14027432139) (lf 14027432139)) (lf 974899) (lf 125351036878872)) (node (node (lf 116558702747794) (lf 14227783764) (lf 116558702747794) (lf 116558702747794)) (node (lf 1098997070630109332) (lf 891813892295540772) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195139) (lf 981870486713958428)) (node (node (lf 55528894341157) (lf 15301853284) (lf 55528894341157) (lf 55528894341157)) (node (lf 15034212570) (lf 8191291226307494019142) (lf 15034212570) (lf 15034212570)) (lf 3227975) (lf 589864)) (node (node (lf 1515687) (lf 8781370836397368541204) (lf 1515687) (lf 1515687)) (lf 128108608643239) (lf 9059893259) (lf 1026915281496997932))) (node (node (node (lf 95118293049477) (lf 14227767368) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449862223) (lf 891809487940616218) (lf 7449862223) (lf 7449862223)) (lf 958549) (lf 1008922871206674456)) (node (node (lf 5972959257) (lf 9150639019429028773972) (lf 5972959257) (lf 5972959257)) (node (lf 53332287348761) (lf 891813892429758502) (lf 53332287348761) (lf 53332287348761)) (lf 3293453) (lf 8633995046589074866204)) (node (node (lf 2751782949) (lf 792723702625468452) (lf 2751782949) (lf 2751782949)) (lf 123710025179345) (lf 3359063) (lf 16643981352)) (node (node (lf 14295867587) (lf 891813891221798932) (lf 14295867587) (lf 14295867587)) (lf 66527500755017) (lf 9060286504) (lf 8456306740)))) (node (node (node (node (lf 548899) (lf 125351037157428) (lf 548899) (lf 548899)) (node (lf 1035941177349128326) (lf 7305631311597431685142) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1071986469458690250) (lf 1117015861950873696)) (node (node (lf 270353) (lf 954875279644983372) (lf 270353) (lf 270353)) (node (lf 123159329751244) (lf 972878685319921696) (lf 123159329751244) (lf 123159329751244)) (lf 141303956299961) (lf 125352782102552)) (node (node (lf 6375596055) (lf 1117021358502264918) (lf 6375596055) (lf 6375596055)) (node (lf 136354476007636) (lf 1044936280431722544) (lf 136354476007636) (lf 136354476007636)) (lf 3440925) (lf 123155772080156)) (node (node (lf 11068532859376786243596) (lf 828753600296828940) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 15772459235) (lf 3457387) (lf 1053936877918814252))) (node (node (node (lf 1409392645) (lf 15435874356) (lf 1409392645) (lf 1409392645)) (node (lf 129206509478091) (lf 7969741119849947774998) (lf 129206509478091) (lf 129206509478091)) (lf 69826438324327) (lf 123151745089560)) (node (node (lf 10134659219) (lf 8634103159368411021388) (lf 10134659219) (lf 10134659219)) (node (lf 981901281160872082) (lf 8560289137286418513952) (lf 981901281160872082) (lf 981901281160872082)) (lf 1007725) (lf 774704901304713244)) (node (node (lf 3422871587) (lf 126458870415456) (lf 3422871587) (lf 3422871587)) (node (lf 6510321693) (lf 1044946176573243466) (lf 6510321693) (lf 6510321693)) (lf 3424565) (lf 5771788328)) (node (node (lf 35737416605737) (lf 7674521155976508391444) (lf 35737416605737) (lf 35737416605737)) (lf 15369789605) (lf 3416479) (lf 1053936877918928940))) (node (node (node (lf 1188989886728896516) (lf 1053965465221333056) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 14027432077) (lf 8191291199919214952470) (lf 14027432077) (lf 14027432077)) (lf 811091) (lf 5771886616)) (node (node (lf 47830836387863) (lf 8486484175180238897236) (lf 47830836387863) (lf 47830836387863)) (node (lf 47834326425623) (lf 1044936279626416164) (lf 47834326425623) (lf 47834326425623)) (lf 3350935) (lf 10469408796)) (node (node (lf 94569074278532) (lf 1117019159881777254) (lf 94569074278532) (lf 94569074278532)) (node (lf 1843297) (lf 8560289158177139441734) (lf 1843297) (lf 1843297)) (lf 3195211) (lf 14227767336)) (node (node (lf 2031801) (lf 7305649324896429572116) (lf 2031801) (lf 2031801)) (lf 135805324288199) (lf 85770966892568) (lf 1053936879261270060))) (node (node (node (lf 918820095555379332) (lf 704584) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040730831) (lf 936857579513495578) (lf 16040730831) (lf 16040730831)) (lf 2007253) (lf 119852807929880)) (node (node (lf 18143888236565) (lf 1117009264277127252) (lf 18143888236565) (lf 18143888236565)) (node (lf 53332287332425) (lf 999900283486847014) (lf 53332287332425) (lf 53332287332425)) (lf 3260687) (lf 8412670146501176623132)) (node (node (lf 7046766631) (lf 1103500669249847366) (lf 7046766631) (lf 7046766631)) (lf 123710025113761) (lf 3359067) (lf 954857684640104492)) (node (node (lf 14295867525) (lf 7453376399873705295892) (lf 14295867525) (lf 14295867525)) (lf 66527500738601) (lf 123154362794024) (lf 1008918473160097844)))) (node (node (node (node (lf 1335429) (lf 8456421428) (lf 1335429) (lf 1335429)) (node (lf 57729796874311) (lf 8560009908611962896406) (lf 57729796874311) (lf 57729796874311)) (lf 7315742765) (lf 85765396856856)) (node (node (lf 5436088337) (lf 1117004865827684428) (lf 5436088337) (lf 5436088337)) (node (lf 123159329734800) (lf 7674737335355692335136) (lf 123159329734800) (lf 123159329734800)) (lf 141303956185305) (lf 16643981336)) (node (node (lf 53330676293661) (lf 136347898544214) (lf 53330676293661) (lf 53330676293661)) (node (lf 122610245066955) (lf 8191246178216592326704) (lf 122610245066955) (lf 122610245066955)) (lf 3277089) (lf 126454307012636)) (node (node (lf 15906218149) (lf 1044936278015803404) (lf 15906218149) (lf 15906218149)) (lf 15504007363) (lf 3252619) (lf 8265060173910305767468))) (node (node (node (lf 1155205) (lf 16643981364) (lf 1155205) (lf 1155205)) (node (lf 981897982156300482) (lf 7674638250666331865110) (lf 981897982156300482) (lf 981897982156300482)) (lf 131407344877774) (lf 94562832187416)) (node (node (lf 29139004497941) (lf 9150639015030982262860) (lf 29139004497941) (lf 29139004497941)) (node (lf 102762974726248130400632852) (lf 7969741127546529169444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17181868268) (lf 774704903586414620)) (node (node (lf 15235063971) (lf 136354475212896) (lf 15235063971) (lf 15235063971)) (node (lf 1826911) (lf 1071971072872398928) (lf 1826911) (lf 1826911)) (lf 3350935) (lf 136347495333928)) (node (node (lf 1450156) (lf 6051252713483388846100) (lf 1450156) (lf 1450156)) (lf 1892455) (lf 3539325) (lf 8634058105779951190060))) (node (node (node (lf 614411) (lf 15704342592) (lf 614411) (lf 614411)) (node (lf 5436465227) (lf 8781623039076013375510) (lf 5436465227) (lf 5436465227)) (lf 2007267) (lf 524312)) (node (node (lf 10134634630) (lf 981901275455766612) (lf 10134634630) (lf 10134634630)) (node (lf 103367511432038939215151126) (lf 7969930278730879074340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211529) (lf 1035913683047809052)) (node (node (lf 1026915284114751620) (lf 16644030584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53332689952801) (lf 8560262142076933308496) (lf 53332689952801) (lf 53332689952801)) (lf 3244369) (lf 1026943867054456872)) (node (node (lf 5033746499) (lf 828753600833699860) (lf 5033746499) (lf 5033746499)) (lf 131407143297191) (lf 9060286488) (lf 125351036977204))) (node (node (node (lf 385055) (lf 15435874376) (lf 385055) (lf 385055)) (node (lf 14966972615) (lf 6493992592248802672672) (lf 14966972615) (lf 14966972615)) (lf 8121147479) (lf 704536)) (node (node (lf 10478164982626875768844) (lf 1117012562409111638) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 48933972287513) (lf 7969885243834116915238) (lf 48933972287513) (lf 48933972287513)) (lf 3227925) (lf 9150539909450900865052)) (node (node (lf 7046832169) (lf 5903624713299868942348) (lf 7046832169) (lf 7046832169)) (lf 141302345441441) (lf 3375457) (lf 11543150636)) (node (node (lf 116561924341892) (lf 8560181044298291658772) (lf 116561924341892) (lf 116561924341892)) (lf 136355080093924) (lf 94567060389932) (lf 1117004865827602484)))) (node (node (node (node (lf 1597575) (lf 119855223881780) (lf 1597575) (lf 1597575)) (node (lf 5973352521) (lf 828752501456273430) (lf 5973352521) (lf 5973352521)) (lf 15906726117) (lf 1026906483658555416)) (node (node (lf 14026940557) (lf 8634058123372137234508) (lf 14026940557) (lf 14026940557)) (node (lf 6107619411) (lf 7674755349754201849888) (lf 6107619411) (lf 6107619411)) (lf 9445854497302812360920) (lf 85765396955164)) (node (node (lf 123705863938193) (lf 1026940570264436826) (lf 123705863938193) (lf 123705863938193)) (node (lf 14698561738) (lf 8191327243009885143088) (lf 14698561738) (lf 14698561738)) (lf 3211559) (lf 94562295316520)) (node (node (lf 130303739076749) (lf 8191246158425383026700) (lf 130303739076749) (lf 130303739076749)) (lf 1876069) (lf 3449251) (lf 9150503889449974857772))) (node (node (node (lf 1237127) (lf 112158642372672) (lf 1237127) (lf 1237127)) (node (lf 1679437) (lf 1044936278686892054) (lf 1679437) (lf 1679437)) (lf 958563) (lf 11543085080)) (node (node (lf 83418980732527781374738436) (lf 981901273039814740) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14564368595) (lf 7305703376888051138596) (lf 14564368595) (lf 14564368595)) (lf 1720444884832075870) (lf 774704906270769180)) (node (node (lf 1351717) (lf 128658162139236) (lf 1351717) (lf 1351717)) (node (lf 69825498701911) (lf 1071984267011932264) (lf 69825498701911) (lf 69825498701911)) (lf 3506497) (lf 125351036977192)) (node (node (lf 1387172460461703204) (lf 7305631310497920057364) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 61029808136231) (lf 3441023) (lf 123156845821996))) (node (node (node (lf 81000833945388945089052676) (lf 112155958018120) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 5302214727) (lf 1044923081459761178) (lf 5302214727) (lf 5302214727)) (lf 1859795) (lf 128649974579224)) (node (node (lf 5972893719) (lf 1026937271729553492) (lf 5972893719) (lf 5972893719)) (node (lf 66526426882133) (lf 828759099599880230) (lf 66526426882133) (lf 66526426882133)) (lf 3326217) (lf 10469572636)) (node (node (lf 1324114368627269666) (lf 936830094608564244) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 12986944728738600517664) (lf 3424597) (lf 1117018059967332392)) (node (node (lf 1859779) (lf 828759098391920660) (lf 1859779) (lf 1859779)) (lf 9076843046387410583718) (lf 125353386082328) (lf 119852807815220))) (node (node (node (lf 1695889) (lf 1032264) (lf 1695889) (lf 1695889)) (node (lf 1712209) (lf 828753601639006240) (lf 1712209) (lf 1712209)) (lf 16712130791) (lf 119855223881752)) (node (node (lf 10738704524) (lf 15033172054) (lf 10738704524) (lf 10738704524)) (node (lf 66526963769369) (lf 8191291208715307974694) (lf 66526963769369) (lf 66526963769369)) (lf 3277079) (lf 1053928081825906716)) (node (node (lf 1925283) (lf 7453151215494289850380) (lf 1925283) (lf 1925283)) (lf 1153045214564909216) (lf 3514795) (lf 918828887084367916)) (node (node (lf 1630279) (lf 8560226080294565445652) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 9060401224) (lf 1026937269984591924))))) (node (node (node (node (node (lf 286725) (lf 116556688949300) (lf 286725) (lf 286725)) (node (lf 12027736546106405347394) (lf 6051252714582900473878) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 13355992207901063921738) (lf 1106006)) (node (node (lf 2214731789) (lf 8634031101774372962380) (lf 2214731789) (lf 2214731789)) (node (lf 12396644407632502259728) (lf 7969786161343779700768) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1693419988264583272) (lf 123153758814232)) (node (node (lf 6375612447) (lf 15435874390) (lf 6375612447) (lf 6375612447)) (node (lf 15034163412) (lf 891813893100847152) (lf 15034163412) (lf 15034163412)) (lf 3244315) (lf 8412724189696705167388)) (node (node (lf 59926672416781) (lf 7969669056758351577100) (lf 59926672416781) (lf 59926672416781)) (lf 7181475939) (lf 3539301) (lf 11543248940))) (node (node (node (lf 106501) (lf 15301640244) (lf 106501) (lf 106501)) (node (lf 99739700883462732043010058) (lf 828753600967917590) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906480301) (lf 3489988632)) (node (node (lf 1543675923) (lf 123158993305676) (lf 1543675923) (lf 1543675923)) (node (lf 14295916691) (lf 8191327234213792120864) (lf 14295916691) (lf 14295916691)) (lf 1040507) (lf 1026906483658653724)) (node (node (lf 15033704592) (lf 136354072559706) (lf 15033704592) (lf 15033704592)) (node (lf 6241869853) (lf 1044943977549987910) (lf 6241869853) (lf 6241869853)) (lf 3178801) (lf 4295393320)) (node (node (lf 1450033) (lf 6124994653782087483412) (lf 1450033) (lf 1450033)) (lf 13134604257418382426148) (lf 3219847) (lf 116559775957036))) (node (node (node (lf 4899282969) (lf 14630469696) (lf 4899282969) (lf 4899282969)) (node (lf 15906480331) (lf 8560181045397803286550) (lf 15906480331) (lf 15906480331)) (lf 1007715) (lf 426008)) (node (node (lf 116558232961156) (lf 1117009263874195540) (lf 116558232961156) (lf 116558232961156)) (node (lf 52232775721031) (lf 936849888569327652) (lf 52232775721031) (lf 52232775721031)) (lf 3252619) (lf 1008892084880834588)) (node (node (lf 88255274378863047984037892) (lf 128658296356966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 123160269373646) (lf 8560226107782356140102) (lf 123160269373646) (lf 123160269373646)) (lf 3260743) (lf 954875276826345512)) (node (node (lf 1515671) (lf 6125057704176870785044) (lf 1515671) (lf 1515671)) (lf 135805726957799) (lf 9060024331) (lf 126455380754476))) (node (node (node (lf 112711552835717) (lf 119852807929928) (lf 112711552835717) (lf 112711552835717)) (node (lf 14027448523) (lf 114361557975066) (lf 14027448523) (lf 14027448523)) (lf 958517) (lf 1026937269984591896)) (node (node (lf 10404098780955983101962) (lf 1053958869493825620) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 66526426882121) (lf 909828290939273254) (lf 66526426882121) (lf 66526426882121)) (lf 3162383) (lf 112160655638556)) (node (node (lf 57727112241189) (lf 101166210785318) (lf 57727112241189) (lf 57727112241189)) (lf 141302345490649) (lf 3424599) (lf 1032232)) (node (node (lf 15369609411) (lf 936849887495585812) (lf 15369609411) (lf 15369609411)) (lf 66527500754985) (lf 112159246352424) (lf 954875276826345524)))) (node (node (node (node (lf 9518817198302440800260) (lf 128649974693940) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 126457193447558) (lf 7674566193072293806102) (lf 126457193447558) (lf 126457193447558)) (lf 1941613) (lf 16644104312)) (node (node (lf 401425) (lf 1008918473160179788) (lf 401425) (lf 401425)) (node (lf 1008921229322190992) (lf 999900283084193824) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 136905775456473) (lf 15435874328)) (node (node (lf 1318945) (lf 128651317035094) (lf 1318945) (lf 1318945)) (node (lf 1794139) (lf 1071957878195994672) (lf 1794139) (lf 1794139)) (lf 3522845) (lf 125354795368476)) (node (node (lf 11879686309) (lf 7305658327697637818380) (lf 11879686309) (lf 11879686309)) (lf 15369789635) (lf 3285391) (lf 11543314476))) (node (node (node (lf 2483134469) (lf 15704342580) (lf 2483134469) (lf 2483134469)) (node (lf 129206375243971) (lf 8191102048734865047574) (lf 129206375243971) (lf 129206375243971)) (lf 61030076833839) (lf 327704)) (node (node (lf 14161191059) (lf 125358016593996) (lf 14161191059) (lf 14161191059)) (node (lf 1744981) (lf 6494001601647080685604) (lf 1744981) (lf 1744981)) (lf 893021) (lf 774704902646890524)) (node (node (lf 6644097059) (lf 128657893703776) (lf 6644097059) (lf 6644097059)) (node (lf 6241820749) (lf 972891881070067792) (lf 6241820749) (lf 6241820749)) (lf 3473717) (lf 123151745187880)) (node (node (lf 91880723694654925561987088) (lf 7969669061156398088212) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15906709733) (lf 3441021) (lf 11543429164))) (node (node (node (lf 1188989886728962064) (lf 15033172032) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 130306155323533) (lf 8560226081394077073430) (lf 130306155323533) (lf 130306155323533)) (lf 811059) (lf 125351036977176)) (node (node (lf 1252017190694215698) (lf 8634058127770183745620) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 52232641372183) (lf 7674737337554715590692) (lf 52232641372183) (lf 52232641372183)) (lf 3514795) (lf 85770363109404)) (node (node (lf 125355869642914) (lf 136355146301546) (lf 125355869642914) (lf 125355869642914)) (node (lf 53332690051161) (lf 8191291228506517274698) (lf 53332690051161) (lf 53332690051161)) (lf 3244363) (lf 116556688949288)) (node (node (lf 21475369008) (lf 7674584206371291693076) (lf 21475369008) (lf 21475369008)) (lf 135805324288167) (lf 9060024344) (lf 136350985551916))) (node (node (node (lf 918828891648401540) (lf 14630469704) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 13893198023) (lf 1044943972181000218) (lf 13893198023) (lf 13893198023)) (lf 2023543) (lf 123151745466392)) (node (node (lf 18143888236557) (lf 1008926169741606998) (lf 18143888236557) (lf 18143888236557)) (node (lf 66526963769429) (lf 1044936279760633894) (lf 66526963769429) (lf 66526963769429)) (lf 3293455) (lf 8486457122796149047324)) (node (node (lf 3288670245) (lf 1071967769841221706) (lf 3288670245) (lf 3288670245)) (lf 141302345490593) (lf 3391835) (lf 94563771777068)) (node (node (lf 15369609349) (lf 7674737328758622568468) (lf 15369609349) (lf 15369609349)) (lf 57731139051561) (lf 1105960) (lf 1035940071326974004)))) (node (node (node (node (lf 1597573) (lf 1053962166686400564) (lf 1597573) (lf 1597573)) (node (lf 5436416071) (lf 8781370837496880168982) (lf 5436416071) (lf 5436416071)) (lf 7315693645) (lf 954848888546885656)) (node (node (lf 5436219409) (lf 112158642454604) (lf 5436219409) (lf 5436219409)) (node (lf 1728595) (lf 7969885240535582031904) (lf 1728595) (lf 1728595)) (lf 141303956185273) (lf 1032216)) (node (node (lf 53330676293657) (lf 8634085152666482901082) (lf 53330676293657) (lf 53330676293657)) (node (lf 122060489244874) (lf 8560181059691454447664) (lf 122060489244874) (lf 122060489244874)) (lf 3326241) (lf 128653330300956)) (node (node (lf 15906218125) (lf 7453376395475658784780) (lf 15906218125) (lf 15906218125)) (lf 15504007331) (lf 3375481) (lf 8412634126500250615852))) (node (node (node (lf 11074183301) (lf 1032244) (lf 11074183301) (lf 11074183301)) (node (lf 1053955576194228418) (lf 7969786155846221561878) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 16040935630) (lf 918828887084204056)) (node (node (lf 46731190542357) (lf 136353133035596) (lf 46731190542357) (lf 46731190542357)) (node (lf 12544308436063486623764) (lf 8560036937906308562980) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 14093884496544902529118) (lf 8043555121041219354652)) (node (node (lf 1368227) (lf 15033417824) (lf 1368227) (lf 1368227)) (node (lf 53332690034775) (lf 999917876880851032) (lf 53332690034775) (lf 53332690034775)) (lf 3375425) (lf 8456142888)) (node (node (lf 11879678096) (lf 6125039689778361270292) (lf 11879678096) (lf 11879678096)) (lf 61029942616135) (lf 3359103) (lf 119858310889516))) (node (node (node (lf 1155085) (lf 16643981376) (lf 1155085) (lf 1155085)) (node (lf 5436465223) (lf 8560289131788860375062) (lf 5436465223) (lf 5436465223)) (lf 2007251) (lf 5771952152)) (node (node (lf 18143619768341) (lf 123159530176596) (lf 18143619768341) (lf 18143619768341)) (node (lf 1777753) (lf 8191327236412815376420) (lf 1777753) (lf 1777753)) (lf 3227913) (lf 1053928081825726492)) (node (node (lf 125355869642884) (lf 1103490769752735756) (lf 125355869642884) (lf 125355869642884)) (node (lf 53332555800609) (lf 8560289163674697580624) (lf 53332555800609) (lf 53332555800609)) (lf 3342673) (lf 15033172008)) (node (node (lf 1630403) (lf 7305658332095684329492) (lf 1630403) (lf 1630403)) (lf 135805189808295) (lf 116557292929048) (lf 524340))) (node (node (node (lf 647199) (lf 15704342600) (lf 647199) (lf 647199)) (node (lf 16040714439) (lf 7305649331493499338784) (lf 16040714439) (lf 16040714439)) (lf 8523800679) (lf 8456421400)) (node (node (lf 88521223348365) (lf 119855223881814) (lf 88521223348365) (lf 88521223348365)) (node (lf 66526426865689) (lf 8191246172719034187814) (lf 66526426865689) (lf 66526426865689)) (lf 3162391) (lf 954848891365916700)) (node (node (lf 1417379) (lf 6124985642184786214924) (lf 1417379) (lf 1417379)) (lf 141302345375905) (lf 3408225) (lf 1116987273641361452)) (node (node (lf 125358017364100) (lf 7674755343157132083220) (lf 125358017364100) (lf 125358017364100)) (lf 15638249700) (lf 9060286516) (lf 116554004594740)))) (node (node (node (node (lf 1335443) (lf 1026943867054456884) (lf 1335443) (lf 1335443)) (node (lf 7047094345) (lf 7305649325995941199894) (lf 7047094345) (lf 7047094345)) (lf 15906726093) (lf 1035913683047514136)) (node (node (lf 11879587985) (lf 119860458373196) (lf 11879587985) (lf 11879587985)) (node (lf 5839151171) (lf 8560199065293870940192) (lf 5839151171) (lf 5839151171)) (lf 9445854497302812360888) (lf 85766202261532)) (node (node (lf 10805805200) (lf 126458467762266) (lf 10805805200) (lf 10805805200)) (node (lf 122060489244874) (lf 8560262124484747264048) (lf 122060489244874) (lf 122060489244874)) (lf 3227943) (lf 1008900880973791272)) (node (node (lf 1062946280693858444) (lf 8560181039900245147660) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 59930430971941) (lf 3473785) (lf 954857684774584364))) (node (node (node (lf 1368199) (lf 116554004594752) (lf 1368199) (lf 1368199)) (node (lf 44535388921869) (lf 7453376400973216923670) (lf 44535388921869) (lf 44535388921869)) (lf 1007735) (lf 112155286732824)) (node (node (lf 117108525670547) (lf 1008922871206690900) (lf 117108525670547) (lf 117108525670547)) (node (lf 119311307530389) (lf 7674638258362913259556) (lf 119311307530389) (lf 119311307530389)) (lf 17249018081) (lf 85766202359836)) (node (node (lf 29140078370853) (lf 9150639028225121796196) (lf 29140078370853) (lf 29140078370853)) (node (lf 69825364451415) (lf 7969903275824812474438) (lf 69825364451415) (lf 69825364451415)) (lf 3522881) (lf 524328)) (node (node (lf 1387172460461703188) (lf 7674566191972782178324) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 108203214782563847118798918) (lf 3473791) (lf 8634103141776224976940))) (node (node (node (lf 81000834017446539126980612) (lf 1053954470104891464) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6375989323) (lf 891802890870751258) (lf 6375989323) (lf 6375989323)) (lf 135256306630866) (lf 589848)) (node (node (lf 2214797333) (lf 8634112170965712289876) (lf 2214797333) (lf 2214797333)) (node (lf 48934106603545) (lf 7305703377987562766374) (lf 48934106603545) (lf 48934106603545)) (lf 3178765) (lf 7822338307344378200092)) (node (node (lf 15503515811) (lf 1103490770423824406) (lf 15503515811) (lf 15503515811)) (lf 12986944728738600452128) (lf 3473749) (lf 125352782102568)) (node (node (lf 13624729795) (lf 7305703368091958116372) (lf 13624729795) (lf 13624729795)) (lf 9076870067985174806694) (lf 1105944) (lf 128649974579252))) (node (node (node (lf 1695879) (lf 954875276960628812) (lf 1695879) (lf 1695879)) (node (lf 53331750395977) (lf 7305658338692754096160) (lf 53331750395977) (lf 53331750395977)) (lf 2040055) (lf 1026943867054456856)) (node (node (lf 10537304204) (lf 1117015860944044118) (lf 10537304204) (lf 10537304204)) (node (lf 66526426767385) (lf 8560226090190170095654) (lf 66526426767385) (lf 66526426767385)) (lf 3293463) (lf 10469687324)) (node (node (lf 15704883362) (lf 7674512144379207122956) (lf 15704883362) (lf 15704883362)) (lf 1153045214564843680) (lf 3391845) (lf 954857684640202796)) (node (node (lf 47834058006599) (lf 8191327227616722354196) (lf 47834058006599) (lf 47834058006599)) (lf 61030211084363) (lf 123154362794056) (lf 1035944469373550644))))) (node (node (node (node (node (lf 286739) (lf 119852807929908) (lf 286739) (lf 286739)) (node (lf 12027736550504854511682) (lf 6493974572352735019030) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 15906726091) (lf 136348502523990)) (node (node (lf 3288473613) (lf 116561923440716) (lf 3288473613) (lf 3288473613)) (node (lf 123709085573325) (lf 891813892027105312) (lf 123709085573325) (lf 123709085573325)) (lf 1693419988264583256) (lf 1035953265466703896)) (node (node (lf 2080595991) (lf 126452293746774) (lf 2080595991) (lf 2080595991)) (node (lf 16644776148) (lf 936849889374634032) (lf 16644776148) (lf 16644776148)) (lf 3277083) (lf 8486511165991677591580)) (node (node (lf 59926403915789) (lf 891789696731136012) (lf 59926403915789) (lf 59926403915789)) (lf 7181492323) (lf 3457383) (lf 954857684640268332))) (node (node (node (lf 172037) (lf 1117018059967332404) (lf 172037) (lf 172037)) (node (lf 99740291179273090748661770) (lf 7305658333195195957270) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1067481769849749676) (lf 4295295000)) (node (node (lf 1812111379) (lf 9150593979034708475980) (lf 1812111379) (lf 1812111379)) (node (lf 14698569923) (lf 8560262115688654241824) (lf 14698569923) (lf 14698569923)) (lf 1007723) (lf 1035913683047612444)) (node (node (lf 1335331) (lf 14630764634) (lf 1335331) (lf 1335331)) (node (lf 6510321749) (lf 1071965575314260038) (lf 6510321749) (lf 6510321749)) (lf 3309873) (lf 112155286732840)) (node (node (lf 35737416622125) (lf 828744804740546580) (lf 35737416622125) (lf 35737416622125)) (lf 13134604257418583777316) (lf 3375485) (lf 981879282807259180))) (node (node (node (lf 1188972293469110276) (lf 1026943867054456896) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 13758980237) (lf 7674755344256643710998) (lf 13758980237) (lf 13758980237)) (lf 1007699) (lf 8456142872)) (node (node (lf 954848892909928580) (lf 116556688965716) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 52232775720983) (lf 972878685588357156) (lf 52232775720983) (lf 52232775720983)) (lf 3260675) (lf 1026906483658752028)) (node (node (lf 125905692565667) (lf 136354877866086) (lf 125905692565667) (lf 125905692565667)) (node (lf 15034212558) (lf 8191327255104513048646) (lf 15034212558) (lf 15034212558)) (lf 3342663) (lf 1008918473160097832)) (node (node (lf 1368215) (lf 6493992585651732906004) (lf 1368215) (lf 1368215)) (lf 131407277777095) (lf 9060401163) (lf 128654404042796))) (node (node (node (lf 112711552966797) (lf 123151745466440) (lf 112711552966797) (lf 112711552966797)) (node (lf 14027448519) (lf 118759604551706) (lf 14027448519) (lf 14027448519)) (lf 2040053) (lf 1053958868151468056)) (node (node (lf 85232590831888008332066826) (lf 136353669906516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48934106505241) (lf 936849888703545382) (lf 48934106505241) (lf 48934106505241)) (lf 3211535) (lf 918820094346887196)) (node (node (lf 3288670247) (lf 134702523793446) (lf 3288670247) (lf 3288670247)) (lf 123710025179297) (lf 3178841) (lf 94562295382060)) (node (node (lf 15369674947) (lf 972878684514615316) (lf 15369674947) (lf 15369674947)) (lf 57731273269289) (lf 116557292929064) (lf 112155958018100)))) (node (node (node (node (lf 1106053) (lf 704564) (lf 1106053) (lf 1106053)) (node (lf 1035941177349128326) (lf 7969714098252183502870) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7315742821) (lf 85764591550488)) (node (node (lf 663569) (lf 1053954470104973388) (lf 663569) (lf 663569)) (node (lf 114912791199888) (lf 1044936279357980704) (lf 114912791199888) (lf 114912791199888)) (lf 136905775456441) (lf 15704342552)) (node (node (lf 35736342732825) (lf 16643981398) (lf 35736342732825) (lf 35736342732825)) (node (lf 52232909840411) (lf 7674737344151785357360) (lf 52232909840411) (lf 52232909840411)) (lf 3178785) (lf 1026906485403975708)) (node (node (lf 11879686285) (lf 7305703363693911605260) (lf 11879686285) (lf 11879686285)) (lf 15369789603) (lf 3482023) (lf 7822338316140471222316))) (node (node (node (lf 10000375941) (lf 1117021358502264884) (lf 10000375941) (lf 10000375941)) (node (lf 129207314784459) (lf 828759098526138390) (lf 129207314784459) (lf 129207314784459)) (lf 131407411994831) (lf 94561490010136)) (node (node (lf 14161207443) (lf 126457528238156) (lf 14161207443) (lf 14161207443)) (node (lf 51133264076821) (lf 828753601907441700) (lf 51133264076821) (lf 51133264076821)) (lf 1711434936395595868) (lf 7527046286976412385308)) (node (node (lf 11208532131) (lf 9150639026026098540640) (lf 11208532131) (lf 11208532131)) (node (lf 6241820701) (lf 999913478834339920) (lf 6241820701) (lf 6241820701)) (lf 3506485) (lf 125351036878888)) (node (node (lf 11215841098488869093392) (lf 8559964871516177481748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15638241445) (lf 3473789) (lf 1116987273641639980))) (node (node (node (lf 106507) (lf 15301640256) (lf 106507) (lf 106507)) (node (lf 15906480269) (lf 8191327228716233981974) (lf 15906480269) (lf 15906480269)) (lf 679987) (lf 126450682822680)) (node (node (lf 10256777031044749778962) (lf 119860995244116) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 65426780905495) (lf 7969885242734605287460) (lf 65426780905495) (lf 65426780905495)) (lf 3383707) (lf 85767678853148)) (node (node (lf 1026915284114751620) (lf 15704506474) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53332690018385) (lf 8560262138778398425162) (lf 53332690018385) (lf 53332690018385)) (lf 3457357) (lf 704552)) (node (node (lf 21475368992) (lf 7969732111551181389844) (lf 21475368992) (lf 21475368992)) (lf 128108608413863) (lf 94567060045848) (lf 11543756844))) (node (node (node (lf 918828892453707908) (lf 15033172040) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 14966972619) (lf 1044953867785797658) (lf 14966972619) (lf 14966972619)) (lf 8523817079) (lf 125351037157400)) (node (node (lf 15944730714125) (lf 1026940568519524438) (lf 15944730714125) (lf 15944730714125)) (node (lf 53332287332377) (lf 1071957877524906022) (lf 53332287332377) (lf 53332287332377)) (lf 3326223) (lf 8634031075386093895708)) (node (node (lf 57727649128485) (lf 1103500669920936016) (lf 57727649128485) (lf 57727649128485)) (lf 141302345441489) (lf 3490139) (lf 1008900880973856812)) (node (node (lf 15369674885) (lf 7969885233938512265236) (lf 15369674885) (lf 15369674885)) (lf 66527500509225) (lf 136348502523944) (lf 1053954470104891444)))) (node (node (node (node (lf 1204359) (lf 14630469684) (lf 1204359) (lf 1204359)) (node (lf 5973286983) (lf 6125057705276382412822) (lf 5973286983) (lf 5973286983)) (lf 7315693613) (lf 85767678558232)) (node (node (lf 10805715085) (lf 8265123241897275113548) (lf 10805715085) (lf 10805715085)) (node (lf 5839167571) (lf 8191246169420499304480) (lf 5839167571) (lf 5839167571)) (lf 141303956054201) (lf 136347898544152)) (node (node (lf 87045020344130017658339344) (lf 123159932829786) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14899962066) (lf 7969930285327948841008) (lf 14899962066) (lf 14899962066)) (lf 3195173) (lf 1053928083168247836)) (node (node (lf 97318390243469) (lf 7674737324360576057356) (lf 97318390243469) (lf 97318390243469)) (lf 15772442819) (lf 3408249) (lf 8633995055385167888428))) (node (node (node (lf 1220741) (lf 136347898544180) (lf 1220741) (lf 1220741)) (node (lf 1053962173263995074) (lf 936849887629803542) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16040902862) (lf 954857684640038936)) (node (node (lf 46732801155093) (lf 13691240524) (lf 46732801155093) (lf 46732801155093)) (node (lf 12544308438262509879316) (lf 8781397866791225835556) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1720444884832141422) (lf 8412490002516081475612)) (node (node (lf 15235080355) (lf 1117015861346893920) (lf 15235080355) (lf 15235080355)) (node (lf 69825498701915) (lf 1044953873154637912) (lf 69825498701915) (lf 69825498701915)) (lf 3408193) (lf 116553870213160)) (node (node (lf 11879678096) (lf 6493974571253223391252) (lf 11879678096) (lf 11879678096)) (lf 61029942616103) (lf 3383707) (lf 8412724198492798189612))) (node (node (node (lf 42334217805837) (lf 1032256) (lf 42334217805837) (lf 42334217805837)) (node (lf 6376005711) (lf 891800691847462938) (lf 6376005711) (lf 6376005711)) (lf 2023651) (lf 119852807815192)) (node (node (lf 1677910037) (lf 9150593983432754987092) (lf 1677910037) (lf 1677910037)) (node (lf 53332287348821) (lf 8560262117887677497380) (lf 53332287348821) (lf 53332287348821)) (lf 3260681) (lf 10469507100)) (node (node (lf 1324083581899038754) (lf 792714906532446228) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 53332287299617) (lf 8781695128555888640080) (lf 53332287299617) (lf 53332287299617)) (lf 3375445) (lf 1035953265466703912)) (node (node (lf 1663171) (lf 7674593213570546450452) (lf 1663171) (lf 1663171)) (lf 9076870068535266394310) (lf 9060401176) (lf 8456241204))) (node (node (node (lf 9961593105864873607178) (lf 128651317035080) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 16040845519) (lf 7969732118148251156512) (lf 16040845519) (lf 16040845519)) (lf 8523800663) (lf 1008926169741606936)) (node (node (lf 87971467526284) (lf 1026943867054456918) (lf 87971467526284) (lf 87971467526284)) (node (lf 66526963769417) (lf 8560181054193896308774) (lf 66526963769417) (lf 66526963769417)) (lf 3211543) (lf 981870486714236956)) (node (node (lf 15772000419) (lf 6493920523659648335884) (lf 15772000419) (lf 15772000419)) (lf 1153045214564909264) (lf 3440993) (lf 94566456131628)) (node (node (lf 125358554235012) (lf 7969930269934786052116) (lf 125358554235012) (lf 125358554235012)) (lf 16644907238) (lf 9060286528) (lf 981901273039798324)))) (node (node (node (node (lf 1597587) (lf 1053965465221333044) (lf 1597587) (lf 1597587)) (node (lf 7047159881) (lf 7674584207470803320854) (lf 7047159881) (lf 7047159881)) (lf 15906726061) (lf 1053928081825431576)) (node (node (lf 14027071633) (lf 9150566957436944203852) (lf 14027071633) (lf 14027071633)) (node (lf 5839151123) (lf 7969930276531855818784) (lf 5839151123) (lf 5839151123)) (lf 9445854497302812229816) (lf 918820090991149084)) (node (node (lf 123156108116112) (lf 128657491050586) (lf 123156108116112) (lf 123156108116112)) (node (lf 6510321755) (lf 936857586492899398) (lf 6510321755) (lf 6510321755)) (lf 3309863) (lf 11543085096)) (node (node (lf 3288719399) (lf 7969930265536739541004) (lf 3288719399) (lf 3288719399)) (lf 13134604257418583777378) (lf 3506553) (lf 8043735273822407524396))) (node (node (node (lf 1630343) (lf 1053958868151468096) (lf 1630343) (lf 1630343)) (node (lf 12249124504285802504266) (lf 7674737329858134196246) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 974947) (lf 5771788312)) (node (node (lf 117108525670533) (lf 1026937269984608340) (lf 117108525670533) (lf 117108525670533)) (node (lf 14295916693) (lf 7969786163542802956324) (lf 14295916693) (lf 14295916693)) (lf 17249009888) (lf 918820090991247388)) (node (node (lf 55528357437477) (lf 1053967665586847844) (lf 55528357437477) (lf 55528357437477)) (node (lf 123710025195727) (lf 8560199086184591867974) (lf 123710025195727) (lf 123710025195727)) (lf 3547567) (lf 116553870278696)) (node (node (lf 11363716796102272647188) (lf 7969714097152671875092) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 131407277777123) (lf 3506559) (lf 125355869110316))) (node (node (node (lf 95118293082253) (lf 13690830920) (lf 95118293082253) (lf 95118293082253)) (node (lf 6375989319) (lf 101166210138138) (lf 6375989319) (lf 6375989319)) (lf 991349) (lf 13690830872)) (node (node (lf 48930482233365) (lf 126458065109076) (lf 48930482233365) (lf 48930482233365)) (node (lf 53332287348809) (lf 7969786164642314584102) (lf 53332287348809) (lf 53332287348809)) (lf 3195149) (lf 918820091662532636)) (node (node (lf 126455045701766) (lf 1103500666028621846) (lf 126455045701766) (lf 126455045701766)) (lf 12986944728738332016672) (lf 3490133) (lf 15435874344)) (node (node (lf 14161600707) (lf 7453277320681902964756) (lf 14161600707) (lf 14161600707)) (lf 1908841) (lf 136348502523928) (lf 589876))) (node (node (node (lf 13825605766) (lf 8043735291414593568844) (lf 13825605766) (lf 13825605766)) (node (lf 101553310987325458780586000) (lf 7969741125347505913888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023655) (lf 1035951066443415576)) (node (node (lf 87971467526284) (lf 1053967664244621398) (lf 87971467526284) (lf 87971467526284)) (node (lf 103971162662587912732344344) (lf 8191327237512327004198) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3326231) (lf 85770363387932)) (node (node (lf 1417261) (lf 828744804203675660) (lf 1417261) (lf 1417261)) (lf 1153045214162190496) (lf 3424613) (lf 94563771875372)) (node (node (lf 56630151028807) (lf 8560262109091584475156) (lf 56630151028807) (lf 56630151028807)) (lf 109412288176133265261609034) (lf 1105992) (lf 1053958868151468084))))) (node (node (node (node (node (lf 548883) (lf 123151745466420) (lf 548883) (lf 548883)) (node (lf 113263053914246) (lf 828750302432985110) (lf 113263053914246) (lf 113263053914246)) (lf 16040943819) (lf 14630838362)) (node (node (lf 5435957261) (lf 9150539935839179931724) (lf 5435957261) (lf 5435957261)) (node (lf 123709085556881) (lf 936849888300892192) (lf 123709085556881) (lf 123709085556881)) (lf 1693419988130267224) (lf 15301640216)) (node (node (lf 6375596059) (lf 15704342614) (lf 6375596059) (lf 6375596059)) (node (lf 16644833497) (lf 972878686393663536) (lf 16644833497) (lf 16644833497)) (lf 3391773) (lf 8634085118581622439964)) (node (node (lf 1351139264859242508) (lf 7305631306099873546252) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 15504023779) (lf 3391851) (lf 94563771940908))) (node (node (node (lf 303109) (lf 125352782102580) (lf 303109) (lf 303109)) (node (lf 120410416455883) (lf 7674593214670058078230) (lf 120410416455883) (lf 120410416455883)) (lf 1957999) (lf 116553870016536)) (node (node (lf 1812127763) (lf 1008918475173527628) (lf 1812127763) (lf 1812127763)) (node (lf 14698569875) (lf 8781623044573571514400) (lf 14698569875) (lf 14698569875)) (lf 1007707) (lf 10469310492)) (node (node (lf 2617548835) (lf 125359358771296) (lf 2617548835) (lf 2617548835)) (node (lf 6510321741) (lf 936859785516154954) (lf 6510321741) (lf 6510321741)) (lf 3391797) (lf 116553870114856)) (node (node (lf 35737416622121) (lf 7305586274501646270484) (lf 35737416622121) (lf 35737416622121)) (lf 15638241507) (lf 3391869) (lf 1026915279752052780))) (node (node (node (lf 1188989885655154692) (lf 1035951066443415616) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 15906513101) (lf 7969930271034297679894) (lf 15906513101) (lf 15906513101)) (lf 1007667) (lf 116553870213144)) (node (node (lf 116558702747780) (lf 8265123246295321624660) (lf 116558702747780) (lf 116558702747780)) (node (lf 48934106488855) (lf 999900283352629284) (lf 48934106488855) (lf 48934106488855)) (lf 3318163) (lf 1035913683047710748)) (node (node (lf 125905692565637) (lf 15436071014) (lf 125905692565637) (lf 125905692565637)) (node (lf 14967062734) (lf 8560262136579375169606) (lf 14967062734) (lf 14967062734)) (lf 3162443) (lf 13690830888)) (node (node (lf 135252279607446) (lf 828752501322055700) (lf 135252279607446) (lf 135252279607446)) (lf 131407277777063) (lf 123154362793995) (lf 9150638997438796218412))) (node (node (node (lf 774704907479523460) (lf 128649974693960) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 14966989007) (lf 909835981346619418) (lf 14966989007) (lf 14966989007)) (lf 2007269) (lf 14227767320)) (node (node (lf 1286173) (lf 14228111444) (lf 1286173) (lf 1286173)) (node (lf 66526426882073) (lf 972878685722574886) (lf 66526426882073) (lf 66526426882073)) (lf 3244303) (lf 954848888681562140)) (node (node (lf 57727649128487) (lf 101166210834470) (lf 57727649128487) (lf 57727649128487)) (lf 141302345490641) (lf 3277145) (lf 918828887084269612)) (node (node (lf 15369674957) (lf 1044936278552674324) (lf 15369674957) (lf 15369674957)) (lf 66527500738633) (lf 9060401192) (lf 981896874993221684)))) (node (node (node (node (lf 1204357) (lf 136347495612468) (lf 1204357) (lf 1204357)) (node (lf 48933703852103) (lf 8191075027137100775446) (lf 48933703852103) (lf 48933703852103)) (lf 7315742797) (lf 774704900767711256)) (node (node (lf 3288604689) (lf 13690912844) (lf 3288604689) (lf 3288604689)) (node (lf 123159329751184) (lf 7453376406470775062560) (lf 123159329751184) (lf 123159329751184)) (lf 136905775325369) (lf 128651317035032)) (node (node (lf 53328528777241) (lf 1032278) (lf 53328528777241) (lf 53328528777241)) (node (lf 104576584825608357357961290) (lf 7969885249331675054128) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244321) (lf 8634112140179386712092)) (node (node (lf 11611185293) (lf 936849886958714892) (lf 11611185293) (lf 11611185293)) (lf 15772475619) (lf 3359091) (lf 8043699245025388494892))) (node (node (node (lf 11074117765) (lf 128651317035060) (lf 11074117765) (lf 11074117765)) (node (lf 129207314768067) (lf 7305703369191469744150) (lf 129207314768067) (lf 129207314768067)) (lf 16040935654) (lf 94562295316504)) (node (node (lf 1220629) (lf 128656551526476) (lf 1220629) (lf 1220629)) (node (lf 12544308438262711230546) (lf 7305658340891777351716) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2105581) (lf 7822194192156302082076)) (node (node (lf 1351843) (lf 1053965466563592288) (lf 1351843) (lf 1351843)) (node (lf 6241755165) (lf 1044949475108126800) (lf 6241755165) (lf 6241755165)) (lf 3522869) (lf 426024)) (node (node (lf 11879678096) (lf 891794094777647124) (lf 11879678096) (lf 11879678096)) (lf 9003074085041039229092) (lf 3506557) (lf 94566456410156))) (node (node (node (lf 221195) (lf 15435874368) (lf 221195) (lf 221195)) (node (lf 1062963875027697804) (lf 8560262110191096102934) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 111830139851395718072385586) (lf 128649974513688)) (node (node (lf 1252047977422446610) (lf 9150566961834990714964) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 103367511432038939215151174) (lf 8560181053094384680996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178761) (lf 1026906483658850332)) (node (node (lf 125355399856260) (lf 1117021358905032810) (lf 125355399856260) (lf 125355399856260)) (node (lf 53332690018337) (lf 8191327260602071187536) (lf 53332690018337) (lf 53332690018337)) (lf 3178833) (lf 14630469672)) (node (node (lf 175926222913568) (lf 6494001592850987663380) (lf 175926222913568) (lf 175926222913568)) (lf 127008828350631) (lf 9060122648) (lf 112155286831156))) (node (node (node (lf 253969) (lf 15301640264) (lf 253969) (lf 253969)) (node (lf 16040714443) (lf 6125057710773940551712) (lf 16040714443) (lf 16040714443)) (lf 8121147495) (lf 128649974693912)) (node (node (lf 18143888187405) (lf 14630469718) (lf 18143888187405) (lf 18143888187405)) (node (lf 66526426865737) (lf 7674737338654227218470) (lf 66526426865737) (lf 66526426865737)) (lf 3195157) (lf 116558702215196)) (node (node (lf 7046766629) (lf 1103509466550960216) (lf 7046766629) (lf 7046766629)) (lf 123709622460577) (lf 3318163) (lf 1053936877918650412)) (node (node (lf 125358554316994) (lf 8191246162823429537812) (lf 125358554316994) (lf 125358554316994)) (lf 136904835916005) (lf 9060728872) (lf 13690830900)))) (node (node (node (node (lf 1335431) (lf 1117012562409111604) (lf 1335431) (lf 1335431)) (node (lf 7047028807) (lf 6493992586751244533782) (lf 7047028807) (lf 7047028807)) (lf 7315497005) (lf 1008892084880637976)) (node (node (lf 11879456909) (lf 8486484170782192386124) (lf 11879456909) (lf 11879456909)) (node (lf 6107603027) (lf 8560181050895361425440) (lf 6107603027) (lf 6107603027)) (lf 136904835801273) (lf 774704900767809564)) (node (node (lf 87046200935750735069642768) (lf 1008926171754922074) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14899962058) (lf 8191291214212866113584) (lf 14899962058) (lf 14899962058)) (lf 3162407) (lf 10470015004)) (node (node (lf 130304007577741) (lf 7969885229540465754124) (lf 130304007577741) (lf 130304007577741)) (lf 15772442787) (lf 3424633) (lf 112161729380396))) (node (node (node (lf 1351813) (lf 589888) (lf 1351813) (lf 1351813)) (node (lf 1053962173398212802) (lf 972878684648833046) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 974965) (lf 94563771711512)) (node (node (lf 46732801187861) (lf 1117004866230616140) (lf 46732801187861) (lf 46732801187861)) (node (lf 12544308438262711230484) (lf 828759099465662500) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1720444884832141406) (lf 8486276978811053899804)) (node (node (lf 1859747) (lf 126459138850916) (lf 1859747) (lf 1859747)) (node (lf 53332690001999) (lf 1071975470918910040) (lf 53332690001999) (lf 53332690001999)) (lf 3440961) (lf 123151745286184)) (node (node (lf 1450128) (lf 828750302298767380) (lf 1450128) (lf 1450128)) (lf 57731273252903) (lf 3408255) (lf 8634085127377715462188))) (node (node (node (lf 80999653353768227677749252) (lf 136347898544192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449747535) (lf 936836688792256538) (lf 7449747535) (lf 7449747535)) (lf 2023635) (lf 123151745351704)) (node (node (lf 2214797335) (lf 125358553464916) (lf 2214797335) (lf 2214797335)) (node (lf 48934106603593) (lf 8781695104366632828964) (lf 48934106603593) (lf 48934106603593)) (lf 3293449) (lf 1053928081825792028)) (node (node (lf 10847144907794660253730) (lf 936830094205911060) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12986944728738600517712) (lf 8560289168072744091736) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391829) (lf 15301640232)) (node (node (lf 1728707) (lf 7969741118750436147220) (lf 1728707) (lf 1728707)) (lf 9076870068535266394278) (lf 123154362794008) (lf 5771952180))) (node (node (node (lf 1187975) (lf 16643981384) (lf 1187975) (lf 1187975)) (node (lf 8781650092566125297862) (lf 6494001599448057430048) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7986798679) (lf 14630469656)) (node (node (lf 10738704532) (lf 1053965465221333078) (lf 10738704532) (lf 10738704532)) (node (lf 53332287234073) (lf 7969930279830390702118) (lf 53332287234073) (lf 53332287234073)) (lf 3227927) (lf 1008892084881113116)) (node (node (lf 1925293) (lf 7305577262904345001996) (lf 1925293) (lf 1925293)) (lf 1013431976446263456) (lf 3490145) (lf 94562832351276)) (node (node (lf 125358554316932) (lf 8191291198819703324692) (lf 125358554316932) (lf 125358554316932)) (lf 16644907236) (lf 116557292929096) (lf 1008922871206674484)))) (node (node (node (node (lf 1597603) (lf 15033172020) (lf 1597603) (lf 1597603)) (node (lf 1663051) (lf 7969732112650693017622) (lf 1663051) (lf 1663051)) (lf 15906676941) (lf 10469212184)) (node (node (lf 14027202705) (lf 981896877409255500) (lf 14027202705) (lf 14027202705)) (node (lf 14698586323) (lf 8191291205416773091360) (lf 14698586323) (lf 14698586323)) (lf 9187586568371679461560) (lf 954848888546983964)) (node (node (lf 15033704604) (lf 9150639022727563657306) (lf 15033704604) (lf 15033704604)) (node (lf 6241869909) (lf 972886383511928902) (lf 6241869909) (lf 6241869909)) (lf 3391789) (lf 1116987273641295912)) (node (node (lf 7449485359) (lf 8191327223218675843084) (lf 7449485359) (lf 7449485359)) (lf 107598678076773038304280612) (lf 3539321) (lf 8412670155297269645356))) (node (node (node (lf 4899151889) (lf 14227767360) (lf 4899151889) (lf 4899151889)) (node (lf 12249124504285802504204) (lf 7969885235038023893014) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 974931) (lf 123151745187864)) (node (node (lf 85771907383428) (lf 1053958868151484500) (lf 85771907383428) (lf 85771907383428)) (node (lf 14564368533) (lf 8560081973902582349860) (lf 14564368533) (lf 14564368533)) (lf 3162371) (lf 954848888547082268)) (node (node (lf 55528894308389) (lf 136354743648356) (lf 55528894308389) (lf 55528894308389)) (node (lf 123160269373646) (lf 7969930297422576746566) (lf 123160269373646) (lf 123160269373646)) (lf 3162439) (lf 5771952168)) (node (node (lf 1387172460461588500) (lf 8560009907512451268628) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 128108608643271) (lf 3539327) (lf 9150611975841031946284))) (node (node (node (lf 112710479126669) (lf 1008922871206674504) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449731143) (lf 891803990382395418) (lf 7449731143) (lf 7449731143)) (lf 958565) (lf 112158642372632)) (node (node (lf 5972893717) (lf 128657088397396) (lf 5972893717) (lf 5972893717)) (node (lf 66526963769431) (lf 8560081975002093977638) (lf 66526963769431) (lf 66526963769431)) (lf 3244301) (lf 8486421093999130017820)) (node (node (lf 26940786663461) (lf 972865488697360416) (lf 26940786663461) (lf 26940786663461)) (lf 12986944727638820388896) (lf 3539285) (lf 15704342568)) (node (node (lf 15235342531) (lf 7674638249566820237332) (lf 15235342531) (lf 15235342531)) (lf 66527500755045) (lf 9060728856) (lf 136347495497780))) (node (node (node (lf 1187857) (lf 8265096220299510841420) (lf 1187857) (lf 1187857)) (node (lf 12396576851988690042896) (lf 8191102054232423186464) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2039929) (lf 1053965465221333016)) (node (node (lf 2214846491) (lf 15301640278) (lf 2214846491) (lf 2214846491)) (node (lf 136904298930389) (lf 8560262118987189125158) (lf 136904298930389) (lf 136904298930389)) (lf 3162395) (lf 8634058096983858167836)) (node (node (lf 26941055082509) (lf 7305586270103599759372) (lf 26941055082509) (lf 26941055082509)) (lf 1859683) (lf 3457381) (lf 1026915279751872556)) (node (node (lf 56630687899719) (lf 8560289130689348747284) (lf 56630687899719) (lf 56630687899719)) (lf 13355992209000642732130) (lf 589835) (lf 14227767348))))))
set_option maxRecDepth 524288 in
private def p19713 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fa619cbe900b130c62988282985f08e402c412186d20482616c03703e1080e2da81f48013055c0048202985709c41064c2984e208225eccbd9022d309e0e98c2584e22e62611c01f029d002e06684f9001516a604a85a89843074c5cc4c1f82a2307600f81f2978714745e14c1b86c20a3a60cc17d00d5305e5c98150981309cc104424b849601aa5fcc27300f92fc620d84b097a72e5c1d14bd1875a07d25e3c4f3178d2f3e1d6814a97970264124806a9767074c0fa4b7b895a2d9629d81cc8b6b07640eb845a833300bc0cc824d00d516c619085468b5f16ac2bb83568b5b027414545a9851e2dec1464075812601d2276c04d09d9169e2518bd28b4704045e545a184b62f3a2ccc4a317a116462518b648b1b0404604458b82022fc227dc10109f516260268bf88afb128c5d94401894a1002201c4a508050ffe25283fe87fb12941fe430f894e0c3a1d0c45f07410e8e22f83a281c7013c071405b809a016a072c04f01c9015e0268056844b0144112422380a2088a02cc04d00b106f623181bc8377118c0dd41bf88c606fa159c46105650ade23082b6856b118415a42b188c20ac20dcc4630371120e22e84828967128c259448788ba121a157c461055d12d625184b48973128c25c43a588be0e921cec45f07390e7e22f839e8ac716642b145798b3215f22a3c5a90b4d147e2d4851e8a0f16a428344f18b2213c228ec5a10a3912fe2d084be8a7b16842a3453b8a7a14ea297c53d0a5d142e29e850a8aef15e42bb456d8af215b22aec5790ab916162c685888aff16342c2454d8b1a15322a9c58d0afd113e2da844e8a6314c42a945678b16159a288c58b0a2113062d184c08a2b168c28a44ad8b6212b22d5c5af0959169e2d384ac8b1f16b425644c58b5612b2227c58f089d002e262800a8983130400544bf897e002a5e3c0a7178d12de25184b6894311942504b8d88ca2e325c2c09d17090ebe23383ae82bb00ec0ae449988ca1262160c4690581126e232849a893f119424f449d88ca1272105c03d04152e460ed8b90982b107c2584c13872a0082608c249051914862c6852097ab022c5ea4b7b84962dfa2a7c36916f5138e1d681f280eb01d412a835109c616842a78280981f0d9408e420d807a0832606c09d05191e9619c87a489ff168427f4c0b809a02140bf802b00ad302605180d30195301e09f8b6c980b01e41a340758126095403a44e989d201d2276c4ed00b506b60be81ac980714fc26745498b46152227bc07509ee0332600c75d0ebe10a43b14bff807601f25fec07903652fee133834697f3008c02d4bf780f206da5fac4ed00ad2fce15f830286130afc1844bf181ae03325e0c4d30aa11476271807489c3138428e456f86de0a3a292c161004e011227dc0d7011205940ce800389f615bc28e8155000a000c5e044fb89ae13ec29240d1807202a40684bef807203422a2c5310a8913b6276807497db04bc0a444e589ca01d25f5c47f03912fa626984de97bf11745ef4be78352073a103c03d04ca074c10344e18ade13825f2c5970a6d1326264855297c7120c5f0c4ad0b2a16a42d344cb899615725efc46d090515ae2d4856a8b2f16642cb44eb89d601d22abc5a90aad12de23a8339096d16ce2da85b317552f761d6814c97b7075411b451b8b22146a5ecc50f09a716442694bd582ca2f52067c07509ee033a5ebc09d06de048a5eac025008913762d184dc97772eec0d64bd3899a12da5e8c45d099a2eaa276c4e30b42136a264c075099213b2273c4e700e915062c88540979f074416582048a4b011400080ca89ef13dc2c884e6898f131c29244f38b4213ca5e6c13f0ee12f2e013808901ae2f260228bb980ea2ee426745058b1614125dfc07509ce130e261851b02a9145e5df8516978f04140654bc58b42145a280c5a30a0114fe2d0853e9787143408b4bc1819601142798bbf8b42133a277c5a309dd2ef6263851c8b0f16dc0a9c5a90b0d052e0a5801102a52eee03a8523177316842714bb7805a019a5dac2bf01852ece23684b516c612025d8c03d03a6082a266c5b3099a16962d284ac975f09c41a34b6588da2d9209ac13508b5132e265859c975b11a42584bab88da2e525d2c5950a4f16a4293435b895a0d6c5d285a697532e4c0104ba7822607325d2c5a90ae52e5625184b68a5306ec2568b950a51121622e84848ab316642ac45698b6a15a22b0c5b50ac12e8e2cc85288aeb017c08c80f885230d5c2cb85990ae90a26144807905212e8623082d7052a0aba5cfc00f003a07c25cec12f02f52e6e13581db046d128625d84a0973300f410344f98b1613e21e4c3bf0792116a5cbc4ad0afa2e562cc85aa972704c422d4b91807a09ac1034b8f84ea01f25c6c479093d2e2e1288280971301dc0904b8788ca12825c2c3691707099c1474b81813606da5bfc37309612df61b384b096f7099c1a14b7783aa2dda5bcc265041300f40e9820896ef0904131823096eb12b40e585a70b5214d25b9c45309612dc619084a70442103c18784ad0ad216d42d24b6f894e103c110840096db1174241839f16d716542bdc5a90af52da62298b67884612c25b2c483096a2d8e2c98b618b6a16ca5afcb5f11a60b6447c4b5f85be0bac4604b5d85420a8c0104b5b88ba121422081b896b30c74253833305320c3a240c45d0901) (ReplayFast.packedGroup 6 0xa3c53e803b15ee00e4687c4fb148d0a461848215056e0a4419f85d100f601dc01d8017051e2bdc3028ad102c217b2302c3ad188d0c262e88605067e01ec03b803d1a3d0ade148833f00f601dc01e82b71a1e08741848d1f851e2cfa184c5d10611343e2e88605007a17441838b46856f085410b8291067e174403d807706120a3c5a84291867e01ec03b8291056e085c686c28f13f133d629381be856f0cfc03d8077007a0ada148c33f00f601dc01e8291056f0a3c4f54291867e085467382b7052217441fb45e380ee048a148c03b13aa0f742e881e7075a272c0b085ed0bc6121c1938290856f0854673803b13aa26144e58161056d33ae00c800d08d2119c0fa4bd197a2087410a8b2297a32c7c10b8b34930b00640068bd08bcb33cc67a42b7856e17922e9c3ad19d5173e2e78a5501da261a2e7c0ef01d2261219fc5cf0436086410985d100f600f401c83071a1e28fc4f6833f01aa31e42ee85d50ba6121c19284cb1741173e03b8123015e086c10c82130ba20c1c68685dd0baa11c424385950b26149c2b085cf037611341674d1d807a00e450480d51371346e1c18cdf090d346623684b29a2f05842e54d15845a1022302c2f505ba1812180c5d1060133de0e88222941f16542fcc527037117d62bd8141082a0e922f0c3070ba317442f0848b092e00ec01c81c68bc301dc2ed81230ba217d406b80d50bf20afc2f045f98bea176c2fc80d501ae01dc09185d105a600540068a0f1a26030c67b85e49a270a5415985570ae6275a507c015001a030c67b85e893af0c941ac45f993ae17e22fac9d700ee048c03d80390bea0d1450749d7945601ec1a289d69a2300e44db49d7807a084c10d8b48939b084c59045fb884212c22f5c9d702c227322e8cd110ba217ac2ed8077024617ec0b285f5036e2a0a688c5d1145601dc0918d0d0bb5343e01e82131689343601e8039042628fc06b8a929a170a541574a15858e2852684c03d0076341e557816b15b5341629581b8945728ac2ed4a7d836e2c52515c077024628ac2e88a7d19ce2a7253ec03901ae339c523460182ca037c4e245fb807600e451480d714f917462e885fb0c020bdc2fc45fb85c20b942fd45d18bae174416e85d499d330ec58c4a7f98762c42515c07b068a28aa4dbc9b701ae036c4d249b7936e035450345e1807a26e44df8cf70bc1294e06a8a34945701dc09185db19d2125c01d803914fe294c5154a7f807a035c53f8aa9152a178610b85e094a700f401c8a531482085c0b485e0990b32142b84d038396340629d85be99ff003400b841f084605422fac5fb0ba2044c2fa4cfd81ae036c4d44cfb807a00ec10b816915dd33e603b81b694ff00ec53f8169155133de01d89bf02d226ca67ac03b15b205ac5564cf382ca058455b4cf182ca172a677c38707b133b60b08ac099d7003400b814e99d32cb4673c07b00ee0a3a672c2730419338e03c812299c310b41c783d4846309140ea82308ff3067c04284e68dd301dc0ea80350041198e62d84868c8319043318619016a1ba2331c0b1016e198a320c6410d8a02cc3fc4cdf8b2a15ec1ce4cdd88f60fcc24c4cdb87060e72661c43f0882330a66cc46d0901031e19280c698ff0ebc01b8c7e847f163c2a6823e99af2e8c2bc8c770375335618e8335061d334e19680b3198d33466178358999f15741574c61815e3182295c5530a5533361c1839e98c30c9422e82eb0b5613142ae8c609997030c07d4cc9815e03ea663c29505b60ac2662c2210805330e1588cc18376157e297855e997f0a7c18c4cbd804601121dec3bd08b532ee2c78553073932e662a83fe996f008c0238be90b1132d626582b0996731f41574cb182660572657c03100d532b621e8449059d061623185270a8e06140df4cab826e116a654c127097d329e028825b0a3932960b88aea812f025c0c6806a994711cc25a4ca1848612c264fc09b00f93276132828c96b7073429a85370a4e165c5ad45b38b66164a64dcb6b09050e8e1c183a2840700dc1014c9981aa037c5194c97804608ec02c4c958066030a071c105014e038a5e0cbc104fd324e5f48056985f15dc2d541218102008c09083690516039c61744c189821342648c0370041323e1c88c8d88fa116a640c26b19010ade19283570ae6155c15b4c8b812e01aa644cba30a6d321e03280fc990b2d8425940c7852a031a2dec3590ab315dc2de40c785aa12dc15885590b710306063800f0181320e17f8c789903076c10641f788960e8a0f7c1ef002607da63fc1d503e131f62ae85aa98f70cd418e835898f30a7c1604c7788960e7263ac06501f531ce2c78585080531c622c83af006e075c0f84c6785b2319c1584c6f87121022636c22d062531ae2b9835698d30e340104c678aba16742424c6588da1212631c467182931862cb82b1087e121262fc11306bd0e2e1c6838b0041317614f831298b72f940e64c59823201f262bc2d918a131562c2858e98a712b421d848498a32f842424c4f8706100a626c09500f9312e0078148989300c40344c478066053a090c09d02413116077805698270e3c2044397872e304a621c30b067d3106133834483bf077c0ee845a987f0dbc144424b8b6a07c20cbc197049530f604d81ae8a2f049c292851702a930ee04f81b69873133c12a851c986f0eb41fb4c358036)) (q (ReplayFast.packedGroup 6 0x7f40008249048a27544ef80cf13e5000601d897b12e625d4120836f12f225c402880d7000107f612e8239056e042424b8cf9053a09041b7808100460134165810904ba00ec1fb83f5075a0ec426484e30086035c4d981fd1361138e01d8001138605ac2f344c98076273c4da89dd138a035c2d08c030a490a7614e89de856f33ac01c859d135108c6095804f019200e411882cb19ce26a2118c12b0192013c12e803b0072085c1188ce71352275408484c912f609144f98cf913be033e028819d02ca022c15b8005019d13266738239053a33e44ef429d8102008c01d89d5001a005c0b2819d03fa13b44e5817d17b908c603d80771a1904ae109804e80eb1324140404f89d60ddc064803d0bba0a744f5803d043627c42f484970072269c0848255011a00ec4e9804f0462139c28d83f7075a27240b085ea809f00f410d89f10072269c02789b901ae04ac01e8039134e035c2f48109011a00ec4e98331047201d44bb824513d20c4c653829f099e261429289c880eb00f401c89a70bd2042402680750bc1013e01e821b13e217a424b8039134e042412a808d19d60cc402784e70a360c1418382b906e20c4c650803d043627c401d89d30032003409584e3008627242f5c12702a9013e01e804f135d17a601d803d13a606742f0ccf913b508c603d803d009a01444bb823113d10a7614e83768997132c24345dd86ee339c2e3cceb0b3913ae675837700f601dc27582cd0b460a3a2e2c52f037d168e1b684b089d70ddc275829d13c513ae1098377007a0a744f0444f88e212121bbc0c919f2113c275803d007217140fd8377043228f458682c50bb90dde01e815903f60cc401c8017167e2c3c51f808d04aa05940ce81090c0a068401383770bc62a4c1a885c70b450dde03b803d06ee046c07380f3132e01340bf8bf48b8b00ec01c801704ba03d410a821315ee291c58a860502120b2c045816515a2171409382b6889f33e4064807b00ee00e400b8ce7089e085c10a8ceb0bc217a44d58a33149e022c0b282cd0c0a2dfc50f828d141a009c11c8249020607f44c145e9819204a422745e1807600e40948a28889f032401e803b00721784578844f144917860648cf919ce01ec03b803d0072005c2f0895b147e269c517821d011605940ce8a43059a18145bf828d14362824120802701c2040c51d8045194e133a2f0cce7007a176c06c80d712d22a4c1668b7e8bbf120c5d281ba8003022c0b2819d0a3a13dc2678001008917760b285e68bb30b142f345cd858a1752275c03d09d627b410c89ea89d7085410989f4889f0b1406c85d486cf00f4164c2c9042a084c59542c9963e086458e41298596180a07ac2150426085c5a840c981ea04a416483670192113c5c0837c889f33ac1b384ea819303d409482c90192113a2c4c415028206fc29583a4819333ac1b384eb042a085c109803b00720064006801716a22bdc4b68a47162a12c4302808b02ca0eac56881f3004e08e4211824d133a05fc06481fc889f03d409482c906ce00f401c8017089e05640fd8589043228f430280d91a2e2b2a2c4c1fb007a056401c8019001a005c51f8b3f12d20234302837d159a009c25883ab170207cc58782391942108c126819d1676265c12885cc859b01ec03b82cc889f01dc03d828d025203d4164836719d6113a27dc373011600f401d8aaf1316009c0bf858917d201121b9c1a302ca34221b3c03d06e613ec2ec836714fd176601e8cf9161a086458744fb8426085427d836719f22c5227dcce9169d0dce03d8077007600e400b808b09f6084c10b82150bb205942ee8b4f149a2d5c3028373051a2b4c55182390492009c08081fd133d177601c836b06ce343c54e45d995fa0d9c57b44fb807a00ec27d8af306ce07ea27dc1650bba00f42ef84fb0bb1177e10e84bb0bde175c2f645dd807a00e451f8a4104320d9c51e45d9968a0dac54945cd82fe13b4064c5cd019217c22ebc5b317bd13060bf8bba83fb0674093817f09da016c0fe84df0a36055a166c24705190b2607a829d802a00345da429b82c22b0a148c441037507ee01e803b15e2086457741a1959a0864565415982b2086410d8b4682b32cfc10e8b4281eb03d4094c291034103d6094803d01ea27ac10d821913da02344f78039134e0d944dc80d7025600f401c89a713de27b41b289b901ae27c44f084970076274c2ee83050b82079c2ea85d908e212042ca85930af6158465682cf07420a6c14e8027024e1304292412b807a086c4f8803b13a6006400681f3075a345c4e440f5807a04a44f78039134e01ec03b8ce706c20da44f680d9182200f44d789b901ea05644bb412980f601dc1098217042a04a44fe89f9183627fa094c2910252339c109812a8343175c02185e8825704ac2e989ca825700ec4ea81610bd104a610a8217042600e42f085eb13c627d424b83651376022467e895712b200ec4ea8039135217542e085dd03fe0b2416681fb0902164c094812b034215f42ef45eb80f600e41b08369135626f406b85eb18f20d1a2f5c03b130a17ac2e545e199d627ec4fb859d86da13ae1ae844f848e12c21aec07b00ee0a320acc0eb0b9104ae08084eb177a0562094c12b0252113a148c34905210c261c383ae856f06745df42918bc20adc1ee833f0612085414884870b3a15dc1ae807b00ee) (q (ReplayFast.packedGroup 6 0x174c1b88a1d02c2049c67c8a310116067425883ab03e60fc411c824d076226040ab84e1019d01c618f8297055d019e00080d50bb501665b18484808330bc1af4015839e0d7c2bb8538800b000400280d5002a000c01c8215146d005600080af000a34440018039042603245294005800a01042e540058006085c109803b000a00545728b2f0a4a174c5614015800200940028045002a30ec2e985e4807b090414640158006085c002800100762bac5ea8b090a4a2b2403b818b035d0016001821704260004012807b00ee00f400b84cf09a214f426e801517a22cbc002836f051608e412082491652264412c81d1044a016c1fc817d02f5005626784f309a2000c10980010072001400a8367146a028c033805906ca00fc59640598002000c1098039146a028c27784dd004a0064006805903e20aac03880b880b308e4122898f00b201c60738b8880cf00040018213007228d4051803b15ca134427784cf004a00640068b2700a207446548ac3130a0eb415581f30172039c1188cff049d00560028003042a01ec03b8039002a15bc51b40158006085403d80770ade000c6738369002a2cca002c4cf09e6000400182150072019c0028a890b1a28da033c0010072133c279800304262a1c2c68a34800b000401c8ceb09a213740018213004a01ec03b82cd0b460a2c11c824900ce00141988a2b060d019e50381fd12f9001600084cf09e6000c0518005151600fe08482cb0199001600084cf09e61632001c005000201ec03b803d007200640068cf90006019c64c8b0f145e086410e8b0d162600fc14581f306d20eb458883730bb100fe01e803f131a020401d8adb047201c426885250ba62ae2038c081007a009426e805901da2982033c00319d60014000803d0116019c06a80cb00e200fc0fd8165033a174c28b81a080e300f403d807700e205640398b7f0515032e03380d5011602bc03d8077007a00ec0948159025605540d6821d15ea2cf40ce8bd5099e134426e812101962d220d6c0d5011601ec03b803d00762bc459d819d17aa133c26884dd0242032c5a24155803200341208b7718f207c2095c99b043a265a094c06701aa022c67c8025007a04a40fd816517aa134426e85150ba6068409589950432265a095c12700320034095817f0472050c1cc81f2825301ec03b828d0252174c1b94129848208e406a808b004a011426784d109ba174c27d819d02562e14094412b807a016407680cf14b504a601e89991326032e0848ca680cf022c012803d007600e40068017144a28fc0b2821901be087451e80451486134426e803f12fe0d7411c805b02fa05fc5ee8a1a807f33ac03d85a8800700040028cf9004a00f401c80c90006174c1b980cb01aa00fc5178039007a00ec51285d31436049c0ce8ceb00ee0064006811b01ce055428c84dd020225fc03383ab049a07ca080c17f00ad032e000800519f200f406480030ba60dcc01280390202023402284cf09e604a46788a2f0146178c1b28b110212032a094c03d0192000c2e98cf9004a00ec01c8a25014602341b98045099e13cc01c803d007628942f18365019604245794101800a00f40648cf900762bbc6788b0c800733e401e803b020203542e085e306ca04a410d8cfb15de2c345a0819d01160424001412981aa00f401d8af516862c4c5a4819d011a2f540848c38820300f401c8a3d0436290a039c03d059a0562038c24902b1019e2f183710961001601e800500ce33e45404067800200f400280710b9e0004002803d00e2039c0578d1d007629ec5ea84d7098e06740b2808b00ee00340d6806680e300f401c8a09014602bc68e803b14f62f54268851509de1374045802501720aac0388a91007a006400681f10472092402c898680e300ec01e8a7b02ca022c03b8019001a086c54b898503e207d453982390732049c02c8143130e05f407b8066800b0004012803d007600e404480db056e13ac67c812900e201cc0808a25147a28bc14e8bd502ca133c26884d9178a13bc298812b055602e400281548257006400681f104720a02094c00101b60224012803d007600e419b8aef147a2c340518bd502ca0674267812909e60d242c5812b167e170c18043378002036c0448025007a00ec01c821b053a045c28784d309e201141b984ed17aa289419b8af489db00f401c8b13145e0cde4c280a3055602e214ec34905390c0608080a301b6022401284cf09a21354279851d09de14442c580b9022e0aac1a48337060113ae15b8001007a03a4534800101d2039c06d8089007a01dc01d8039001a173c52f8a0100d204041228a6719f201441288a6117aa06745dc44e381fa172215bc07b00ee0adc14744c997d22f521b9c373007a34241bbc16115710ade15b833f80f601dc60842b78002036c05780fd0b92000415b80ef01b60b3401c803d12fe254c5be84b113320db42e68996856f039c03b800d049201a214ec351067d07f607781fc846301dc006818f00cd07f6041805882570b1416e82e30ba21822094c0d717b20112067c17f00b503261b78ce6809f166c243401585961752000c3770032003400081f1057e0324027807b00ee00e4109828d025226a2000c377002a00345da804f19d60ddc09582310002085c2ce89f880030ddc27580c9009e04ac11882b70596042412e803b19f2) (ReplayFast.packedGroup 6 0x12d22f3c92b03ce1ee445182210642179a4edc4110f71275e0ad856987b20f5c139c2731731100e18e84a50b4a15a42c7858519aa11242014921972605223fcc59d04de10ca2f3c4a508c610442d285690b1e1614233891512660ff4494838708fa116c47c82930bcd148625184a71241056607d80f702b2089c62641bd84d6076c3fc807c830f118c262858f174614840de818700a633224e9c0af139f042c07b4973894e25ca4e5c5470a1314d40e740f18222142407849c1823e2702302c2d50c0925264a481a0939305fc0df49c3915e105c3e249b992720f9c43949b5927210543e249b388e218224d8cbdf135f2db42ca844b0bf126a62208d04934f15c4243450b864e0c7444c450988c614242858ba3095a111c0dd499f85be0bd443349978276265a38dc141027e1c6a4cec47d0726116a4ccc141027e1c7a47dc33b066a23ea48bc45908ae266244fc917063a0c9c44f499b88ba314248bc8a70642245a479c46d08e223ca4ccc15b07b5265e23685e8932b31e44c9c1d5131f00d40f9498d890a04e42b8475182761d424acc95903f5262e19786a0930f11f408048c991920c8444048d191a20c84444498588ca11ec22d48c396b2230a462c5ab0ada2d644624983881a326c66d49818532230a3f9cb590fe525fe1fe858712e9160666d8ccf0b011c660a0813f0e3125f618f895692f702d41584979882623da4bbc31f0656227a29bc5790a6d25d62148473096525ce14b88f692e304f45b64895863e0cac192889492db02d42e145f1828217c2390c13f0e4125a619c84b292bb07fc1f082e3090a166c2bf83ba8a2b0e14214851492b70ebc0f58c6892b314ac0df4957894611b43044041822601024a9c3390b4d252630b822703d605ec3fc801700f9240623e81c689db0ce427648f788c232ca3cac4610f2a16aa47ac4850b2a22a62bd81fa8ff3017c66547bb991206fa3cac55d02a91e4e66081548c7f0444086863e8b8b171425646fd85b20bac47a4697881a1a5a1fec38508520ff2362c411081e1d9a0d0c6530342056466546b596e60c52351c6a3082a104c3ca46a38f76105c45446978822103c3c94653803605ea2e1ccc30b85187623684710df900160028b6b19b1185e15383148c2314b4297855d095a111415a4337866e0ad2304c46318a1181619c8d128c070ce466841db83b609ac11945f7975617ce5b285be8be312941c1840d0bdf2e5c1cf45ed88f20f6a2f5c111021a19ea2f4c571090915f62c5857c8bcf0cec18745e587ce1f722f1c4750676169a2f0c55906ad17760ea802086e70dcc36745db82221872140c471050115ae2b58c6a8bb3007400980c28bab042c0e645d388ca12ec25845d185be22f22e7c471120117362068c4e89af135c2dc45cb85b223da2e4c2d905de21a22e3c2d91019170e242833f8b2a149c2ab833e8b83027414745bb941e121a263c4a3098d0a462a384c50b2a2e8c14884828b3b0fbc1c3859c8b53044407845a198fa0ad22cec47907a9164621488708b1b10a449442ed88522372174c2ed05d1162e21488288ae333d42ca455f852e335229ec037029d14961f48c0689c70a5427145198ad215c228bc013029d14560ff83ba89f733642408471102113b625b855913ad13ae5cc83da89c702dc2388c6680b3016425b44e18b0a16ec25a44d78b2e2f7a264c45d08c22002263c5470b2a2f7a1f8c0b5016e185a1e2c2d512110e8e2528c72872b128c2a3859519b10dde00085f286e7043c32543678abe06fa1afc0010bed0d76089861085d30ba416a8652868704bc0a7433f85620cde22681ba8603128c166c46d18a10ade5f08486853b128c252882e85030b7c628400387be000a039c08f00e5033e02687f8805700ac0674231881a336a115c0291889088e22e859083fb00a40fe41fb881a0e8a0cbc099032d06be20c8c6e82b305640d0806a835b075411941a1802205ea0acc07902f6007c11941578282061a0aac0b5198d053617f849c8287006c007814e82670e2420c83ae825704ac49c8413115d04ae207840d115504a623b847108ea252207ac0f502b1019e0118066824f04bc0a64121853e0c52080c45b0b6a032e1c9802081930f14672407b826605ea03bc3ad006e05341fb8191092212c2033c0811926011201ccd0702ca0dda00cc41b072a08ac204400d801a0064354813f0d69006609d813d0d89003634b86a302821a62002c4130739000e237838119be120a000c0390006019c00282150426291c673800500ce000c0008039042a084c523833f130602bc0068a0d01de036c271400d842a00e41098a47059a25745bf400580ce000c002800d00f601dc14782130072178c505400d800a00e40338003000200ec012821301b6003411c801919ce289c4c08cf903fa13245184019801a01ec03b828f0472036c0448213007201ec01d8a27048a33e45228a3100a209640e8819d17aa133c29e851d0446040c18583431491003606d8089042e084c012803900f601dc01d8019001a0a2c5138a4b03e60e641d68cf9143a28c40b081270a4a134426e851500e6050c60c898080e703bc08040058b8e000c0338039000a000405780250426085c5258073141633f403380030072084c0648cf91461032603380390006084c01d8cf1144d01ce24b80390076289c6758019001a)))) (q (q (ReplayFast.packedGroup 6 0x153440a480f83ee13123d6c33119a107de2bc8ba303ee06e234ac8a5063a201c3e3880f0d2a0cd422f84a70a8e16dc2f18b950f5a11040c34695900e229418e84a70f8e117c42b84ad0a762e9c34a480f894e1f1c22f880f105a20d2452c6a3100e1534491486385be218a44ac037182d222e1f489708f8f105420687c690ff07e449345bf900e24fa2b1c1410b49013e2a9804e86b7024c0cf8bba85a323d4156c2ad12b1037622f8c5081a70d6c42589151266207c3dc814111f211d414c833b172a16dc2dc85bf0a4e158c29d8681039a06fc06e80d305a1219648a831f11a516362c689328b0f05042c348138666243a390c5bd1729161e39087748973204c2c384b8905b0c742a385b7096d037606e81be904326d4208840d0f79207664283589033044c1708cd0830f05040c347a5866a1e9240bc335067219a2403c17b026e201c4c244e189c2204e1c183fe900f21641ad817b003e006c15e82a88ffb32ac0bd435b86b6142a0d0c1a1062d142e28583148fef236445e847512a51fce19287a286b70a7c1ad455f864a157a311c13d0c451e465d38c8903751a8e3c8817a8b0b0884038855b0b0a173234bc6970d451fb65cb81fa8f271e4c43282db0cad1fa622e83008f270b5c178866a8b33230416e8860808309ec02042d5864a23320fcc2d503d607e42cc817a8abf0c7446642d58abe270c0fc82d5130a05ec153801101861fb23c8c0110b33006c4bf455f93860b540fc817b130a006c00f82a8874702d43c9435b854e05ec008897e85ab166441883a303f20b541ad85990992157c198829d047e1ffc3c8829d0ffe0c941758cd08f3301e41a243a383f20d6c2cc881d094a1fdc3f4832b099208fc1d147918216318407b45998b321e441ad87988fe3128c252894e8f3307e4472817b002227ec0578951018e24323c8c59912611b1613682328bcf0cac451459985aa0d6c0fc855f06621b142f3823f078a166447346c5912a228c19589330f2216622f3c2eb064a170c05785cb93f615b601880fa8abf252418b43c5864e221216ac35b03f221fc16a84c90d8a0f1440b81f90fea204c2948804878b07e416a83c510020d6c3f8882109920a5c416881916e10f161ad82d503f213241e2881303f221fc2af85cb0d8a1f8c11085ab0ada1fca2afc1f90b961ff21e2c1f910fe1fdc3628813074714a440342d586b60e8c49181f910fe222c45383c5052e118c45282d50bce1e642d5856d112208842af8910914b229449a88fb16e10f161e2892c914f222c0fc887f0f3225ca445c1f910fe179c23187990b5615b446a88e1110e088446143a386b60e8c0fc887f13de222c45382eb13de118c0fc887f123a12944508c50914f07e4466488b922607e446384630a5223aa201c2f312d90e8e1ad84030746172e17581f910fe08fc4b9452988e2315a1d1c1f910fe129c23187910b96222c11083a3089605ec0088529015e27ea445c8a712ae0b6444545cb925e07e443f87910b96255a201c9ff112a07e44fe84a708c621fc5008221118a118c2014a0188c6238c23683350b4d27fe0fc8884912b07e4469487f912a21fa4fec9fd082e103c3d049fd910610443c647ed82f600444fd46c58d8a1fb43b749fb81ee03ec04a806a93ef004400f81f09227129c252891290ff21fc193831d10f921fe43f8321118d228621f88f68f6f119c1c38c8c8a43129429045a58b4a14bc0dc8447088231423c8c7b7081e10443c847b79142105c3db49ed894e129446544cb89960aca4e1c38d02f525fe06188588ff306a40e547df852a23da2fecb51154a0d445ab435b897a318a17ac339066a23ba0fcc1e705ea0a2411f823d03f20d043fc881e85eb079c11e81f9103e0bd41ad423d853e048418c826d04790bd62fe82f505ba203a2fec7df05be1f5a1adc5fd101a1fbc40a882b0fba088413d835a9027129c252881290330ccc40747f9902225fc40c8b9b0ff120663f7881510561f7411089ec9023270c40c8333102125fe40687ef102a20ac4198829066625fa4e1c339066a20124cfc2f905be18f244fc72f07da1f7215bc45d056d1fb620b87ec8bfb0c9c18e87e6800300042fe452988c614a242cc0f701f6025409145e7894e129448f45a58b3e314a2b5c099051d07e60fc854d853e0484285c31904da0d1211ec1e7035907e60fc823d129a10443e6423d83f2179c4a681e7113e249423184a50b1e15340f388b5044208f413d887886b70ccc2b58b5883f3079c0fc823f9386103c208879683f3179c2318859047e07e41ad88ef05ba21aa1adc35b064e128c2d585770a160d5c19c88ee8a1709ec435435b83ce226a0fcc463063a128c26285a50806158c5b0822103f2079c42e82dd03ce223a0fcc33512ea079c45988ad111e11d414c84b3059e109c0fc859c80830bdc020423f83ce179c285891d0946118c19a899f13e608fc1ad8053021603e24f9c27b10e5267e0f388ae90b3079c2f3899f10b2226c19384a308c616ac2bb89f310d609ec17a835693e70ce44318463064e0c02431c2f510c527c62148ca290b30c74231840304420c0416f82f510b1267e23684a308c6142c2628597133e12123ccc9f1081e10443cc49f18f8e105c458449f87de127a4f7c9c3081e226a4f6c27b169525fe110897e8bcf179c48a49e988ae0ae424c49dd9a06) (ReplayFast.packedGroup 6 0xc043a441a1809e07ec0d087a283f7208409b81fa844f0b3416c82f30cdd07ee472801712460c7c1138950826f208402782d300b212ec23d8499002e0f7409b82d308be0d7c0fd8141055a17c21afc38306be031c3ff837d0282042c1cf858316ca20fa1c8c8e50d220b6c48643778f120b8c3d442f18fb60b8c40542d790ea0b8c48542d185a21e1c17d863685a30b8c17386308563172415842cd917e0b9c33242b191820b9c333427784ee0bbc16c878684ef1e6c1718784844f117c11341fb83f609dc3f083530fad09de16b82f10c7907ee3ec82d7100904de46f81370cde0b5c32c41a1834218dc16b863083430bc416d8786826f0bc416d886681c711b4238890e81a70cec5b8404f9042034c0d081371372038c02741bd828226c209bcd1b07ce04dc1c8887883432084069882b0bca13ec2ca857b19b504de1f3878a81c705043e2406782fe019a069c0d31296038c07b80d3106202bc4cc895881c7034c41881370392194c02c8bef023228dc0738b9d02f62994562812500f6038c09f81b515ce140c583819d0985034e09b80d301bb01642e98425002e12ec23d849d038211a406e834704ea1ff425d845919ba2ebc2f640dd81ba01620c3c0590ba6109425d8017030e0ac41bc418780b2174c21284bb08f612740e084690ffa12ec22c8cdd06ee031c62c837504ea09c42f6413781a601640c3837100b20bfc3e3846902f603dc09b82bb0342116a0c3c65301a6016417f8469096210940c381e90c16031c15f81e1194209344c380fd085e082c1b2827718b106864ce846b1296254427084291289061e15c80d282af0f9c1f4874081bb091c1ba40d381a6208406e8521030e055c0d0882b129a25f448e41578f9a11b40ab41a188be06840a085a5063e23cc16841a188be20cc40a83531019061e47388df0f460e443ff41578ee21ecc18f8608809f16ec225804e81bb2084069817b01ba04dc03d8053034206f40fd8c650b2a061c28f882b02ae1f120fdc8330f9a2534487814108e20b420dec1bd12ae20ac236818709c213ec213858b07ba07e623e83d6837b117c41985630f99068641f88e70f461ffc0a0846d0379056625184a511c50376329817b01f6004406140d383f61a5c06e87f111ca0684140815901a61fc422f82cd0b0a07e2166c8b706a622420d0c8e50fe2068448488b1052a0cac0fc41a180f605ec09b801f11ca01640d08331067a08cc18c829308ae254425c84270852251445983d706560b3216fc3210bc507ee0fd82de86f72384484894f123e0d4e18f85e285bf25443e3845f11ca005c491831f044f178c48641fb844e07ec18f88df063e239c3d188c106760b7c1a9813d0e910b7e4608475172907ee00b891d05be016400b84bb10861ecc477860708ea031c0fd837b06622e541cd835283f7042c1cd81fb16ca160a1cdc14110290b7e00b892485630d1c142837c844f2084113897305610b361ee85808563117c47385e31181089e4108227002e14843ef88ee844f233400bc05902f615d400b807d044e0a5e19e831685030a0418f8321110d0a06467832b113907e647b88e082b31f7c47840dd80b210942e940d3852e2602063c287050a01f202cc0d310fe034c40381f9018e24ec02c82df11f901660fc880701a6031c49d893d08da016447e40c781ba034c0fc80c7063a05642a6891911da11b416f805882b30c9406981f90af2236445e846d00b1031e06e80d303f2031c2a6815908221f043d387a508da0b7c1cd415981ba129406981f90501031e06e84a501a607e42bc80c702b210443e0846d0f4a0e6a0acc2cd0c12255c2e740c783f2034c06e857902b210443cf87c10f4e031c4e984ec82b305ec00b850b052607e406980dd0af2117425285ab0fee157415880af01ee056408587ad062d0b3622e82cd104d15e637e85d0850323fc22e828081bb07e42df80d381ba034a1efc9a9073d0e460a0846d11e9032e1c880ca86a722a42db434b881a12941a942f9867616ca16ac037183d037634a80dd063a0d2c16f82d505f20cd43d4846d08be10542d342f985aa1a541a582df12150b5634a834b05f20b7c16a80dd063a129c31b840d06a7117c0a087ec86970d2c16a80dd0d2a07e418e84a706a61ea441089b286a7117c20a856286970b5406e869506a60d2a1cdc5b309090d4e206831d12ad0d2e16a80dd0d2a103418e84a706a610341a5435393661eba1a5c45f0ac50c061c1840d11150b5634a899f01ba1a5422f82d50ede105418e84a7059a20ba16ac0dd0d2a103422f82d506162044206831d094e117c3ea8cd10226191216ac31d0601013e027839e830f16542c9815316c217345d5821f06620c5a06ec0dd0a9a1a5443186a301ba153434a846d090a164c5b084b711dd037634a86a308da128c4168187069603743d8879d081a0c9430440dd86960b5406e434b85be0bac45c40dd882a03720c3c69508da194c285817b08ae1164008801700f6061c1a58353064a255c20687a90f020ce40de839b0bad0d4e1a5846d00b21e6a1a5c2df05d61e6a0c3c46d082a05040c3832507be0b7c1a9834b0bee20ea1efc1bd107a0e0c2928734837b2d6c4e985e8830f050420a846d0946117c0c384c50a8e169c22585790b6e0cc419c839f096a0c5c1ef8427037a0f6c48146a38d461534492482d8d46)) (q (ReplayFast.packedGroup 6 0x2ea2041c0830f5d029e08280a6898300c40ea824503e5021604284c0880f101c5ce46d385fe12ec1ba445588aa1462327c0bd0176032a2edc5db021e044c36945db8bb6193a00ac111002920b61988120890b2d9c02c42eb88e20bac19285590909209617f82c0903b15ec1bf839c9037108c5d6481780ca03e22e6c0b30b99131e22e84c69023119c2fd480b865617da403c6fd051a0dd2402c9450852252a3c9c13b027a208a1a5c43508110b961a5879310be198417288ba8ffb0afc17e47ad806a1eb204dc09b0245030e01a82bf173e030a3fbca7901ae288a3f8c3ab07e5128617f84a08b1f11745f14565827e0e7e231858f095a154c297879d073d0bf601a85d903e9077e0ef8b9884bb09741a782c30402159417e47ed81f200b407b47e1806600bc07d4443898a110c1ce47df805a01a228cc1df04150d6619a881c861f0d6428c830e8fb7106c68a43a1827e0e840df47d98fb205ac0b08a768fb329c40b28a6e82df05bc580816115ad05be0b4816f1569198e2218b6c8a57043433143a18a560e823d9c42303351db600e8013017d1da63b480b3016a1b223b4c6ef01621ffa136c26d00f9160651a80d513c5150619a88f88a37245417a89248423160406c80df134900ee01d821086bf108c1af4093811e024a114c2290836304a01ec2630079139e1b08b82826b04d40ae4211825a0f0a0cec47d07a9024e0cf84e6801306741298211076e024c2a885410a3600222b7c09d04d215ba064c1d301910f4e0818ca6879f0f3c1e9845a8e73245c4ce47378112038402340278116009a354c0791841062e0c581b08d4309a41b08344878716d46484049811a0122049c09305050ef61e183bc8d37017407e463581b2037c07089a08c1f183c31a86af016a1aa231ac0b101661da2307c6350c1e02dc3164629810232da312c08d04321db200ac3290029061e0c3837a8c1b18343128113021e1a6a312c737021a1a82306c6290c4a0444306471f8f661c7a391c7230e321ce23ebc1f502a3007c0a847d58022007c0fa47c7842e2d023dac32d065e22023d9c16902e205bc55547b186561e523d7c0eb022d1eb615f81f48f53107c4ad47a5894a103c19785468f4312ac3c0c3e90f011e7e096853c8bf315ec225c5f908960e823b6c04718621362395c72b103604f43b64751806e308c0fa471b8e361d443da479d889606e23cdc46708ca0fda2b2c53f0ac91e2660185e487bf10541ef435384923122180c35306021a0a3c3c469038f071c25c8bee87bf05041ef4785802230723c0c13f07bd1dbe21083ae8e6b09d464f4731845a0c5a38fc71f02ca058455f471f956605ac56f41bd88da10540de470581de00a40418057082e07f20b1c0810091057e0b18ac91612057c57541638e0a05b40b18ad88e0b2adc0b38aac8dfb0dd404e83788da3118419685468d9b12ec17f84988d471d6439881410e3d1a5e09d813d104919961f5893e804f009c3324695804e011a33cc0e101ae28ca2e8c0e10ba1029e05380cc8ce72e4c62340e5814e0392337c035017d19960b580448cb30b1c17e46538046011a324c00f003a07ca322c41d0ba518f6382861b02261b4231bc4bb06f918c61c383ef075d1856318811302221852318c649021e1b32305cbf708691826116831887bf182421e83de8c1326bc24145c3816e0cb42e14151806e0542303c15b029111be23784290965180611783128bef0b642ac8c648be30ee41da8b228bdb103c3a345e981ca15d402345e584b2074410045e3814a03fc07245d181ae287a2e7c0af01ed173665a84808b7f0cac68545598b2a155c68543db88fa0f6a039c02900e500ae042802a8457020c115438d88420e32284c099036d06160b08600830715642548183030a14222acc547098a14d45d189c9039d0d5e1ab8559172916ee19084c48b672e7c16645ab86562e822ccc03503e1161662d84828b03279406a8a368af316cc66c45758a0213421ecc47d07b1135e26b8020871b0e340a283ae826f02ac07d4129825204da1f3c389075e00dc1f345638036312a1cac45d0729148629089bd01ae26aa29bc0a30199148606a80db1419140e5f781c689f72c1c0b28ae68993118c26444ed854e0c54270c6c50631135e05d8858898700940234189882e0622020c32700810b461688cf3155912e60e3846b815a116a212cb4904262d4a1f3c38917da0eba1ebc03117950b460b582d08737099c145437b96120594575437796ba008405d82c081c70cc4071435f80ca093a1a9c8170cea0cec335434b85d21662180c67905e30ccc33942d199e62b62166c03501850ab6055845a84ef0dc425e4227816a18120c3c17102d22b6209bc46f1209038e26b8d1881bb25dc468404f809e208407180dd13720b5c23682f1037a0dda06ec04f05a6038c09b80dd1295038e0278821030e038c1684187809e0b4c09b818701ba1f2a071c0e3034207ec0ab81bc83f7203417187dc8343243c1718878830f06840278137030e21dc48682e50d21061e0278187035218ac3a682e50e81061e410804f05a6016425d818708f612640a083dd039614dc66641a1809e20dc42082e50ca104de410804f002e117c0d081fb026e089c1bd41fb8f421f243d883530f5106860278017034209dc0fd82d9055a0c7c1a5880c855b0b6447741fb81c6) (q (ReplayFast.packedGroup 6 0x1e3c19783210d651e3e35683230f1d138614f84e103aa0c624c8c0cb191926360578c770bbd110e24185950b2e15ec221444988920ad24c5c74505c621724c3c47f07e9242e20887708d831af419086c091230fd41c644e1853e138409048458ff21f123f3c10d0d851ea60d487aa8f07321c3b2cb810f6517762ee835e8e331c64391813d0ec91da620887828e1322443b486668c7f103c32e435d8c7e0d72361c6d502261c222f5c1ff16450dce36185eb06e62112381c4630f490b3e23a82ce895310ec25446cf83c61ea2055c2bd015507e61c981f889db0074276418388c6060a331c4a51971110e22f8442861f0c741874359863a0d62254c4a90cc50f9e20c83e68d871b3c30c81130e050d761ae86c28d1f0c8c3f345cd88b616d415e8598810b01340424445888a12940ac87150b9a1a3a45cc6e7064622e244cc4a502b20b6448546ff91321bfc19086e091330c8c19788988f6b23e4193888e8dd7065464546df8dd61ed436f46bf930e1afc19586bc930f0cb419787e28ddb261c376832b0dc1261e196832f110525b6197870a915322a4377832911a522a6192832d0e111d16447840f120d1cf64b68885065e1bba375c7b50dd51bce39e86f306561b9239ec32d065e222234ec8a90e8a0ca434e43e38e7a0cb41f1405d81f603dc02e837119c601f24c0c85d065e1b62491c9230cb525261988948905b20b43a7489b91361b8c190870091370cbc191889a92ff086c10b8b1c867b0a7c0908319067a06b24bec46d096910fe4ab843e92e301c440a496d865a0cac3714957888a0aba44fc467075225c22e4c5c910fd219e233824a8bcf219c41544cd870e0fb667781d30ad10f864a1840f11590f1619384cd10750c2634684110c710a7614e83c511a50a7619285e68423128c252894c82af0f84108897702ad08461f0821102ae0c242058419083e10841f687ff10660a743f785c708da25b21f6c3ed10c2196c43c878b05e602d44cb430984220fb43ee815707ba0e1c10883ed10c2196c43c82f3016a11b44c683ae84230f8423f81c90c560c240ab838708ce11fc10881d7191d084623e83dd191a02ac44f803b015a084244fc47d0ad102ae05582cc8e7b1d0c197869e87c70cac34e430986121cf417787488613055c1ee8309083e102c44f87470ec61d24195895687c30f843a083e310e10f861f683e10eb925de1c3847d07ba07b40f289d712b525ce1c381ed12b521f6465840f10f919f631e810d022219f24b8c2b908b525b6195899a8dbf0cac36f406d80da0282390c1110e4125a601880fc92bb11a414f845a92b711a41b38c8c92a7074c139495188b2193c160473f81ae28d239ec73f05b21cf24a7c0350581252610f8c5c927b09940ef45f38be612d22eac5d501ed138e19684e2927702bc4108c8702550f660ad83d88daf216c19786d68a4b21cc1c185250e8124d603081f28b9b0bcc2e64931885a01f2497c42d19c209ac609492d88be32ea491c2e710d1247e1b382c0923307a4010491780f2046a2e8c5d114ea03645014915932a32fa462c03103e5000600088c49163000445842a580020a92019c00100651ebe00087ae8c9f0004327426d800209b2065c00101950f0e00083c2871700041c5473580021cd226bc00109ad0dde0008376818f000406347a980021ea22eec0010bb9040600081009227000462c491180022e3a03ec00100f90086000802086cf00045ae415586ce0552486c40d10e523de5b38bf1009d10fe47b843f13351ad6251887884eb09d41a2460180020a943008020880b0c5c20286b4872f00041cb4909883a12c209bc17300ca075c000813700412416000831502e60a920fcc15b03f123f604f8bfe88d711ac5f748fb963e2b9c1dc8b3691eb131c34448f1940a036454148ed82c22882475c421175916ee25385ba91b30e041d047b380ca1eca46ac4210ba501be037804684230c1410848d1857e0b32463c7db08b231b2462c179054915b601a856c8e572adc24b8abc8c232e440d745a18c2206ec223844d0b411c6e38d872a918726440778a8c8ccb19940abc15710de0fb43ab466590ee19943b048bd95520d545a948bb83ea07c420f8308916f1f340d48854916706a43e548b188b60a9615382a5004122a6193898a914f0bec1718670914b249c47f8339128115d607485750089227606c8aa69087118c19680b70b891cce42186e30652228a162c2c5014d0d3e1a78aa1069a17f21a7c34f0bf9161e2c38733027a04fc3ba45f1967217c457548918ed2187c05b8642808b009404480db0089222e0d88b04900b20144a84797882a104c3cb429188ba0a4243fc8df081e221243ac1cd17ca2f7a433c40f0fdd04c6098814e90c7007400980c490bf00dc1d68bb290af020465e48498dfa046c1bc4843864e0cbc384483d937e035450847078d0e103434645db8bb62124383810d0cfd121634086510222187a167c29906760b3a041c0ff0105059e5f884848013059c004483b88ea25a2027c399009d194e0b28ca488ab096467b445188a211522f1c0810ca5058e011816281d303a42f1412988fe04a21a9c09906a501de09780768a53118429445a588c616921adc25706b518462308610906b11c44ae44eb88f213aa094c46d02510e461588390905f2e44103824e8f5f2fe420440338066) (ReplayFast.packedGroup 6 0xcbe20d824f0812017c48842758c12116413a4019803205e401042758fb609d439842e7803e145a000c3150fda0002148c6c9065a1ffa071c29f0fb631b421380e2800704a400188ab0252000c4b681290006055c19784c705ce209c14880b111e90b9e0ab84c70e19000e173832f00061e0434e843a8007000c3f7432f82520e7409542e780060cbc0ab88390dca224c32f82e70a550cbe197815702520cdc09584c7067a226a19bc15708da0cbc001839d066e05dc1f4840d07be13b4169852b0c6510360ab876717be167c29d863b021a2f9c39243e98f9e0f7c3bc433782ae05dc19b439d825205dc3cb432f87d21bcc1f4839d0006055c19786e5081a1e0414880b70e851036206888309c62232197c7e310561294206832e87d30e74001815707d212ac22286be87d32f7c2ca85570a4e131c206882b11060bbc370439d82ae0e7435f83df02ee14521cec00302ae04a40bb8797066e0e741ef8291016e1e321cec3e90e490cde2cd86bc865f14a43f242ef816e0cda001c41302ae10fc197832105de0e741ef80030afe15b437f88f3130515b600181570ada055c38a870f17be11f42ca881d12b915fe0bb86b30d6e11f41c7895c873b0cbc20981570d961a3c5ef85950af6000c1ce857f06fe0f8e23e895c85df0bbc1f1456d8c3a260a221c38f191910fe209843b82ae10ea1f4c3e90ece15b421f443b88ba110c21e843b1975166e1ef86ac89db2f7c2ca857b09da263463c457f8fd60cbc363456d882a104c3b345158d5e0cac19686ac85230a4421d84470bbd13b65ef84c70b2a1e3c2fa868e82ab02d40aa434f86620d3a254c3df0e3910fe09e843e88df104c45a44458f020f8c263443f895217bc2c742ef8f421afa094c12908fe0bbc23e843e85df04a41c382ef084211f40ab84670f6e092c2e6803102ee066c5c0829308fa092c158803101fa121c2ca85570e7a0abc43f8159056d0bbe094847d05de11fc21fc1c9070e1e1c4b943e188ce0a7c4ce897284f709ec3a042ef8b66172c158847f039206c40ab843f060a229a171c32b05de11120d0c13b156d04a623f81a10ada04a42108467096207b40f2889100b904a60ab88530252120c2cd857f0b2e11741f0885308fe055c2b682e3057e13b45f783f50b910f8611f83e108de16ec43588ef1236145448e45c9836207245648b0913ce28e40b580d50c550b8e3a5847f02ae0b8a2b6c2b102ae11fc2b0c30505c512062b682a488df223c45a88af10ba145445643e1924a22d44c385ba872b25fc1be42e387ea0b5e0e48b34859f226c2c741a190a60b3c1ca8157025206841f084a50b1e2604171888e834304a4241859b0afe165422e82d7094a1e942c7848103410b5e16b84c70dae0cbc17186f8872b0e544c543e1911a0b8c42d4395881e1d141718872859f0b3c45a82cf072a214c0ab84870b2a054c2c98b6107c21fa444d88af115a11bc4a483fc87c30b3c42983e1115e0e142148745106a2172167c85302ae121c2ca845d059e25343d28716859f0e54094885302ae121c2c985610b3615fc16787e9065e120638989810df6145438842cf87c2103c439874503fe0b3c270891c888b11742228595090210ec45044458aae22ca1ddc87b081e22fa1cac15708ba04a424185950b36164c2bf8b61072a11144df887f137a226437686df07761bca222c3950252055c2418595088a0b640bb85c911320cac19686dc872b055c4df85e7072926fe0bb8444937b1b9c43d87a5117d179e25585e6888b214c0ab823f088a04a424185950e7a226622e8547098e2262222c853047e055c1cac395087626f21cac73d137a0e5422245e790fe179c19f84030c3d26f639e82b6934b2ec407a4987882e1f324b8c9f3125501761bb82bf00b9255e3a983270e8d248e2ca8557124501c6492807111cd248e4b887fe867f02dc661833f0901229e562816b160d1d2e4538922887f121c2ca855713660f8c21f874a9167255c2a34853930e04ca3f9c16915b91ee63f987b88dd71bac3b046b1934a1d7a355c6ad0d6216ac35546eb9166214a017c02f0dd51e8e44284170f4526d64da8756937322b42098936936b104c3a349b38e3a105c3a348978c72105c32e4375912e0dd2464c45f17a50ede1db865a912f30144d8486591920c7c19588968bdf10f42f746c18d820cb418f87008abf157c43244ad882612b24bcc32b12f1218e15f886286033174180486390c626524d8c11b06f91bd618f832d0de90bb647382ed11bd1f1e10d87c6935f12ec24e45ef88be17ba326c67d0c9926b654680d714711e5e3cb87bd082e22aa4d5c639082a1a1a0c4cc0901e9015602a8188907b20f406d80d7135926a66408ce5035d2696206875683eb00740fa427b8ea609ec3a349a184ca0a3a1dbc3b70d01204e4098872876f09ec32e43b595ce036451143b387660ed41db8b2487672b841d98aec933f2b841098ae493372a9406b8a4e932f265c0b081651579265e56e816b1561265601a81f48faf0eb43eb474b872a1d2a4bfc26706f1146e4bf851a91f3079c144451b965e084c59142f585ea146a409c59110f1146e47c89330676146a17ac2f51026146a4bac9cd16591e1e0ad87868d83233419186ee8d5f1abc197878c87770e14214897505860eea14bc319052e0a9448987ec8d1f1b04197868e8f1f))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa44cf807f12ca027c04c8ad91312008c0228aed02a2016c013804710ae2ab410e865300ee13ea02dc151008a2bb404e8a790132262404f8ad904f201fc26884dd000206ac10e8ae700e62744103802315c2085c15f803515d6016c5568c0b01d6297202dc2db075a08e4093817d00b5087610e821515d6032457041ab820606ac5748ae7042a06966138ae0805718a4015817d080e2ab2039c4d50a22134426e84cf12c6259c0778073045607f43828117022a2ab40be8327034a101c2d783d315c506ae08186a115d1054604e8a79019f1fdc06d8448808b027c56c819f01322624011804d013a29e403f820715c2097c0228ae7042a1cdc26784850a3901161038ae104be027c56c819f01322624011804d013a29e403f849f019e139426984dd035605445e480450fee112606889d082a300dc0118653075a11240a8817d00b608ac11c89d1057e0b6a0d5c04d0a3a148c27284dd00462b641688aad03562f2224fc09d14f2121607f8a5c889307cc3d6823903fa27421b5c6610222184a14ec36b0b3d00ce14e80330abe05f409b88a880670a7401987b9097a2da4285855e854f055c2eb403380661ee213ac2a70c1104de13a805880671194454829d001231d440b847b0eca0b9c0a187e1026e00ca218c61702f207ac300440b829606c455f436b8a761fe21a0c479093105be0b784310e3d0a3e34f87270162189a137c65f0909078e31e864c8013002440b40f582e60082004c17703c610842338b7f00ca108412781e303d60a3c135826f08ce0d243b283ad07522fdc60a88d5026e0dc40e48c8d196203d44098008851f10842338bdb09620dac48241e399c60a3c0f18340851f0d7c04e828e8683102c6718341046d102e33f87648683338c1a28616851f0a3c1af432388c21682177c55d08910b7e199831d139e334201ec24116ee00f4144878503de19243748c8285b70eb40f742b18c6a265a130c31f0ab2113a111c3390bc220ea0e5c011186906f61858340828b05143514155817a0d9a0a2c1450d2e26643b941458eb21a5c3df408f88f2127a000c15510ee055c43c8837037a0ac436c82db0692055443b8bdf0b3e14ec2ca85270bfe088c2eb88750396067c13083310216040c0478bc3028a21cc00082de828b055443b81cb03460ac436c85910e821fe43c587dd0f6e16cc09c8145028e06fc1b3860685b7055443b8bdf0b3e14ec0de874102aa12f43fc88110f1506f60aa81bd10ed0ac63ee80e702aa21dc158800302720bbc32d80b10e96269a158c15510ee0b6c15842ef82aa055c43b42db85b61492158c15702aa21dc430832d05620cfa16dc15510ee055c43c8bdf0b262d844be8bab084e0cc416d890d118e0b7e435833b10d10b6e0aa887710f2055c5ef859316c21ad42ca82ef10c22eac198815308da163c191886b053e31b462e8873043e313a0aac15510da196c41b811310f20554436840b0399055641b82db0db20554437865b0fba02c40868741039a04fc3dd42db88ca055443784bb11ee0554437885d0826117c43c886905b60bfc48a82df10d50b6e434815510de217435a8861052a25e416d865a896f11e42f3440b8a662d8425b886882ab1a3c1f781550c22102c1f3c3e700b1102e34783ef0cb611ec3ee86b509761b342e98c6310d2218420587b110b9089e089822682ab1a3c1c3898507de196c41b847b0fba119436c80b1021a188c229838d0272051c1b388b110c221a436081548c471d043c5862302761eea347c7dd0c221a3c436883710f21d043c581a910e211cc2e9841910262772347c8370e821e2c09d865b0692044c31185350a4e06fc05780b110b21b62308c65b106e21e443488d510da2e9c68084b688632fdc218444d8a4e155c2264607816a2182292c1e710dd06f643c886f0fba06f43c5817710f211b443787dd121a1492177c5570a4e0cb4177444d837611344bd41bd82ae06f22b4c47d070e078c0f381eb0ad2181c45d459d8c2216722efc5df109903ee07d811f122e1a3c0638c0c8d1f0bfc25d829f06e90fa61f486868c47188c3a043fd881e0ff233fc147028a008233ec47b039105a60b4817102ca2bd20b4cb1302d22b6a025c089009506ae047817f181604340d5439d8e36044c1ce87230fa204ec3bf463d8c7a19f408788468cbf1b0c08787e71095114e1f7876e865f106c11686090e62114c22c8b7d065d171623185c48c5f19fc347862e8c6b197c01c816b02ca28520c2c0df030a03644d145218c6a1482347c1a90c7119fe0d486508cbf00e416388ed142d18ee170874c8c671854335462d8e9a1ea4420462397ce1e2a0fac00f03e9170667185c08c4326ec06a8a0a8c3b11ec4d7460398422c7a2fac269086900265858aed16722c940048b30881b115c20645ef82ae088a2f3c3ef0935177e3ab81a90f7917265c0819a8b7707b41b345b38f6604a22cdc47b0976126a0eecc291902082c0ee8312829b11ec0a644258f8e10922c6c29f08d200dc490458b87121f6a2bfc76910a115b608686f68a53118c396451788c2118c3ff414d89760532281c1a90ee113b62768bcd0e3913b609e81410e5d138e20a871c888b163433f443f8946180a1f4c3e90c4204fc316443b81a22162206c459038d10260f081e906ed0fa60a08622873b0e6438c433d8b1620aa19bc15b0a05) (ReplayFast.packedGroup 6 0x274401280071446028c0168ae315c2074412c802914f20144024899f042a2b9c2b78aed00b62ba4084803f001613d427e81250a921514112820507f210ac27b808b01022b644c4818d02f5016e0148b8514f100be0038a2315c200a453c82cb058e2ba4573802f170a267a017c02313a200940168ae315c20964024802f15ca02345e08046805f2b840148a79005a2b8c024854f005e0c2c12484551312152c26985e2805f00a453c8365008a0e6a015c5430a8a13e426c806f0a6d001e511802b15ca08e45708007005e2622026c369073500be0168ae3009200bc02d8ae6805f00a461f8a78800f288c0158ae5047200b45718ae104b200a453c802313a2012452e81050a122b64012808b000e30fc5734007842a0b1c0238007099d00ae52e808d04f2008c4e88049133e00940238151099d00a601780291312011401582391892042c01180f6805700ac0178ae506a202440168ae304b6040c028807500d201ac4a98aed033e013456c406b805e267c269802f15ca024401189d10092130a034c02f00562b941a88091005a2b8c2a88b8a809b00bc0148989008a06340da402f94ba022401189d1005e00b4571802b04b6040c0288049061a15d4074850509fe13a42868115034e30ec56c402f804600bc4e8402b805a2b8c574802b04b20692015cae9008a00ac133807c805700ac573802313a201245728355004a1892015cae9184e00ac4cf8ae9008a139a015cae9004627440248045004a022402384d109ba01341338361051608e4124802a809b2ba4014898900622b946138ae10092008c4e880250112011c26c853109a612140168ae304b201440498ad9009a09fa014c02313a203bc0144067861608da026c239012d012e011804d13a100b601189d100962624016802901da2972025c031008a091465781d5009607c426088eb00ce2b94131836d0515019e0228245006201a40ea81f10556008c4e8802501ce2e4457080490426023402384d109de013405c404b80960114136404b95d2087c5738ae3004627440128049005a033c5724029804627440268ae5010e008c4e880290092019c571823b192e033426f899f043613c40e98aeb01720aac42f8b9917ee012a033cb9100a7267c000404d814a2972025caad00922b641688066805b0904016402f81ce03bc1a98988805b098c022828c805707f44c4402786162dda011c02315c200b45738215005a00ac572802706a626240118ae1006a2b9c02485e3099e13542798567005e0aac06280a91446297416380a6805f00b4573804d0692012432c80728057008c570802d15ce083c03588688047008c1038ae4804700bc4c4802303a600b4573804d06920124015823904762b8c13581db0c4a011412b8aed12620832015c049005a2b9c10c85e309b214c426a851109a21374040804d069209f412b825115da2b8c0158a5d15b2020c0758a78805f00b45738027009201145db835315ca023410c802f0aa2134c34a818f155900be013835315ca01143ef802d15ce01341a4808d043201da016c2bf0182009e029898901e629e452e80ff005a039c026802f040e2b841a4804912ca022408b850f09a6012c5568695004e085456c8ae7032e168a025c18f07ad00be029898901e629e452e80ff01ce01341a4804915ca024408b85130a6200bc5708253133e0a0a017c053131203cc53c8a5d01fe01341a4804901ce2b9404881170a2614c428784d3008a03940258695155a06642e98077005e30dc0c340778472091403b827c81cb074c029898901e629e452e80ff009a0d2402480e715ca024408b8511043608645758ae7057e166442f8817024d014e072805301f10396073804d14ba01cc024810503260da41b78ae915ce0b1427a850101ca0c2c1868b7715c5064e0a88ae50102012426d84cf192e178c5718b91133d05460248bc6819b178c0408c32800f14fc2798201000e0332049c04501262444576404d82a201341728ae682a30134181412789aa01240228aad004e06cc56c404d8092013457282bf15ce086432b812715c2074c0268ae5057e2b9c1a68c2515d1049e15f8ae7009a2b941078000819f09541a6862480d70b1c039404d809a0a2202dc215058e015e3c485e2809b0aac022804d14f20afc573824115c6015c4d08ae080af0124022821503a209745c18ae8809b012415f824115ce2b8c5c282bd06262ba452e830d0cea195416e86688093049c0678a7900922f5c5724049808a0124067811b14f101260678a79008a048c02480cf14f203cc4e880df15ce01144b28371096200c4126819300d5012602480cf170229e2024c27912ca012410d899f15d6074c105840d0791012602680e71312008c56c8057155a0b446058be90091015e02680e71312008c56c8087006e06ac02d84d109ba054402b41ab806e0eb41a1415182fa2fb2026c04d15ce0ed406f89d1019302a4337404d809a02160218000809b033c53c8045181e2ba412a816315d62b644c48087009a09e40a8899f01922bb40cf811d069206ac1ad808500ea05f45568239075a0b520d5c10714b9054601180870092136429881510505058e10d800082a30d2408f412795ce0ed406f844881d7095c12a8aed0e6a2ba2067c10b019d01fe05488d080ef09445714045808a0002039c0d11445016e3298162808b)) (q (ReplayFast.packedGroup 6 0x2078c67d0d9903be22f852881db04ec3d340eb837e021a074c6f5117103960728997009d03960c2804e81c705ac56040cf8e3e013a066c57318bd02fe44e8a1281731f64158863281670dac32340a98a5e1e72053c40f094a0c841108b6f12d63152052c13f037e0e84177852c8147190c04bc13f009d024e20983270ac902462bd813f0895023614780b3016a1a62041c2d1009d018e01a876d017e263c1d382ac809f013c3b1872f0e761d4c03187490c56089c3a64063809e1d8c39d87530c5618ec027875300c618ac089872f015e2e9c3c885330a7211045b08577172a31ec41640638106018c0488093011a00dc1a1408d811a020c0318091012626d4027895708d21cbc231873b012e24243af84a50a8e14d42ea409782e6025c018805d06ce07644c284bc812f12bc2e480fc812720440f281ed02e60172048c0630b96023603180830e5e118c0278753011a1d3c253874d00020b7416f8c7509c6079c3ab408d98ea04da031c73b0c561a9c031872e8107013c3b187490e5e1d4c39d808d0d4e044405b8082811b013c42c404d813a0132045c39307b102261c38452810f00144184081885a08a203bc4a3078901ae01b87d6809f18ac397804f0d4e1cec031c0b100c5013e3b1874d08ea01ac2aa8b61009e1d3c19d8b94809f01ac2aa8b610ab6154c0408761009e1d8c3a684750b360f7425d84b5172a0cc4202875f180208c41f7875680d702043b0804f00d61d24315861d0e9a0a54169807705650206315806b0e9201dc0ab82f30e9a0a542654077816a1cba035c06b0ec21d8c03b874f0e9a0cec1534077809e18ac035876102ae000417d807701020f841fb80870a362e446138c5c810f0d8409040818e9a00043ae83f503ba17aa03bcb3507ee0f841fa406b829a013e040806b17d61d8425d8077009e318c3ab4077897611945f8406b8e5e01dc3a480810c561d1c19589b300d61d32040c1c900ee1d2423284bb0c8a18ac39785fb0d6202045b38746810302d4195832280ef072423d807701020724322875f094a11ec36683dd0e5e1d5c3588383010e1d1c044829f0e9e0c8449640898c8a1d7c3ab86b108f61b341ee82ff08d220944a780af0176335c2dc89910eba27c43b140878976206a040c71d0e5e072423d86cd07ba02043ab84ed09c6021c3a38589015e320c3a784a706420e7a043c4bb08d223da040c47b00ef1b341d585d280c701dc23280810976021c3a482ff08f61b341ee808912ba0e9c3ab85890e3a05dc03184b081130dd45fd8848810f022429a808681131a9c2ab8cd30e99021e353810d03990206353810d0ea602043a48763010718143a640818d4e1d4c0868081037e149c29a8ba681030ca42318081039e14d428385270b5206ec22381830a8e1c740bb80830ebd0206040871d0652118c0bb875f094a2dec041c6b103ce17b2040c32902fe060407840778d4e1d8439780b102ae1cec086876100ee16545ef876280ef1cec39787610a4e06ec220858480eb103c6624073916e1d8a037c62f0c5501ae1d184470f2901a64f1849713e9018e14f83190486138202dc1e70251015e1f7834080a700dc1d74051882e1312025c3b30be101262c3875b0f8204ec4134047865a0cfa016c19b00c603d200bc475067211842d34005800a1ffc2e38833000a005c4918c64802f001400b88330ffe1fbc405880c802f005c40681fb089e164c5b0802d0b16109c4198d19066210c200bc0050ffe171c002802d002e0a4441584a502ae0adc485883302ae20ac2be87b703d600fe0b982a4802f002400b402d90462034238802d0092207c023803f101a00143ff82d9089e16542ab85bf065e1fba024c80d000a0bac3ff4047901a00143ff82d9089e16542ab86c919a6190a01fc80d000a1ffc16c8261102900be21084bd175900b64158157130500160fd8833005e20540168005025200dc2f782a70662317401f833d045e04bc30b8020807f00bc40a83e1000b208c4198157005e205401687ef000a0dfc1c083e3105100be4198c6505f22032016c833005e11fc016803f102a2034022c33b0bad00fe13a80e303d20e5a017c83302ae11b441581e71306208a016c157106100ae394813d0ed500a60a580290f7a208c0e4802c805300bc01584ed00521dc401f85f90b2900fe24184710f5500a6015802f007e13b40a581b1008a1f4c2818028808b00ac01783de807f12a4397402f82ae00aa016c1b10bbe06843ab402b83621bac0a581450053072455b402593b624aa011c9c702d62762005c34f117a17f2003c00703a62e641388ae9040e2b945d8802d15c601244b2840d14ba0f2418d830d15d6086c32a400780a600a453c8ae1000e08545eb8ae6800f008c4e88053000e00b45718ae10092015c2f289890a8a1364261808b0a122b62003c007005229e4022811a800f00a453c802d15c6008c4e8804901ce0094003804b14ba002c1b2836f15d22b944cf8107061a02342f4400b805229e40228122800f001c005800f17dd002e5708ae705862ba401189650016103430e82c10721002e5708ae7042a002c00380ad00462744012802d15c62b840e880510092310452e8ae5014a023402384cf03ae12fc092802080172b9c01182c105c9001e5118ae1005a2b8c01189d100920094017800700561792003c02f0046) (q (ReplayFast.packedGroup 6 0x108c2e9893f109a2eb414f81ab0d0e034c204852b0e15034e0f083630c2e2462058c0b109c2010a058c8ab104623fc14c846301a62502029c937127e04bc2c98b6113e22502009c03f01621084000801300a623741c285d311ca0bb40b74053884201c42e988e4802700fc058883f00021084252803311a6069c00987b7070e05cc1f7805311ce31c415288c100120bd416e84750e421bba009c8d3107e10bc1768667022608a400480128453030438489c0834f00cc472815716be0adc25e8c6310fd05be41a88c0816302c4017c081084200bc2e981c907ea2ec40b7402f82e616ec01783a9130905be0008bd10a36069c18340b1810205cc2dd804f196202c40b781c905a105be4c283a70e3d02c60f2808118762fdc10680b103ce0004119881109760d1462e82f512ea124c21240b1810232c40f3804f02520fd4402816e807f24e446f817303ce0204210803f129a174c4a18907000222bc23b892b12e20c9c19c82dd06ad00fe4a58087025204e40a38229007e1c4c058868c807f108401f8bac845315c4097408181021eda113c2bd132908961e083cb0331088625d8cdc843b06cc166421b874e06620b2c165009d085625d881103dd05060d2898e818f018c063837c80c70504031420f828224f2102c1410819080e0a08202826b050409a42018282110a0fec141121107ee0a085cc83e3050428c41eb82820f220efc14108d507760a088f683b705045f841678282059a0ecc14103bd07460a083ce839f050439c41cd82820ef20e3c1410ce506ee0a084b8836b050412541b382820ab20d5c1411339069e0a085a28203050408041a5828216d20d0c1411725067e0a084b08333050422d4197829606c42e8818100921c6c1ce862d063a0b8421f4193905e09942b5418f828222520c3c47b093505fe17b800082b3021402741278352118c5ba40a98826128c46480a9024d054e0a08b668033006c0088018828311a40a0846507210506233846507ee1194234830508ce1194332896e822b234c1f8881e82230d1455140f181e21282074cb910f5e0e3c228403b88320e2423f885307ea00ea06ec74b0b85029e18282d681132d345ab830d14d901d61348c0c80bb00a41fa405180a2000201fc1e500b9004e009803f0f6e1654097842118e20fbc472403f8026165409785b702ee00fc019887f05da239c25a8ca3086e10f433188da807f23541768945194623a2009c1770842054c044801302e600fc240850b11be0a5c43f82ed043e100201fc15900ea00fc2e9887f05da13240a085470bde1bca01fc83f0066234c053840f0a8e10e401f40a79102222436d8473085204442f9407582b220ac376817e807f054c2a383ff08c61fec2148802802700fc0a3812902ee004c11a8089085e0bb403a88d5110e238405388ce80eb21fc4f68114807f037401f837f02ee27b40a980e911aa00cc03a817f88c621fc2a340758fc601d44154141910e238426487a50de1045601985170a8d0376044817701b900fe0448177007e0376097859316c211744f6811501ba04541dd887d081e0be444440dd8a8e21944f880dc822b238c45f82f9119500fe0448153007e115c23d888711c2251426488e902b2103c1fe8547043e0c64140403f8112054c233845b022a118c0bf888711c212940a0803f119d05fe210846713ee22c44f6887f0a8e174c0194141881e16c208ac4670fc61fec41589f7070a22c403ac0750fe9022621087b700e2022440083ef18e10226038838708fa10842338463022a051c0448177110e23842e680310f4a066c3788b8101f9045623e886681d3221c4708075119d016e0a0817e80a3045410d883c808f0854000403b80a62fb2014c12f0b2a149c002874b00b605f401d8029025204e40df80af008e1f844fd4047825e16542938129027206e4223859702ae117439e80510dc6011c4424029807600a2040c1730b75016e074803b870e016c233847d08b60a8c23f81c900760202074c0e9005301c42b4847f039200a2074c071000a1d2c097859f0a7616542ab852702ae04a409c80e9037e02bc0c385a50f46011c2ea86aa830f175428a40e98ef21dec3be85ab0eed00a623f8029010101c623e8387030e119c0b988b10e9600140c7800908ce116c149812f0b2a155c0ab80e900e215e419d88cd008e1c02074c0e9055e1b9c02388c0831f11f4233818704950636097859502ae11742a384c7094e24920c3c14703d604a2040c47d070e119c0e34029830e0fdc014879b078e00041e681290362056c0bd841f035e0204120824500fa12c416482770141061e3cd818c805300043e580870dd600a423381b1009e04ec0c38ab7128a06362b1812d08fa0f0a0c3c3b107ca0fd4584418588fa10cc1ea418383d20d9a0c0c67911e105fe20a839e8087000433b80430e9d054605a844c828b05140b2817115fd05163f98b1a827b044c469413781c202fa097c1570e96121a093c45f0959049623f80288247276406a8a2c822f0b24000411599fa1882087c12f0335043640f864306ba043c35d410b89da1ef2076c99b01b203b2046c3e90c82183c09e808c8213000414489a4820f2be40b28b16820b2694000400d8e360fa4087800c81db0384508402b81da00ac40440ed827e03b2081c247051103fe0b08ac681eb07a44ad40f38a36) (ReplayFast.packedGroup 6 0x23c027824b008e2c740e983cd000e0a6c3a88037010607ca03fc0471639010e126819e802b010c00a800f0429010e181801580060bfc021801510b2047a00ac003002a01fc58e82ff001e2a1c05680e70c6603ac0f140ad80062a1c021801500fe2c7417f800f01ee18cc075861a802b000c17f8015015a08640ab8b1c802b000c15c847905fe010c169800f0c860fbc027824b00aa2b0c0b5813f160a192c33d809b17ee005403e869b0c3102b6007822f042d010e15f8003003a17640218479093612ec18140438416010a03fc00317220bfc0078c2906022cb2021cb1d02ae007646880430ff9003e007858101b200745c888d10ffa03cc021c00309160e9c0d9401d80fe2a1c00780d9003a0d940a78042803b01fc543800f0b0203641818ce3057606840a1400f800601fc54380d117de278c00d800f003a02b406f8b2b01b60bfc26b811e81b7000c23d81990606166c1d381f480ff038406d873f165601fc4f142518c3a000a125c06f1115085600184bb04962c140d881530429092e027806f02e205ac5978ac305b6000c25d8152842b08540014219984e0862084c0030cfa072c15f81e700c625cc0788108848b2b540238ace80e724cc08988548093052c02480730362258211fc3dd023a089a11ec91701b908ee02780850ccd08e619c892881ff06f4027822f01fd08de07589e0846b00044f04233824a1a1a0bfc22f16a505460b38288819b05fc46e884f02a2058c066422f845e0bc4341422f867608ba09ecafb00022bd2059c83f027a02ca118c93304561a4a117c3350cd508b654b8aa905862a92077c45f08c603bc158880884570b841998aa2817306c4027811f017108a65a08047169d089e001849908f20412111ccdd00050886001803b012e079c01e421f80061b3425d82ff1036018c06b821f122e0374403421f800612ec0e44219972202c210bc1bd1659084e1d68104816300ec0584003809e021400141438576053c05840d5943203544e34117808e2a42041c1e103d2108c1f78479033e124c2488213042e00840a181eb044a020c61d8116842f006c08042138846067c2498183054611e419b4207985a18c40f7419383260a220abc12f02ad00fe01f809683ff04bc4f540d9946a036459541d7953e2a641868a56807f1b1401f41c986f20e5406e414f829e2c9a0d3c9e7176204bc4f0418d81d62b3a0c4c189152204bc55041898002058c54b414f965a0c34531411d87ba01140c484790d9a23e4022818907ba04740c684790d9a07240d38207011600840a780bb0f0619220d3c045031a069c1ee818908f21b341008059023907260f08288834f01141ee8367040e022a006c00d06e604344ac85da8343310c04b411d823a099c1ee8189008a11e43668344823b081c1ee8189008a11e436681a1013a04720d0c1a107ba062402284790d9a09ba0d0c053004e06840978a8f061a29520d0c12f152906361ee8189008a11e436681e9051106263328977008904de22f880e808b05bc0278045024a0a240f3893681af00ec16040bf826e02fc06b8a50808b0f74078804502df04a4027415780022cba09cc267188500e601c8047132d00061098000825f085c000412987ca0002092c3eb0001048610c800081d707fc00040dd86160d1a053c30b0551010e18b8042812f0c640214087845a010a040c311008501c60eb8226802f0c9400b4061950a125c549405d8312000202ac1a10a79000e0018690808b000c4a2403f862a010a01dc29f008500be4558327124d001603080fc8007000c0bb8125000a00ec00140298f8606a44274005800a00a4092400582ee000e23f815702de00a400183f50e96079c0534003800a000c45a8001025e16542ab8097121e16ac01f4005800605bc094813908fe22d40028073010e04bc2ca851f00aa167c29d8527037e02bc42a85d50e2d00160b78003116a04bc2ca81290f921dd438181210d71000e0ab84a308da00bc0028003008a08fc167404582de055c23f874b0052079c2b04003805e01140b7847f00060172022c16f075a00dc0ab847f0e96029c0278005029204b40d881570b1a19f41bd400582de00bc0ab8bdf0b262d842ca84a3012e01c400980050da21c4c4f88710800b05bc04b8013000a00bc25580dd0bee1bea017c16f012e01140948139031a0004017801300e203ac0ab8bdf0b262d8417188af13e222b2038c08100e103ae002815717be167c29d85950a4e11fc255887f01d6100c05785d50ca106360d3804582de00240c6804303ce055c5ef804f0392011414e883e808b055c5ef859f0a7601142bf841110890726021800905f21eaa0d3c16f024204a20c6c16f031a11fc02ec05d02ae11fc3a580a6831b08f40b7c159012e1a1a001c1e7000504863f08bec812f0014097859502ae025c09c85f8812f00140ab839908fe0fdc0e48097159102c6189804280a70484021404586160c7c0c64041821e066c01b81430bb900fe01f801311ae010447f8001008a249c16e882308c6250445280b100a6034e2a6804280a7249c14c831d087e014c18740b1909a249c089868680a7249c18e8475043e0fec111835904f20d7c1b940418002011441184a5025622ac4938463109a01043434045808a014c17f8220808b23fc05884230ba624fc4a081570e96034c022804281a7)))) (q (q (ReplayFast.packedGroup 6 0x162010c1b113b22ec401082370c5900a613b800d0362177c00e89d8800b00140ac8028800b012c1c3807d000900a60028029038a0814003804f03c6015407f82d1005b014c5fb8344800b012c48080050096021c0b5808f005a012c0ad808700520f0407a4087800a047c02581e3001a00a4043808f009e08cc54683730572028c02a8ac8811f047c0068863136d021e0f38977135a00b203ec1e303bd01660d8805e800b012c006800505122f5c0a884af029e016422c807d0326067203ec005001a2f5c134807d0103026407c405984ba0e3c40b8058800b012c04080f3000a074421d8900800b02040c384af01e6012c0f1800d08b208141e8815b060607645c88c130576256c671800500b10206007800d029e059c1db808504f5019e42086330c2a15b2025cbb10096019c1cc83f301e5012e006830300ce0e640f18b7917ae0a242fa87fd04920ae402283f31876015409a81a71186057c02580fd0d49019e0ac800d0606019c0f3802c80db0564338406780ce056433686890cf603ac19c804f00da2ec4590406d801a0c0c0f181bd185200ec09a805519da001a033c685010a1d52032cb3d16920c345354061841201e4074404188460194020405f82960fa40378ab6805b0a241db800e80530c0c00640258f26042a010c029009d0036128800d17ee30ec00781210041007e09d87c4801b009400f800d001d007e00f8b7905120b940f3804507e6011c5914025803e0684047825702ae12bc0278121001e064c012804701c62c0a012c2e7006e07cc02f814a803f007c0478025005a013a02fc0030ea100b627d879f114d00965fb8c3b001e00860008602803f007c5998799036e013c65884fa803f007c4818239128d007e00f804f1962182c27d401f976232c447d4011842e0de2006c0011762048458f400b82f2018401083f302e6004400d838b0016019c03c800d04ba00ec06e801f042e1bf200fc05903ce0a24036400b80c200841f9801100360e2c0308067004201e400f89f7075a0eac005828704820094125802d06960164062804f0e12008a012c9f700160a1c019815302ce02040bc805f103e234c0128115064502060108cb080bf00340338061075a27dc005828702ce013c3ec899705d202ca005c06113ee01e400f8021041a003402f80e101021c24005408184de00aa033c17303610186030838d0362008403389f7020a03c4144406780ce094c33e825480cf006c03081e70d9e04b410b804f05ca0512030c0210f0a041404f8099048e043c0a58cb1019d017e004805f03620282010c061004205ac3c24061803600440658061003e106c03c815b0866096a030c01b0022032c0d0815b00420664102824b033d00ae090800100c1008603c801f00332e64045400d803e01e45cc809d001a0414045800d813a025400680190faa0eac008801b071627dc00f81e30332029c1278087023e002402c4019804201e404e800d0faa10d41d5801100360e2c4fb8095003e085c08c824f109200ac00c80668057020412e400d813a01e401581e7018609ac08c800c8187027403c834500d2036c0588179035901a6114812100022d12015c3f3004302540b587d5035601c407d400d81ba072c06b400b801e01a40bf80c302de00ac005867d04a60af40e6800f00d205bc0bf867d0056002c0618253057a08940d5803500ae05040f0821d001a008408f421d877e256a006c17f0186003c034867d02de00ac00580570282078415e81ab006a094c08b83db071e0084001800c804302ec01041d784de075a0e9c1130455071e0e880ce82ff00ac181806902de00ac005817e82df01a4007867d0056002c061825302de0fca08bc117153905be12980ab0435030e0158bf300d100ae03482170056039c0618c6305f900ae034816f0056013a0d9c2fd074e08720b7c217044e1fc412c402b842e068402b8253036609ac06880e10156309c0b7822502822e041588003005506ce10b817f80ae0bf20b7c3ad038d017620f83f2801701a4027800f0496050c005810500ba04944bb80cd810a1a1a02ecb51008e02145a18c2702fe0862005c00f03fe092c0a18085019a2d440238b4303a626540b7805d041a30ac4d48b5519c6002c222416f932a00d40ff824b11760e1c0d98c94819b05bc09280cd0d0e0e1c10e40cd80661a2c49480cd00fd00ae316802b157509f603783e91575020e1ce83e88007020c001406180c2000a103c2070005061e0c3800281e303c4001405780ae000a01ec03d000503ee07d800284f31674001414d829a000a047c08f000509de2cd800284eb12dc001426d8e56000a135c6d30005099e412800284cb18c400142638d9a000a130c6450005097e4f4800284bb2614001425b89d6000a12cc5d30005095e5c6800284ab2e1c00142538932000a125c4930005085e25d8002842b123c001420b891a000a0ffc4890005078e23d8002834311e4001416b87de000a0b2c4970005055e24e8002829f12440014143892a000a073c2ff0005038631b800281b703642a0890e81b30cec199893280d3000c06c89f900d2036c02389ea81bf0eb43a840db976203644fc83cd13aa30845fb816513bd03660ff80d913be2fdc61040d982e2013a056c8d5000501fe0ac8642802b263c06b400f802a2cac03f8bb100060054595800f171a) (q (ReplayFast.packedGroup 6 0x68c0d88bf7068a0104016833b00ca1f4c426884b027e0b841158ad304de01540ca80ab01f900b610b802d0025010610b801d116a20cc4a0893310aa11bc193846302260b844af89ca802700340178012801b2104406800d121d004e030805f00a6085c00e801300e608c2009c06100be014c0278217003a0cec032884b05c20104009406580c2085c00e800d03a6207a030c6430ca20034349405f809e00e40268217008600740de803b01ae0154068818101da05b42e8402f842e338c0304013809a0074170833916ad003610b800d002601b423a80390d0e229401789270966044c17085bc8073013410b801d03ca0a2401c8273020a022c4b94013801a109c01c88ff00d6004a01cc04d042e0074144810503f225ca009c463042e128c34388a5005e2064493400d809e013410b801d09460e6409f80650026109c006803919c601d402f865d114622b408982e103f214f453a4075809a010c257812b125e26e2009c399002601ae3cb81770255004e10b84a3009e04fc032801319c601e403588a3107607dc2dc406b8946013c09f806508c6085c00e80770d0204dc39983210876014c48880be80cb085c44787b5082604da009c04f027e004c030c217003a000c1a285ad0412008c02940398946003401c841300bd00e645680030071017e1cc8043003a04dc190814101ad004e01c8413002500e610b801d0cba228c08982e106720442009c217094604dc1a2832100a5003600680650026013401f83b1084e088c0d78cb1190206c4027803f179e00e2012c04d03f9004e1d8800d009a00fc4088222801b004c0278129001a017c03080af0e12013c0f7878300490186027812900fe2364066405f802600343a84013809e0034214801302520ec421381af08320e240998cb10316320463f816904820ee409e401f89461a1c321868101261972006c01f009e10a41d88129001a017c032841d00c2056434386430ce204fc0c640658852004c027405f809e14f40ba8013810a1a32006c01f01e20aac1d88013001a04cc47c821280270e64009401f809e016421483b1036204a4032805f026601ac00f833c80bf0ec4027812900be01940f1889e80d704cc55f81a90f8901960278129004b009420580850c5d017e078804f1762041414481e7029600941224059809e0214328400582120012026c24b0009012e10a8004808f082c002404383fe001201fc1650009009e0e18004803b050c00240198032079c0f282bd000600740148105009a009c01bc11d004100a6002824b0756067a00ec005000600fc0298419170a067c12581048033000c00e8018804709ac06c8068803b007415e8003048204745c28023012d007615e80031326025c00e804d023a008e1f980218112011c032401d800600661f981048007068400c816b00060504002801902d6000c3c28165003a0b04014891e803b000c00e801880070014010801902d607d4125815300d6000c0b281a1036600ac5f78022805706c403783e904fa04841364021800a006412581650056008405d80bd02d6068403881008043001400c824b175a000c08f826b047a00ec12180968007001400c80030496091c0cf4003800a00640108165013a2e141258c9d051201d442481cf12a20f6c112815501f6000c6574021803205ac0f785c1050a244c00280190b822e141258165109100660108019006e052c61e80ce804307040024019800a00640a18021033e026c0e08191019d008600281a1003203c401b8143004206c4101804f01e207bc018871e806f006401b8ce3070e010c0068c210309010e00c8303006f001401b83870032050c0d081190086204403d83ec808724c413c4037800a0e1c00c81430342047c48b80f11842022c0c284190266069401b820702a60522020c1711631006602181a104a6085c08f809b003212bc2e08041009609940a381b48097010c0d08253042e170400c809b023e01040f740438342094c10b8ce3023e010c00c404180120102021c951034205dc0ec8184803300640d08253042e06c42e082e5008605640374043962a058c58d401983c6094c10b811f19c6010c20481e10031010e0f18253042e047c4a885cb03c607ea018c1db00f5008e002802302d6052c0d881c101c900ae160804301f500a601880fa8047001412581e302a6008c08f821f000a092c0b580208047008c00e800382d6099c1508003126a03ea011c16b19c6026c2e08041003a035c610834501b601a200ec16b03dd003e0158116801b00140b281e3113e04ca003c159000e013c0d4864302761c240be80c1001a052c0d889c4801b0014321817d0e12013c09d81bf0a5a157400381a9018219f40d889550c3e08ec09d817d065a210c184838903320a4c15a40078ca2013c38487d3027606fc296855d107e210466986d4800b00345f78005001e001c057814d042e0074011802902a6017c09180d50bbe07740464029829a07ba011c14d042e06c4010c15303dd00760a68750801f001410b8811000a09dc1d6804f042e09d40d88cb105a100360028277042e003413a83a70036078c0ae81ba801b05340fa4007801a0014027801d0ffa09dc1f9814d01be271c13b802302c22fdc00383cd11fa08d4007401d803a02b4002401d809e001413b800d042e012c0148275003a0082025c399010a) (ReplayFast.packedGroup 5 0x56430f400d98c600c40a5871e80170494052400584760006009800b001e00040d0800503ce00340a9818f18422ff40e3400f8002068400580050026003c0e884cc801f001400081a10026005410c8c271722006c131800f0c922fbc0eb8019000a00040d08263001e0edc0b1883c8027006c00a800500020684131800f0025006e00280010342098c006800b0512054c0f48101003606641c7817a803300340028001034200e200ac00f01ee02ec0068001000a0684129800f00160afc4b481008003000400280f08003005402581f1002a034c007800500320afc0de8001045e009c028401981a604e40068151001e001447c803d023a09bc00c401581a606f400a401995522a6c1868a58802b2ec40698005001a041411f802104820a22007c00f002a039c15f8858802b000c0058014801f000c005800f002b00b4160400f81ce047a005c005001a097a002c03f001a003c002800b002a000c017891f03da088a00ac00f000a005400c8799006e034401f800b008e0af401a81a506ee010c0114015807e003c002800b00f2011c00680d70582072406e818308b2077c290822f051201a2007c03f008e00345d8820f079a07ac0ec800300ae0074151803b04e22fdc5f7800f0a42013c1178107076e054c5e7802a801f2ec415e81ea800b00340028bad001e005405d80bd008e0af41d5810100ba050200ac00d175a011c07e81a507560934462400f801a2eb400187f0800b046c02080c9008202bc01f83dd002a011400782bd000a0434306837304ba0dfc1d04045802a010415e8043988200dc61d8047001a018c0a9803f129e09741d38131001a088c1128201017203bc4108196802b00fc00689b1039200ec00a8096808300fc16082a301ae00345f7811b0a42072411781bd00d2040c0cf4023801e008c0334019807e011c0068019003a02040634039857e094a00ac03b007e078c0ea82410436005201bc03f001a02c40ea8029033e090c00a4001800204bc0b18b4080032d4c0008b48805f000c016cbb10031007600680e706f900360268217003a003400185c10209003600681e7005a013c338802f024a23fa017c04d003a009c076402d805a085c006804d03ce010c0388055033200bc3278039006e06f41108012806f00dc0294039809a30840e88bf7019d00de006804d003a079c011803d006d00be021804d003a00340f3802d00e2015425782171762041461d804504923104122822d0336020a016c217001a00740f0804d03ce035c16081bd030611640168bb1020a011401e8020805b013402189d6802709bc0c4400d842e010c00e8039009e0184006802f0026))) (q (ReplayFast.packedGroup 3 0x173c0df4017800e0f74005893b0ac900060008032802b0334027401387e6001a006c007009a054a004c025000f001c00980ad0002056431c86930946199c003821700b2190c02781b1001a225c32e832b024d001e000801302b2002431c83e7000d0026000801302b21a4c340866702ee1a3400a80090c7e005c33840158002056434086670d2609bc38486050ce1004e00081590c861a4c33386870146004c32e832b0151004e0ac86870146013c009806f024a102a009c00102b21a1c321800f0d26028c251842304b200cc63a80af02ee1c1c2e2400f82b2190c002800f065a02dc3438159000a190c005804e801f) (q (ReplayFast.packedGroup 2 0x128c02480090421000600a8013000e013c01f83dd000601fc09f80910b6e00142558001074a00442c183310a5e02140dc869308822e52002c07f001e00140098007009e000c00b83dd0016159402d80af016a00644d5800707ba0984006801e803311bc64387cc802f001c1ee813f002e12ac1d285830a5e) (ReplayFast.packedGroup 0 0x200a400340018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19713 : (runProg 6 (evenMask 217) (s19713,get4 s19713 0) p19713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h77 h84 h90 h91 h93 h94 h98 h100 h107 h110 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u95 := (R (R (R u93 (R (R Z1496 u77 77) u89 89) 93) u94 94) u125 125)
  have u85 := (R (R (R u93 (R (R Z1498 u77 77) u89 89) 93) u94 94) u125 125)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u91 Z1580 91) 93) 95)
  have u87 := (R u95 (R u93 (R u91 Z1590 91) 93) 95)
  have u79 := (R u95 (R u93 (R u91 Z1591 91) 93) 95)
  have u127 := (R u95 (R u93 (R u91 Z1592 91) 93) 95)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s19713 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5380 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1787 u3 3),(R Z7181 u77 77),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R Z2743 u21 21),(R Z4594 u107 107)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z5712,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z2054 u56 56),Z7437,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R Z3092 u64 64),(R (R (R Z4886 u56 56) u76 76) u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R Z5806 u107 107) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7632,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3443,(R (R Z5033 u56 56) u120 120)⟩,⟨⟨Z1089,Z6912,Z1089,Z1089⟩,(R u57 Z2509 57),Z3782,(R Z5243 u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5401 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1879,Z7216,Z1879,Z1879⟩,(R u126 Z2816 126),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R Z386 u68 68),Z5734,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z2117 121),Z7481,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3123,(R Z4914 u84 84)⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5834 u127 127),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u62 Z2356 62),(R Z7751 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3531,(R (R Z5072 u84 84) u127 127)⟩,⟨⟨(R u7 Z1148 7),Z7038,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2584 u34 34),Z3866,Z5273⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u98 Z1951 98),Z7275,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u57 Z2941 57),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z2185 u110 110),(R Z7524 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3319,(R Z4944 u90 90)⟩,⟨⟨Z882,(R (R (R Z5861 u56 56) u120 120) u127 127),Z882,Z882⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z7824,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3645,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120)⟩,⟨⟨(R u95 (R u91 Z1372 91) 95),Z7081,(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,Z2643,(R Z3895 u76 76),(R Z5302 u127 127)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5669 u56 56) u100 100) u120 120),Z290,Z290⟩,⟨(R u7 Z1997 7),(R Z7346 u77 77),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4861 u76 76)⟩,⟨⟨(R u4 Z564 4),Z5784,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z2249,(R Z7590 u28 28),Z2249,Z2249⟩,Z3378,Z5008⟩,⟨⟨(R u4 Z973 4),Z6359,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2485,Z3716,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩,⟨⟨(R u98 Z1743 98),(R Z7130 u28 28),(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2674,(R (R Z4142 u84 84) u100 100),(R (R (R Z5362 u90 90) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5384 u90 90) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1814 u100 100),Z7195,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2766 u125 125),Z4666⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z5716 u127 127),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7449 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3104,(R (R Z4893 u76 76) u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z5812 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7695 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3454,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R Z1102 u30 30),(R Z6961 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u121 Z2538 121),Z3806,(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1900,Z7223,Z1900,Z1900⟩,Z2836,(R (R Z4761 u76 76) u84 84)⟩,⟨⟨(R u65 Z415 65),Z5739,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z2131 u107 107),Z7486,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u62 Z3181 62),(R Z4921 u90 90)⟩,⟨⟨(R u1 Z825 1),(R (R Z5844 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u62 Z2364 62),(R Z7757 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3566,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨Z1193,Z7048,Z1193,Z1193⟩,(R u98 Z2596 98),Z3875,(R Z5281 u107 107)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z5634 u96 96),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u98 Z1963 98),Z7284,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u57 Z2945 57),(R (R (R Z4829 u76 76) u96 96) u107 107)⟩,⟨⟨Z500,Z5763,Z500,Z500⟩,⟨Z2204,(R Z7529 u28 28),Z2204,Z2204⟩,Z3328,(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5868 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2454,Z7830,Z2454,Z2454⟩,Z3663,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z7088,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,Z2647,(R Z3974 u76 76),(R Z5309 u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z2013 71),(R Z7378 u77 77),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4868 u76 76) u107 107)⟩,⟨⟨Z653,(R Z5788 u127 127),Z653,Z653⟩,⟨Z2253,(R Z7594 u28 28),Z2253,Z2253⟩,Z3386,Z5015⟩,⟨⟨(R u4 Z980 4),Z6638,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2489,Z3733,(R Z5198 u90 90)⟩,⟨⟨(R u98 Z1756 98),Z7152,(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2681,(R Z4162 u84 84),(R Z5366 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1824,Z7200,Z1824,Z1824⟩,(R u62 Z2781 62),(R (R Z4735 u76 76) u90 90)⟩,⟨⟨(R u7 Z343 7),(R Z5723 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7469,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3114,(R (R (R Z4901 u56 56) u76 76) u120 120)⟩,⟨⟨Z774,(R (R Z5816 u107 107) u127 127),Z774,Z774⟩,⟨Z2332,Z7715,Z2332,Z2332⟩,Z3472,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u85 Z1109 85),(R Z6999 u28 28),(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u121 Z2547 121),Z3854,Z5261⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1919 u69 69),Z7243,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z2874 u87 87) u120 120),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨Z452,Z5748,Z452,Z452⟩,⟨Z2159,Z7497,Z2159,Z2159⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z4928 u107 107)⟩,⟨⟨(R u65 Z847 65),(R (R Z5850 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2401,(R Z7762 u28 28),Z2401,Z2401⟩,Z3613,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),Z7068,(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120)⟩,Z2613,Z3879,Z5288⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5647 u56 56) u96 96) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1981 7),Z7289,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2951 121),(R (R (R (R Z4835 u56 56) u76 76) u96 96) u120 120)⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z5767 u127 127),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z2212,Z7557,Z2212,Z2212⟩,Z3352,(R Z4986 u96 96)⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2463,Z7844,Z2463,Z2463⟩,Z3691,(R Z5172 u84 84)⟩,⟨⟨(R u1 Z1672 1),(R Z7097 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2658,(R (R Z4002 u76 76) u100 100),(R (R Z5346 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z2021 71),Z7400,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3021 57),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120)⟩,⟨⟨(R Z678 u30 30),(R Z5794 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z2257,Z7614,Z2257,Z2257⟩,Z3415,Z5019⟩,⟨⟨(R u4 Z989 4),Z6886,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2499,Z3758,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩,⟨⟨(R (R u98 Z1760 98) u100 100),Z7156,(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,(R (R Z2713 u100 100) u120 120),(R Z4218 u107 107),(R Z5371 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5396 u90 90) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z1836 4),(R Z7205 u28 28),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u126 Z2803 126),(R Z4745 u76 76)⟩,⟨⟨(R u71 Z364 71),Z5728,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z2095 57),Z7474,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3118,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z799,(R Z5827 u127 127),Z799,Z799⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),Z7727,(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,Z3500,(R (R Z5060 u84 84) u96 96)⟩,⟨⟨Z1121,Z7019,Z1121,Z1121⟩,Z2560,Z3861,Z5266⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5607 u96 96) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1924,(R Z7255 u28 28),Z1924,Z1924⟩,(R u57 Z2935 57),(R (R (R Z4781 u56 56) u76 76) u120 120)⟩,⟨⟨Z462,(R Z5753 u107 107),Z462,Z462⟩,⟨(R u98 Z2164 98),Z7515,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R (R Z3235 u31 31) u64 64),(R Z4936 u127 127)⟩,⟨⟨Z864,(R (R Z5857 u56 56) u120 120),Z864,Z864⟩,⟨Z2407,(R Z7768 u28 28),Z2407,Z2407⟩,Z3618,(R (R Z5121 u84 84) u96 96)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z7075,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2632,Z3883,(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨Z269,(R (R Z5654 u100 100) u107 107),Z269,Z269⟩,⟨(R u7 Z1990 7),(R Z7305 u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2961 121),(R (R Z4845 u76 76) u100 100)⟩,⟨⟨(R u4 Z555 4),(R Z5778 u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z2245,(R Z7578 u28 28),Z2245,Z2245⟩,Z3359,(R (R (R Z4999 u56 56) u100 100) u120 120)⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z6151,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,(R Z2477 u64 64),Z3710,(R Z5181 u84 84)⟩,⟨⟨(R u98 (R u65 Z1695 65) 98),(R Z7118 u28 28),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2663,(R Z4026 u76 76),(R (R Z5355 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z2030,(R Z7413 u28 28),Z2030,Z2030⟩,(R u121 Z3046 121),(R (R Z4882 u76 76) u127 127)⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨Z2261,Z7624,Z2261,Z2261⟩,Z3427,(R Z5025 u107 107)⟩,⟨⟨(R u93 (R u85 Z1067 85) 93),Z6895,(R u93 (R u85 Z1067 85) 93),(R u93 (R u85 Z1067 85) 93)⟩,(R Z2503 u110 110),Z3763,(R Z5236 u96 96)⟩,⟨⟨Z1765,Z7165,Z1765,Z1765⟩,Z2719,(R (R Z4478 u100 100) u107 107),(R Z5376 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5381 u90 90) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1788 u3 3),Z7188,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R Z2744 u21 21),(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨⟨(R u7 Z336 7),Z5713,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z2055 u56 56),Z7440,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4888 u76 76) u127 127)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z7690 u28 28),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3445,Z5036⟩,⟨⟨Z1092,Z6913,Z1092,Z1092⟩,(R u57 Z2512 57),Z3783,(R (R (R Z5244 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1893,(R Z7217 u28 28),Z1893,Z1893⟩,(R u126 Z2818 126),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨(R u1 Z389 1),(R (R Z5735 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z2119 121),Z7483,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4915 u84 84)⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R (R Z5835 u56 56) u120 120),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R u62 Z2358 62),(R Z7752 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3545,(R (R (R Z5075 u84 84) u90 90) u96 96)⟩,⟨⟨Z1182,Z7040,Z1182,Z1182⟩,(R Z2585 u34 34),Z3868,(R (R Z5274 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R (R Z5629 u56 56) u96 96) u120 120),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u98 Z1956 98),Z7276,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u57 Z2942 57),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5759 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z2194,(R Z7526 u28 28),Z2194,Z2194⟩,Z3322,(R Z4945 u90 90)⟩,⟨⟨Z887,(R (R Z5863 u56 56) u120 120),Z887,Z887⟩,⟨(R (R Z2451 u79 79) u127 127),Z7825,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3647,(R Z5138 u84 84)⟩,⟨⟨(R u95 (R u91 Z1373 91) 95),Z7082,(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,Z2644,(R Z3903 u84 84),(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨Z292,(R (R Z5672 u100 100) u107 107),Z292,Z292⟩,⟨(R u71 Z2007 71),(R (R Z7357 u28 28) u77 77),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4862 u76 76)⟩,⟨⟨(R Z620 u29 29),(R Z5785 u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z2250,(R Z7591 u28 28),Z2250,Z2250⟩,Z3382,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z974,(R Z6409 u28 28),Z974,Z974⟩,Z2486,Z3719,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127)⟩,⟨⟨(R u98 Z1744 98),(R Z7132 u28 28),(R u98 Z1744 98),(R u98 Z1744 98)⟩,Z2675,(R Z4146 u84 84),(R Z5363 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z5386 u90 90) u107 107),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7197,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2772,(R (R Z4722 u56 56) u120 120)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z5718 u107 107),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z2078 u100 100),(R Z7450 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3105,(R (R (R Z4895 u56 56) u76 76) u120 120)⟩,⟨⟨Z758,(R (R Z5813 u107 107) u127 127),Z758,Z758⟩,⟨Z2295,(R Z7696 u28 28),Z2295,Z2295⟩,Z3458,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u85 Z1103 85),Z6964,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u121 Z2541 121),Z3823,(R (R (R Z5255 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1903,Z7224,Z1903,Z1903⟩,Z2838,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120)⟩,⟨⟨(R u65 Z422 65),(R (R Z5740 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z2136,Z7490,Z2136,Z2136⟩,(R u62 Z3191 62),(R Z4925 u100 100)⟩,⟨⟨(R u1 Z827 1),(R (R Z5847 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u62 Z2365 62),(R Z7759 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3568,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨Z1203,Z7049,Z1203,Z1203⟩,(R u98 Z2598 98),Z3876,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R (R Z5635 u56 56) u96 96) u120 120),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1966,Z7285,Z1966,Z1966⟩,(R u57 Z2946 57),(R (R Z4832 u76 76) u96 96)⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z5764,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z2207,Z7547,Z2207,Z2207⟩,Z3337,(R (R Z4951 u90 90) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5869 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2455,Z7834,Z2455,Z2455⟩,Z3665,(R (R Z5156 u84 84) u127 127)⟩,⟨⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z7090,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,Z2648,(R (R Z3978 u76 76) u84 84),(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R (R Z5684 u56 56) u100 100) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z2016 71),(R Z7381 u77 77),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3018,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z654,(R Z5789 u107 107),Z654,Z654⟩,⟨Z2254,(R Z7595 u28 28),Z2254,Z2254⟩,Z3388,Z5016⟩,⟨⟨(R u4 Z982 4),Z6669,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2490,Z3735,(R (R Z5199 u90 90) u107 107)⟩,⟨⟨(R u98 Z1757 98),Z7153,(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2682,(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z5368 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5393 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z1825 4),Z7201,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u62 Z2789 62),(R Z4741 u76 76)⟩,⟨⟨(R u7 Z344 7),(R (R Z5724 u107 107) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z2083,Z7470,Z2083,Z2083⟩,Z3115,(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127)⟩,⟨⟨Z777,Z5819,Z777,Z777⟩,⟨(R (R Z2342 u110 110) u125 125),Z7716,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3475,(R (R Z5051 u56 56) u120 120)⟩,⟨⟨(R u85 Z1112 85),Z7016,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u121 Z2548 121),Z3858,Z5262⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1920 u69 69),Z7244,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R (R Z2875 u87 87) u120 120) u127 127),(R Z4773 u76 76)⟩,⟨⟨Z453,(R (R Z5750 u56 56) u120 120),Z453,Z453⟩,⟨(R Z2160 u34 34),Z7499,(R Z2160 u34 34),(R Z2160 u34 34)⟩,(R Z3232 u64 64),Z4929⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z2402,(R Z7763 u28 28),Z2402,Z2402⟩,Z3614,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩,⟨⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z7069,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,Z2619,Z3880,(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5650 u56 56) u96 96) u120 120),Z247,Z247⟩,⟨(R u7 Z1984 7),Z7290,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2952 121),(R (R (R Z4840 u76 76) u100 100) u107 107)⟩,⟨⟨Z547,(R (R Z5771 u56 56) u120 120),Z547,Z547⟩,⟨Z2242,Z7561,Z2242,Z2242⟩,Z3353,(R Z4987 u96 96)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6074,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2467,Z7846,Z2467,Z2467⟩,Z3696,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩,⟨⟨(R u98 (R u65 Z1689 65) 98),Z7100,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2659,(R Z4010 u76 76),(R (R (R (R Z5349 u56 56) u90 90) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z2022 71),Z7404,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3029 57),(R (R (R Z4875 u76 76) u107 107) u127 127)⟩,⟨⟨Z689,(R (R Z5795 u107 107) u127 127),Z689,Z689⟩,⟨Z2258,Z7615,Z2258,Z2258⟩,Z3422,(R Z5020 u127 127)⟩,⟨⟨(R u93 (R u85 Z1054 85) 93),Z6888,(R u93 (R u85 Z1054 85) 93),(R u93 (R u85 Z1054 85) 93)⟩,Z2500,Z3759,(R Z5206 u90 90)⟩,⟨⟨(R (R u98 Z1761 98) u100 100),Z7158,(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z4266 u90 90) u100 100),(R (R Z5373 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5397 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z1837 4),Z7208,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u126 Z2806 126),(R Z4746 u76 76)⟩,⟨⟨(R u71 Z368 71),(R (R Z5729 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z2097 57),Z7477,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3119,(R (R Z4908 u84 84) u96 96)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z5829 u56 56) u120 120),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R (R Z2347 u77 77) u125 125),Z7728,(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,Z3501,(R Z5066 u84 84)⟩,⟨⟨(R Z1128 u94 94),Z7020,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2573,Z3862,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5608 u96 96) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1928,Z7272,Z1928,Z1928⟩,(R u57 Z2938 57),(R (R Z4788 u76 76) u90 90)⟩,⟨⟨Z473,(R Z5754 u107 107),Z473,Z473⟩,⟨Z2166,Z7517,Z2166,Z2166⟩,(R u126 Z3302 126),(R (R Z4939 u90 90) u96 96)⟩,⟨⟨Z875,Z5858,Z875,Z875⟩,⟨Z2413,Z7819,Z2413,Z2413⟩,Z3619,(R (R (R (R Z5124 u56 56) u84 84) u96 96) u120 120)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z7077,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2634,Z3884,Z5299⟩⟩,⟨⟨⟨Z270,(R Z5659 u100 100),Z270,Z270⟩,⟨(R u7 Z1992 7),(R Z7313 u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120)⟩,⟨⟨(R u4 Z557 4),Z5779,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z2246,Z7581,Z2246,Z2246⟩,Z3372,Z5002⟩,⟨⟨(R u91 Z958 91),Z6206,(R u91 Z958 91),(R u91 Z958 91)⟩,(R Z2478 u64 64),Z3712,(R (R Z5182 u84 84) u127 127)⟩,⟨⟨(R u65 Z1698 65),Z7121,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2665,(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R Z5359 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5708 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z2041,Z7416,Z2041,Z2041⟩,(R u121 (R u91 Z3048 91) 121),(R Z4883 u76 76)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z5800 u107 107),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z2262,Z7625,Z2262,Z2262⟩,Z3428,(R (R (R Z5026 u56 56) u107 107) u120 120)⟩,⟨⟨(R (R u85 (R Z1072 u69 69) 85) u87 87),Z6896,(R (R u85 (R Z1072 u69 69) 85) u87 87),(R (R u85 (R Z1072 u69 69) 85) u87 87)⟩,(R Z2504 u110 110),Z3776,(R Z5237 u96 96)⟩,⟨⟨Z1770,Z7167,Z1770,Z1770⟩,Z2722,(R Z4486 u100 100),(R Z5377 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5382 u90 90) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1791 u3 3),Z7191,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u85 Z2755 85),(R Z4614 u107 107)⟩,⟨⟨(R u7 Z337 7),(R (R Z5714 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z2058,(R Z7446 u28 28),Z2058,Z2058⟩,(R (R Z3094 u28 28) u64 64),(R Z4889 u76 76)⟩,⟨⟨(R u7 Z716 7),(R (R Z5810 u107 107) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z7692 u28 28),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3446,Z5037⟩,⟨⟨Z1095,(R Z6925 u77 77),Z1095,Z1095⟩,(R u57 Z2518 57),Z3789,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5406 u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1894,Z7220,Z1894,Z1894⟩,(R Z2821 u120 120),(R (R (R Z4755 u76 76) u84 84) u96 96)⟩,⟨⟨(R u1 Z392 1),Z5736,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z2126 121),Z7484,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4916 u84 84)⟩,⟨⟨Z811,(R (R (R Z5836 u56 56) u120 120) u127 127),Z811,Z811⟩,⟨(R u62 Z2360 62),(R Z7753 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3550,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨Z1184,(R Z7043 u28 28),Z1184,Z1184⟩,(R Z2586 u34 34),Z3873,(R Z5277 u107 107)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z5632 u96 96),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u98 Z1957 98),Z7278,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u57 Z2943 57),(R (R (R Z4798 u76 76) u90 90) u127 127)⟩,⟨⟨(R Z491 u90 90),(R (R Z5760 u107 107) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z2196,(R Z7527 u28 28),Z2196,Z2196⟩,Z3323,(R Z4946 u90 90)⟩,⟨⟨Z897,(R (R Z5866 u56 56) u120 120),Z897,Z897⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z7827,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,Z3651,(R Z5141 u84 84)⟩,⟨⟨(R u95 (R u91 Z1384 91) 95),Z7084,(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,Z2645,(R Z3939 u107 107),(R (R Z5307 u56 56) u120 120)⟩⟩,⟨⟨⟨Z293,(R (R Z5673 u100 100) u107 107),Z293,Z293⟩,⟨(R u71 Z2010 71),(R (R Z7358 u28 28) u77 77),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4864 u76 76)⟩,⟨⟨Z621,(R (R Z5786 u56 56) u120 120),Z621,Z621⟩,⟨Z2251,(R Z7592 u28 28),Z2251,Z2251⟩,Z3384,(R Z5011 u127 127)⟩,⟨⟨(R u4 Z976 4),(R Z6410 u28 28),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2487,Z3725,(R (R Z5195 u90 90) u96 96)⟩,⟨⟨(R u98 Z1746 98),(R Z7133 u28 28),(R u98 Z1746 98),(R u98 Z1746 98)⟩,Z2676,(R Z4150 u84 84),(R (R Z5364 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1817 u107 107),Z7198,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u62 Z2777 62),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z5721 u107 107),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7451 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3106,(R (R (R Z4898 u56 56) u76 76) u120 120)⟩,⟨⟨Z770,(R (R (R Z5814 u56 56) u107 107) u120 120),Z770,Z770⟩,⟨Z2310,Z7713,Z2310,Z2310⟩,Z3469,(R Z5046 u127 127)⟩,⟨⟨(R u85 Z1105 85),Z6985,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u121 Z2542 121),Z3830,Z5258⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5413 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1905,(R Z7238 u28 28),Z1905,Z1905⟩,Z2863,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u65 Z428 65),(R (R Z5744 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z2149,(R Z7491 u28 28),Z2149,Z2149⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4926⟩,⟨⟨(R u65 Z840 65),Z5848,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u62 Z2367 62),(R Z7760 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3569,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R Z1205 u56 56),Z7051,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u98 Z2602 98),Z3877,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5640 u56 56) u96 96) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u98 Z1969 98),Z7287,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u57 Z2947 57),(R (R Z4833 u76 76) u96 96)⟩,⟨⟨(R Z515 u3 3),(R (R Z5765 u56 56) u120 120),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z2209,Z7548,Z2209,Z2209⟩,Z3341,(R (R Z4982 u96 96) u107 107)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5870 u56 56) u120 120) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2459,Z7838,Z2459,Z2459⟩,Z3675,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120)⟩,⟨⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z7091,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,Z2649,(R Z3982 u76 76),(R (R (R Z5311 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z5690 u56 56) u100 100) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z2018 71),(R Z7393 u77 77),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3019 57),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z657,(R Z5790 u107 107),Z657,Z657⟩,⟨Z2255,(R Z7596 u28 28),Z2255,Z2255⟩,Z3390,Z5017⟩,⟨⟨Z983,Z6674,Z983,Z983⟩,Z2497,Z3739,(R Z5201 u90 90)⟩,⟨⟨(R u98 Z1758 98),Z7154,(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2686,(R Z4182 u84 84),(R Z5369 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z1827 4),Z7202,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u62 Z2790 62),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u71 Z362 71),Z5725,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z2086 57),Z7471,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3116,(R (R Z4903 u76 76) u127 127)⟩,⟨⟨Z779,(R (R Z5820 u56 56) u120 120),Z779,Z779⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),Z7723,(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,Z3489,(R Z5053 u127 127)⟩,⟨⟨Z1114,Z7017,Z1114,Z1114⟩,(R u121 Z2550 121),Z3859,Z5264⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5417 u90 90) u127 127),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1922 u69 69),(R Z7252 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z4774 u76 76)⟩,⟨⟨Z456,(R (R (R Z5751 u56 56) u120 120) u127 127),Z456,Z456⟩,⟨(R Z2161 u34 34),Z7500,(R Z2161 u34 34),(R Z2161 u34 34)⟩,(R (R Z3233 u31 31) u64 64),Z4931⟩,⟨⟨(R u65 Z853 65),(R Z5852 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2404,(R Z7764 u28 28),Z2404,Z2404⟩,Z3615,(R (R Z5117 u84 84) u96 96)⟩,⟨⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z7071,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,Z2620,Z3881,Z5292⟩⟩,⟨⟨⟨Z267,(R (R (R (R Z5651 u56 56) u96 96) u120 120) u127 127),Z267,Z267⟩,⟨(R u7 Z1986 7),(R Z7300 u77 77),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2955 121),(R (R Z4841 u76 76) u100 100)⟩,⟨⟨(R u4 Z548 4),Z5772,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z2243,Z7562,Z2243,Z2243⟩,Z3355,(R (R (R Z4988 u56 56) u96 96) u120 120)⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z6127,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z2472,Z7848,Z2472,Z2472⟩,Z3707,(R Z5178 u84 84)⟩,⟨⟨(R u98 (R u65 Z1692 65) 98),Z7102,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2660,(R (R Z4014 u76 76) u107 107),(R (R (R Z5351 u90 90) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z5704 u100 100) u127 127),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z2023 71),Z7407,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3030 57),(R Z4876 u76 76)⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R Z5796 u107 107),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨Z2259,Z7616,Z2259,Z2259⟩,Z3424,(R Z5021 u107 107)⟩,⟨⟨(R u85 Z1056 85),Z6890,(R u85 Z1056 85),(R u85 Z1056 85)⟩,(R Z2501 u110 110),Z3760,(R (R Z5207 u90 90) u127 127)⟩,⟨⟨(R (R u98 Z1762 98) u100 100),Z7163,(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z4422 u96 96) u100 100),(R Z5374 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5399 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z1838 4),Z7210,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u126 Z2807 126),(R Z4747 u76 76)⟩,⟨⟨(R u71 Z369 71),Z5730,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z2099 57),Z7479,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3120,(R Z4910 u84 84)⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z5832 u56 56) u120 120),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u62 Z2351 62),(R Z7749 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3505,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z1135 7),Z7027,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2581 u34 34),Z3863,Z5269⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5613 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1945 u34 34),Z7273,(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u57 Z2939 57),(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨Z484,(R Z5755 u107 107),Z484,Z484⟩,⟨(R u98 Z2171 98),Z7518,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4941 u90 90)⟩,⟨⟨Z877,(R Z5859 u127 127),Z877,Z877⟩,⟨Z2429,Z7821,Z2429,Z2429⟩,Z3620,(R (R Z5128 u84 84) u100 100)⟩,⟨⟨(R Z1312 u28 28),Z7078,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2640,Z3885,(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5660 u56 56) u100 100) u120 120),Z287,Z287⟩,⟨(R u7 Z1995 7),(R (R Z7322 u28 28) u77 77),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4856 u56 56) u76 76) u120 120)⟩,⟨⟨Z559,(R (R Z5780 u56 56) u120 120),Z559,Z559⟩,⟨Z2247,Z7584,Z2247,Z2247⟩,Z3373,(R Z5003 u107 107)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6218,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R Z2479 u64 64),Z3713,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z1700 65),Z7122,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2666,(R Z4042 u76 76),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),Z5709,(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨Z2052,Z7419,Z2052,Z2052⟩,(R u121 (R u91 Z3059 91) 121),(R Z4884 u76 76)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5803 u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z2264,Z7627,Z2264,Z2264⟩,Z3430,(R (R Z5028 u107 107) u127 127)⟩,⟨⟨Z1076,(R Z6907 u28 28),Z1076,Z1076⟩,(R Z2506 u110 110),Z3778,(R (R Z5238 u96 96) u107 107)⟩,⟨⟨Z1771,Z7168,Z1771,Z1771⟩,Z2740,(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z5378 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5383 u90 90) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7192 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u85 Z2761 85),(R (R Z4638 u56 56) u120 120)⟩,⟨⟨(R u7 Z338 7),Z5715,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z2071,(R Z7448 u28 28),Z2071,Z2071⟩,(R (R Z3097 u28 28) u64 64),(R (R (R Z4891 u56 56) u76 76) u120 120)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z7693 u28 28),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3452,Z5038⟩,⟨⟨(R (R Z1101 u21 21) u30 30),Z6939,(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,(R u121 Z2535 121),Z3803,(R (R Z5249 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5407 u90 90) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1899,Z7222,Z1899,Z1899⟩,Z2825,(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z5737 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z2128 121),Z7485,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R Z5840 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u62 Z2362 62),(R Z7754 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3564,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨Z1187,Z7046,Z1187,Z1187⟩,(R u98 Z2589 98),Z3874,(R Z5279 u107 107)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z5633 u96 96),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u98 Z1962 98),Z7283,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u57 Z2944 57),(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5761,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z2198,(R Z7528 u28 28),Z2198,Z2198⟩,Z3326,(R Z4947 u90 90)⟩,⟨⟨Z909,(R (R (R Z5867 u56 56) u120 120) u127 127),Z909,Z909⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z7828,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,Z3661,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩,⟨⟨(R u91 (R Z1391 u89 89) 91),(R Z7085 u28 28),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,Z2646,Z3947,Z5308⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5676 u100 100) u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z2012 71),(R Z7377 u77 77),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4865 u56 56) u76 76) u120 120)⟩,⟨⟨Z652,(R (R (R Z5787 u56 56) u120 120) u127 127),Z652,Z652⟩,⟨Z2252,(R Z7593 u28 28),Z2252,Z2252⟩,Z3385,(R Z5012 u107 107)⟩,⟨⟨Z977,(R Z6411 u28 28),Z977,Z977⟩,Z2488,Z3729,(R Z5197 u90 90)⟩,⟨⟨(R u98 Z1755 98),(R Z7135 u28 28),(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2680,(R (R Z4154 u84 84) u107 107),(R Z5365 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5388 u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1823,Z7199,Z1823,Z1823⟩,(R u62 Z2780 62),(R Z4734 u76 76)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7468,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3107,(R (R Z4900 u76 76) u127 127)⟩,⟨⟨Z771,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z771,Z771⟩,⟨Z2316,Z7714,Z2316,Z2316⟩,Z3471,Z5047⟩,⟨⟨(R u85 Z1108 85),(R Z6996 u28 28),(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u121 Z2544 121),Z3833,Z5260⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5414 u90 90) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1914,Z7241,Z1914,Z1914⟩,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R Z4771 u76 76) u96 96)⟩,⟨⟨Z440,(R (R Z5747 u56 56) u120 120),Z440,Z440⟩,⟨(R Z2157 u34 34),Z7494,(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u126 Z3201 126),Z4927⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5849 u127 127),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u62 Z2368 62),(R Z7761 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3570,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z7061 u77 77),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,Z2608,Z3878,(R (R Z5284 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5644 u56 56) u96 96) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1974 u110 110),Z7288,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2948 57),(R (R Z4834 u76 76) u96 96)⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z5766,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z2210,Z7550,Z2210,Z2210⟩,Z3351,(R Z4985 u96 96)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5871 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2461,Z7843,Z2461,Z2461⟩,Z3689,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7096,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2655,(R (R Z3986 u76 76) u90 90),(R (R Z5341 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z2019 71),Z7398,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3020 57),(R (R Z4872 u76 76) u107 107)⟩,⟨⟨Z663,(R (R (R Z5793 u56 56) u107 107) u120 120),Z663,Z663⟩,⟨Z2256,Z7613,Z2256,Z2256⟩,Z3413,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u4 Z986 4),Z6694,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2498,Z3756,(R Z5204 u90 90)⟩,⟨⟨(R (R u98 Z1759 98) u100 100),Z7155,(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,Z2694,(R (R Z4186 u84 84) u127 127),(R (R (R Z5370 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5395 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z1828 4),Z7204,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u62 Z2792 62),(R Z4744 u76 76)⟩,⟨⟨(R u71 Z363 71),Z5727,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z2089 57),Z7472,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3117,(R Z4904 u84 84)⟩,⟨⟨Z780,(R Z5822 u127 127),Z780,Z780⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),Z7724,(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,Z3498,(R (R (R Z5055 u56 56) u120 120) u127 127)⟩,⟨⟨Z1118,Z7018,Z1118,Z1118⟩,(R u121 Z2551 121),Z3860,(R (R Z5265 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R (R Z5595 u56 56) u96 96) u100 100) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1923 u69 69),(R Z7253 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u57 Z2933 57),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z459,(R Z5752 u127 127),Z459,Z459⟩,⟨(R Z2162 u34 34),(R Z7512 u28 28),(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R (R Z3234 u31 31) u64 64),Z4932⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R Z5854 u56 56) u120 120),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z2406,(R Z7765 u28 28),Z2406,Z2406⟩,Z3616,(R (R Z5120 u84 84) u96 96)⟩,⟨⟨(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),(R Z7072 u28 28),(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120)⟩,Z2623,Z3882,Z5294⟩⟩,⟨⟨⟨Z268,(R (R Z5652 u96 96) u127 127),Z268,Z268⟩,⟨(R u7 Z1987 7),(R Z7302 u77 77),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2956 121),(R (R Z4842 u76 76) u100 100)⟩,⟨⟨(R u4 Z551 4),(R (R Z5776 u56 56) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z2244,Z7566,Z2244,Z2244⟩,Z3357,(R Z4998 u100 100)⟩,⟨⟨(R Z940 u3 3),Z6149,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z2475 u64 64),Z7849,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3708,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u98 (R u65 Z1694 65) 98),Z7103,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2661,(R Z4022 u76 76),(R (R (R Z5354 u90 90) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z2024,Z7412,Z2024,Z2024⟩,(R u57 Z3032 57),(R (R (R Z4880 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z5798 u107 107),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨Z2260,Z7623,Z2260,Z2260⟩,Z3425,(R Z5022 u107 107)⟩,⟨⟨(R u93 (R u85 Z1058 85) 93),Z6894,(R u93 (R u85 Z1058 85) 93),(R u93 (R u85 Z1058 85) 93)⟩,(R Z2502 u110 110),Z3762,(R (R Z5235 u96 96) u100 100)⟩,⟨⟨(R (R u98 Z1764 98) u100 100),Z7164,(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z4474 u100 100),(R Z5375 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1871,Z7211,Z1871,Z1871⟩,(R u126 Z2815 126),(R (R (R Z4748 u56 56) u76 76) u120 120)⟩,⟨⟨(R u71 Z370 71),(R Z5731 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z2115 121),Z7480,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3121,(R Z4911 u84 84)⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z5833,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨(R u62 Z2354 62),(R Z7750 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3528,(R Z5071 u84 84)⟩,⟨⟨(R u7 Z1139 7),Z7031,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2582,Z3864,Z5271⟩⟩,⟨⟨⟨(R u4 Z159 4),(R (R (R Z5614 u56 56) u96 96) u120 120),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R Z1950 u34 34),Z7274,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u57 Z2940 57),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5757 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u98 Z2177 98),Z7520,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3317,(R Z4942 u90 90)⟩,⟨⟨Z879,(R (R Z5860 u56 56) u120 120),Z879,Z879⟩,⟨(R (R Z2449 u79 79) u107 107),Z7823,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z3642,(R (R (R Z5129 u84 84) u100 100) u107 107)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),Z7080,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2642,Z3886,Z5301⟩⟩,⟨⟨⟨Z288,(R Z5665 u100 100),Z288,Z288⟩,⟨(R u7 Z1996 7),(R Z7325 u77 77),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4858 u76 76) u127 127)⟩,⟨⟨(R u4 Z561 4),(R (R Z5783 u56 56) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z2248,Z7586,Z2248,Z2248⟩,Z3375,Z5007⟩,⟨⟨Z971,Z6335,Z971,Z971⟩,(R Z2480 u64 64),Z3715,(R (R (R Z5187 u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z1701 65),Z7123,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2668,(R (R Z4046 u76 76) u127 127),(R (R Z5361 u90 90) u100 100)⟩⟩,⟨⟨⟨Z334,Z5710,Z334,Z334⟩,⟨(R Z2053 u56 56),Z7420,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3071,(R Z4885 u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2280,Z7628,Z2280,Z2280⟩,Z3441,Z5032⟩,⟨⟨Z1088,Z6910,Z1088,Z1088⟩,Z2507,Z3780,(R Z5241 u96 96)⟩,⟨⟨Z1773,Z7170,Z1773,Z1773⟩,(R Z2741 u21 21),(R (R (R Z4503 u56 56) u100 100) u120 120),(R (R (R Z5379 u56 56) u90 90) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19713 ok19713)
