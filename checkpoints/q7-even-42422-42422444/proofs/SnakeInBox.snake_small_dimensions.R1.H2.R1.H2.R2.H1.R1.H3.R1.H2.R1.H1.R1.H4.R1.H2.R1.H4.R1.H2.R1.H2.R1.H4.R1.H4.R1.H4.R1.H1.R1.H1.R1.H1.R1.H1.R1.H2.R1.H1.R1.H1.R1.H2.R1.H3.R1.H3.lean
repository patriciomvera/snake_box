import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s22989 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981870486713958428) (lf 90117) (lf 90117)) (node (lf 1433773) (lf 1008911876090396736) (lf 1433773) (lf 1433773)) (node (lf 6510256201) (lf 104465953177632) (lf 6510256201) (lf 6510256201)) (lf 3359035)) (node (node (lf 221195) (lf 15435874358) (lf 221195) (lf 221195)) (node (lf 1531963) (lf 792723702625468452) (lf 1531963) (lf 1531963)) (node (lf 6913024067) (lf 999913478834339920) (lf 6913024067) (lf 6913024067)) (lf 3252619)) (node (node (lf 14161240211) (lf 94563637575724) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 6051198665889813790732) (lf 1613893) (lf 1613893)) (lf 991349) (lf 14630469643)) (node (node (lf 18143888236557) (lf 1144034160575987764) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535388872717) (lf 7674539170375017906196) (lf 44535388872717) (lf 44535388872717)) (lf 3211529) (lf 119852807929867))) (node (node (node (lf 1204359) (lf 9150449837458353291292) (lf 1204359) (lf 1204359)) (node (lf 11611185293) (lf 1035937872303784008) (lf 11611185293) (lf 11611185293)) (node (lf 1558312547387064346) (lf 828759099599880230) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3342661)) (node (node (lf 918828892453707908) (lf 12885606464) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953559213) (lf 666607513789169672) (lf 12953559213) (lf 12953559213)) (node (lf 128108608413863) (lf 8191246189211708604484) (lf 128108608413863) (lf 128108608413863)) (lf 3359103)) (node (node (lf 85772108734596) (lf 8043699245025388494892) (lf 85772108734596) (lf 85772108734596)) (node (lf 98531217785703672605851654) (lf 693631310576697356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114783975) (lf 94563771711499)) (node (node (lf 1302559) (lf 918844280247222326) (lf 1302559) (lf 1302559)) (node (lf 7449731143) (lf 7674728321559367811092) (lf 7449731143) (lf 7449731143)) (lf 3227925) (lf 119856968712216))) (node (node (node (lf 9463472261) (lf 11543150636) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 9150593979034708475980) (lf 12819226791) (lf 12819226791)) (node (lf 69825498701911) (lf 8191246172719034187814) (lf 69825498701911) (lf 69825498701911)) (lf 3490133)) (node (node (lf 1695919) (lf 119860458373196) (lf 1695919) (lf 1695919)) (node (lf 140200551866527) (lf 891787497707929608) (lf 140200551866527) (lf 140200551866527)) (lf 893005) (lf 83571944112152)) (node (node (lf 18143619768329) (lf 112155286749236) (lf 18143619768329) (lf 18143619768329)) (node (lf 7047028807) (lf 828753600296828940) (lf 7047028807) (lf 7047028807)) (lf 2105533) (lf 9060401206)) (node (node (lf 14966841503) (lf 119852807929910) (lf 14966841503) (lf 14966841503)) (node (lf 123709085556937) (lf 7305703369191469744150) (lf 123709085556937) (lf 123709085556937)) (lf 3522845) (lf 900803494129762328))) (node (node (node (lf 1237127) (lf 13690830900) (lf 1237127) (lf 1237127)) (node (lf 3557187603) (lf 1117015860944044118) (lf 3557187603) (lf 3557187603)) (node (lf 9371954918371161129118) (lf 8560145030894435418160) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3318163)) (node (node (lf 11879456905) (lf 126458467762266) (lf 11879456905) (lf 11879456905)) (node (lf 869299194305118384) (lf 7231979435594699227144) (lf 869299194305118384) (lf 869299194305118384)) (lf 1657385143260479568) (lf 11543830572)) (node (node (lf 50031738724379) (lf 1035937872303685684) (lf 50031738724379) (lf 50031738724379)) (node (lf 128106595147913) (lf 7674737324360576057356) (lf 128106595147913) (lf 128106595147913)) (lf 17249067233) (lf 105558888153099)) (node (node (lf 10773132750418740527108) (lf 981886979388637242) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12544308434414017740820) (lf 101165404782618) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3391789) (lf 112160655638556)))) (node (node (node (node (lf 155655) (lf 864776894657511452) (lf 155655) (lf 155655)) (node (lf 1532067) (lf 981890277923536960) (lf 1532067) (lf 1532067)) (node (lf 5704851481) (lf 936853181466918944) (lf 5704851481) (lf 5704851481)) (lf 3506491)) (node (node (lf 81000833945388945089052676) (lf 109963645616186) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1414197357163462682) (lf 101166881873968) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 15570862244) (lf 122058139615326) (lf 15570862244) (lf 15570862244)) (lf 3449251)) (node (node (lf 46731190542357) (lf 7527109346167288709164) (lf 46731190542357) (lf 46731190542357)) (node (lf 13490495683) (lf 7010429357724455305228) (lf 13490495683) (lf 13490495683)) (lf 8523817079) (lf 15435874315)) (node (node (lf 1279038238836817932) (lf 102260219002934) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14027432133) (lf 936830091722489876) (lf 14027432133) (lf 14027432133)) (lf 3326217) (lf 1008926169741606923))) (node (node (node (lf 1597587) (lf 8486403079600620503068) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 1008916274136924232) (lf 1433647) (lf 1433647)) (node (lf 14967070875) (lf 882806693175001126) (lf 14967070875) (lf 14967070875)) (lf 3260743)) (node (node (lf 647199) (lf 136352327729216) (lf 647199) (lf 647199)) (node (lf 1564735) (lf 7674512142180183867400) (lf 1564735) (lf 1564735)) (node (lf 1108013067185733798) (lf 8560226107782356140102) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3473791)) (node (node (lf 84023517438318590189256710) (lf 9371864818334892130348) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 127007486189767) (lf 7231817308207136849932) (lf 127007486189767) (lf 127007486189767)) (lf 136905775456441) (lf 3624304651)) (node (node (lf 6375612447) (lf 1035937872303685686) (lf 6375612447) (lf 6375612447)) (node (lf 14966989007) (lf 1044916484793237524) (lf 14966989007) (lf 14966989007)) (lf 3277079) (lf 139648178307096))) (node (node (node (lf 10000375941) (lf 112161729380396) (lf 10000375941) (lf 10000375941)) (node (lf 4362477585) (lf 136347495612500) (lf 4362477585) (lf 4362477585)) (node (lf 69825364418591) (lf 936839989340799014) (lf 69825364418591) (lf 69825364418591)) (lf 3211609)) (node (node (lf 2214731789) (lf 704596) (lf 2214731789) (lf 2214731789)) (node (lf 9371810785588751483038) (lf 7305658325498614562824) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 7449927727) (lf 1143997877296545816)) (node (node (lf 2214797333) (lf 918836583665713204) (lf 2214797333) (lf 2214797333)) (node (lf 44535120437257) (lf 747674511339733004) (lf 44535120437257) (lf 44535120437257)) (lf 69826438225983) (lf 139646432886795)) (node (node (lf 87045020344130017658339344) (lf 1035951066443415606) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8265082710607389065360) (lf 891813891356016662) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3277089) (lf 83568655761432))) (node (node (node (lf 9739988966106397196292) (lf 15033172020) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102266595197074) (lf 9372063005305799114848) (lf 102266595197074) (lf 102266595197074)) (node (lf 6510338129) (lf 882809992917844030) (lf 6510338129) (lf 6510338129)) (lf 3514795)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (node (lf 1153027620231119024) (lf 7674728314962298044424) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1657384043480219696) (lf 1105974)) (node (node (lf 87421711769747) (lf 1117004865827602484) (lf 87421711769747) (lf 87421711769747)) (node (lf 128107132035209) (lf 8191291194421656813580) (lf 128107132035209) (lf 128107132035209)) (lf 17248821441) (lf 109960223178824)) (node (node (lf 94569074278532) (lf 981886979388653626) (lf 94569074278532) (lf 94569074278532)) (node (lf 52232641372183) (lf 828753601236353050) (lf 52232641372183) (lf 52232641372183)) (lf 3522861) (lf 123155772080156)))) (node (node (node (node (lf 286739) (lf 981870486713974812) (lf 286739) (lf 286739)) (node (lf 1351139265060642852) (lf 9150566950839874437184) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 8120770585) (lf 1044949469739221024) (lf 8120770585) (lf 8120770585)) (lf 3408193)) (node (node (lf 112710479126669) (lf 119859250413626) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685107355) (lf 936845487771353136) (lf 12685107355) (lf 12685107355)) (node (lf 61029942616103) (lf 7674737351848366751806) (lf 61029942616103) (lf 61029942616103)) (lf 3219847)) (node (node (lf 83418980732527781374738436) (lf 864785692092792876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13758931077) (lf 8191020978444014092300) (lf 13758931077) (lf 13758931077)) (lf 8523800679) (lf 17046683659)) (node (node (lf 121506572230797) (lf 1116994970222805046) (lf 121506572230797) (lf 121506572230797)) (node (lf 121510062301381) (lf 828759098391920660) (lf 121510062301381) (lf 121510062301381)) (lf 3326221) (lf 702645110525100056))) (node (node (node (lf 1409359877) (lf 85767679016988) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 9150593976835685220424) (lf 4228243495) (lf 4228243495)) (node (lf 14832853149) (lf 1044936279760633894) (lf 14832853149) (lf 14832853149)) (lf 3457357)) (node (node (lf 1302673) (lf 13422477384) (lf 1302673) (lf 1302673)) (node (lf 69823216705591) (lf 828744803935240200) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047274569) (lf 1044957166723465310) (lf 7047274569) (lf 7047274569)) (lf 702645113813434392)) (node (node (lf 711652314142883974) (lf 1035922479140995116) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1035941177416278150) (lf 8559982881516640485388) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 136905708339384) (lf 112155286732811)) (node (node (lf 4228112407) (lf 981896874993221686) (lf 4228112407) (lf 4228112407)) (node (lf 1712209) (lf 936831191234117654) (lf 1712209) (lf 1712209)) (lf 3195163) (lf 83568521297944))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (node (lf 864788446912544912) (lf 1117012562409111636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 105785658228184424395685918) (lf 882806693846089776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3359067)) (node (node (lf 3288473609) (lf 16643981396) (lf 3288473609) (lf 3288473609)) (node (lf 35738356162593) (lf 7305703361494888349704) (lf 35738356162593) (lf 35738356162593)) (lf 7449976937) (lf 837755296490422283)) (node (node (lf 101715094462613) (lf 1035930175722176564) (lf 101715094462613) (lf 101715094462613)) (node (lf 5436416009) (lf 855785093665898508) (lf 5436416009) (lf 5436416009)) (lf 141304358756543) (lf 102260219002891)) (node (node (lf 1335331) (lf 7379562422871689527354) (lf 1335331) (lf 1335331)) (node (lf 1008921229187940496) (lf 7305766419586253045782) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3227941) (lf 1008889885857857560))) (node (node (node (lf 9740205143287027277830) (lf 12482723894) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 34638307581975) (lf 666609718516678668) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457250336) (lf 104465953570878) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3285391)) (node (node (lf 10134659219) (lf 900814488306352172) (lf 10134659219) (lf 10134659219)) (node (lf 5570617411) (lf 8191246156226359771144) (lf 5570617411) (lf 5570617411)) (lf 1007667) (lf 12885426187)) (node (node (lf 120409073885339) (lf 126450682986548) (lf 120409073885339) (lf 120409073885339)) (node (lf 1044949476249731208) (lf 1044912086746726412) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 3293443) (lf 981896874993221643)) (node (node (lf 10847144907794593103878) (lf 9150566947541339553850) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8120885333) (lf 7674737332057157451802) (lf 8120885333) (lf 8120885333)) (lf 3424565) (lf 7379472334386467536924)))) (node (node (node (node (lf 1106053) (lf 7084387479601361141788) (lf 1106053) (lf 1106053)) (node (lf 11879686309) (lf 8486421118188385828936) (lf 11879686309) (lf 11879686309)) (node (lf 1794139) (lf 7674593222366639472676) (lf 1794139) (lf 1794139)) (lf 3522881)) (node (node (lf 774704907479523460) (lf 139650460008506) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 855787295844221082) (lf 5682227753418909384712) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 61029808136231) (lf 8191291221909447508030) (lf 61029808136231) (lf 61029808136231)) (lf 3441021)) (node (node (lf 702645114753925252) (lf 900814489246040108) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 56630687899719) (lf 7010438364923710062604) (lf 56630687899719) (lf 56630687899719)) (lf 7986798647) (lf 864785690750451723)) (node (node (lf 990895282651873428) (lf 105558888153142) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5436465223) (lf 999900282278887444) (lf 5436465223) (lf 5436465223)) (lf 3293455) (lf 109961363914776))) (node (node (node (lf 2483134469) (lf 1035913683047989276) (lf 2483134469) (lf 2483134469)) (node (lf 11879702695) (lf 1035940071327039564) (lf 11879702695) (lf 11879702695)) (node (lf 1008927827197264028) (lf 8560145025396877279270) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3260753)) (node (node (lf 1433735) (lf 136352864600136) (lf 1433735) (lf 1433735)) (node (lf 140200686117051) (lf 8191029983444245594120) (lf 140200686117051) (lf 140200686117051)) (lf 15638257865) (lf 837753097467133963)) (node (node (lf 1253401) (lf 8486484153190006341676) (lf 1253401) (lf 1253401)) (node (lf 4899528773) (lf 882782497342226444) (lf 4899528773) (lf 4899528773)) (lf 1007675) (lf 139646432870411)) (node (node (lf 12819095707) (lf 123151745450038) (lf 12819095707) (lf 12819095707)) (node (lf 6510223433) (lf 7305658333195195957270) (lf 6510223433) (lf 6510223433)) (lf 3391773) (lf 7084387477402337886232))) (node (node (node (lf 188423) (lf 442420) (lf 188423) (lf 188423)) (node (lf 105564995960976) (lf 1008926169741606998) (lf 105564995960976) (lf 105564995960976)) (node (lf 140202833862815) (lf 1044936280431722544) (lf 140202833862815) (lf 140202833862815)) (lf 3539291)) (node (node (lf 5436219409) (lf 15435874390) (lf 5436219409) (lf 5436219409)) (node (lf 106115691421881) (lf 882806691161735176) (lf 106115691421881) (lf 106115691421881)) (lf 7449747505) (lf 981870486713761803)) (node (node (lf 101165338640532) (lf 1035933474257109044) (lf 101165338640532) (lf 101165338640532)) (node (lf 128106595147973) (lf 1044936278015803404) (lf 128106595147973) (lf 128106595147973)) (lf 1153061708849987774) (lf 900825483422728203)) (node (node (lf 12013838499) (lf 9150449853951027707962) (lf 12013838499) (lf 12013838499)) (node (lf 14698569923) (lf 7674737329858134196246) (lf 14698569923) (lf 14698569923)) (lf 3227943) (lf 10469408796))) (node (node (node (lf 900799099506311300) (lf 688182) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 136902151184537) (lf 76973666582540) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709958095056) (lf 936857586492899398) (lf 123709958095056) (lf 123709958095056)) (lf 3482023)) (node (node (lf 10403111059) (lf 1116987273641361452) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 8560289124092278980616) (lf 14161584323) (lf 14161584323)) (lf 2023635) (lf 1106004)) (node (node (lf 981886983952629915) (lf 126450683002932) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1695939) (lf 7674521155976508391444) (lf 1695939) (lf 1695939)) (lf 3482023) (lf 119852807913483)) (node (node (lf 1035923583015338118) (lf 900825484228100160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510272537) (lf 936839987327189024) (lf 6510272537) (lf 6510272537)) (lf 3359031) (lf 85765531271196))))) (node (node (node (node (node (lf 155653) (lf 1035913683047710748) (lf 155653) (lf 155653)) (node (lf 1417379) (lf 1035933474257272896) (lf 1417379) (lf 1417379)) (node (lf 8120967253) (lf 108863999754272) (lf 8120967253) (lf 8120967253)) (lf 3391803)) (node (node (lf 1155085) (lf 16643981366) (lf 1155085) (lf 1155085)) (node (lf 1414197357364863026) (lf 101166076616740) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 15637979301) (lf 1044949475108126800) (lf 15637979301) (lf 15637979301)) (lf 3375481)) (node (node (lf 1220629) (lf 94563771793452) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 6124985642184786214924) (lf 46734412161093) (lf 46734412161093)) (lf 958549) (lf 15033491552)) (node (node (lf 15944730714125) (lf 864793387331960886) (lf 15944730714125) (lf 15944730714125)) (node (lf 1495254455284244548) (lf 101165002129428) (lf 1495254455284244548) (lf 1495254455284244548)) (lf 3227913) (lf 123154362794070))) (node (node (node (lf 1335431) (lf 9371810766343270563868) (lf 1335431) (lf 1335431)) (node (lf 12684992653) (lf 1117002666804412488) (lf 12684992653) (lf 12684992653)) (node (lf 14967087323) (lf 7305703377987562766374) (lf 14967087323) (lf 14967087323)) (lf 3162439)) (node (node (lf 647185) (lf 119859653066816) (lf 647185) (lf 647185)) (node (lf 12953559197) (lf 828743704423596040) (lf 12953559197) (lf 12953559197)) (node (lf 135255501365446) (lf 8560181070686570725444) (lf 135255501365446) (lf 135255501365446)) (lf 3383707)) (node (node (lf 1237015) (lf 8265060173910305767468) (lf 1237015) (lf 1237015)) (node (lf 98531217821732469624815622) (lf 6125012663782550487052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 139654621749478) (lf 981879282806915083)) (node (node (lf 2214846491) (lf 109956800512054) (lf 2214846491) (lf 2214846491)) (node (lf 7449862223) (lf 7674737328758622568468) (lf 7449862223) (lf 7449862223)) (lf 3326229) (lf 123155503644696))) (node (node (node (lf 10000343173) (lf 11543167020) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 9372062994310682837068) (lf 1450033) (lf 1450033)) (node (lf 69825498701855) (lf 8560181054193896308774) (lf 69825498701855) (lf 69825498701855)) (lf 3539285)) (node (node (lf 927837191354318982) (lf 123158993305676) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 864796144299262110) (lf 936823494652723208) (lf 864796144299262110) (lf 864796144299262110)) (lf 892973) (lf 1008889888475185176)) (node (node (lf 2214797335) (lf 5771804724) (lf 2214797335) (lf 2214797335)) (node (lf 4899528713) (lf 7305658327697637818380) (lf 4899528713) (lf 4899528713)) (lf 1810621) (lf 5771804683)) (node (node (lf 35736342749213) (lf 123151745466422) (lf 35736342749213) (lf 35736342749213)) (node (lf 123709085556881) (lf 7674638250666331865110) (lf 123709085556881) (lf 123709085556881)) (lf 3178785) (lf 8265042148516679974936))) (node (node (node (lf 1368199) (lf 688180) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 1144037459110920278) (lf 3959873587) (lf 3959873587)) (node (lf 1144037465621381278) (lf 7305793455477668479024) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3342687)) (node (node (lf 14026940553) (lf 136354072559706) (lf 14026940553) (lf 14026940553)) (node (lf 9445602264933595545776) (lf 7305766411889671651336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1657385143260479536) (lf 11543085067)) (node (node (lf 85231410240267290920763402) (lf 112155823800372) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 128107132035269) (lf 8191246158425383026700) (lf 128107132035269) (lf 128107132035269)) (lf 17249067201) (lf 981890277923356683)) (node (node (lf 1315075282931302404) (lf 1008908577555513402) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6376054855) (lf 882790193923620890) (lf 6376054855) (lf 6376054855)) (lf 3440941) (lf 10469670940)))) (node (node (node (node (lf 155659) (lf 918820090991263772) (lf 155659) (lf 155659)) (node (lf 102266259734690) (lf 1008911876090413120) (lf 102266259734690) (lf 102266259734690)) (node (lf 8120868889) (lf 999903577189629984) (lf 8120868889) (lf 8120868889)) (lf 3522875)) (node (node (lf 81000834017446539126980612) (lf 112162668904506) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105016045559987) (lf 101166881923120) (lf 105016045559987) (lf 105016045559987)) (node (lf 1605796) (lf 127555697754216) (lf 1605796) (lf 1605796)) (lf 3473785)) (node (node (lf 46732801155093) (lf 837764094462738476) (lf 46732801155093) (lf 46732801155093)) (node (lf 13758931139) (lf 7231790286609372577804) (lf 13758931139) (lf 13758931139)) (lf 8121147495) (lf 16644104312)) (node (node (lf 86322065875085) (lf 102260353220662) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027432077) (lf 7674584206371291693076) (lf 14027432077) (lf 14027432077)) (lf 3195149) (lf 1144034160575987723))) (node (node (node (lf 1597603) (lf 918820091528314908) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 1117002666804428872) (lf 3288719399) (lf 3288719399)) (node (lf 14698569883) (lf 891813892429758502) (lf 14698569883) (lf 14698569883)) (lf 3293511)) (node (node (lf 647215) (lf 139650862661696) (lf 647215) (lf 647215)) (node (lf 35738356244535) (lf 675614713043927048) (lf 35738356244535) (lf 35738356244535)) (node (lf 135255433986214) (lf 8560289158177139441734) (lf 135255433986214) (lf 135255433986214)) (lf 3506559)) (node (node (lf 84023517546408279848181766) (lf 94563772039212) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 927851487757353094) (lf 7305604284502109274124) (lf 927851487757353094) (lf 927851487757353094)) (lf 141303956185273) (lf 102258474123275)) (node (node (lf 2080595991) (lf 1117002666804314166) (lf 2080595991) (lf 2080595991)) (node (lf 1695943) (lf 7305604289999667413014) (lf 1695943) (lf 1695943)) (lf 3293463) (lf 8486276976612030644248))) (node (node (node (lf 11074117765) (lf 11543412780) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132681342992) (lf 139646433149012) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 105785658228184424664186958) (lf 8560289140584953397286) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3227993)) (node (node (lf 3288473613) (lf 14630469716) (lf 3288473613) (lf 3288473613)) (node (lf 1144019871287591070) (lf 7674593206973476683784) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 8523735119) (lf 10469212171)) (node (node (lf 1677893641) (lf 102260219002932) (lf 1677893641) (lf 1677893641)) (node (lf 7047028805) (lf 7305703363693911605260) (lf 7047028805) (lf 7047028805)) (lf 14093884496544902529118) (lf 864793387331960843)) (node (node (lf 87046200935750735069642768) (lf 1117015860944044086) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 941365585509941392) (lf 936849887629803542) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326241) (lf 1008889885857841176))) (node (node (node (lf 79791760533807327459983364) (lf 15435874356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1387172460461703204) (lf 792708309462679560) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510338081) (lf 891817192172601406) (lf 6510338081) (lf 6510338081)) (lf 3424615)) (node (node (lf 1543675923) (lf 139653010145376) (lf 1543675923) (lf 1543675923)) (node (lf 1153027620096901296) (lf 8191237149027105013768) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1007735) (lf 442379)) (node (node (lf 120407194837147) (lf 5772050484) (lf 120407194837147) (lf 120407194837147)) (node (lf 936859236700815496) (lf 936825695689637900) (lf 936859236700815496) (lf 936859236700815496)) (lf 3187075) (lf 981894675969933323)) (node (node (lf 1368103) (lf 1008908577555529786) (lf 1368103) (lf 1368103)) (node (lf 103367511432038389123694614) (lf 7305703371390492999706) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3309873) (lf 126454307012636)))) (node (node (node (node (lf 548883) (lf 1035913683047727132) (lf 548883) (lf 548883)) (node (lf 1351139265060642828) (lf 9150593972437638709312) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 12691792315561036808216) (lf 114356591919136) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3440961)) (node (node (lf 95118293049477) (lf 123157785346106) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819325107) (lf 114361558327376) (lf 12819325107) (lf 12819325107)) (node (lf 57731273252903) (lf 8191246185913173721150) (lf 57731273252903) (lf 57731273252903)) (lf 3375485)) (node (node (lf 86321931657363) (lf 8043645201829859950636) (lf 86321931657363) (lf 86321931657363)) (node (lf 918844288368394372) (lf 8559955859918876213260) (lf 918844288368394372) (lf 918844288368394372)) (lf 8523800663) (lf 94561490010123)) (node (node (lf 103914386137229) (lf 900825483422728246) (lf 103914386137229) (lf 103914386137229)) (node (lf 114912724033677) (lf 7674638249566820237332) (lf 114912724033677) (lf 114912724033677)) (lf 3162383) (lf 94568200896536))) (node (node (node (lf 2483101701) (lf 1008892084881096732) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 9371954905720602493000) (lf 7449468967) (lf 7449468967)) (node (lf 15101305037) (lf 101166210727974) (lf 15101305037) (lf 15101305037)) (lf 3490125)) (node (node (lf 1433745) (lf 119860189937736) (lf 1433745) (lf 1433745)) (node (lf 69823216672815) (lf 7231799291609604079624) (lf 69823216672815) (lf 69823216672815)) (lf 66527500755017) (lf 10201653272)) (node (node (lf 83573018345606) (lf 1116987273641623596) (lf 83573018345606) (lf 83573018345606)) (node (lf 1035941177349128326) (lf 693631315811188748) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140754200363192) (lf 5637570571)) (node (node (lf 6375596055) (lf 1008918473160097846) (lf 6375596055) (lf 6375596055)) (node (lf 5436465225) (lf 999881586956828694) (lf 5436465225) (lf 5436465225)) (lf 3244315) (lf 83568655515672))) (node (node (node (lf 13221798021) (lf 126455380754476) (lf 13221798021) (lf 13221798021)) (node (lf 105564995961004) (lf 1144034160575987796) (lf 105564995961004) (lf 105564995961004)) (node (lf 140202833862875) (lf 891813893100847152) (lf 140202833862875) (lf 140202833862875)) (lf 3391835)) (node (node (lf 5435957257) (lf 17046683732) (lf 5435957257) (lf 5435957257)) (node (lf 175926223028272) (lf 7674638242969750470664) (lf 175926223028272) (lf 175926223028272)) (lf 7449976881) (lf 864776894657298443)) (node (node (lf 101715094462601) (lf 1144016568389681204) (lf 101715094462601) (lf 101715094462601)) (node (lf 57729796874249) (lf 891813890684928012) (lf 57729796874249) (lf 57729796874249)) (lf 140204310257855) (lf 102260353220619)) (node (node (lf 2617548835) (lf 864793388674187322) (lf 2617548835) (lf 2617548835)) (node (lf 5839167571) (lf 7674701301061115166742) (lf 5839167571) (lf 5839167571)) (lf 3309861) (lf 1116976278525362200))) (node (node (node (lf 110511187435657) (lf 12885426230) (lf 110511187435657) (lf 110511187435657)) (node (lf 11437512784544503578662) (lf 666609718919331852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025212113) (lf 891820490707484740) (lf 123710025212113) (lf 123710025212113)) (lf 3309935)) (node (node (lf 10403094675) (lf 94563637559340) (lf 10403094675) (lf 10403094675)) (node (lf 6644359235) (lf 8560181037701221892104) (lf 6644359235) (lf 6644359235)) (lf 811059) (lf 13422878792)) (node (node (lf 120409073868947) (lf 136347495596084) (lf 120409073868947) (lf 120409073868947)) (node (lf 1695949) (lf 675621310113693716) (lf 1695949) (lf 1695949)) (lf 3318163) (lf 1144026463994478603)) (node (node (lf 10847144912193109417990) (lf 9371927876426256826426) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5839167513) (lf 8191291202118238208026) (lf 5839167513) (lf 5839167513)) (lf 3473717) (lf 7527046286976412385308)))) (node (node (node (node (lf 1204357) (lf 8043618171436002656284) (lf 1204357) (lf 1204357)) (node (lf 12685025453) (lf 109956934828104) (lf 12685025453) (lf 12685025453)) (node (lf 1558312547588464722) (lf 7305703376888051138596) (lf 1558312547588464722) (lf 1558312547588464722)) (lf 3547567)) (node (node (lf 918820095555379332) (lf 109964048269376) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953559227) (lf 630578716770140168) (lf 12953559227) (lf 12953559227)) (node (lf 108203214782563847118798918) (lf 8560226103384309628990) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473789)) (node (node (lf 85772108734610) (lf 8043681230626878980140) (lf 85772108734610) (lf 85772108734610)) (node (lf 56630687883331) (lf 7305586270103599759372) (lf 56630687883331) (lf 56630687883331)) (lf 7986667575) (lf 918828887084204043)) (node (node (lf 990895282651873420) (lf 981890277923356726) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6376005711) (lf 1044936278552674324) (lf 6376005711) (lf 6376005711)) (lf 3326223) (lf 112160387203096))) (node (node (node (lf 4630618117) (lf 1116978477548617756) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 1144026463994544204) (lf 12819243183) (lf 12819243183)) (node (lf 1826911) (lf 855775196047982630) (lf 1826911) (lf 1826911)) (lf 3342673)) (node (node (lf 1695879) (lf 139651399532616) (lf 1695879) (lf 1695879)) (node (lf 140200686117039) (lf 8559964864919107715080) (lf 140200686117039) (lf 140200686117039)) (lf 136904835915977) (lf 864774695634010123)) (node (node (lf 18143619768341) (lf 9150566939844758159404) (lf 18143619768341) (lf 18143619768341)) (node (lf 40136939708425) (lf 891789696731185164) (lf 40136939708425) (lf 40136939708425)) (lf 1007725) (lf 102258474139659)) (node (node (lf 14966579355) (lf 126450682986550) (lf 14966579355) (lf 14966579355)) (node (lf 101553310987325458780586000) (lf 7674593214670058078230) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3440925) (lf 9371783742546483036184))) (node (node (node (lf 319495) (lf 12482723892) (lf 319495) (lf 319495)) (node (lf 105564995944592) (lf 1035947767908483158) (lf 105564995944592) (lf 105564995944592)) (node (lf 1144037465621479630) (lf 101166881816624) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3162463)) (node (node (lf 9731940489) (lf 16643981398) (lf 9731940489) (lf 9731940489)) (node (lf 106115691389105) (lf 891813890416492552) (lf 106115691389105) (lf 106115691389105)) (lf 7315726385) (lf 1008892084880637963)) (node (node (lf 101165338640520) (lf 1116998268757737524) (lf 101165338640520) (lf 101165338640520)) (node (lf 110514274869385) (lf 7305766414088694906892) (lf 110514274869385) (lf 110514274869385)) (lf 140754602934462) (lf 918839882200645643)) (node (node (lf 1368227) (lf 9371846811632964010042) (lf 1368227) (lf 1368227)) (node (lf 14698569875) (lf 8191246163922941165590) (lf 14698569875) (lf 14698569875)) (lf 3260711) (lf 10469425180))) (node (node (node (lf 900803497552822404) (lf 704566) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12886417560) (lf 76974069235724) (lf 12886417560) (lf 12886417560)) (node (lf 140752589668572) (lf 999907981276201030) (lf 140752589668572) (lf 140752589668572)) (lf 3506545)) (node (node (lf 12013723795) (lf 837764092583657516) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 5534689831825006821388) (lf 1630403) (lf 1630403)) (lf 2023603) (lf 688139)) (node (node (lf 981886983952621714) (lf 136347495612468) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1794243) (lf 828747003763834900) (lf 1794243) (lf 1794243)) (lf 3547567) (lf 123154362794068)) (node (node (lf 126455045701766) (lf 900825484362317888) (lf 126455045701766) (lf 126455045701766)) (node (lf 8120885321) (lf 101166881308704) (lf 8120885321) (lf 8120885321)) (lf 3408183) (lf 918820090991247388))))) (node (node (node (node (node (lf 286725) (lf 1116978477548339228) (lf 286725) (lf 286725)) (node (lf 1532077) (lf 1116998268757901376) (lf 1532077) (lf 1532077)) (node (lf 6510256153) (lf 122058139484192) (lf 6510256153) (lf 6510256153)) (lf 3440955)) (node (node (lf 42334217805837) (lf 17046683702) (lf 42334217805837) (lf 42334217805837)) (node (lf 11585104751532957909018) (lf 101166210785318) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1900740) (lf 114361558220880) (lf 1900740) (lf 1900740)) (lf 3408249)) (node (node (lf 29139004465171) (lf 981879282806997036) (lf 29139004465171) (lf 29139004465171)) (node (lf 97926090784102505085681668) (lf 6493920523659648335884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 958517) (lf 15033171979)) (node (node (lf 18143888187405) (lf 900822184887795766) (lf 18143888187405) (lf 18143888187405)) (node (lf 1495254455284244492) (lf 882786895388737556) (lf 1495254455284244492) (lf 1495254455284244492)) (lf 3260681) (lf 123151745466379))) (node (node (node (lf 1597575) (lf 7527172387765978988572) (lf 1597575) (lf 1597575)) (node (lf 103915460010125) (lf 1144024264971288648) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832853147) (lf 7674638259462424887334) (lf 14832853147) (lf 14832853147)) (lf 3211591)) (node (node (lf 385035) (lf 123158187999296) (lf 385035) (lf 385035)) (node (lf 12684992669) (lf 7231790284410349322248) (lf 12684992669) (lf 12684992669)) (node (lf 135255501365414) (lf 8560226106682844512324) (lf 135255501365414) (lf 135255501365414)) (lf 3408255)) (node (node (lf 47832447000599) (lf 8486421102795223040044) (lf 47832447000599) (lf 47832447000599)) (node (lf 98531217821735768226848774) (lf 828747003226963980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2039929) (lf 1008900880973791243)) (node (node (lf 2214846487) (lf 981894675969933366) (lf 2214846487) (lf 2214846487)) (node (lf 1712335) (lf 8560226080294565445652) (lf 1712335) (lf 1712335)) (lf 3162391) (lf 126454038577176))) (node (node (node (lf 11074084997) (lf 105564659515436) (lf 11074084997) (lf 11074084997)) (node (lf 4362477615) (lf 119852807929940) (lf 4362477615) (lf 4362477615)) (node (lf 69825364451415) (lf 8191291208715307974694) (lf 69825364451415) (lf 69825364451415)) (lf 3359063)) (node (node (lf 1187857) (lf 136353133035596) (lf 1187857) (lf 1187857)) (node (lf 1144019871287689390) (lf 7305649318299359805448) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 7315497005) (lf 1035911486239457304)) (node (node (lf 1677910025) (lf 136347495350324) (lf 1677910025) (lf 1677910025)) (node (lf 57729259986953) (lf 8191102043237306908684) (lf 57729259986953) (lf 57729259986953)) (lf 17181671612) (lf 119852807667723)) (node (node (lf 35736342732825) (lf 126450683002934) (lf 35736342732825) (lf 35736342732825)) (node (lf 123709085524113) (lf 792716005171658774) (lf 123709085524113) (lf 123709085524113)) (lf 3211553) (lf 9150485864056349065240))) (node (node (node (lf 1630343) (lf 704564) (lf 1630343) (lf 1630343)) (node (lf 12550824099) (lf 1144040757645852758) (lf 12550824099) (lf 12550824099)) (node (lf 1144036915530023070) (lf 891809490625151024) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3408225)) (node (node (lf 14027202705) (lf 139652607492186) (lf 14027202705) (lf 14027202705)) (node (lf 1153027620231151800) (lf 7674701293364533772296) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1657385143260282928) (lf 1105972)) (node (node (lf 85232590831888008332066826) (lf 981896874993221684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 114912455598217) (lf 8560181039900245147660) (lf 114912455598217) (lf 114912455598217)) (lf 17249018081) (lf 1008911876090232843)) (node (node (lf 11611185315) (lf 1116994970223018042) (lf 11611185315) (lf 11611185315)) (node (lf 6376054807) (lf 891797393312579610) (lf 6376054807) (lf 6376054807)) (lf 3457325) (lf 10469687324)))) (node (node (node (node (lf 286731) (lf 85767544553500) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 1144019866924793920) (lf 1417261) (lf 1417261)) (node (lf 8120967241) (lf 891820483057057824) (lf 8120967241) (lf 8120967241)) (lf 3350935)) (node (node (lf 95117487743109) (lf 12482936890) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819341499) (lf 882802292242808880) (lf 12819341499) (lf 12819341499)) (node (lf 1892455) (lf 7305793463174249873470) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 29139004465157) (lf 8043618180232095678508) (lf 29139004465157) (lf 29139004465157)) (node (lf 13758963909) (lf 7305577262904345001996) (lf 13758963909) (lf 13758963909)) (lf 8121147479) (lf 16643981323)) (node (node (lf 103914386186389) (lf 981886979388424246) (lf 103914386186389) (lf 103914386186389)) (node (lf 14832738501) (lf 828753600833699860) (lf 14832738501) (lf 14832738501)) (lf 3244301) (lf 1144037459110920203))) (node (node (node (lf 873787397950718084) (lf 918820091662532636) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4228259887) (lf 1144024264971305032) (lf 4228259887) (lf 4228259887)) (node (lf 999920078253867162) (lf 936849888703545382) (lf 999920078253867162) (lf 999920078253867162)) (lf 3342663)) (node (node (lf 81605370723245044590002182) (lf 112163608428616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 69823350956091) (lf 6051207670890045292552) (lf 69823350956091) (lf 69823350956091)) (node (lf 1908841) (lf 999907976310145094) (lf 1908841) (lf 1908841)) (lf 3539327)) (node (node (lf 84023517546408279781031942) (lf 981879282807242796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8486430125394151096454) (lf 7674539165976971395084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140754200477928) (lf 105557411659787)) (node (node (lf 4228112411) (lf 1144024264971190326) (lf 4228112411) (lf 4228112411)) (node (lf 1827023) (lf 101165136347158) (lf 1827023) (lf 1827023)) (lf 3326231) (lf 837753097467379736))) (node (node (node (lf 13221601413) (lf 11543429164) (lf 13221601413) (lf 13221601413)) (node (lf 106114751783085) (lf 1008926169741606996) (lf 106114751783085) (lf 106114751783085)) (node (lf 105784551419033653416149022) (lf 999890384124100646) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277145)) (node (node (lf 5435957261) (lf 15033172052) (lf 5435957261) (lf 5435957261)) (node (lf 1144019321196232862) (lf 828759097586614280) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 8523735087) (lf 85765396856843)) (node (node (lf 2214797321) (lf 102260353220660) (lf 2214797321) (lf 2214797321)) (node (lf 4899512329) (lf 7674638245168773726220) (lf 4899512329) (lf 4899512329)) (lf 14093884496544902529086) (lf 900822184887795723)) (node (node (lf 87046201075363972919787536) (lf 1144037459110920246) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1008921229322190992) (lf 999900282413105174) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178789) (lf 1116976278525345816))) (node (node (node (lf 9740205138888510980100) (lf 16643981364) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1387172460461703188) (lf 101164197568520) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332689952801) (lf 936853188446388286) (lf 53332689952801) (lf 53332689952801)) (lf 3457383)) (node (node (lf 1812111379) (lf 139653412798566) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 8560172030501967134728) (lf 1597507) (lf 1597507)) (lf 974899) (lf 12482723851)) (node (node (lf 102814874558611) (lf 119852807913524) (lf 102814874558611) (lf 102814874558611)) (node (lf 1044945627757707400) (lf 8560289126291302236172) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3195139) (lf 1008916276754251848)) (node (node (lf 56628540203047) (lf 1116994970223034426) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510272597) (lf 8191147086930162090010) (lf 6510272597) (lf 6510272597)) (lf 3375413) (lf 136349911810076)))) (node (node (node (node (lf 548899) (lf 1116978477548355612) (lf 548899) (lf 548899)) (node (lf 1351139264859242508) (lf 9371954901322555981888) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12691900407449786056728) (lf 1044957166320730144) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3473729)) (node (node (lf 112710479093893) (lf 126456320278586) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819325083) (lf 5460866824533992112136) (lf 12819325083) (lf 12819325083)) (node (lf 56631493189671) (lf 8560181067388035842110) (lf 56631493189671) (lf 56631493189671)) (lf 3391869)) (node (node (lf 86321931657349) (lf 7527172396562072010796) (lf 86321931657349) (lf 86321931657349)) (node (lf 1630279) (lf 666609718046916620) (lf 1630279) (lf 1630279)) (lf 8523800631) (lf 94561624227851)) (node (node (lf 846763051944411276) (lf 918839882200645686) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 990906280989720716) (lf 855785094202769428) (lf 990906280989720716) (lf 990906280989720716)) (lf 3244303) (lf 10200973336))) (node (node (node (lf 4630585349) (lf 1116978477548601372) (lf 4630585349) (lf 4630585349)) (node (lf 7449600047) (lf 9371981927318366765128) (lf 7449600047) (lf 7449600047)) (node (lf 15101304989) (lf 7305766428382346068006) (lf 15101304989) (lf 15101304989)) (lf 3178833)) (node (node (lf 1695889) (lf 123158724870216) (lf 1695889) (lf 1695889)) (node (lf 69823216672799) (lf 7305586267904576503816) (lf 69823216672799) (lf 69823216672799)) (lf 8121032777) (lf 774702707851493400)) (node (node (lf 86871620378758) (lf 1144008871808499756) (lf 86871620378758) (lf 86871620378758)) (node (lf 1646665) (lf 792710503452639244) (lf 1646665) (lf 1646665)) (lf 1040507) (lf 5771788299)) (node (node (lf 6375858207) (lf 5772050486) (lf 6375858207) (lf 6375858207)) (node (lf 5436448841) (lf 7305649325995941199894) (lf 5436448841) (lf 5436448841)) (lf 3277083) (lf 1008889885857595416))) (node (node (node (lf 1105927) (lf 136350985551916) (lf 1105927) (lf 1105927)) (node (lf 97318457409680) (lf 1117015860944044116) (lf 97318457409680) (lf 97318457409680)) (node (lf 123710025195679) (lf 936849889374634032) (lf 123710025195679) (lf 123710025195679)) (lf 3440987)) (node (node (lf 3288604689) (lf 14630469718) (lf 3288604689) (lf 3288604689)) (node (lf 175926223028256) (lf 8191147077034557440008) (lf 175926223028256) (lf 175926223028256)) (lf 7449944145) (lf 85767544340491)) (node (node (lf 101715094446217) (lf 105558888153140) (lf 101715094446217) (lf 101715094446217)) (node (lf 7047028745) (lf 936849886958714892) (lf 7047028745) (lf 7047028745)) (lf 140754603131102) (lf 981886979388424203)) (node (node (lf 11208532131) (lf 864793388808405050) (lf 11208532131) (lf 11208532131)) (node (lf 6107603027) (lf 8191210135125922136086) (lf 6107603027) (lf 6107603027)) (lf 3162407) (lf 1143997876692238360))) (node (node (node (lf 684626317392527492) (lf 13422362678) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11437512784544503578646) (lf 101164466003980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345490641) (lf 936856486981271620) (lf 141302345490641) (lf 141302345490641)) (lf 3375473)) (node (node (lf 12013707411) (lf 981879282806980652) (lf 12013707411) (lf 12013707411)) (node (lf 13356277955) (lf 8191291192222633558024) (lf 13356277955) (lf 13356277955)) (lf 679987) (lf 13691314252)) (node (node (lf 837756402579759250) (lf 119852807929908) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1679555) (lf 828744804740546580) (lf 1679555) (lf 1679555)) (lf 3350935) (lf 9060401236)) (node (node (lf 88859811120685952352403462) (lf 9371954898024021098554) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6510272585) (lf 999883787054333978) (lf 6510272585) (lf 6510272585)) (lf 3506485) (lf 8043555121041219354652)))) (node (node (node (node (lf 1335429) (lf 9150422815860589019164) (lf 1335429) (lf 1335429)) (node (lf 11879686285) (lf 981894675970031688) (lf 11879686285) (lf 11879686285)) (node (lf 12765696389844703002650) (lf 855785095276511268) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178821)) (node (node (lf 918828891648401540) (lf 112163071557696) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12685107373) (lf 5534689829625983565832) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 1044939574537420862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506557)) (node (node (lf 83572884127876) (lf 918828887621337132) (lf 83572884127876) (lf 83572884127876)) (node (lf 56630687948871) (lf 8191029985643268849676) (lf 56630687948871) (lf 56630687948871)) (lf 17114800375) (lf 94563637493771)) (node (node (lf 8117414155484147122316) (lf 1008911876090232886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7449747535) (lf 101165002768404) (lf 7449747535) (lf 7449747535)) (lf 3178773) (lf 10201235480))) (node (node (node (lf 2483200005) (lf 9150593952646429409308) (lf 2483200005) (lf 2483200005)) (node (lf 1433767) (lf 1035940071327055948) (lf 1433767) (lf 1433767)) (node (lf 53332690034775) (lf 7305793449980110340134) (lf 53332690034775) (lf 53332690034775)) (lf 3391829)) (node (node (lf 1433759) (lf 13690896460) (lf 1433759) (lf 1433759)) (node (lf 140200686117023) (lf 693629111553441800) (lf 140200686117023) (lf 140200686117023)) (lf 16712016073) (lf 900803497418096664)) (node (node (lf 13745439023113) (lf 9372062976718496792620) (lf 13745439023113) (lf 13745439023113)) (node (lf 5436416071) (lf 936825693675978764) (lf 5436416071) (lf 5436416071)) (lf 208915397509228) (lf 105557411676171)) (node (node (lf 12819095703) (lf 136347495596086) (lf 12819095703) (lf 12819095703)) (node (lf 123709085573325) (lf 828759098526138390) (lf 123709085573325) (lf 123709085573325)) (lf 3473693) (lf 9371810764144247308312))) (node (node (node (lf 581639) (lf 12885426228) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 1117012562409111638) (lf 3691421747) (lf 3691421747)) (node (lf 1008928926708908190) (lf 7305766433879904206896) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244383)) (node (node (lf 11879456909) (lf 17046683734) (lf 11879456909) (lf 11879456909)) (node (lf 106115557171377) (lf 936849886690279432) (lf 106115557171377) (lf 106115557171377)) (lf 7315529777) (lf 1144000075715018763)) (node (node (lf 101165338624136) (lf 109956800512052) (lf 101165338624136) (lf 101165338624136)) (node (lf 128107132035271) (lf 7674701295563557027852) (lf 128107132035271) (lf 128107132035271)) (lf 140204243140798) (lf 105558753935371)) (node (node (lf 1466531) (lf 918836584202731578) (lf 1466531) (lf 1466531)) (node (lf 119860928987282) (lf 8560181045397803286550) (lf 119860928987282) (lf 119860928987282)) (lf 3309863) (lf 105563585773596))) (node (node (node (lf 900803498022609030) (lf 14630469686) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16644571321) (lf 675621316220600340) (lf 16644571321) (lf 16644571321)) (node (lf 140752589668560) (lf 1044943977549987910) (lf 140752589668560) (lf 140752589668560)) (lf 3539313)) (node (node (lf 14161207443) (lf 900814488306368556) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 5682263784414951669772) (lf 14161600707) (lf 14161600707)) (lf 1728691) (lf 1106006)) (node (node (lf 1286173) (lf 1035947767908483124) (lf 1286173) (lf 1286173)) (node (lf 119860593524930) (lf 7231817312605183361044) (lf 119860593524930) (lf 119860593524930)) (lf 3383707) (lf 123151745449995)) (node (node (lf 126455515504774) (lf 9371846814931498893376) (lf 126455515504774) (lf 126455515504774)) (node (lf 5839069209) (lf 891809487940616224) (lf 5839069209) (lf 5839069209)) (lf 3424567) (lf 85767544537116))))) (node (node (node (node (node (lf 548869) (lf 837755296490635292) (lf 548869) (lf 548869)) (node (lf 1532079) (lf 1144019866924777536) (lf 1532079) (lf 1532079)) (node (lf 8120868937) (lf 127555697704992) (lf 8120868937) (lf 8120868937)) (lf 3473723)) (node (node (lf 80999653353768227677749252) (lf 105565599039546) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1414197357364863002) (lf 101166210834470) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 1900708) (lf 1044957171689521246) (lf 1900708) (lf 1900708)) (lf 3424633)) (node (node (lf 29139004497941) (lf 1116987273641377836) (lf 29139004497941) (lf 29139004497941)) (node (lf 11953868503918762827780) (lf 828743704692031500) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 2023543) (lf 15436144742)) (node (node (lf 1279039888305635340) (lf 918836583665713206) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12249124497688531337228) (lf 891794094777696276) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3293449) (lf 139646433148939))) (node (node (node (lf 1335443) (lf 900805693018800156) (lf 1335443) (lf 1335443)) (node (lf 846773498580074636) (lf 981894675970048072) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967070931) (lf 855785095410728998) (lf 14967070931) (lf 14967070931)) (lf 3227975)) (node (node (lf 385055) (lf 126456722931776) (lf 385055) (lf 385055)) (node (lf 864795044787617948) (lf 7305577260705321746440) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 127558852591782) (lf 8191291226307494019142) (lf 127558852591782) (lf 127558852591782)) (lf 3441023)) (node (node (lf 84022336846697872777953286) (lf 9150503889449974857772) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98531217821735768159698950) (lf 7010456379322219577356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1693419988264583272) (lf 1144008871808172043)) (node (node (lf 4228128799) (lf 1008916274136809526) (lf 4228128799) (lf 4228128799)) (node (lf 14027448519) (lf 936830093736149012) (lf 14027448519) (lf 14027448519)) (lf 3227927) (lf 136349643374616))) (node (node (node (lf 13221568645) (lf 109962706092076) (lf 13221568645) (lf 13221568645)) (node (lf 4362477613) (lf 123151745466452) (lf 4362477613) (lf 4362477613)) (node (lf 69825364418639) (lf 8560226090190170095654) (lf 69825364418639) (lf 69825364418639)) (lf 3178841)) (node (node (lf 1140957193) (lf 139651667968076) (lf 1140957193) (lf 1140957193)) (node (lf 1144019871287689374) (lf 828753600028393480) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 8523735143) (lf 1116976279532273688)) (node (node (lf 18143619751945) (lf 139646432886836) (lf 18143619751945) (lf 18143619751945)) (node (lf 5436416069) (lf 8560036924712169029644) (lf 5436416069) (lf 5436416069)) (lf 2089087) (lf 123151745204235)) (node (node (lf 53330676293661) (lf 139646433148982) (lf 53330676293661) (lf 53330676293661)) (node (lf 1008921229322191048) (lf 855785094336987158) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3244321) (lf 9371846792941266337816))) (node (node (node (lf 1122313) (lf 14630469684) (lf 1122313) (lf 1122313)) (node (lf 12550824083) (lf 1144050653250650198) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 8560226095687728234544) (lf 1843297) (lf 1843297)) (lf 3490145)) (node (node (lf 936845489248239752) (lf 126458870415456) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1153027620231151792) (lf 7305793433487435923464) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1657385142991847472) (lf 425995)) (node (node (lf 85232590957989897410068490) (lf 1035940071326974004) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 128106595131529) (lf 891789699415851020) (lf 128106595131529) (lf 128106595131529)) (lf 17249018049) (lf 1144019866924613643)) (node (node (lf 11611185285) (lf 1144016568389894202) (lf 11611185285) (lf 11611185285)) (node (lf 5839052823) (lf 936833390257373210) (lf 5839052823) (lf 5839052823)) (lf 3506477) (lf 119857237147676)))) (node (node (node (node (lf 548875) (lf 85767678771228) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 8265123235300205346880) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510157849) (lf 1044943972181000224) (lf 6510157849) (lf 6510157849)) (lf 3375425)) (node (node (lf 95118293082253) (lf 12482953274) (lf 95118293082253) (lf 95118293082253)) (node (lf 105016045559963) (lf 936845487368699952) (lf 105016045559963) (lf 105016045559963)) (node (lf 61029942616135) (lf 7674728344649111994430) (lf 61029942616135) (lf 61029942616135)) (lf 3187075)) (node (node (lf 46732801187861) (lf 7527136367765052981292) (lf 46732801187861) (lf 46732801187861)) (node (lf 13490495621) (lf 7674512144379207122956) (lf 13490495621) (lf 13490495621)) (lf 8121147447) (lf 17046757502)) (node (node (lf 103914386186381) (lf 1008908577555300406) (lf 103914386186381) (lf 103914386186381)) (node (lf 13758931085) (lf 7674593213570546450452) (lf 13758931085) (lf 13758931085)) (lf 3260685) (lf 702645110390882328))) (node (node (node (lf 872488965) (lf 8265060165114212745244) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 9150566955237920948296) (lf 7449485359) (lf 7449485359)) (node (lf 15101305051) (lf 999900283486847014) (lf 15101305051) (lf 15101305051)) (lf 3391821)) (node (node (lf 1187975) (lf 13422461000) (lf 1187975) (lf 1187975)) (node (lf 69823350956087) (lf 6493929528659879837704) (lf 69823350956087) (lf 69823350956087)) (node (lf 8121032807) (lf 8560289163674697580624) (lf 8121032807) (lf 8121032807)) (lf 105562176487435)) (node (node (lf 87421443301523) (lf 1008900880974118956) (lf 87421443301523) (lf 87421443301523)) (node (lf 1035937878814244998) (lf 8191048000041778364428) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140754200477880) (lf 109955995041803)) (node (node (lf 6375596059) (lf 112155823800374) (lf 6375596059) (lf 6375596059)) (node (lf 14966972615) (lf 891795194289324054) (lf 14966972615) (lf 14966972615)) (lf 3162395) (lf 864774695634255896))) (node (node (node (lf 11074183301) (lf 119858310889516) (lf 11074183301) (lf 11074183301)) (node (lf 106114751766673) (lf 1035947767908483156) (lf 106114751766673) (lf 106114751766673)) (node (lf 105785658228184424664121374) (lf 855785096081817648) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342681)) (node (node (lf 2214731785) (lf 15435874388) (lf 2214731785) (lf 2214731785)) (node (lf 1581121) (lf 7231916385199915925512) (lf 1581121) (lf 1581121)) (lf 13503584176538181550126) (lf 85765531074571)) (node (node (lf 84122774184073) (lf 981886979388424244) (lf 84122774184073) (lf 84122774184073)) (node (lf 7047094345) (lf 8191147079233580695564) (lf 7047094345) (lf 7047094345)) (lf 14093884496544902398014) (lf 918836583665713163)) (node (node (lf 87046201075363972785569808) (lf 1144050653250650166) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1008921229322158224) (lf 101165136986134) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195173) (lf 1143997876692221976))) (node (node (node (lf 9740205143286557491204) (lf 17046683700) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1387172460461588500) (lf 891787500862357512) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510223393) (lf 999903583229689918) (lf 6510223393) (lf 6510223393)) (lf 3162479)) (node (node (lf 1812127763) (lf 139654620758136) (lf 1812127763) (lf 1812127763)) (node (lf 4765294659) (lf 7674737322161552801800) (lf 4765294659) (lf 4765294659)) (lf 1007699) (lf 12886007872)) (node (node (lf 120407060603027) (lf 123151745450036) (lf 120407060603027) (lf 120407060603027)) (node (lf 1044949476249747592) (lf 999876090472939532) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3260675) (lf 112155823800331)) (node (node (lf 10846928735012479320070) (lf 1144016568389910586) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5839167561) (lf 1044936278955327514) (lf 5839167561) (lf 5839167561)) (lf 3391797) (lf 139648446742556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144000075715231772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786243596) (lf 9372062987713613070400) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12691900407449651839000) (lf 828753601907441700) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3506497)) (node (node (lf 112711552966797) (lf 136351925076026) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824091) (lf 5534653800828964536328) (lf 12550824091) (lf 12550824091)) (node (lf 65428391780423) (lf 891817187206545470) (lf 65428391780423) (lf 65428391780423)) (lf 3416479)) (node (node (lf 702645114753925252) (lf 900814489111822380) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 56630151028807) (lf 828744804203675660) (lf 56630151028807) (lf 56630151028807)) (lf 7986798679) (lf 837764092583575563)) (node (node (lf 990878240020267148) (lf 105558753935414) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1695823) (lf 891813891221798932) (lf 1695823) (lf 1695823)) (lf 3260687) (lf 105563317338136))) (node (node (node (lf 1409392645) (lf 1008892084881113116) (lf 1409392645) (lf 1409392645)) (node (lf 1450159) (lf 981896874993287244) (lf 1450159) (lf 1450159)) (node (lf 14832738461) (lf 7674701309857208188966) (lf 14832738461) (lf 14832738461)) (lf 3244369)) (node (node (lf 1302663) (lf 126457259802696) (lf 1302663) (lf 1302663)) (node (lf 106115691405487) (lf 7674521149379438624776) (lf 106115691405487) (lf 106115691405487)) (lf 16712016103) (lf 774702701744422923)) (node (node (lf 86871553228934) (lf 1035922479141011500) (lf 86871553228934) (lf 86871553228934)) (node (lf 44535120453701) (lf 101164465258508) (lf 44535120453701) (lf 44535120453701)) (lf 1007707) (lf 119852807651339)) (node (node (lf 10671579287) (lf 119852807913526) (lf 10671579287) (lf 10671579287)) (node (lf 6510223437) (lf 828753600967917590) (lf 6510223437) (lf 6510223437)) (lf 3375389) (lf 1143997876691976216))) (node (node (node (lf 73735) (lf 139649520484396) (lf 73735) (lf 73735)) (node (lf 864788446912544912) (lf 1144040757645852756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140202833862863) (lf 999900284157935664) (lf 140202833862863) (lf 140202833862863)) (lf 3490139)) (node (node (lf 5436088337) (lf 15033172054) (lf 5436088337) (lf 5436088337)) (node (lf 175926222913568) (lf 855785093397463048) (lf 175926222913568) (lf 175926222913568)) (lf 7449944113) (lf 85767678558219)) (node (node (lf 84122707067016) (lf 981890277923356724) (lf 84122707067016) (lf 84122707067016)) (node (lf 114912455614661) (lf 999900281742016524) (lf 114912455614661) (lf 114912455614661)) (lf 140754603131070) (lf 1144016568389681163)) (node (node (lf 1351843) (lf 8265006138411358617658) (lf 1351843) (lf 1351843)) (node (lf 6107619411) (lf 7305793441184017317910) (lf 6107619411) (lf 6107619411)) (lf 3211559) (lf 94568469331996))) (node (node (node (lf 7379382255801213173892) (lf 13690830902) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11437512780695877238806) (lf 936825696562053132) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1153045214564942032) (lf 1044942878038360132) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457393)) (node (node (lf 14161191059) (lf 1035922479140732972) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 8560226073697495678984) (lf 1614019) (lf 1614019)) (lf 111830139851395718072385586) (lf 13690830859)) (node (node (lf 981871590655615122) (lf 123151745466420) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1794253) (lf 7305586274501646270484) (lf 1794253) (lf 1794253)) (lf 3449251) (lf 5772050443)) (node (node (lf 95668720124038) (lf 9372062984415078187066) (lf 95668720124038) (lf 95668720124038)) (node (lf 8120967255) (lf 101166210138144) (lf 8120967255) (lf 8120967255)) (lf 3522869) (lf 9150359765465805717532)))) (node (node (node (node (lf 1597573) (lf 9371783744745506291740) (lf 1597573) (lf 1597573)) (node (lf 12684992677) (lf 1008916274136907848) (lf 12684992677) (lf 12684992677)) (node (lf 1558312547588464666) (lf 936849888569327652) (lf 1558312547588464666) (lf 1558312547588464666)) (lf 3227973)) (node (node (lf 918828892453732493) (lf 12885590080) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685107357) (lf 5682263782215928414216) (lf 12685107357) (lf 12685107357)) (node (lf 135805324288199) (lf 7674737355146901635140) (lf 135805324288199) (lf 135805324288199)) (lf 3539325)) (node (node (lf 85771907383428) (lf 918828887755554860) (lf 85771907383428) (lf 85771907383428)) (node (lf 98530627489893313900199942) (lf 675616917301673996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712130791) (lf 94567060389932)) (node (node (lf 990895282651824268) (lf 1116998268757737526) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6375989319) (lf 7305793440084505690132) (lf 6375989319) (lf 6375989319)) (lf 3195157) (lf 10201251864))) (node (node (node (lf 4630683653) (lf 9372062967922403770396) (lf 4630683653) (lf 4630683653)) (node (lf 1564847) (lf 1117004865827684428) (lf 1564847) (lf 1564847)) (node (lf 69825498701915) (lf 7674737338654227218470) (lf 69825498701915) (lf 69825498701915)) (lf 3424597)) (node (node (lf 1695903) (lf 13690912844) (lf 1695903) (lf 1695903)) (node (lf 140200551866543) (lf 101164196823048) (lf 140200551866543) (lf 140200551866543)) (lf 136355080093896) (lf 83571944095768)) (node (node (lf 1677910037) (lf 102258474139700) (lf 1677910037) (lf 1677910037)) (node (lf 44535120453641) (lf 76973196181516) (lf 44535120453641) (lf 44535120453641)) (lf 2105565) (lf 5637586955)) (node (node (lf 14966579351) (lf 139646433132598) (lf 14966579351) (lf 14966579351)) (node (lf 123709085573321) (lf 7010555464011580047382) (lf 123709085573321) (lf 123709085573321)) (lf 3490077) (lf 900803493995544600))) (node (node (node (lf 1122439) (lf 13422362676) (lf 1122439) (lf 1122439)) (node (lf 3959857203) (lf 1035951066443415638) (lf 3959857203) (lf 3959857203)) (node (lf 1144037465621479582) (lf 7674701315354766327856) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3277151)) (node (node (lf 14026940557) (lf 123159932829786) (lf 14026940557) (lf 14026940557)) (node (lf 141300197695665) (lf 999900281473581064) (lf 141300197695665) (lf 141300197695665)) (lf 7047094321) (lf 11543085063)) (node (node (lf 1269787) (lf 109956934729780) (lf 1269787) (lf 1269787)) (node (lf 114912455614601) (lf 8191210129628363997196) (lf 114912455614601) (lf 114912455614601)) (lf 17249067257) (lf 105562176667712)) (node (node (lf 1351717) (lf 102260353433658) (lf 1351717) (lf 1351717)) (node (lf 5704818709) (lf 8560226081394077073430) (lf 5704818709) (lf 5704818709)) (lf 3326247) (lf 109961632350236))) (node (node (node (lf 106507) (lf 15033172022) (lf 106507) (lf 106507)) (node (lf 16644513944) (lf 936830094608564244) (lf 16644513944) (lf 16644513944)) (node (lf 140752589652176) (lf 108864000081990) (lf 140752589652176) (lf 140752589652176)) (lf 3359091)) (node (node (lf 12013756563) (lf 918828887084285996) (lf 12013756563) (lf 12013756563)) (node (lf 1728707) (lf 666609712812425228) (lf 1728707) (lf 1728707)) (lf 16510501042) (lf 14630838362)) (node (node (lf 18143888236565) (lf 1117012562409111604) (lf 18143888236565) (lf 18143888236565)) (node (lf 1679437) (lf 7305604288900155785236) (lf 1679437) (lf 1679437)) (lf 3178761) (lf 139646433132555)) (node (node (lf 1035923583015338118) (lf 105558888316992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8120885273) (lf 936845484885409824) (lf 8120885273) (lf 8120885273)) (lf 3522871) (lf 85767678754844))))))
set_option maxRecDepth 524288 in
private def p22989 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7429e46958d2a14f233fc69b0a7915c634c853c89ef19fc27b40178ae2005a2b7c56f002d15b62b680169b5f033c02b8dae9ad303bc02c8d689b2b018c6ca4d898a0a36222a7c5350a9d335e0328cd683f7018c0fd41f980c607e2196c065065904de030813680ef017c03b407d80be01f2098c061026101e602f8078865f0194197433180ca0cc26fcc2fb19f533a60228ce89af7038c6bd41ff80c607fa6fbc5610a8937d60a681ca9be704e46c84daf9b5e01a26f8c393079517962f985d58cf217920cbc0d10ba904d60308134832b065c2a181949bdf15a41508cc29b5306b402d82711b510cce024811685d3019419942e185d215041704d17808a345a03ac04300e916be34785ae9bdb01fc065820f0072021a0fbc063004e07da6a5c0631a9537ae05880b508c933760238cdc8b2f017c0228078815b165c0564de986c201e26f3c0e5074e030a6f2c0e50752030a6f1c027004604da40cc807055e206203ac14f00e90b3611d82cc9bc3188c2bf467d8cfa186c30c82d69bbf36840e645758aea02b26eec2370185164e02b80ad0b261a3c2bf806d000a370a6bac0ad1aea04a26edc0630472030a6ecc3490775375e6c381cc9ba706b40408dd29bab02d406082548bbb09c42ee4dd381de09c46c14dd180c612340fd41fd80c607f26e7c02f0115373605a82588b37166c0564dcb80ae05040944dc9816202f412a4dc78b0618da6d1c1411b4537162c980ac9b87354c0f84dc1855a21c26dfc2f5062535f602b8d7c9b7b033c038c05700e135f601980689abf0504067822b0bbb015c6be86610bba07bc00880051abd35f602b85870b5635f22bac57503e536ee2d385b29b7303c403081bf0261187e340861e82670184099462d8c1a18b26dbc2db04b136d602582211b67075c0f44db181ba09426d7cd87039136b602b80c7010e01ac6d5c5830b1936a607781269b1f018c6c74d9f817a367a6c6c5011b19369e15682d29b4b1a94301c6970c05368e02b80cf034a07240938da18b4e171a6cfc0b104b1367631d860d0b210cae03283a705ea0caa6cdc04f0239366611c82589b2f1a1c3094d95847207da6c9c5270a7a1a1434b86949b23018407881329b1f08e46a54d8d8a12149a6c5c6a50ca71a5c32946878d121a1a2ccc599015918f634b863c9a7f141412f826c8c030b4c69f86008a9f144c220854e9b13097c1354d4784c60ac414246a18d461a846a3459f8b3e1a442c045d98d0217626c3c5c70b071a042c145d580b617526c2c1410391360e02c80ad1aea04b26b9c6a30c0135be282826b1a8a149a2eac03100d1162e348858a8aeb35cc2ec45738c5a02b42ba859a8ad717542ee856b0ae615fc3158d6e8b2b16540564d6f9ade01b26c0c2ef015a0c842ca86278d02189a6bfc5dd0cc218aa6bec0690006049a6bdc04519d935e61d280c29aef35d40564d719ae202b22d3c6810b4d35d62d38d738d0216526b8c5971a0a049a2f5c5730bd535be00383209adb012c0f445a58d1e16926a7c069015a353c2bf4241848235ae03181f68b6b19c42da4d5b9ab617526b4c1ab024d359e34785d49acb017c03a45b18d2216c2311c68f0c45358e2e181ca9ac30b3411d82ea8b5316a433885da9abf049c0348d5d8b4a356e347857e9ab317146abc6910b3d35562b985dc9aa7177405685730b31354607c817a9a9f1a3c2c94d4d816202cc1664d4b83aa07da03dc05f00f519de27185798af219da6a4c06505ea0cba670c01f005607a265fc04719c11a4e2a6857d8d4215f42ffc6930a790b1e2848cbe858b0b1c05e82c48af715ec2ff4d359a6a18026a3c5091a71349e69386009a8b1a142f7c6970bdd15de34385770c260b4a6a1c0c108c535060ec802c9a7f15f43074d3d8a2a153a69dc60f0bf31a8c2fc4d398a6a153a2f8c5f105aa15dc3094d378d4234d635185ec9a6709b467ec53d19fa17c2698c12504e918fe344863e8ca3194435185b69a5f14742ab4d2d8cae19a43044d2b8d461942694c6511a4f1a8c3414d258aee17f413a46458d461912691c6890be1024621b809103353486151854487a308fc10543c7878e02d41e84d1f8a2a0abc1394d1d803600a41894d1b83ae087c1054d1985720a6268bc05f01c201d2484c2a105362422671c2fb19c534562b285329a27342c57b834115dd344605880b508b9343e2b18d0d85421512685c34f067a2bca684c0650655341e3148d058ce216a2681c32d093e13fa680c1bf026d33fe05d802c99fb1a2434c41d983b213fa67dc06507560caa67cc0650a5a147c1994cf781ee0f7267ac5670a6533ce28f853099e300a408f465b8d1e196a677c433072933b602f836900f133ae28e852e99d3017c070807899cf017c1b3807899cb0eec311868f0c69338e1d5837c99b711d4239854488bf0bdc66d445b88be02fc22d4ce180be038c1b2807899bf017c1d3835f0659337602f80e306ca01da66dc38919b30e941be4cd7874e0d7c1954cd58a7a0b4c34a86970c21334e21b8cd1854a1512667c4370a89333620d8ccb8a7a194435186929993076c1054cc78422331629e85e50cf21a6a661c4330a8933061df83c5018532fe293854d0d0632f635186a09977130c12384e8997314e413182ab050507fe0ed823d03fd32de29b843d07ae106a65ac4c1070532ce12384c30421) (q (ReplayFast.packedGroup 6 0x3a6e1528e9a9e5302e405782589e4f08641284f2588621512791c06500c2017c5e48adb0282300a790c0bb015e0f3a78fc22b1a0515ae2b581f09e3b0a7414c4f1b85de0ce418f4f1983a63c5e11981f09e2b0e3c789c2f706f93c4611780cb0b293c3e14f8cce9e1b02bc17b805100593c2e2148ce29e1303f409b4f0781b601e2090c18d02413c16030805f02ad061e32881869e070a6c2a24f018a42155277fc5691a1937ee1b68dfb06e13bf6021807a9df7121c24280531d0934f633f8631070d19be69e866e9df30c24187802c9def0abc16a4ef5809a028267ec50519f93926724806c9de710ec2384ef189721212777c2a90aad3bb613484fe9dd70f0423f4ee9997a15325bdcb8316f606045834ee784ba041c1364ee584ba09b20c4c1890a7933f667e8d889dc71a142f78d889a63146c69846438bee190a770c67f0af2138233bc6770cfd139633f857909c93b7e29c866c9a4b34943534edd89821a6276dc5f71da93b6612f8d329b5700bc0358dab0d1d2cb60c2817f16593b5e2a182ea9dab1a342934ed3809a02720eec1dd09fd3b462318ecf81620f32766c0e507993b2e24c83249d9311ac2378af49d8f11a42284ec581ba087404e4ec383720a540ba4ec18a22153275fc23704a93af611b82191d77075c10546a18d421a0a20ec3d508393ae61238cd49d6f051457d4eb584f614ba759cdab010d380601f8e009d6308fc061459f869a0f7c2cf806a9d5f03ac0778afc8b3f167c0884ead81fe05ea6bac0591ae93aae2b085549d530e8424783209d4f030405a81f9003a01e2752c1b71d4703e409b4ea187560cc26bbc1a51aee04aa74fc1b9052a08fc161425b852a0f42129c25b0166094a74ecd230c253a6e21b8097033d3a6617581bd05993a5e1758de508fd3a5621a847a824303cc0ba411b8242006c08d4e93847e0b2a748c5030cfd3a3e06f83cc9d1b09e429741898b820622745c5050cfd3a2633f857909d13a1e06f809c9d0b0bdc1894e8384ba17dc1354e818c821a6273fc445083939f615682869cf714d473cc4c10ae1398e2608e629cef15a423b4e7584ba0abc13a4e738c0a348c69f441f887e107a738c23f059139be1db838589820e12736c29d0a89084e12382129cd7043c0c44e699ae616da733c5ff04be35cc1444e6584be0a22731c07f076e0e12730c08100fe071c0c34e5f87aa1082315c05b0c56189c6aa8595001a07c272ec01b03d1396e026809a9cb30c846f0806c9caf10d40cf4e55806a0cec1908de100d5318e1a1834d18c5394e217843302ee006c04d4e518082026a23ec47d0a7e11e2727c0e119cf011c6734daf85a2069c6d74e4d81ca0952725c3a908c50bf617e84fe9c93356c0f84e4784760b6c71d4e459b5a0c4a721c48d065d39061d3832c9c7f0f940944e3d87aa106a71dc0e504b138e61cd86689c6f01840de80c29bcf013c6f386809c6b0b742a24e339b560222718cd3b05a538be00d8d649a2f054c68b4e2d83820b0a715c23b04b1379611d81c11bc938a623783ba9c4f0bbc18f4e2581e204da711c0291a1138861d782e89c3f0ebc1984e1d86a211bc0388e1b9b0e072a70cc2f51c2f0ebc6844e15804e04726e5c5830b42169c6e5806a9c27097c1414e1187020222707c0b301620b0a676c0e319d938361d38d089c1709ac2f7861105a5382623781ca9c0f0d64684456f825234142b74e05844a1512701c2f51a11368623583e5039636840944d638cd2358a700c3df022136ee0948dbb02c937fe17a82e89bfb0bbc1904dfb874e0ba26f4c1bd0269379e013811e9bb3160c0384dd38b0601a26e7c0df072602726e5c11107de04a26e2c53d1b87186416a4dad85f213fa6bfc1af0cd1357e0348d5d1ad133ae2af8cea9a8f010c6b24d3d8c661a62689c0f10261342e6bf832099e3007c6784d0380b6370a2bac05b0ae934060328d028ad701742b54cb581a63762351c2311ba51a7e03f8dac858f14d4163469d895a344a34dc0651bd11a5e0328de68d2b06946e54691834a357a347c07f1b9d1a2629c8d468d03013c0f446798a6a34f2339c3511a1519c60308d0080db015c036406980ae01a2037c05700dd01ae02b806a883f14dc20f441b8a6e106a0b1c08102c507be02d81ee811701fc0454165810205920b3c08102cd0c8e02e832286430174190408780fe021a18fc05d063d0c9e02e8326864b017419241f580b607d20f8c05b03e107ce02d81f2825b0164096412980b204a2095c0590255049e02c8126811301fc044466f876e32d2136c50504d909be282826e87c3140c1f0426b8a0a09aa293c5010a4d152e29a854a850714e414144218a6e108220ec53708390a2629c8288850f14e414342858a720a122a6c5350a9901d603080748cd71a2433545fd8d1217f2336c6970d2918be34b862e8bc31a5c2f045b98d2e16e2325c6810c95174634085d08b431a042d046698d1e371230dc68f0cdd186630d86188c17186c30545f78c3617da2f4c61b0bd1170630d85c08ccf19a433346578cd2195a320c6690c8118ce33486328b7f19a42df46638cf219b2318c6790c6113de35184f68c1b1834331464f8c1a193a31dc60d0c75188630686208cc3198433945d38cc2174a32fc6710cbd1936338864c8b9319c42e4456d8d2215b22e7c6910b9d14f634f853c8d33) (ReplayFast.packedGroup 6 0x18c03080cf028e0944147829105b206945dc8bd917820d241a983b9032e2f5c5ee85810b0a173c2e481cf00c201940318bb909062ed40e9824703c50b661638023019e00c4032806105b22f645f286bc85b30b1c0118147019e00c41dc869085230b1c1a8828f04a20b1c011806500c6018463c8c3f17b203ac79482cf05b639646d1428f84a20b1c0118147019e02bc0328061003205f40c2817f05222f645b08bf1034a026410e802100c201945ec8063187e0a3c2ee8ec319210a461a882c6851f0194010822b04623b0c62e4251866a02ec05c80b7015e01940308251034a068c0d381a917922eac5e88bdb0d7e0a4416c828f0592114c1e746bf84a20694030806503522f6c66d8f2084a30cd405d80af079e0b1c0118147019e00c41288dd30b8d094623382c70046051c06780b9016e02bc0328021039607340be8185059e1b8455e81750d7e0a741478b5b05a209445a546bf80460b1c3708185028e040c03080651636017c66d86bf16c51b860be80af00320e2c04d46bf82ae0f9436042c780461afc16346c3830a032404442c780be01940308ab5027e040c16346bf8046017c0328061156a2b0409d810302ae1afa35ec1410d23386c034408b841e022a347c2df1c6911e60e981ee8793131c1578ec0852302dc010817b053e05da02ac5f704dd00960128adb069a31ca012c34306722b62011c291066a009400c8023086610d418980210032047c032805f00aa2a9c1a68b9e80ab0d0c19c8aa480470cd4030805f0046055c35e402385220cd401180bb015e2ebc1e44023804610ec23e847900aa0cd403280610d860d445ec83e50ee911e621d847d066a1b0c1f187748523008c348868f0dc210ec02f833d07c611e414887828dc3019402f843b00c22bbc55a846907ca11e43c1468f80ca01841a183510d1e2f62348c69106861a4419a80bb015e019403086e1069a2f5c3b4c38907951b8634780228d93149c6a2826c8d8b034411586691aea15fc00180688d231a4401146af86820d2c573469180ca018402f854b156a1a3e1f286fc8a970f8c37e42c782ae1b02148c46b158504861a1835118f1045e1a683551945015621d806500c2017c5608ec9156a0f943c1402380460d0c656802300aa0cd40328117069a0d4479b8c9e822f32b4011805500ca018402f811702b63c8c36083fb0d8e14bc28f851d0d8a1b242638c7e822f008c1aa8cad058e11cc02a806500c2045c6078bdd019e05040d2854500c201945ee80631886048459d8c9482430b6454d8aeb04f9045e011834d195a0b1c23980550172019408b8c0d0242318c71a8e3a824301940308bd700c630f43488271191a048416c8544824302e405b82c3051a151208bc0af066a02ec1e5837f195a2ddc01182c708e6015424183930a8a045c0908291054a0ece37082470ddd0a465bb80210032047a090c02100320a8c08f41178a8a02dc032806300c2008400c82911e060a8c16c82dd0242045c62e8c2317822ff45a58beb027209c4067802f1abd0a4603280611e522f045fe8b4b18360514067802f1afa16042c5868f011208340be8181054e0a445f542c780aa0cd4032834d06a232846538f3508f501561a1806500aa31ec1a8847518f101562b2856904f9008e656833500ca018402f80230d3a152c3b48aef156a2bcc1a38ae709062b140e98f370ad215842b28f2915822b4406b82c707660152163c05f00ca3ca45688a6f0e1e1c2c26c82c680ab08ac0d2805504e20b440f786af1aa5152e032805f0d3a0cd40318061067a0ce45658ab715d20f9c79b85690ac215947948ac315a6050c387870b01aa01542848d8d0d0632f42a58d3907420b443578a9e8d431a846c64f3788fe009400c8433062532ae56d833d15b9008e19a80bb015e008c1e54af995e60ce4576471f86722b42011ccad16ee1c7c1c4848b00420064011868119b60a9408f4aeb8a3a14b256ac143034a07323afcedb1dc91c7e19a80bb017202bc032805f15e232ac19e834106722bd457c8aeb09063cd423d85410ad238ec3af83cb15aa0e4c12382270e3d3cd6012801907220c4a799c4ed04d939661388c908ed301940318769187d32a61a8835519512dde02f80651cb22a9c0308b7702ae051436086bf87de1afa790c3351e4139661a18f0500be018454e8aa102860f9c3604d778c52189c6828595001604a25f2c46719592ebe0108019086e047a59dc2310bb92af655e8be503062cea55ec18502fe2caa09ec06500c22ebc09e8b86953f09c41188d76953702e405b82d905952a6654c8aa1152a060454f4a9995322a6c0c18abc953306140bf8a989cab008400c8139023a2a8a705c015000a3962658c319172d2a8e030805f154507b66be857f03da19a2564c25d1c151db61778e548ed30194031805f067a0d4456446c38d861db41f787828d870fb420087688d7b1af43618783081e1da2361c3f907fa1db235ec6c30d7a0fd43604cad8dfa1c0c1f686f899570194030805f15720f9c5784c4d87ce1bf25c1c14315612a8e5ba8b831546018402f813b15612e0e0308b7500be2afa5bacb830282051c5ba4b83970604f45d6412d83ea16a40964c4b8042006408e4c419956312c620848f189932ae6588cab092232b2658c493093232c2798c4c70a953cbe15786791e5b0b4c795c6190d59))) (q (ReplayFast.packedGroup 6 0xed41c24a4587b610b2515c86507e2218a513c89f07e22282511c87b07e221e250ec5250d3924ae21a8efe8f8f24ac3e3840907de1f52495ca4b0f9e0ff451247c7945a0fcc3e347cd957232ea3e4c3af06dd1f163e687c508120fcc5154411880e10443e449199256101c1f88918925724ac1fd891693f327e41fd89fe8fa71f4c20383f1144d1f4e52283fb14391f3652487cd07fa288a3e2c7c507de1f4a35ac20f0d693de605980b105953dde65f847c9eeb0abc1694f738a3e159425d852c9ee315947754e8d8aca3a322bec2af0afa32827b7c6a50a993db62b08f6b886a11fa798c3d51e610afe15f8556877b0f0c1de80c29383143428789c09dd317843084d9d9b3a0eea321c64307c119d677486749a6f2e7c33ecd371d9113a633e84e88c2b091c65d861505a53da674e826c9c2b007470a4f67875a11727acc10b14b13ad62af851d1d691f467ac8a1b07f21efa3e1c7d114520fcc3e146158af218527b2c4bd15d53d8e29085569ec30aa45b04f5f848e227a7aec247114518966ab86249eb7091c33b44e5848e13923e8c3ef08121f427acc3f5081e1f227a8c04d03393a4e7a88e930531138e12384e29eaf009c01583dc94ab00ac52a4f4b90a2091c452496d92da0fc44ba4a5984ba34ca526ca4d0806232a526ca4d07e22962665c1df09111076665841c9e0f007401583128967233c25988ae9847143c28589ba946314542a644f38a2a13ca4e5c9cb080226aa4dcc9b9080e269a34eca3118461a747ab4a6180be056a52ac02707ba3d2a518ca551e0e28c252aca4714aa0fec50f4a3194620fbc5304f5794920fd45114f3b8a123cea7aac3ad1e7d3d4e287850d128532667a8829898173d4c64c846f18153d4e235846918113d46132826700593d3e287850d133134ce2828d329e9b091c1694111822235640e54f4b84ca13fa7a4c4b70a613cb6796854c9e8f38d41578f2c9e8b07640f44f43853e2a927a0c10302be066279fc55f1da1368e278826c838b041c0e28da29e7b111421f8a609e77142c2868a649e7337e42534f3781aa29ba79ac1c71ded3a0e2828e829e670abc66a45778aee149a564c2af15913cc61eb8a489e530f5452ec3d314b93c8e281866c9e3f17dc78f4f218a06332a78fc4ed04d53c5e0e38da29e2300746ca44f784ba146427b4f0787e2101c5144ed18a3a1552765c04b01413b2612e826a9d8f0bfc27f405580aa14f2741ce830a793b0666282149d67012c04d482d87e220b2418c3f71061282e0e38dc48d231a44505497787e225da6d1c2af1b453a0606f809a89df17d42fb86410a7a13bc1f04c0d981a0f826e1cdc30d5920de1f888369cff02fc1654d299a52108261ec55f187939960b08e649ccf08fc0dc82c89cb3038c03c4e53804e05ea728c5650a8938d628a82af0a9934d669a8e129c3b14e42828ed89a4f0ab46c68d271c25384629084aa994712bc6978ca30d4d382e69b854c9beb0c347784df1860212126e9c1b701f205da6d1c5f11dc9368629a8c429abf19b42b886851a463ccc2934d1b896e346a6a9c4b70909351674083e09a5f14447984d1b8a3e128a60dc40518351a761fb840d143519ce34e8672955b2ab40ad4d199cca34d46c44cc9878211da654c4bb09492e76186848a97330c440f3848a972b2e545ce85491731328e3438d8c92e7140428189729943131c7604c4d9a463b92621c66d0d0a363261ec51d0ab1308e200840307da28aa60dc40107da1f02607cda50a99303627a826c97fb14e47334bf18a06043c0c44beb835236825f2c0d31c39152e1cf854a851f03541474bdd80fe3c425edc0cf1be92f661d48ed097af0e6c763408b8072022a08bc343022d2f261d08eca978303347084bb9886a394a5dac3d71cfd2ebe0aa827a8d3f00bc34f4461837611825d5c1bb0d7d1b0e01b86c2973f0abc33c469b81c21a6a5bbc29b1a311af611f86bc95d7157c5754b7580823c1a5b0c55f1a5d2d2e11e8cc8963712642b54af381023992569c5350cfd2b4629a85370f152b2e2578526958b1a1c2934abb896e14b255cc3b108fd2ad611c81fc956707540fd4ab19aba01aa557c2ef06452ab609a8e2502b92a9e06f809e8ad7382c2b54a97809e047a509cb7515622dd40a18abe9403039423e469d94021a72502c0e104b119ce500867315ed28061a18ca88d6b00bc35a478383a608c40f7477b81b639423bac04301e2053c08c407781c60da403b46b5818e3acc03446b1820210ac0bd4461875a10a423046918d2228041f88a128d230fb41fb8a0489e7131c2a686a70bfa19ac13984f3093915ce151856305c9152e040805d07c606bc2b98f1a85b3011c1b38076827b04f43bd83f70ee904f620183f10f0502ee24c8f1680471a4409e80230686018402f8335067a0ce41a08ab715662aec05d82d9152e2abc79086b10a962ae2358c06100be040c66d81571556120c0a48185155a1ac410782a50d692a9621b819e851f06141474a9b8b1a17462e881e294df074c78f46e19aaa07c235fc42902ed1af61468d1a8d23313409e421d843a095205dc0bb015e37c21c8c5d303c50b6605d80b9015e38ec1e583cf04aa0e4477f42c783660a461f48128851f083c0434251848e0b5a0cbc1b1167504f601182c7032e040c09e805f00c2073e0ab86b2832f008c163803100ca) (q (ReplayFast.packedGroup 6 0x135c58250538472414a096c1b100b209c400685951b06176400881f4801b002c006812ca0cf04dc7c0c0fb1f01419626a8b129ab7356c03650639fa62c32826c3e9209941860a68070a0bf0e74587505581c62c3c0708b0506c2415282ec013002a04a42d481f09f0f18dc31a85a71f0d416e02f80e10185416610c8252845b069c1168668a0af0bec66b505589be2c4a829d045160941461f18b10a09f08bc58a504d826e2bea825c39d1629412668480b500f1411e1b4807ca08b136458a504389b22c3a820c0d300d93c467888078a07f0d6c8114f27816a08fc793503d9d3e2bf25d8c1a503462ec457d503b9af640e626b8b12a06f12641d086270bb20c8481ac0150175392619f8b1a941b12445068001001a39222eecafb1d6e1772819c1bd206304d4583902f82a60d0c54a4bb395fe068c5d8cea515f92dee03e8b2582a62c1a55fc4d509ae2c3c582823b0d2d275e24c82ef07420c9a047c2a5011e067a4e7cb2516f51ef6156888c8f771eb43dd87bc8f6f2ec42348bb28f5b1eb43db4145957e05145d649919322273a4cec99d0562275a5b9c145029605345b94d85819e36120b5c43102d540b60d283e7025536ae0638daaa057012408f502980a2047a506c2330b25263e6ba8d770f5f004c18f47ad8f5a1eba3c8c2ad055e263a3c7c78f07de1e424c2c2af130927be4df89e70556281a4e3c9ef138e0aac5065027898a0852812c0e12047011c03c438d871a108c7f4502186ae121280fc10f1a65407621a8df697532ea45cf4d2d9a5a108275cc4c31d713da6042838696ff097c7b44abd957a2dfa80dc18103954066015802904d105ce0168173193119de28084af0ced405e08787daa02b143c76d8ec8a027188c323501183a6403e11581f09bc33784037461d8c461872806c3931cb50d260698348a0170f7c4644fb9807e3ee2804c0f31755401e1558cd58a723352777ceef05a5401629b8570a007157c55d4f9383763e4a800c52109493ffe06980cf17fd044607581a502213fde217843502ed3e660208f989e570ac41318282964b3cac7fb8b249ffb083c00a80070bae173c0f14f2b830a2c9258dc3a116353bde1f38f7097c70e9c198460199720aac3004ba99e563bda59cc49309322ea2594cb29030605fc59c4b29965206145f14b7f96fe2c327fdce0d003e01e27fccb7d03022e125bfcb8703022dfa59bc3a1166d342e5858b03161a0e840e98b3785de0ce46854b25966e05fc592482786720f7c4134ff783062f827fac0451e892a6e01c820f1536022a7f9c03300d52e0e0a68b829fe303bc0944fef81de05927f6c1dd04153fae1d684291e253fa61d68f129f5306940a08fa887a307741e84fe786ae0caa7f2c02f00d53f8e05880bf07950a1613182849fc306fc09a4dad805600a46d64ddf834a377c0934fdf8c4216427eec2a51ef53f6e2b2847e9c13035c7044fd9896e121a7ebc1db1fab08f46b54fd387560bec1744fd186be01e27e7c62b06423f3600780151a0538a619e8e289f970e8c26747f39f5a1fca354c3ad06f9198e33186a89b4314046d04fc980a63e22747c38b1d1d3f1e2b2852c9f8b12642488c7c9a4b145469286789f8700c4076817f019e05947cb806a937306cc1f289b89e370e7c78d4fc187320f9c78d4fbf86ae38627dec0ed034605925edc46b03522f6a7ddc0f91755167e018859e9f730bbc19c83df06093ede06f83a50716026c00f837c9f6b03440364fb38a2634942a7466f898219ba7d8cc71093231aa7d7c3a103a6342a7d6c10f1dc93eae12f828494c301845304fa9819e07246c3806a9f4b098c1558272999310cc664428f806e0a3a7b8c13b1f49032e2198f708117032c0454fa78aca3a52522c431148927ce29a89f283db016c0f64dcb827e372a54fc05b153d35c602c8d709aef01646bb4abb8a3e2aea685c4991a1602ea7d2c1a513710d261a4803500d5093e2ed858500d200140f8424d849e09340614fa3821e34fa7d0c05106250af615e82bb01853da67b489aa9f3f10fc33c4f9d808e01ea7cdcb4b09553e6606d809c9f2f16c42c04f9587aa0f824e5c43b08f51eb615687ac934f269c4e54a179ce206e40cd49cf939e285a705c02d02da32624fdc2ad1c1636224fcc9f907e2101c4fd4f9184be3e424f9c5370a7227ca729ce5304153e4e0e082989f230ab41424a4582de29127c7c05309092f0601d8bc09f1b06dc07c81309f1706e40bd4e5d804e39727c4c2f70059304e2348c129f0f04a40058668937303ac09442ff85fe0df24d3c9b9081a269a2f8c5f104d525ce28289729f0b062c0ae4e75875e0cb252ec5151ce9273e4fb82ab139d26ae15682d4885b3cc452e8a5082d705ac21649a79346269c20189aa933f131446349919322267a4c2c2ad1309085e26282169f07221444c82ab115537063798dc110e53e0607e84fe9b9f01346e74be5837e056a379c2af0562221a011c0230de51b1602d86c493b305345f2499f93b20ac44cf4f7f855a34e46d28286981f0ab4607828697fb14145fe4c1b855a0abc4c549cb939626f23ddc2ab0f751f4660d87d09b5b09a46d649d380a204724cbc9d30562265a4c8c2af055a26427bec5fd0d4d3dee21a8e509dc703d407b84fe9d1336241568d3495733b8c6c6467d8cfa38d2547c2ad194129265478e88870b) (ReplayFast.packedGroup 6 0x118c6608e0c815b123458a8afd035a020459b8599015a19842da85c9099e152458883ad027206b4074801108ca118c20c846702ce2bfc15681cc967303ec27f4b378452009c6b58b0304662c5255ac35d1c1919de1ce83a1161e1a5c5864219846e08622a5c46d03522c341cc8677098e152a33bc46d035210ec586839907621354589847d07c6152c26687850ced1db600883ad0eda017c3c1c0e11bb91db658a8aff161a2c2c54a876d091a1e0a3b6c399049e1db409c81411fc22bea2efcb0303a62c3405d85df0bb218b455a905102720b645878d0b09b213545828e4f16252ad61d08233093204e402d89d7064e0c94585800f008e2ad458882d9067a2c3a55acaff03521654062807895630da40728b1500f2007c7278b0b1af62c045588b0303a62cdc7068b0c956303941b48f10955f033c54fc14d00d51e0e24c864e8cef093c02e8e4f15fe2c2c0d483371b010c8e24683230c9f2ad4581432389322c5216cc0ab161a0b645898341064616a65828b1309ae2c52191c3a901c600445868ddb16062ce425388b685b3038c1d480ab161a00446bd8b0105b22c147278b0b1bb60bbc19c8b031f5e2c5216cccbf01c602ac5868b0b05de0ce4583904f15fe035454f8afb034a0f9c0f981f587422c520f9cd77063d02ae17d8e16814b0044114822f20b62c12008c0a5152a004419a80ab161e02c481183471615029600880ab06a22c3a008cfd7160602ac587801107362c440e08b09037e2bec1388aff03763abc127846f02860b646ef401181562c3c1278fd71606068453981f315fe02940088b09037a06e40e08afb1d5e2c44236814307ca35d409482330b5a18ec327860d077610542098bd709823c8c2848f6e802302ac587824f03e6029457f8fd71606016c0d08231015a17240088afb037e2c4423682d903ea073216cc0b1017a0b3c1688259160907d60df82d9162100467eb8b0300b602ac587824f014a068411885950bb209c40fa8011028635c2052c0ab161e093c7eb8b030102029457e81b7037206ec57d8b0916220f94096424f81ae2bfa0f9c48d03e6418a003c06b000e0c820f9c24f03e50a4619b8e2683e702ac58781f315f62bfc0df8b1108da11f419e83e31451093e0558b0f073207cc57d81b715fa02040d08fd71606016c57f80d7037a2c2411885950c4e06fc588833507c62f2458a41f395fe0f9c0558b0f067a0e647eb8b0300b6068453980d708de050c12785ad0b4e18b431d864f063e0c945e483bb082a003c2608595045619da055c0ab152a2bfc19185ad03e62bec1278b0d06be16a2127c1431fae2c0c816829120f907ce0f98b0501562a545838aaf049e2c4c7eb8b03016206f468b815316122c046b2823103a6007c3c181f0955f177c191c62d0b52093c58980ab152a3f5c581833506be0d945868b0b09262abc1f183e715622c420f9c24f162602ac54a8aff1fae2c0c0d0822b01aa16a419a835f06ca2c34585849305de3f3c0f9839f0bbe2c4431681bf20e20c8a3c1c48d0926337c58645a981562a540588597090e093e0558a9515fe3f5c58185a9160a08ac06a824e8b530da405f80b1017a095471d83cf1bde3f8a127c0ab152a0da4058824f065704e403e424f9fae2c0c3c18b1121060cac040800b15fa06dc0dc8afb1612093c13885a88f071e0c558c1bf15f51e0e0dd8afd03822c247eb8b0304e236a42d4c5a916123f5c58180ab152a35ec3c18b00865702ac54a83691fae2c0c02d81a1015a34145588afb06562c440e081bb161236a457e4ab181622dea54fc15300f90cae57f8fd71606093c75781b916120f9454f424f834238fa055cfd71606016c0d080ab1626093c58481bd0372070483f8aff15f62bf47578b11019e02045588d5d161a420c5838e4706562c14585822b006a353a6aec24f161206e457e808115fe033c0e08b11037a2bec757907f1fae2c0c0d080bd073e0fa416386c51a0a2c142c28d7d04322c02558c33506c60d745858b0d006a2ac4163424f9fae2c0c0d080bd0462357457d81b7037e2bf45888aff0102033c83d824f160a420484285c31c9942167eb8b0300b60684334908387462c52840c2cf1c75093e83d8d5d15f62bfc06781bf16220684168824f1c9b11ac0e6424fa0f6357457d8aff019e06dc57e8081037e2c447eb8b030462016c0d085c30b9219a4127839f091a418a6aed0791fae2c0c13881a11aba36a40958afd03760f945884d5d8b5635547eb8b0304e2068405e8b3b0f0603445808b050433086472640ab815628360678afe815702ac7eb8b03034228345868493068a3f3c1188b0920fe0a446ae8070a0ff06f475b4a0d9fae2c0c05581a11bf20cd458a8233141902ae58a80a301563f5c58181a107462c440df81c10bba2c220f9c0ab1fae2c0c249839f03e62c440df81c115f641f61388b088913035457f4291834206f40dc81c115f63abc1488b1085b302c405e813920f62a546b2801d05b235ac58142d9a0f62a5457f814315f606dc57e813901623594022804704620b64244454b87c63c6c228865f0c510b660a68a9502720b64585807d06c20da45868b0f01ae152a83dc14d15fd41e60a08afea0ef0fa4192507584320952839c065018608ec8344de1891e0d146f08324a0e30f9c57d506f837a04da836d069162941ae26a8b0ea0d3)))) (q (q (ReplayFast.packedGroup 6 0x377200ac1ad025a2c4c586823904662c5410c81f3002a07da0f9c36316160bbc0528a9506c62c2c01a833507420c84316858903e50866127812d162608cc11c8b0d014a2a5416c8b0b06762c340968b13047208cc16c8b0b05de086458a42d986c61da210ccfaf04322c02127cd99160508ce58782390022376c5818233161908e65868fd716060e945878233962a08cc0528a95049e39220fbc68f160d07ce5578afe835b123419190628263074c019904103c6174c2c3412d825a1234327812d09222c52096cb07025a04c405c8db68263029454a8063160601845068afb000e004458481b101762cea096cb15002204c4581812d1bb904c658a80a5152a00446ed81ad161a363c5808a0d026106b611c8011035904c60528a95068a00cc1cb8007002201b42bf83ad0c462c448268324825b08cc0528a95002203041cb812d02622c340d6c69720d504c61a2856a825b2dec052cb15025a04c45878cbf014a06b46858b00835b04c458780e320762c1411b9074814b07fc09680a51fae129a0b3c22f0b2904b609683a7161e04c60529064825b0294589906900be00443c140a5814a2c52007c399034a050c19e83e7025a003c4c740a5814a2c140b39042825b050c19e812c81570d842508ea70661029658a80a51c9e2c2c0b38b0f15fe0d842a5876d162102967278b0b01c204c457d832b014a0f9c1f28b0d01562c42052c167161e0d1c57f846f073a093c0988afb034a28a423e80ab161a0bbc0f983ad0149059e0b38ab11609059e0b3836901c63fea0b3d04f09122c541b4813115f62bfc071832b05b22c441d181a5161a33b41f4801d008e35dc58589d705de2c0c6e883268263001c0088b25026104b60d283e703e504061cc83371bf903fe57d81b10bb903f61f388b0817704e40988eb6802b0f2c21983ce801b0d7458980110d2e41a2003c0fd161a07d458a80fd161a00545818499001a2c4409680ff0202001c57d8b3706a602ea096c101002a2c0c07e8b0d000e2bec59b81ad162a12640968166835b12240fb410181fa2c34003907081ff008400880c5049e030c1d48b0e801b00345818015804e3f52006c00715f600341388015161100360808b0501fa2c3458a8499046e001c57d81b307d22cdc07480ff001a360a00ac101160a005457e8b0705b63a7a080cb150912001c57d81b301fa2c341f48b37093202ee3158fcd064d005658a8fd71606001c57d801501762c14244810104e2059e11f8b08817708dc00ac0ff01fa2c341d08fd7160612640038afb0356020402c8b370b32166c6aa862d020206b4582816701762a5400a8005064e04946a741ad800e2bec7eb8b0302022c1c1388b0901fa2c341d081ab166e020402c85990cc2126400882db0596151c267410181fa2c341d0800715f606ac59b80811fae2c0c24c857481ff008400881ac815b02b406140fd800e2bec1a98329160600a40038afb01fe09c45848b3705d2123407e8101152a08fc0088b070b522c1416d8697161e093c74f8afd0102340c2c981d3066a2c047938d088b532c5426b8b13162a00a426c8ab5161d0ca61748027094236542d4410181fe001c57d802706522c241388b03020235ac1af9053161d0ca608082e900420044194836120aa2c4c061823b20d90406014801b209103f607e8a9500522c5466b905e81fb001c57d90790202028c1cb802901f90406080904b161d0406014839701d202a40038afb0afe16940948d0901fe0d7458983e5162241b40038afb0042004408042e980520eac17441019bca03945848ddb04e22c0a07fc3ab005234240038335020234142c28677152a16ac58180ff160a3adc244807081ff004407f823900ed16ae33b8a95020234142c285ab1aaa0cd459b85df0b6a2c1405180fe8cef0d7c5879045160a412c07f45b5866a2cdc2da806c8bbf3ed42dac00503dd04060038afb02020d4e0d28afe8203001c57d80e9024e050c57f40ff846e001c57d8b3701d200a4010801101861a5c82d80c5161e2a5457f8141034a049c6b88d05010200042c28afd00d603fc080833506a6340458940778cee2c52003cb15000e01dc0fbc237160901de03b8b03047a001a0b3c489093229bc58084d920762c3a07ec071066a342203bc02900ee0e741d08b0f161a2ad481c407783d6122400380c101fa03ec014801b02ce2a5426b84d916262c3c6bd836900ee2c0468085de82cf059c02d80f915fa020459b8595000e0304014801103ee2c34818903683ef0ba4684848d066a164a0b3c0f917662bf2003c01102ce07dc5868b15000e2c2407e80fb005213fc55f8b13093e0ba20fbcb15004200440b380c3018a001c58481f7160603e457e8b3709320e842da8bb383462bfa2dad0331f9d059e0b385b496f7283454a45b597660e5c0fb8b0300b603e457e8081166e16642ca8d550c4e2c541d583a5161a2c3c24c9035072e0cf419040078042004400381ad818a030c0b3c24f015b0e945874007962a02b407c8afd01022cdc0d681f71606016c0b385990cc2001c58885b50932418a2dac549166e3f2a003c167005238845868b0703ee2c0c24c805b01f22bf40408b37035a16542c186271fc204e40a9902f000e2a520b3c3a120c502b658a81f71606016c07c8029004200447c08521026a02b41cb83a3073a0e845888b0f161a) (q (ReplayFast.packedGroup 6 0x14ba031c02319d61c3c37486ef017202dc16580af04b20cd41578062959f2f141f38c6480c70194031805f189e31c46358ad7184e09141248b1a8e3f1c7c56741438412050a660c0511ea132be27f82971fd91d06286850f0e81327e285850f110113d6277826d09e213d46a24c93808601e259ecb3d030606045c44b3d800205fc59e4bfd82c22ff2645c42f07b9305660a846f195d31761ad8d48981314e42608cfc836306940d88c08989b13fc17fc427075a0bfa5f5c3a106492f5e12387d697a30f9c62e4bc987ca0f9c64943db979211721ecc5611ec5050e1ed83d90059049e0d28143024d2f2623285610aad2ece1f8840311ad22a651388a89763135c62a4b8390aa091c4544b7b897a2ac259dc56108f52cde54b9029091527de29a853913ed1f163e28f9716112c96282810f00a92c560408d7e90470f9434b481f816202fc1e748199032208c40f4b138a6a3a0a588c46b08d23042089c11303292c3e6458fc518612c3674982c49617341c34b4b098062033c0a38068960f13bc136492f8aea24ba582c87f1106100c43c4b039b863282580c3e307ca2f4257fc2a50fd92bf626085fe95f70bf42554aef890e0c3425f45998b320b524a7c5370a72253a573c2371c752afe28786c8956b14046af4ab1861a12124edc98513b52a762d28f7085070aac131826d0bda35cc1414a9582862a72538c2d51b2e3632514c9c10d9126261ae9020927f28a42e34807927e201c0878988902f205c08789be9033208c40c4a298b4e1a5a411ca2914e2208a539cd1d205129c6158880880db0cd40364a5b81c6411a523c0cf032d0a16155828494530ab41558816943f31b462784d918e1286e281850510c528362458359090d27fe62685ba935705fc4d549fd81f641ba4ebc2b10cf11b160d186c489c7130c2714455834611521a2c035068926e61cf9076801f035c00749998ad23a521e2c3c508f90a461cc8290931f03447ff497f818e3f923eac3a51d1d1f4609f89b88f970f8c78d47c582fe3ef23e1c565199111462b084508f8306dc6a847bb81be40323dcc0eb1b951eb614f8e0a89cb130c27244ef8a0613ba208c4110f891e0e2198eea8edb1404282897e83e710a40f94769809e3502362c0c920351a5e0d58ff08d1f0e943b4467783723ac2331c14317d519863308343067a0ce457446618cc20d341a38aee8cc3327c1a88ae68c9f17f413946478882177a316c4c71dc116ae26385aa8c570dc46ff836e8bbf071c5d441f18ad210d41518e9703e117762198df68bb3130c6d045d389a60b4a2b6c4c30ae1098623f8cbf02ad07860e9805b041e00e403f85d71ffa162c2e7856d1bda022c0f082610982041469945b59496102c3ea45ab8cea1382208c5ab07f610422d5c5ab07fe102c50d45ab8f7e0fc43e045a98fa21f0c50f87cb07fa291a24ec4c71942198c24e459f97ee2edc0a08ac68b3334ec13945938a1e15f62808d928aeb212c1f6884c8ad714d42be430580760c147ef80888a970ab42a744cf834a072a250c1491c1112260a48e0088ab051c7e144518a42115c2aa42fd85fa3422054c5691e05028e20986470c96188c2e3831f0152028c0e5441d873e11ac1f1831f2026104a1a9c2ab056227f21a2c34d066f2f6c6c38aae865705247048d591c010ca6076859e864f02fc7674323833601240cc4321809e012c0ce42e980923a0216dc04901350b6617e832e84eb306c4cc424f88aa05aa11ec04500f508e62608da084670a940cc42318a1a142c52d4219878233ba0fac54305c907ce0dd8f6683e315a415182e4828b2e0c0a24189898a021476041678bee130c29e412d84123be424240bb84ea0f9433c40a581de36ea047c1c108c501de29b85030839013606a8166802b1eb43dd82af05621ee2008c0d71c7100360268f88800300047eb8b02800f10c40474001960e0864052800104622c241158b0505b600160ab827a800300040528005002a039c0fa8b0d016637e40068b14800b000400a80b3002201da000c21915f6029454a907904322bec1a980bb00022c0c0028015018a029454a80570466353a002c015000e00440408afd03b60a54761825b02f61094047400184322bec0528a9520f2086457d8015018a029454a805714e229cc0968b0503e20b3c000857f0b0a161c2e485eb15fe092c0d28d85098619a404081888003005406280a5152a01a40f98001000907c605d821915f608e41a98005825a2c1410c8afb002a031405a80a5152a015c33485951a9e1b142bf85d9000a01c40f88335063212341988b0c825b02ec58382db0472086457d801515fe06940728b0f018a029454a80570cd215fc0964239810240f205dc21915f6005406280a5152a2c240d88aff028202ec59d8b028177029454a80bb046700cc58081d5002a02cc6b540bb84322bec58481b1014a2a5402b8015018a08cc00380110176353a119c21915f62c247eb8b0304e21baa0d6c46d08a104b61a8906081ff0fdc20189fe815b0cd46fc4015802a04b45874015815a004400a8b15035a2c24581822b014a2a542448007026e03fa0d6c1ad161a0bec1d3801120e62ad45894219800e004409b41f7874a0b620f9cbb115fd06b658a80a5152a00540568b03045612241a18b1a815b08f40318011015a04b68228015960a005403280110756) (ReplayFast.packedGroup 6 0x14847eb8ce30955345e2b182bb1ec5271e4e3857c994b12e47eb84a495df2bbc2454bd797ae1f7241ec5b511d2236c1f688d0907720f441a83ed1075039e2b180e705cd31362568484924f130c2608926986b130c260884895f3158478083d904022be260dcb4b20012f2e2908c4d1e012e1e05983ce970b130c7ad4b7d9e520f823e4c7c90c552ca65948ff900010ba6174847e95f311641614a158d5215524f5c179037206ec2ac49c984c6345a41bc83707e2100c4f549c78a16143c4e4499d8a7227823c8c9c70f2226724c8c30b005908de072823684af265c13a83f1132107e606081f88297052c56b4237846e095a4facbe5155927560608e7e939b12442478c34938f27d450a82ab139909d613a89c68c9f14542a6864f0d4d09d613a82b118362752529c5350a6e294a576c4c10ad527be4c88407132f27bc3dec7bd132d280e4988cb314051a4e26386928b5714442d54ae9979631b41388c2c8d5f0ea41e54217810a085a1a7caed06aa0d2c1a78ae8822f045c3578af886772af454c833b165200045c2818116f92e165c2833b170d2bb6576834d068e2bda576caed06a232926cbc3b9076a230a45cc8b91b4222ea6c7cd8f158d02de2b380b69b2b3654248849318fd3656615848f1865364e00f832e9b1f30ac19f8c2c8483365412082e69b0f10044674cab9aba0b920e6c0cf03992be608b8af88aa7154c1734121824232aa6c2ce1f1e7d26fe43c8125119126ae7c889ab1a7d26b66d089bf080e26b26c1c4c30b2536061588ca09aff10bc6fb496b87f6247a0e7c1cf080e0fec4b54d7d96ea393c1134d7981ae0442551c561154506b61cd81ac99fb035c67e4021837200826bbc4351fb502ee28980ba9a9f015c6a74d7580b23e1a6b8c3a11bc11ee601887b89ad700cc6d7432982960ca2116c0d5045900460d48010835b06a40d644f78a0a13da67ec3991c5120ce29c8cfc90630ed465d44fd9066100c41844f989f213f2359c6b314970fec2038a4a9acb1a3430c82471ddd357e1238da6859b07041664d5d82b635148374d599ebe212a054c42f01511fae25787ea9aab15a423f4d518ad21e0a4bbc40312ed35160ae80f102b527264e48403137535066e08f829a77097480f4829895e20a2690c4af1351345e0b082889a1717fc65e8b9f055e11ac6e24d078a121532681c2af1175337e6e78e56999b043c0004cc98bda17e468f4cad87f6232264eceb910813266286850b12f1325e185848498cb0c342ee82250431312e025804f033d249626184c1124930ee21a85691a412f561f888d893c700ac4f14bc9895e21aa4f1c02913c52ece05980c10799267e4cf885693cf043c5e449e3895a1c2c24245b5976616d24efc53913cd20de4ef83f713c512a61ad8fd7095120ce41b883297931fc42628824978b10bc2a24b1b82b2056c0218e588f9f05640ad811500f116d646483f711990ffe2da83f107fe1f3a586ce3702b52c1e6c48e9d1b4d2bee2609004959f136c2688f46822304ec08849db87aa190c69f49d1886611fa4ccc2a51327025c21b819a930b05842ff8d730d1107c60f8899886a726144c9898506a627424c2c9db055626144d64abf8f320fe44584aa388b211ea0c3c1870841039e07382bc85fb406417e44fd89fa2bea0a1c143115d298615c85630aad050e45c83f11161027e06e809e803300640a1476980321da2516c019161919de00c867683e300640f8412d803204b2509c0191af1003600c800c92bf00647e44173803205ca126c01904990af600c82bc8f5b00643d6475f80323e221dec01907791d0600c8c988e17006477c47038032377237cc0191d61030e00c80c2805b006401646f58ac211fa377cdf909551ba61558eb8832b020c0ca40a181423bd4025848a8dcb08dc6d8406180c214d445d46b3945a0fc4512406180c2017c297c8b5115e102e1f688b087670a7c792436d80be1a7216fc01906f600b202fc42f00bd0b7626b82d284ff10bc23d41cf92be0fc44ae413d848e211a032c4531d55018629b88b280bf114c59d40238a6e3332010c29502f1006600c8021004609e437740239caa2984359401980460064625402380321acc551827f00331c2c011802114c20b7c16e801908161c0c21a85448047073c03083b30e16019402f813d1e0a008c37286e906da0f0412e86f509820c043728103160e1be2205c4030df10ece13f852f0d650186256806100be0ecc0ab870b0dca040c37487410ebd0ece1d98cad004209fc50943b38e16006437c840b0d65073e37286e90e16008c032806100be143c12e8abf0d0a17bc31e836b06020c3437c86f509822c1c1d98103039d2afe032805f0a4e12b41b74a138ad20a8c175470f8a6e15f2383c399063d1bfe20c837c8dfb10640b2402180421bbe35986f907e61bf2363cc9d1876124c64b43b382163032010c021004502e65e48bd4815f097455f4063854a025c1134021804200643778cad1fba0eca010c6fd00321ba403180b9015e018402f825904fa1b9412e8cad1ee63e9c38380cb02ae1b1c37a81030e1e13042298d330a6e1bfa00cc06100be008400c811f02ad1bbe13e80628d8f019403084c7159d018e03186f88d8306a40e540639caa018c53083f10d81018e0318e5500c2017c0ad86c68a5f018402f80210032047450940b78a3e))) (q (ReplayFast.packedGroup 6 0x1172405ca9114911ffe08788d08ceb0fb420088b08a27144c46c42578a6a095a271c67509c51fee29a89de8c5b14d431641f58a7e07d2098c1310fe70fc420388b08d2714d434947f186ea00b2031c097054a10dc0318e9b033608041018e3b01e6096478683948f9b358417247419b920b8237ac375041200b2379cd3f1e823eaa377c2090f591ace5a3849916c91a8664a84991871190e2f680bb997a17e405d463d85523352277c20515f112e629a85708953097429a8d3288a72ad427584f10d91114629a8d0a882314e44c243ff86ce12a21fdc25d04be21c216fc2b90536158c17342899f26118a131d0191d8d093e6f58a0084730a9479241cf9dc62cda054c5370a72263200ccce31c21003651185b5003202a4152901d086a143c6d78525040a3bfc293800d058a122c243820d04fa3f5c50386f319c63c4c22f80b519ce27ba006cdaf003202a421a82a5203a3bfc10182050916143c29382a5140e1bcc350843b148a0b7c00680511cad006600c80a9090e122c11c901d039e0a7c49242399b5e006428785270d0e140461a8da10f99006602f80a91876122c00c8487086a36bc11c854108f611fc21d83631b521aca11ccdaf0a1e02a461d85250a4e1a1424580190bde08e4772810304fa10d466f819908fa395c21d8f991f0a36a41ff42399b5e143c293868d0c322174420885b1abe21ba10dc2630511073e21a83630de9006661d8435053e05c41bd8d7f19821d0400c824f145904c665688ae815302a424583011b5e08e409888790fb6043c20183fb098226ca098c2390152121c0e784b909160c040988daf10f210441508205178a114408788131016142c10d445187f613044d889db130d1046187901707f72ad42778da2861f130c26088fe847302a442c4173821e190c7d640a9815236bc24381cf09720fec0b98205047210444e342399b5e143c29386850bde130445e8fad080620ba0b9c50f1b5e149c1fd86850bde08e40548daf0a1e149c34285ef090e073c25c8131138e36840b98fad09f905ce29b848b06120c3c46588d308220a6c10482b902e5104629c883687f702a46d7850f0a4e1a142808411040a09a44bb83fa882302a46d7850f0a4e1a14317848b06021c3c4bb88f312de258c3fe83b71ed102a66d7850f0a4e1a142f78131015210441508205178a11442298fad0437130429386870a0215f457d821a88a7130429386870a0215f457d899c88a31a1430185ef08a23eb44164451946e2774732882a882302a46d7850f0a4e1a142f784870916073c1b181310472143c29386850bde15f46d0853708223eb43f3842f1aa9104646988cb085e114c73b4239923a130c26087f2815336bc28785270d0a180c098850101520a841028bc5129e08e433643fb9dbe252a11cc4c10ff625244e48964815304c46d7870f047215f46d085370a722604054895284731c3c6d785270d0a088e280866d00be14dc4b641cf839e088c29289a6844708e42458525090e12fc03281cf026236bc1fd82a1040a2f144f98223098226bc20389a087f724544d642398916149424384bf00ca073c6d789410472251a032c4510a42019478941cf839e2872134c4c110c1073e6d78525090e12fc2458d1d1e0e04c42b481cf07f60a841028bc504d22f2c4f9850f0a4e1a142be86030bde13042088fad080e2092208ca3b1e5627721fdcdaf0a1e149424384bf1fae24542be8da100c2101c37788d286db1304261892286a725d40b087fe84af14e444c42239b42205c55a421b8a72206a098c4871fae149413e848b04ae0c2c0988b99061a0db410282c508220d4c10d8d7d04063514016421b983a309c0e9837f04462d4410d8a9b189d0db67eb830d0dde12fa12bc36d091604c410282c5041a121c6d7852504fa3f5c1fd835906c60d9c12b89ee87f7149413e83fb14e61a7420886b30d4210ec7bb815c86db14941b685d980be20f21b6c525107a0db4245848706120d8c354847c8957150c113436d8a4a0db42438525095612fa098c5d906ee04c42438fd70dde12e424583011b5e30d431e84eb106117660988487097236bc45c87f10bb2101c4258d8310f1176642385d9117523c6261884a917304c47eb86ee8f9b4014472463d8a4a149c34285ef0c7a1f346d08a4b117120c66d0899e8f9b2474387840713ce3032387c861098a2102098c48b1b5e1c3c098830d06ee3cec3e6857d0fe3294c20380608f9b3cec2938683197a1a142f784c31222101c345c7f111fa3eb447841318e1e3cec6d781310a4e1a2c3418579197a20c42038061121e15f2387c48b1b5e1c3c18685250d3a15842198c9f13f2149c34585790f9a2462387c52502621c3c34e413189163bd42438daf0a4a0cd41b1836704fa3f5c1298c35193e15f45458a8314ea2a1c536813115251f4e7ae884e8e1f36bc02f8915193e1c3c3e94915898613044b58914922324044888931079224d2487c4c1121d20c648e8da1106104c61078130924b122c7838d98921f24942618929121e0f2447f49ef95ae309c6368c1d024204c21a9c9ef06a5281e3428603110a226465c88aa9063281c49a8a3b106228925e2c569178936be2568486933f22144cf85929b5337043504d998416030478943fb84ea0fec1a94ca58fda231404288548ddf148465286ee923b130c260891c8957) (q (ReplayFast.packedGroup 6 0x30ac1b0c361028f051c618439d87760aae1ce8c3282c70694616846f027605f470485c70b8a189c2d385b10b163f045e08c2b16820ebc0c58be901de26046b481631fde33ac20c845d0382309c2b982ab0d21161e0918c2d08de04ec033849f82b61e8a227c17d07250ef65858290858f035c23682c70b86133a1c9c05906fe0e0416d8b4086ab08a412282591841092e12e8cc91dc9072634e805919d607242d48c93075a2f9423141c9839230ba0e8cc93158d07262928bf7039230a409d846b133a37e461541c980b201440e88c2b049630bc1f181c884971a7467585a903a230ac1258c2d067a22c41f38bb7037e0eb4231424b99d6392c0df8b1a839322c41a181c883a307448148d491dc6147c34e41d180a20bd4189899103a2397417a8ee3090e127c19741d180a20bd4189802d13220d5461981d10496016475f424b982e0dfc6108a9b16820e4c125435580b2120c6189023158e0d54297411980a203cc08c87cf0239046602881192046056a182c3e51c2e30ba0a7c3e7060a053c5db430587c60f9c6178db9176d0bfe2378bf685a30d7c563429580b20a3e1d283cc839301e456341c3829e33720a4c69717d104ee09d8bf6828f1354619413b827201640a38ac702922edc09d8d47171906061c08304829306040a48b8c8303051c563805900e9051e0338147171a37cc2cf4135870236745e041018086047a043c45517d101ce237814d1bae2aba02cc13517ee01cc563802f00b207240438c2d08de2abc0a685810b0a162c2e486c517d20404614818106fe3faa0c0c0c501621b0c0c08088820301cc563802f03922abc2c0858b010e30b402c80b107022f04361818080e7021c61680e100e5029e7f58be880b3021c6168c2f00b211b45fb4059985e016461580a7168230cc1478c2101c201740e1828f18422fdc0d480e1158e021c616839b0392031405a84c9099a040461482950c6e19741dd844f06fe10647894295839202c43138583137225fc5db81391391070e5fb807f010e30b40e480b1002215fc0e1428f810e092e26c8c2c80b3016409acb41014f037409a8c2080b330bc02c80a7158e038412540a7814e07240628bf7051e2e340a381851c3625fa147c0a7010e30b41cd81c9018a0a3c2bf85890cb618ec1dd837f19c6106422784cd18650a3e03381c9016225fc09c8d130b3d092e610822f186501660438c2d00b22d0406e807380e6308209ac087185a01ce26c8c3280b3021c6168c2f07360724062807f00e62edc02c81b30cd2166c31a860d07760dfc671841907ca1132039cbf700fe021c6168c2f0736092c0088057158e37e40398134849707240438c2d018a15fc31a83bb070230a46fc835b158e00bc54f41c9810e30b405a8335068e0cf46148e03185506060c08b8c810f021c619418182fa06045f480f30d7d070e5638bf712fe04e44ed4087938e30a40728c21045e038c563805701be2d04017807f17ee03141a68aaf0afe021c61783a3035219a2043c0c501ca038c06f8b4117ee271c6148ac7005e0d3455781c30b0a17242c0858b0b06053402b8c21016a02cc1258be90302068c044808703922f741bf820d05a20e8417f8ebb184e30ac14982fb13123404242424b8afe0394610822f01c62b1c02b80df168201fc5fb80c5049608b43348c27034a2edc21482950f81092e05880b3074230ac7858429077a34420e1c5870bd616042c58583184208bc5638057182e0a3c6f6820f171a05f40c0824b17d2070c0798bdd17560e8c61749c79fce30ac1d080e5184208bc0718ac700ae037c5a0802f00fe2fdc06280b113be2f742c18d4f161204e44e3859e93bf2fdc0d181a517d227767528bb693b7167c4e4c147138f344c5c649bd8abe147479f8e2d0aad26ce0ef8486935f157c78749ad99c239741ee49a78a320abc2638f2c93270aac4d341078fc6218c083879c87b71be41ed499197320a9474d899301e626b42458203132126b61ba84fc93573e8c2f68d2b1cbd1bce282853909822bf429e8d730de5269e74d810312a513d628184f48de717dc37949a18a6a3cca4cfcd0310e9246648c8814933b0f8c19c87cb0c52193420a498588521aa24c0c5c50b6203bc0b2841908b525de6e482e692eb39a4735496f8546158c667496d8a3e3d224b5c53d1e3e15f24a9cd351a7d09ce28a82731efa19e24a5c4b70a3e12946a580c11a12346a4a4c1df1b5d251e7bc8e2a92833fa422f8476907718642fb860b135513f60f381e5005911e627e883a84e32c5c1388b4083df08ac23c41e183a6078411581ee926b074c0f0900e92530d9c7ce4135826a04cc0588e2e87ff0ffc77849259b3e1c0a08bc34f1c82045a2a5c6ad0a95248e2b48cc285fb0bf46844919821e26f202ac50500a904061c08ce502011ebe7d688ae873f407c45742c78b4a188c1f4839f0f5e0b1a0eccf5703b124565b98915027e0524555491596e62a54550491187e60fe4466490f97a22efa05ccb01017123fe4268247114123f60608dcc9173296c7ed42d9869e198429482d8906f08ec5b0433f9532209419f8abc9063015c02e8ada905f0e8c1d08c7a905b137c642482b8a7e3b5a3cbcc2b073e30ba3c9c793048e1e5a412cb3d17ce2cf45968b80893b144424e48178abe334a1c3c6310af20e1c10784e69027130c42a4427884e) (ReplayFast.packedGroup 6 0x10bc22f838d08f9029607e8bb68117022c6168119185632fc5638343011630b465f8ac700061eec5a081191856014409d897f0afe169408f80f101e62edc5f483e70d2d022e08c8c2b000604ec02c8399067a029431b86350b06022c5a0897f158e01d45db8bf707ce069409a40a5823230ac17b833d07320ec403984670276052456380d3014a0eec5a0837f12fe3e842c2836f0b921934241800d082a0f8c6178985014d052608c8c2b067a0e641d8807308ce04ec02c8075176e35545fb83e7001e069406b8229026a170c56a824502c5046608c8fe71859046617a83ab186613547038c3081df04ec1a8897f0b1218ec2c285c9018e000c039846707760e6c6178bab014f03bc5f440a580060164045c38f05b501266168c31074e340201dc00300e6119c09d83930692371c65a400380e6000c5a0808b027600ec6148049185a2fdc0c58be90346119c0be80d70396171c2c18349158e189c0528ce31856053c14840a5827600ec6148049185a000c5a08bf703162fa40d1807308ce05f406b81cb0b8e160c1a48ac70b8a16c402c84191fde0462045c13b007630a40248c2d00062d045fb818b17d2068c039846702fa035c0e585cb0c760dfc1a3839c809300ec614800316822fdc0c58be9034601cc0be8467027601245638035019e072c2e38583069a01aa024c0031682016402483a706be0e2c1e5404980062d04615838b007630a40018b4117ee062c5f481a3032601240be80731d8a119c09d8c2101aa072c2e386270f96336c617403b80062d045fb818b17d2068c0be807300763f9c0458cbf158d022e61584670276033c0e585c70b06022c60b83431fe5022e1108dce8077000c5a08bf703162fa40d1817d00e6119c09d8c2d01ae072c2e385830076022c5638d8f1b79022e616803b18560e645fb807308ce04ec0be80d700b20cf4052403b80b200ec81f8ac68077000c5a08bf703162fa40d1807308ce04ec0be8c2d01ae072c2e385831b7a0d44616400380e605f4233803b1852000c5638bf7011630b405383351bf2363a053c0c7027625fc0538585185e1724360408b81162fa45fb8003158e00ec6148073018e05f4233813b00b23f9c615834312fe16142e481cb17b6069c6178c27075219da045cbf700062b1c01780c7010601cc21a817d08ce04ec02c815f0d8a066c2e385c50a82160c2c5897f01120cd41bf8f6b0d5e11ea001cbf7000630b4039803b18520acc02c817d08ce04ec23e808b18560cf41cc80a5814a046603a8bb6814b069426783e7026a170a045c35b1c31000e039803b18520acc02c817d08ce04ec1b281c3176e2fdc26785c70b4e000c61582f502320c140a44003807630a40e18bb702fa04ec039846705660d945fb84cf0b8a162c2e385a7034a0f9c094800301120dfc17b8fa080770acc02c803b176e022c05281ab97d201cc233813b069a25fc2c285c901df1b145fb40a580ea2b1a045c9dd0077022c1f383e5185630bc01d817d00e6119c09d80a506fe03ba052c073007605f4233813b014a03be04480ef0b1d029609181f1007605f409d8a85150e0e04616905708ea338c6fc8ac717ee017c0ad83b3066a1a7c7d480151d71022e01d817d02760724314858f01162f040448c2b185a0dfc6718419051e2fa40d580a4851f0e9c0be80591e1630bc5fb834505a20f2a0e4c17d00e6119c09d80ef8b92133c5fb408b85de0ce418f83a1186501ce09d81c9066a01cc0778c29011605f4147837f07162d0401d8295158e0da41af8c3118560bbc16380890b1a189c7548c32858f01cc147838b16820ace0648bf6852b25fc0638e32851f0a54039408b80e60164045838b05b5022e0458ac700b22fdc0e4807306be30ac03a8bb707ce0da43f2883d11ae33d40e388a0811707245a08073074a022c0e48335027601cc1d28059079a0dfc6d5820d1bcd022e19a8b41027625fc2c0858b00b2305c1e6837f1b56022c1068c211b921c0a0dcc0f1205506b611480c280df2b1c09d806e81df01cc02c8389051d01ce61682ff01de30a461681c9066a04ec02c8bf701ae01cc1ad836700ea30ac6188bb707ce0e6400781a5045204d42e18ad509be0b3c0b1ca05184104d631185a5063e004c0944073827601cc24f40a781ae04ec017897f0b0216142c585c901121b141bf80a680e703c40398671185d01ce616805900e605f409a8bb700ea2b1c5fb81a913b104d6039817d185a072419a813b03660f940b18ac7026a16940948bf700060cda0b1c07302fa30b40778c2903920cd409d835b18560b1c5fb407380e62fda09ac3350276034c2bf807080e730b40398bb707ca04ae23488d680e706a461680d7073611a40778c2903920cd409d805900ea2b1c02b812b07760dfc72d8b4100fe00bc4bf80730afe0b3c1aa80108257035c09d8dd90c6d03be61681c9066a04ec02c8163185e11a41cd8bf701de2edc03a8ac706920d142c4817d0c760e4c65a40ef8352035c1cd846902760f9422781ad089a10640958be901de208c33185ad02fa18ec1c983ba825704ec0798135072605dc1dd81b90c6e35d461385a7056604aa09ac17d031604d45a0444f81ae04ec32f860d0c72172c1dd844f099d058e5fb8163176e06fc7124163985a11bc06b81630726072419a85730c6e0e722b9cc2d0b0e2b1c0e486271f82))))) (q (q (q (ReplayFast.packedGroup 6 0x4c5a08009185e0eb42148f151852000c5c683df007e002c5db8bf708de35e2005c009185e03e43384009806e30b40098b4100062e3409d8469006201245fb81a900d2035c0e585c70b4e1f445db81b701f20024614838f0105002606b8469027606a40e585c70c9616842e18003171a01641a384890012002c04481ad002101260098b41006e30b401884690736000c5c6817d0ef60dfc1c78c29007e0f7c1a38049077618dc30f8306809300dc61680d717ed00c656380d3006100de0098b4100b20e2c01b8c2f009205f43bd8087958e00c40678bf680930124215805900262d0401b8c2f0716021c0b5877b0f762fdc56383451851021e0248425000601640098b41006e30bc1c583a5171a021c3bd809b154e1eec7598ac70062006c614800d01a205d41ef883518420a747288ecc810f012402c8013168200dc617838b148a2fdc0348083158e033c018408380823e64039c203005901a62358003171a04ec17682f705f630a461583df06720f8c051404980b2004c5a08037185e0e2c1d28003171a04ec78a8ce306fa30a461582ed17ee0f7c19c841c806f0e2c21481bb130a00a400f817b040a0272009c003171a0164041803717ee03240c28049002630bc0348be9085206ec22f8a1318520f7c0398bb70222119c0f9407388523eec05387c1053e395c5d9406997ee01246178003171a061400980ed034601d40df80570b4212240458c290b8a117c2d886fc80af171c05240498092000c5c6813b019206a40c2846b0026072c65f85c71852189c3e5807280932b1c063803180062e34563803100ae04ec02c8069185a0d44234839b00d615fc2c285890c46169430d864d0c761f441dd8bb706fe02240248c2907be1f2c2098c2b19c63f4c20c848d010e30cc06182291f96112401a877d0cd1022632d8623073611a409d83ab185630cc1f184d517d6125c2638707082a1324293844b05e22c54694404980d230b42348ac706a20e6c09d8003171a00c403585890c760eec1bf857f0b4a1f445db85850c9a015c02c8f130832021c0618229162a2fa407c80491e0e37e44af8c2b001a0f8c20a4049958e30b41a88003171a04ec018806b0afe196c311846907360124615836f07c612b43838325089a112c17981b50939021e0018b8d036e021c5fb4069958e01641d28069079a000c5c6803102760dfc1c58389168230a41a68295030a2fda034c003171a2b1c09d806907820e24614834d07be05743df406980062e345638031027601a42bf86230b4a1f445db808918521f2c6158ce308323a945f487c517ed02265638003171a00c409d805903ee1a3c618835718560f8c6b88c32802704ec6168013015a0224563869f041a03340298db2819b083402c8ebf01dd02260098059207e30b400982f701120dfc023831306ce051a044cc2d185603340018b8d006e02242c8863b19fa2fda056c33d015a30aa009cc2d18520d1c6168c290276000c5c68bc10b1a168406683df1c02004c0c040ef958e305c09d86b51841029e6e98f430f81022e0018b8d02fe03b409d808b1c022b1c65f8c28814b01641d280a50e063082052c003171a03b40d185b302ca106409d80d50396119c1d2846b08ba30ba045c003171a068c2508c2d019e2f6c1948c2f18523efc22f8c2b08320d0c22a40758346000c5c680ed176e01d456380cf0f720ca42d98c2902ca106422f4075800605645db8b8d01da04ec66e8c291c0216742d28ef700e7415c615406f8f9618947004035806a37e4616804986b2051a01ac003171a30a46168059006a2edc0758bf708fa06941d7832b030a05fc5a08be903762ee423f8561007500d6001847d075e06fc01a843508fe15042b08199007710a4232403588fa2fdc6148003171a0f7c3f18003171a05fc7dd8be88007000c0458c29006a2edc078803b185a0e4c3ba8ac701de03f201dc03b006a2edc078808b1852000c3ba8ac7069a046201dc07518560e9c01d8d09000633c201dc059000601cc1e082db168216142e48035176e119c09d8bf70d8a3a945f4403580ea30ac0458c29000601cc233813b00b2029401480f317d201240538ac7006a00ec616806f0afe16142d285c90d2e0c141e082db17ee1b145a0403b814e2b1c0458c29055600ea053c0a500ea30ac0538c2d06c201d4615807308fa0ebc71140a7814a00a403a8cd71855012607b80f5005201d4615808b18520cd41a3834b009102960458c2900b2029419a834d03a102960918003014e2fa40528101158d02965fb808b1852000c03984670276019c052815b0b0a1724362833316810466001813b12fe03f68158b40814f029c09180751856000c039805908fa03f40ad811a81fb010c7e840a780062eaa052c035155d01d60018075168202940dc8bb6814b029c0018073011630a419c813b07ce22c41e08c2d077a2fa40798bab08f901d6053808b18520ce40398075185a0f0407e80a4814f016400182db16820c540398467027603f45db83e7014e1e5c5fb811920122fa208cc93f0d8903f60458c290672000c09d8775158e25fc2bf86230f9630bc7dd81aa814f000c0458c29067201cc233813b07ce389c3148d050c9a1a5c20a8be9001a03cc54b4075811630a419c800300e6119c02c83990726033401d83bb158e18dc03a86271f822eda045c0730116) (q (ReplayFast.packedGroup 6 0x33ac21781f51056093c11d81a7059904262b3853308f611f42a18cab01e635ec245410787e61e5202bc10900ae2322079ce4f05d5015e0848ceb11a6159c07982e501e60424081805702fa041c09182b70ace05640ae82eb1d4a038410e89ce824733ac2b38e9902b103ce07981090206015c0be886304ba041c2a1829b111a0ac40ac80d702463ecc466405780ae04243f140578212040c0f88057119a0fe43ce4109834606b40f88567020614cc3ec8109029205740ac80d71d4a10cc415877b1c9e0f7c59441ad8346040c085856719d605240ac80d70a8610bc0fa882b049e06f411d87cd034f081412a41a383462194085810f03461f9408181a68347068c0d5c3ed10d1068e081810f0216068c0d3c0570291068e1f687e881e703cc42c8879021e159c4078533097a0fbc43a411383462332079c10303e2015c07989b5119a0fe43d840f383e2040c02b885902161ecc1f687b480af0a8c2b380f31aba0bac0ac805704760384752801b022609544cc8ec4834712f41fa89a280af159c02b82e4830b140433686850a4e04ec7a94147828e21fa0c0c849048e22720bfcc630e3d05ee28781799a461a1c76489490a4d05d6282853d0c16384a0b5c2b114610596083810902161f620b1c1450291044629a866d0d4a18442b885fd055e268416a82490221058621a8cd082931e7c0a487a707e21e720a4c1490f523d940b1414982c21e6c0a480cb02c701043cf83ef0f3905860a485350aca1e7c260879d0a060fbc020866d1ee61a943d28d2f0876111413f87a0829f0fbc02041498f461e741f6879e828f21cc0e387da80b3145c02c413d898a3da2092c4c30425035e2b280c99a2a3f6c23d89f506d233b458d801b0ce1010629780c91112217c2828041028601842b2843501ae22ec28e8cd1108e049474688750dd2226a092c0410286159421a8cd1108e130c42f80c91112141403087991db2217c08588ae81af01040a18fa710ea10ec7bd82a3054a226c06b8f2e81e709e407940c98286010414f8f7b0a5d010606488bb0082226c3ef806110ea267c42f825d115e3eb480f85ed0bde32f430885d31c6901060a1812504f233d442f887504ba159c02087df00c204d442384c3073d04d6150848b1afa32aa092c14310ea217c12e85670fbe01843cc8ee71a462afc45a8125108e0a84457901f0982330c456412590be141409a40c9915e032420588b48193217c3ef88750f5e14143ef805f11660184691856d108e0814457808b111101063ef814300c2077c42f8505028e04f428e887500823b2445b85ed1a46052445a805f1166049413d8fc709062bec2b688ad108e1774219822501920e52092c14300be22cc32285f90a32097403082790f3222c41eb81251a6213dc13b82a9092a30f421d83ea829321d476485ef0c2217d433385f704ba050c28280610a7a052444d8279157d05260e385f105ae0aa461e843b09ba11c209ec8bb10be077c09e414790be077c0a1813d19d622ea09ec8751d9217b465e8d230a0a050c030856d108e010410288b71b02222209dc50112d504d6030856c823b143c56482af03be0472020c4b7090e12dc4a58c97008104766d78576823314142b884f51a460c04665826e8223097471a8b9f1626347c1d181a914dd04060b08d2d1cf903f628c84c7055e138a07cc4af01ef149c34285e1196501be2908a6100dd03ce2b382e481df1414261869881db091c45540d7827a226a069c6b316e1033e29b866c819b10cc73640c9819e116428e8aeb1af6017c0668fdd0192055c0ec8680819f159476840cd88b2147406481cf02ad032628e9066818f201c13740ad821e13d2053c55913fa13fa052cf8f090d028e0878b90813b24644a24099843e36ca045c161135502266ca8b0e810f0a6c6a6406f8ac6345c780852100dd020e2928aef001901d65ce800c80cb0194242406f9f360eb45a58fed1d76283427c4069959e29c202cc31b0902126a02bd06f02b101262198e508083354c7ec8d1b00a636fa01fc4af202900de1ac8d48806b091c42e403188660032009c3fb04d900465888c148017010c0aa811c801334147b8400380262d040188041006e000c614838f06b63a12001c01102fa00dc17d83ab00122fa40058c2f035e000c5c680ed00262d0409d8e010b3a16bc0b2841906fa0e2c616832b17ed004601b8013168200c4020800b185e00245f48003171a04ec02c809b07160e3c6168c29068e11a41ef803f082e149401a801108f100fe0018b8d01da04ec3248d570022380201bc013168200c4020800b185e000c5c6805918560f8c01b809b06fe0e2c1c78c2d18520a4430e8fb8806f002c6178c2b07c600c40018b8d00122fa4076813b02fa01bc6148cbf185a02b423488b106ce30c46ca84a708fa297a018c00b010e30ba005c00b00262d040018b8d071e30a41ef803f071630b41a3837f00122fa4076813b006238042d18621060d00c60018b8d002305fc5fb400b80062e340058c29075a00245f480131682004400f804106fa2b1c20c834d08aa2fda008c00b1852004c5a08059013605f45fb8003171a00245f480ed027638042d081a3065630b402b81bf00e9002e00480131682000c02c8ed3071a08cc72d400980262d0402c8009185e10a40dd800b02fa2eac0bc801b040a0262005c037185a) (ReplayFast.packedGroup 6 0xe945a586b101a6147c25284bb170e3fb2069ce6701a60ddc3e0819f1fa606ea069c7090d62399c5a5807f1766082c6578027026e3f4c26380d30ece1c9c3c387490a52091c138890e827f004406080070126094c003804f00c6399c03f813f08da136459a413f80fe2d340e58b5c802303040038093009e063c0c887d50a8a018c372846b027e11a45ff81690a56135c008416983163e140ac8f9906ee1f0209fc18b08d22e245ff8169027e3e343db41698d6e091c35d411581660ddc72940c180fe001c0278063018229ec53c8115076205a4220872109ca1d820b4c76709ca1c9a08ac07f16d611b459f40c1800e013c03187d508d6304a049c007010201fc0498b2f17ea1f545f986e509b22fb2049c093010201fc3ea8b2108d60302049c081012603042358be68183013c00380628127001c027806308da0edc06080930ece1d6c21f810786ee1d8a060c71b0e4e0ddc21f8722812701fc0d54063810201fc3b2878d11261c940d78e7c809f3cfc0038f550a3a2d840e0842707a1001e0cd8205000e024c03f804f018202fc7aa83ab0592018c3e08ead0d6213fc28f81bb0e1207fc0e1818c809f066c1028007012601fc79f804f0a3e0b143848fd303fe018c0c687c10229013e0cd8205000e3cfc0278e7100c63ab435884fe80c7066c79f8205000e024c040807f165e2ccc0cf8b26809f066c1028f3f01260a94040807f020e10dc50b804f165e2ccc0ce8b270a92040c0b7404f854a0dd4101809302d22a94016804f00c504560e181ba820f066c79f8205000e024c03f8ce306fa00a40db87c11f1606ec08a81070387045403f819f16ce0fa458f41bb80fe2d7c5ad8b1907d21e143c3843f0f0106de0cd8f3f040a001c049808100fe2cbc599819f058a2c9a0cfc549022a1e3421e878a8337001c0cd81c116c2116a0cdc0071ecd05be3ab81650e7101ce2af8f24800f10c404982a5033601cc0b7837b040600b4003804f00a2122a08ac7610f0e0ab43a94073812610c403982a5036e04540cf407382de0dec03941b782de10c404982a5033e366c113820104b104860908e6283272bcc39c40978e962bcc39640938442024c04b848b090e0bdc25e831280773f7401d418d968a2dbc24c8b62807704d40e481c3086a15947bd829f1aee0efc23d8193031a06ec75181b706d22bac01d4193886a159423d829f1ee607440c98f991d0e006c33881b782ae24540db879483a31c24040807f16962c8c599849909222cac1ae8b308397152439382470ecd07262b2878303871b9c7bd829f1f4e10ec0e181c90ea21d341f78752839307243b0875907de1d720e4c07f0369070e04087190e3a1c8438b871515e6146c3048f7f0cae1c9c72f805f0e4506f638a85151efd06e609284c3198906de03f86bb0d6e1ae40dacaf3035f181c0d6c5d5024906ae0928ee904a1069e7908e5e8347397c3288e6a82cb39cc579415d8102397c65b8776826b009438640d38e1201fc06981351686123c5a440d38e1201fc069413580fe12442498b66824318cc76e411b8e3626bc38b4095886e0e5404a87f08227126449a41099a66097c44b4107963a0f9c5b140879c2e0ebc71084bb19f1009601282790292021c488802504f2052408381650236286c04383fd07e601044df887910c63dcc772851b04ba233c2f68d23197a17e413b8d31055204244698f73119e34bc21d87c31cf622f2084c879029226fc02f8c3d11960f5c322851b08763f841f58a7d092a13da083c02504f2052404382a31ef62442043c02504f205244648113010e23240658108810f009443282790292232443d88bf0982021c46e8f65020d044e20288d68213009413c8149020f102402040f3898218b205bc535203d021e29a8f5880af19cc6a4834e804b159c29984bd00ae00944324057808200941f78862804b04d42b38533097a042408984450ace14cc05b80251a92021c49480f30212041c02b84ad1dca17cc2f68579197a32846c082a902ba0ec4090804082bb131c27084e70986130412182e305360a8448483771219044e2b380b7004a35240438533125203cc0838109098e12b445881210762044c2f985ed0af232f427084e719423604261824305520b8c14d82a1121504d608381091a5e1a942f7811381e6015c77240f38ace14cc25e8057020e009404380b71a9203cc43a81f1023632c443d40f38ace021c299811301e621d2089c8b10f66103c4e14087804a159c2998ceb010e04d2079c3ef0225021e72780f319ce021c17041358906159c29984bd1aba2ab409a87408213159c29984bd021233ac0ae810919d6068c53183ef1199068e1fa8401119105764588a3307da2892084c02519d61f1c2b385330212035c4fa854301e500960128567097a14ca091c32f066200ac0fc4025804a048c674848a8247159c67580250916165c170808705d500960208df90049041e05b810711ce048c2b38533016e12f445883ed1441048e05b8d86820f02dc2b38533020e1304261812302ba28f425e83ef1431057605b8def126e05741f987aa824728e46f78930820f07c408380570ace14cc05b8ceb097a068c29a8123034614d40d389c51a7620e20d3c4a907de26a20d1ca6514ae0fbc51a415d8866035a091ca591375041e08380b712e1041e05b89790356159c08381090192))) (q (ReplayFast.packedGroup 6 0x13e4c88205009d018e37d80630e36020432980d280c701fc03180108093001c1bf8073001a17bc2f081df0092025a039c37f0182077c30185ef00e63b24579809280e7180c008872919720814395404980fe409a008c0070022012429386e7095a020424381df1a3212b405284870dda08146d94049800e143c01dc50d0e85004634286530c5e180c01d808100e6033c2b18205009e012411c8af30021013e3018081009e1ca410d872a809f180c57985b9010201fc02740cf80e61a1430181070d0a180c579862f0b72020403f80ef019e39ac1028750820f02043948739040a1a2439540ef840a0122067c2050da1025e04b871480e7020400386850ca601cc38a80cf001a1c74069ce5f06ee1c8a067c6850bde077c04bcec90e2501ce26186850bc201fc10a81df00e6025c1bb85e1098601fc10a81df018300340034097800e01d43bc84070ed501ce00386850a02033a027c6d11cd61d42024c99118761d3c731889280771cb439e8007010201fc01d8719098605ec2f18655042a077c006875d1cbe041a01dc73d000e05ec3028205012d001e00381350de1001e00386e300fe00ec0d685bc80770484040807f0df639ac37340118e6e397c3994007807600440038135010201fc02487370e5a1b34434873307aa071c0c34049809200ec0088135009e1de4466875d02ba1944730404f810201fc735804f0b761d146918fac809f020403f81a2809300ec00386db022a1b5201dc081007616ec2db8d231a56012400880070db21cdc3bc810f1dca1d1201dc011000e020403f804f00761b6439b8e6b0ef1013e0038135010201fc36980c10e5900ee00386cb010200ec024ce5f08420f5c3bb403b8df619643058d2b0a6e00ec040807f0a0639ac3948cb90e560a742ee8afd0e6100ee0088007010201fc01d878b0dba1dfc72f86590b8204fa01dc03b0092013c00888cd0f12020403f8e5f0cb2170473588688093013c0088135010201fc024876300e6397c32c85c11cd61cb2039c1350eb90126027801115a203bc069877701de034c04085031cbe0f5432c8d2b020217040398afd009103be38685650022020403f877901de10cc3b884c117e21cda077c0111cda1d5439b810f02c9034e0408bb50cae1aac22283d702022e7c049c2050e750126386808100fe01240498e6b0e61024e38680490edd01ce14e8752809f013c32b8072809f0044003804f0db101ce304820500e5013e0408bb50dad00ee0088007026a00ec36986dd0db2024c367403b826a0044040807f00761e2c3b381c7030e0f5c3c3403b8022020401d8e610b6e34ac20f87370ef2043c78b87448077004409a808100fe1cb43b1841f0cb217040604011802200ec39c803b00be03bc434403b826a020403f812102d200ec3ae8e6b021e27fa01dc12101a61c3401d855f02d2013c73081c70b7616fc69186171f5a0b541548c3d0ea2108c73640d38076017c0b48121010201fc0b785f50b7e034a0b7c05f1f5a233201dc1690242004409a876702de00ec3c6416f9cc216ec6918fad0efd05a6008816900761e343bf83ed0f0d00ee02780110eae0a7401d870c82d3017c3a3873f07da1d0a090c0070d95013e0088007009e1b7402f86db0daa001c08ac3ed0dad013e027808100fe045402f88690242233208ac011010201fc3bf81150c1216fc09fce6b0e7104560088192809f013c73085b71ae62bcc077c73307da1cd2027c007026a020403f80ef0da500461bb8115026a013c29a875b1cc613043188010824325d457941158102013c08a8e610b6e35cc73e85bd0c6201fc7378377023708143a74115840a001c02786d100e61b5c305854a809f1c340038135010201fc02786d30eca15942178e6d0e9603be3968af30c1216fc060ce6b0eb9013e1028007009e1b443958535010201fc1bb874f09822fc43a8404f8182013a069ce6b1199030600386cb0a0a020473e86090b7e35cc29a807f1cd60ddc57e876e809f020473e860b0d5a2a3c38486070c621c343828f730e5e013c1bb873080e7001c09a80810da239f4369404f80fe0e1201dc42f1ca10046745872c800f1c3409a803b00e61c04008804f135e001c060853701021c4c3988733098a069a060c011009e001c37d8505135e14dc14080811cbe195c34c80c10982046a060c4c50ded013e38280070de201cc3808ad100fe013c04987270e7214140dc404f81021d2438a804f0e51024e1578081083e362c7cf407380220a7c039800706ee1bc404988cd0f1a1c943a3850306da091c4d0409381261c9c389871b0a6a1414090409380fe024c26181250bce18cc73787730e621414569404f81de195c20f40118102004421d804f01821d2c39e86891b4a275a060c007002210ec02780d301821bb2069c081037a1c5a031c5e10249013e003804f00c503061568081050e181c049c5d500fe0492031c07f0ece1c9c3ab81b50e7100460278093000e2d2c00880c100c6034c08a813f02d21c247e98c40827f3ce43848ea1188104560c781910a8a14ac602846f1901034e0038011018201fc5b78b6909b2094c5a740c18022024c1d287d500fe2dbc0038b4b02de08dc5a784d716da03041e38115079d030603f816906ba06343844011800e024c02780c1002204fc0b7823701a505be1938b7b103d05a628f8ca881a7) (q (ReplayFast.packedGroup 6 0x73c03980d300de32643fc852701021a12069c073003213bc04181df0042073c28785270d0a40543ec8081803213bc2b0852504fa020c02f822304d210cc63282051c0a12fc4f58b591736060c5f740738042073c00c85250ac209f4277808300be1fac10289eb0442273a037c01909de020c0ef806f0bee1a3444085250a1601cc293406f9b1209bc1028806804314744b980d300be15840378021038603e400c8081040a0584134894f0bfe35cc1f8894312aa25341a98284810303e400c80d300be00840e1806f0a42141c006870f03be2f54257857d0a6e02044ab40f98a3a0084436408192fa03e447a402180de034c2b080210102028e3c187f281030084069856101020584006843503be017c4a08c4d202a0c3c0884081804200340ef80d300de017c29085070a8e1fcc19a80a90a6e0fc446c803f040a02042fb868d159500fe00681df007e02761878b25101d008628e80d300be14840378561004212fc2428487014a0c040ef8db302c202742fa864116fa043c3f640218386034c28e805f085a01bc2b080210916121c180830906c61aa423b843503390086069805f0a8e0cd405481c3037a034c80e81df0ac2017c0e4855b055200840ef851d014607442f6809c83a335cc70988968147147403784fb040a2ddc6f387ed04fa094c5c180a28393034c80e806f0a3a10ec71e86551a4602720dec56100be087c35e8ce10379070e06981c3061a2e746da82188387034c2ee85210a3a2bbc25f80a5013106763f68173110501be28e806f11a104962598335015214dc33f85d5095e280a049c29f203901be049800d03be0064037889f0a0e070c0b7409380de006444f85210a0e030429386850bc2024c092406180c215b448b416f8a4e1a142f08125819e32cc47940cfa02a0444261890080df034c02f85210a0e01bc00c82050106077c09280cf043e1772067c5270d0a17bc067853702de253a092c083179212bc0ce40cf8a4e15f434285ef098206ec4b140c1895a12bc25a8ab1144101be28e88d08063365c020401980de343c2da803103ca37bc2b182a1019e03041208018818301bc2da85250182039e25f8def1df5030606080e70b6a158c1e2847d077e0af42ad40e780de343c2da80310542115c22c8cdb049a088407340c18b6a01bc687803103ce158c150812508fa115c22c824d0aa60302092cced06ca1212060c5b500de08146f780cf0ac604941bc8a1480df0724060806f0105072e287850b1846101c4d440c18182033c72e81d9135a3bb20e4ca610183158c27d81c9001a07440e5829b05722ddc6d98977003603020e5c1eb003e072a0f5c1c91b6600320e8cc3b0b69072e0e4800d019e158c75d82bb037907262da85210a4a07242428d51097d07262b185b50866033c22f847e838712b40528db2837b1aa42ad41bb9d9236244c341b9817223640dac1b50d8d06de43183ed10c9067644088a7112a077c76485ed1ae632e206ace35173e0e8c157825d0c3217dc2bd82d305aa3b2468f80d5035206720dac9cd0d4106be14f8e50835b12dc28f8fc6834f081410089bc8217042c0d3413b847a3e742454111827613ac2788d6e800f001c08841ab800e15ba0d3c0071ac5068e0038f36833f001c116404d800e01320cec00714dd066e00381ec8327001c2ca4017800e005a0c8cc750906307a076c0ed10ad063e22b83da831b35cc732418793aa023a0b4c45908f9059605488d507de232a0a1c0251d6904fe49687f5020f043c51440a991ca02a4083813f149904d60ef8134827f04fc4338561040a050c0b0807518ca077c4e08135095a12bc03288e0826b149c34285ef1b12206c09a89e082bb1304460410791ca04fc47140a991ca04fc47188e50152213c433813f0286094c0ae8c4d13c609f41868cd9020d05763e984c302ba00340ef816509d604ea0b2c00d03be130c29386850bc208420aec18b1bea405411880f7133502a64728867027e02a4433891b098604fc51780610eda26940bd8570815323943b688e302ca05a40c3896f02ba130c054818b83be01d2054c16f202a17dc0544187801a077c0b790150bee0c3c054c0a90a7905be6c49015131905a64718165053605a42ee800d03be405443e4169949a238a0b2c4af00de23820aec9050fea02bc087892c827f3d940204135821e09bc4e08eda824b098c1be4121866a356a03ecdf918fa01f40718c8302370cf4020407d80fa01e4811804318ee2e6c08d8c87024231f4177813907be0ce420e8c06824301e400f8cfa823701e400f811b1c2e31f208dd02318ee045619c8040820f041c4168c5a820f13545d840ef847e2c32060c0c102ed034e28e883c819f017c2da40c18a3a176204ecec9013a09ba04bc7ff10d9024e0ef808281033624447407f990e124c63d4073910612bc440406386023e52027c48b060219ba024c5030a7900ee4b48805010a23e2008c317063a22c2003c007007608143714007800e0044375807f024a178c0bd86e68077013c37680490d0a17ec00380110076143c7d2852703d612b43889001095e1c2201dc0490d0a001c031803b0a4d018e394808112923462027c0490d0a001c0278d8d010200440038509181e012430884d71b4d013e0248685000e004439d8d8d0d4a38d430884d71ee9012602480630c06013c3988af30235) (ReplayFast.packedGroup 6 0x3cfc21984730626011c07240f5839e151413082a705163c2427f40e59e7e116406e804b003615944e88ef501e9012e025848a811b055477e404b95d6006c28e8e5d19c2120c02580dd01363fd46458fda8097012c00d8aeb1eca010401282530906159455d8ce11cba017c6bd8e4102fe02342ee8f7b1fc605dc6f3833b17ad02365758d7b003600941298f650082120c6708565157639040bf8e5d00be14742a18b3b08b204dc0468cf70ed102360ab89150f25012e00d805f0a3a012c4d68f448037023479f84730036159410f8544811b023406ec56515763d946c2408d811a026c00d848315d5026e330836b0081023600d8f650b2e081405980251379006e00d808d01ba039407080b501622bac7b684bd0aca274407a8d851c06026a07ac0411fb615944e886611a3a29cc7fb8137067e055c48a878e811b006c41b802504b1006e00d84ab0a3a023459d80df80be11640c7408d804a02cc00d84ab0aca39b44de401b8036037c0b4808d026a115c23e408d8036037c21984350ef606b404680f516c233ac012813f000903d66758aeb0ef6147481580f5027904fe6758aeb0a3a27f409ec4bd0082391416c41358df22d8206fc4731e7d026e7b9804100be338c330401b8aca058428e8b3b08b2115c06f80b30aca0afc09a80410aca032c174845919d600943bd809b003604dc00240df8186037c7ed41358aca04d43dd847e826b147419a8b3b08ae0bf402f8b751f6e1982092c05f00d1043656f814d1809041e102885a802f1b8400b40a98382353410080c280d302a401280691145041625e848480d3219c43e8165055e14d428280a900d2001c75c80830982077c7ec810513222302082c2cf12721f4c4d340ff8962010206ac25d055e17c2054c0a911c621f4451850f10ce05ec35380ff023a0f2471a80d509ae3b5207fc03f11c902a643380a90986238c00c88e50a0212e40bd887c8153213c034820511c6264400681df1182219c604889080eb0ed4020406990fa02a40b28867000e01a408280ff0aca01d455d87d3098624144898939134e059207fc0ff098624ea082c0ff00d204142b288e2820b01a408280cd02b9041603a88a3020a03fc47141059576219c47088910fce01bc0b240ff80ea228c433803f11ca14d407f8105102226dc4828407098601040c58b24820b219c01f88e5000e09742618acf027d03fe433803f11ca270407f82af055a08144c640ff81fe149c6d780f703be3b2443e40ff8a6a140434286830d1a19b465e86190ba6341a054c075114501a646f807501fe219c03488df0fce041405483f511a904160e38105020e04944f8410784be0ab45bf85f103be36bc5388106820b071c448825f055a01bc5bf85f1021e077c7ec8a4e80d3237c03a806901ff227c1f68a0880d31f9c43e810511ca02a4034810d10ce071c07f85ef1f5a12c41dc8075040a1f4c27484c3125d043643381c701fe17bc7d69003149d04163f3887d00ea219c451825d0a2a071c15781c51e2e191c79a85df160616642f8810d020a184c307844300b6074c2fe8cbd14ba38d40d584cd20b903fe308866505aa0aa415788e5015230f41dc8ef280d31f9c03a8069142203fc5074069826a21f4471876d11be0abc29a81c700d2282a09ac8e5007e238a092c3f713d101d6012807511c5041e0878a5080eb219c00c88e50a1214d4012876d00ea230443e81791cf101d6083801911ca37bc03a84b5189a0c3402040758a12081409a80751439041e08384c30032239429a80250eda12e433f8d230c6205b4020816f189a36bc180830d03be04946638ec909be200409e896482df00644728535020e130c012876d188505b625a84070b2626da083c01911ca293429a88f5120a1fd4496825d203e041c0b684b51aa201020b6c4c309822482092c811120a06244d840f984da03de2f685ef197a184416e854c81a72c1c26b89fa819f073c00040c1868e0102051c3df1c39027621a81ae81270abc12e864304d9020e33e84d3159102067b08eb880df2a3c41d86ac800f14142b5800680cb10dc14f8c4a80c305b410482971d8e00b201fc5b5007e01842b0816080c3017c2a380610152101c00c805f00c201bc4e085270ac20192037c05f0a8e12d4054406180de018429b808111e200fc21a805f004215f42568c4d1676306c6d680c10d51020603780610a6e0fc42b080810afa130426180a3123d020625684af18362362037c06100321404286850f1e9e327c481898b07b2130c123863c80c3024c01fc03f0ac2330c00c806f054e020c030808081070a341ec408180be151c4e080a9096a149c203805f00de158400c80658042227c6b2892c80c30204037850100ca020c4ae80611346308c0bc40838a6e0f540418c4d095e20a4690830102e62582041c1cb0a4e15f434284c30bde1a2a040c01900de158401f8cc3054e017c0108075061a086452a8d6c80cb019404140738722005a032c4b5066a072c00c806f03be101c0b7889e807f00340ef801900de017c01f870f00ca061429b84eb12ae03dc47a4065801a077c02f85010a8e12b425a84af00ca02a447b8967100614dc0c4403f801a077c037805f0a8e01cc1f88407015214dc04e9015007e12b403288d880e7006400681df00de017c2808547123a033c2568065024901be00c84ef0042)))) (q (q (ReplayFast.packedGroup 6 0x19421b80698982041a032c0c7038201a406e809112e60194030807702be14dc0888e1d0146040c0ca8d3c812310d40e0853712e617fc695806500d238f41db88cc80d310dc083406580ca10d40e0843700d205cc21e817680d3130429f843b004215641548435038214dc0308069087a224c0ba886880d3070429b806102f205d40bd4065886a04d40e0406180c230ec41e40619152019426180d5040a06240638503134201840ae4065840a03b2030c29f00c205c40e082090a8a01a419180ae80c3008410280e7031e3c3c03085510412096c0614061853e024414c8209012a122c032806081230994048809586160c443d6409184ca099c04a8297053e40742458373086e024419083cf04121c2c6d9848a81cf060c29b89730d32195c210815f004610ec061c021053e0824103855d0aaa0b04149853f1d8e030c37f832301cd030e1b980910185039e67f8ee3033102be377802d0aa202ba054c3d307c1006615080e702fe02a466d8205003102a62b480a91a1a08140bf80e709160e3400c417f837a3bfa054c17f01ce15a423e8205054202a475e82e682ff049406e81df027a07d413781830bda34ac0bf40e781ce0efc1d6847c803337bc0fa80190dfd07d62b480210aa907ce010855683e3179410b417f824a10ec20d413d9876009404bc09702dd03de77282af01ed04d60bf8135087a04f2035c33500d501c619a807080830d0c02041ed869a01020f5c341008107961a5804083b30d4402041d1863201020e5c3f50081072620c8438838f106423241c588320f72034c37b00d1070e211806882e305c403441c1886201a20dec42f00d106be43c83ed10fd015e45088dd055e21ea00dc8d3110a006c437403b80ae010201acdfb00690036006803a812f003404b4109801a04220d5c00d102506760068ca4831f0034493418b801a27da0c4c00d170506160068afe83070034798417f801a3cf20bdc00d13d905e6006897a82ef003451f4173801a29020b7c00d0fd905b600687f682d700344ad4169801a25120b2c00d11d1057600688ee82ab00344994143801a24f209fc00d148504f60068a66826b00345344131801a2792096c00d120d04760068820822f003440e4111801a225a085c00d107d041e00688c481f3003446d40f5801a23e2076c00d10a90376006886c81ab003444140d3801a2052063c00d11a102de0068834815f291403440a781aa11ac69b404b9d923624063403f9d92362447d4035822e010200cc52304c5003600c8403001a00fc469400d801a081401a400d801a012c042c37700d1012e0068019087e012c20680411bea328c467404b88060062006c0190806218c0068e5d03be00d40988c35025a12b408840358032103402084031456119c2928501007e1fec4468035189a2c14186817b1cf222f201ac03f0032100c469840d0082062c55c4019806a0064053804b187621a443f889311d605ec3028f2a809702bc01a804b145604c46a88019001a30d404240af814e00d405b80af054200642808def178a003403481df01a6216443787d910c2216c260841081a714041fd826b1a462bec3f0888b011622f2057c0b7014e00d400c850110d221fc3f4889311d605ec35388cd02d612e408784d1015d02de0538035125621a44498991001a230c0ef8c08814f081401a80a700960a6c00c85011246003461a81df016e021443788410fb214d40c4408583be02dc76580d310ae1fbc0428de7199a234a069c53501a61f6c592887881a714040bd84b8816f218446387e10a6a2c9445e404b806a0064280804a814f00d400c85011876012e434885110fe23ac287853502f215b201aca27006a012c1528991040a00340ef80b7086a37dc6a080a710de231c3798898814f029c42c8e8910e1029e069885b014e017c0b540d38a123b2407b90148097034c3ec87db02f61a9c01f804b0fdd034e01a803f01a60372072c20504ad0376437888511a6043c10282831131034e28480dd10b208144388d271292034a06ec0dd1455029e053810681bb05ec08e86a71c6a134c00340b790d221fc0bd86a7007e23ac025c007023a134c71a4035816e0374292827d04a600d442c88430fb6091c2618a8b10f2043c22984ad023100d6280804b108200d426180e48097094c01f804b1ab20474469404b84ba03b442b87d7055e043c02540ed84ba091c261811d1516407c3f740b781ba217443988450fba0974261803f113e02dc45540dd944e149413e8a2301ba210401a84c30a02039601f89a110dd0376129817d0a0205ec01f80dd10ae03b42618a8b0ae103760bd86a70c260974157811d173e38d40258f4d05aa09246ac8245074606a436f810a814f143c65c86010c0a135c562405f8d4a180c65c404b8a1203e436440478606010200dc0050fde05cc1e988dc800b14742b2802519d6012c023802905f2006c65f805f086a11cc81480a70009017e025801b028632fc023851d1b5a00a4551813702ae0274814401b808e00a406e8ceb004a012c0b4813700be35dc0bb8aeb003601a429b856513a240a477a800506ce0104072802514361f5c04087dc81cb209419e8abc808f3d945b082a915d612b4012801b0082011c6bb83b101ca185445083ef113d039642683ef1095011e00d804b02862d8479f8459004a14742b280f50096) (q (ReplayFast.packedGroup 6 0x19c01c802915d6006c13d813902a218ac1cb89d503360ad40d88bd281bb003403380dd1ee611f425e87c881bb024c00d80c3004a02a404f80d581062c4a049cf65001901e60688033024207ba028c00d01a200e403c809300a2009c70a9029027235dc03885850b9202ac57581db02fa30645fc8d6b17b630dc0678c4480a3003401c809300f2035425d835903f601440688029183230fc019806d0afe169406e813902a22eec5fc83e7034a04a4074875e81ab003401c809300a201e406880670052035460c803300da15fc2c285a50b92037409c815115d60dbc5dd8bf900360bd40d280c3014e00b407481270d2a092c1f681cc81bb05244e980f1177605045fc40d583f6003401c805100ce147c1b782f51dc600b2055c4bd001901e603c8093801a019c25e837080f300e403c8483188e135c6244079801a0754559851f1dc61c2a01cc00d000212f4006803915d6006a01cc0c3014e2e9453f80d51726136c08c401f812621fa008c51501ed000601480dd174a01e45d180411552007c494815316f22e240d28ce7018a2dd40008e4f1726017453f80ab171e08ac2418b8b0072083c0e98935002217440c940ab801a339c05984b703f901e600f8d49001a037425b8ba4803f2e8408a8ba3003e0bec5d081ed155201e405a81151a122e8a00fc0df172603745d28ba103da2aa45ba8001022a2e8c0558b8f14fe007c0228b8b1c8624d206fc025174203745d281ed155204545d1869b003e23f468440dd81be039406e8b93004a23f470140e583d62e8a06fc1e51741037626b8ba681ab031c24340a7814e23340068d77015d029e01284670186227c2828879014e11440ef84c1004a003444f82af0a0a14d475c8fd9125e0814012889f111a22f4467806f13261f8a057c0af0fc5034e057880c819f00940c340cb804a032a066c0251141032e09c827b0051030e0db80c2818f009482c40c390d200340d6886b004a21740068d77013a216428180c315da2182061c00d0aca274205fc859055e02f6012885c813b02bc3fe40298052320c04e8c5509ae321204ec02520b2121c014c00d097a00344b680bd0052027456e4029801a009405e8ceb0246000c0638c1f01860cc419780bf13aa00a409b8ae8818f02f419880b50b2d030e5ba8b551526030c07081e118a9030e05e8d9300f102f663c804115ba2dd40f5804115ba04545aa8c8318ea393c62a8a93190a064408981ff000502760f68d4918e9006e46988dd00360fb4475401b817a00340618257020a0c0404e801a817b003406180bd118e221425e84c1090e077c741886e8187234c0068025017a231c02385030aca2aec47680ff00ea130445583830c6619ec65d885701ca1a6205ec00d11a62374065814e8093081402440af919202bc05e8025113e23343238878817b00344698f65119202bc05bc1cb119902be006800511a6218c43c800d004a227c15785050a6a15940d688cf1942269c0378cbd1ab2223457e80cd11790096012800c8153227c45083ed114902860fe81fb017a378a04fc1af10f5025e1f388d88117022c08a81ed15c5022e5708041191901a656b804103da31ac6a48c6880cb053c46b4063801a33ac0128c0b039609d2030cca700822bd202ac00d0a5a147c01d40219e122ce200cc0bd1a85003606e80c701f200341f68164801b018402a8019001a00846a88131029e05ea030c15d0a6a015409e806914b2035200cc0610a7201a412f801880c30154030896f00190186030806300aa04f441e4063831601a408440559152022c06e850500d2015404b8063040a062c29e85f700c9018e04b8055018e03740458069013e042c0a18b25048e14dc0318085027d027e045809700d2037406385050a6a14f459285e9196605b204bc0690116037406381df09160c04056816e81230c04245405580aa022c0b7405581ba031c034810f015a0c04048805503be122a048c00d0a6e0212045c061115203742828069022214e42ff8d731972035203bc10f015101a603481ab040a03744c8811102de008c06340659b12024413740499126008e04580848043003421985611e05003600684671079006604b8d32801b059406e800d0032008c0c2804900ee049200cc00d009203740b2802100310036032800d02ca012409e8d3f0bda30ec0928049031a05ba010c13d07b20aa44a9400d90d204f461d800d00410196024806900ca03d40b5824704a609f40b48a89200d01960b2804900ca041a010c0210142033a031c4f103e209aa024c0af0222041c034804905be3754030809f01ba067406a80630a6e04940b28ecd076e29da024c06104a602dc034827d15162a2429e85f701ba012406a40b784860b7c0c44023804637da057c2050221028e561811b158102560ec8ada80cb0194140856103e6008470780df0aa901961bf818f024a30ec5fe816e80c725cc29e85f70093025c77240238a7e00842aa8065004607240e14023837a22a40c180dd009206f4034802300ca018c1028091822e043c098406392e614dc2b8863f0a7a17dc13781df040a122c0318130804703740348973037a14dc29e85f7004214fc011855905523ae4032816d02aa3eb40964023837a10ec011404981ba06f429b806900ca024408e80b70092182c65c80d2812306f403bc53712e601a40c685fe80cb) (ReplayFast.packedGroup 6 0x4016400f801e00960558120801f3f4c00f80df02d2003a00fc03b00663a94012802b027a007c7f081331b2203ec78e8149172a05e40a5401f840a00ec0198025003e3f5c6a281390006016c09b81a102ee00ac09e817915ae31c46278c0109960134068858300e100ee0198025027a05c409a80ef1bd100ce02a80258066009201cc003027a05e45e38fb1012e31aa012c025003e12141868175004a121462e8121001d0096055801f827a007c5ba802500160444090813b019206f425585971af602c405a81c708f9009667490250915007e0ba80270052057c0ba802700522f8c012803b022200e40b087bb090604f4113829d01ea007a01cc1210075009e1d88026806705f401c402f82360454020802918a232fc566400f801a01740058033027a010c02b800f17b22ecc1938c8914261f5441780c501c62d5c0868adf00c200bc035857f033e03b4637400f827a002c019800d0086015c01480d90732018c0328003045632241d6806108c6003c0df8bce80cb04f403280191911019601981fc80c700a409e800d0086136402b4061827a301400c83ad08c2023c2318be1180206fc5d681fd07ce1a8c001405798ae0eb45ec808f08c600a45fd8c5b189e06fc11a800f1779010e0058033001a0f8c46c8043025600a2021c033176607f40558088801b002c09e8c53001a00a45ec8bb3064e31ec63f882f045e1f545098b53018a038c4188adb180600bc0d4814d00d6160c0c9403381ca0472006cc5309b231fa005c0571bf2002c08d802901c60e941e7400b80ae003463980c103ca00a403e8ced00862e5c005900a801b32fc8118029016a380c006846f0065015e0ba803b80ae00a4013c0270075015e5f183c70712009201cc0e1030500ae09e801a802b10ec22281bd0029009e013811b006e0252013c0c103b22b62012c02515b607b46394025822a010456c401d800a224c42880dd0a720202008c0ff10f222340c69006801b046c6014001841202cc0bf80008017053c05b400180ae039c006801d00f600e40a980270016018405880b301e2036c07180b500560cb400889d1027e05ac7838ff7004a057403180011922209c64740638182046c6464011816602d405880f108c600446058675028500e6006801d00f6038c05a80b10056009c684813702b2047c0b584630071018600680e300ae045c07080b1016603c40bc8a1e80af075c2434039827a35340318010804b2af408d8824802b044423d400d801a075c245400d9e0e007401386f50072003409180b501663534015832d0162009c09b81fd00ae118c0bc81b8801b02cc0bf80b1016603c405a802b00720cb4013805700ca04dc231801502ae00440128103001a11b4030406580ae0f1c01380b1016603c401c8137002a056c0878085004e00ac0e281dc80af044405a802b00720cb403280b1016603c405a802b00720cb41e18f0700ad01964e88f07013500560288069028a005201cc0e7007101860ec80a280af05e4045405582b6058a01cc10b016a00ac68484a2804b01840ec811b15e1007e0bc8068802303d40b780b911ad003601c8029001a0234012801f0022015408781ce803f009401c800d02222744539801e804b00340b58025006701944664025801a19d40e588c8803f00a401c800d011a026c00f816b0222015423e8cf101ce39d200fc00d00720044014808d0136062c75040118052044c00d800d022e00e404680c3014e004457b81ed0cea037443f84f51366020a008c1130036029c061800d0cea0374008887e801b015c00680ab024e1f2423e400d8126006c0618025001a007c46b400d8036029c02b8033007200a420283ed029205440068ab715862b9403380cf15e9019e1f2846b11ad015e0338038804b0094054400d804a015a002c00500190206040800c832300940d3800c831f009447f418d804a35620c5cabb001906260128f4a828f00940a34181804a06020c3cfc70019035e06b800c819303240064185935e00320c1c025124905fe01289bd001905f601288fc82f7205c0064179804a35020bbc0251b3d05d64b6800c82e722e40064171804a27520b7c0250f2105b6012827482d735dc006416996f600320b2c0251b81057e0128ae682bb009440c41559a36003200ac0250029050e012899682833f74006413f9fb6003209ecceb001904d60128f78826300943de412d9ef60032093cf73001904966a9800c82472bac00641219a2a003208eccf300190466299800c822f14ac00641138abe0032088c5650019043e294800c8217147c0064109804a21ca083c02510110416012899481ff009444f40f9804a227207bc0250fb903d601282c481e3009416140ed804a0b2a074c02512b1039e25b800c81cb12ec00640df804a094a06ec0251149032e01288a6813f14c40064087804a211203cc025130501b6012888680cf00a40128bae80a3009413d4033804a00a413d800d015600cc033836f06e20bd47eb8139005200e40a88aeb00f201b400d80c300a200342b2808708f901e6012894680db311c6088bdf148e326a019c025001a3f5c055803300ce00e40148c67184a2bac00d80cb029205441b8836f1786263c17a819718be275467c856501860146012809f002202a2019c00d097a0034012805101ba01e4068803300da15fc6b39011091a))) (q (q (ReplayFast.packedGroup 5 0x2ac33a4015803614d4010801501fe212c2618a1b0a7a17a465940158036008400c85030a6a12b40848843170a039c00a402581ee334c07c402190b200840c8801a80430064073802502820082012c01901ce02ac50d84ad004a2644018888101e621da012c01901ce008608488810fb601bc1028870803f141404381671d91006600c8487040a121472e820912bd006600f8505004a121c0ef8535003214f441985f71d9221c200cc02b001a00642608027003e121c0ef8991004200a40dd402193220082015c027003e009424381df0a6a00ac261803f0052042c05281e903aa1292015c5050a7a20cc2fb8ec9007e3ae403c402782ca009200cc02502ca121c0ef801f0096009429a80190a0a17dc29e84c10bda32f409180f50056009c2a6402b89da1454069802b020e01e401181048057051c2f840298bda32f40128ca1024603d401485130a9900a60128535003e14142fb853d090e009e26884d3018e318200cc01f004a121c0ef8123030e042c2838027005610d40de802d0052012c2f68cbd1a72328400c402d840a009a015c0270222007c012848703be048c0a08e6d030e141c0148111009617b465e89cb1a7100a6098816d0282012c0ae85f50c8237c403b4027890e061c0858ce11b6601140298034803f009c00f8869004a061c08588630246121c24280531566044404c8db3040a3f4c2a2812d01ea06d40de80e9100625441ea8100803f286c01380250a6a00a400f866d0bfe1a946b9854f019a250c65c894c803f130400f816910c1007e00f8467004a030c1e389910cea027200fc027004a14d400f4029804e009429a8205003d00860f3812502aa0bd4189802109f9009e05f80258246006a010c10b1dc60ffc0ab812f0041007e50d8c9d0179005e0e980168033111446c4015898e2202001c1170005003e0e08cd0801b0144001400ba02e2162001c00b004a002c0558175001e04f408c809f0a8213ec00a800d062a0f8c00c8003003e0ea40678e4b051206fc01c401f804e05d400f807f0056315a00cc015001a0f8c1f38175027a07f40508019179900360058027005205a40064029801626240074015804e05d400f88d9031e316400a8fd318a50056013848f18b5002e00a800a804f007c06f4015801e048400a8473004e05cc7f08054802b007c06f8175002a00bc01481d10057214c12380ca8053007c0c74015803e003c06f817517c600540c78c52802b003c0ba8be318f600540154027801e11cc06b400f82ea00a40078075003e037c013800b024204445ba811b018200b401b8c5313a20602016c01f01be33bc0c08c508003165c6708e5d008a) (ReplayFast.packedGroup 4 0x2bf443b820519a6002c00940098036286c0b2801b0a6a12b40738881098e08145c28842800f006c09c8a1b04ba1454157800705aa2ea458185990c22184c307805b0bde17f465e8ee514ba38d401e81b301d6133400b80bb20b9001e157825d0a6a04e42568eb9000e005400f80090c9e347c2698e3080130abc0e9800909a63c6416985d70c22173c2f781e3007a3b92004c1a9055e14542a68f470d4a1a9c0d190110bde17f422385db1dca002452e401f855e131c2798ca100b6074c35286a70bde17f43358ee514ba00f407581e300e6173402c8a9c802b0abc12e8f2f0cf209cc69284d30d4a1a9c02d81d3034a17bc3358ee5007a03ac0f180730b9a16946b3812900b2403a000c0150002006c00f80d500420054000801b003e006425680e710d603f410288408043216c00a80010036007c157801901ce21ac02f8ca0803f02f407f8001003614d400a825d003e008c80f401f8002006c29a8015003e00640018021106600b2010c0bd0a761304012801e8003000401080188047130400f80f9004600b6102806c804303fc002802101b900060c88000805723342608049118500a60108018801f14dc0074001800a286c00c80df0002009e2ba8850800302041238a8109062a3405581ed000229aa00ac019002a001443f88790043)) (q (ReplayFast.packedGroup 3 0x340c286750039003600281df0cea1fa404880ac801702bc0c280108013001c0c880df000a0064256800b0052063445e83b701560022005c0df003212b44618189015601d4004c3c71015000e00180af119a00244c8804f1179002600780ae800f286c0008019000612b400d8535000e03fc084825d0a2a002404380ab01ce130c065901f098e03dc34981651e1e03e40238075070e3a42004c01b0032042425680ab01ce032c004820502c90026263851501fe153435285ef1f5a03dc4c880f9098201d42d54007803614d40068a1b0002006400184ad000e21e400480e7110214442638ca109c61a9465e88430bde) (ReplayFast.packedGroup 2 0x32000443180ab029e2192000c0190156001c004800b0982001450d800103be0064001800d0cea230a006c0190002077c50d8007000a0024005800302f619d401587e88017130c00280268013001c0008019032200240558a1b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22989 : (runProg 6 (evenMask 217) (s22989,get4 s22989 0) p22989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h119 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u101 := (R (R (R (R u117 (R Z2766 u113 113) 117) u118 118) u119 119) u125 125)
  have u85 := (R (R (R (R u117 (R Z2767 u113 113) 117) u118 118) u119 119) u125 125)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u21 := (R u85 Z1023 85)
  have u37 := (R u101 Z1871 101)
  have good : Claims4 f s22989 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4944 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 (R u85 Z1053 85) 117),(R Z5610 u106 106),(R u117 (R u85 Z1053 85) 117),(R u117 (R u85 Z1053 85) 117)⟩,⟨(R u44 Z2253 44),(R (R Z7444 u28 28) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3589⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1447,Z6359,Z1447,Z1447⟩,⟨(R u57 Z2521 57),(R Z7760 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3854⟩,⟨⟨(R u65 Z431 65),(R (R Z5212 u91 91) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,Z6887,Z1712,Z1712⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4159 u20 20) u84 84)⟩,⟨⟨Z654,(R Z5396 u90 90),Z654,Z654⟩,⟨Z1937,Z7063,Z1937,Z1937⟩,Z3352,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4989,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1108 85),(R Z5667 u106 106),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R Z2320 u37 37) u46 46),(R Z7578 u28 28),(R (R Z2320 u37 37) u46 46),(R (R Z2320 u37 37) u46 46)⟩,Z3641⟩,⟨⟨(R Z298 u69 69),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u126 Z1541 126),(R Z6733 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2649,Z7800,Z2649,Z2649⟩,Z3880⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z5260,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1788,(R Z6917 u80 80),Z1788,Z1788⟩,(R u121 Z3055 121),(R Z4219 u107 107)⟩,⟨⟨Z705,(R Z5443 u91 91),Z705,Z705⟩,⟨(R u7 Z1996 7),Z7147,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3415,(R (R Z4760 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),Z5736,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2407,Z7615,Z2407,Z2407⟩,Z3713⟩,⟨⟨(R u71 Z332 71),(R (R Z5140 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1595,(R Z6786 u80 80),Z1595,Z1595⟩,(R u62 (R u56 Z2786 56) 62),(R Z4014 u107 107)⟩,⟨⟨Z551,(R (R Z5316 u90 90) u91 91),Z551,Z551⟩,⟨(R u44 Z1826 44),(R Z6961 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u126 Z3203 126),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R u71 Z751 71),(R (R Z5473 u91 91) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2067,Z7241,Z2067,Z2067⟩,Z3458,(R Z4840 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1245 57),(R Z5800 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2451,Z7703,Z2451,Z2451⟩,Z3756⟩,⟨⟨(R u71 Z366 71),(R (R Z5167 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1653 u80 80),Z6848,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R (R u56 Z2899 56) u64 64),(R (R Z4122 u20 20) u84 84)⟩,⟨⟨Z609,(R Z5358 u90 90),Z609,Z609⟩,⟨Z1854,Z7017,Z1854,Z1854⟩,(R u126 Z3293 126),(R Z4435 u107 107)⟩,⟨⟨(R Z885 u20 20),(R Z5543 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2161 u46 46),(R (R Z7297 u28 28) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3528,(R (R Z4910 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4953 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 (R u85 Z1067 85) 117),(R Z5617 u107 107),(R u117 (R u85 Z1067 85) 117),(R u117 (R u85 Z1067 85) 117)⟩,⟨(R u44 Z2257 44),(R Z7456 u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3595⟩,⟨⟨Z269,(R (R Z5103 u20 20) u84 84),Z269,Z269⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z6493 u28 28),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z7767 u28 28) u119 119),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3861⟩,⟨⟨Z453,Z5224,Z453,Z453⟩,⟨(R u114 Z1741 114),Z6892,(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R u57 Z3019 57),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5421 u91 91) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u101 Z1951 101),(R Z7077 u80 80),(R u101 Z1951 101),(R u101 Z1951 101)⟩,Z3359,Z4623⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4997,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R Z5673 u107 107),Z1129,Z1129⟩,⟨(R u101 Z2336 101),(R Z7589 u28 28),(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3647⟩,⟨⟨(R u7 Z315 7),(R (R Z5125 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1553,Z6743,Z1553,Z1553⟩,⟨(R Z2663 u113 113),Z7825,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3884⟩,⟨⟨Z515,Z5267,Z515,Z515⟩,⟨Z1797,Z6924,Z1797,Z1797⟩,Z3106,(R (R Z4255 u90 90) u91 91)⟩,⟨⟨(R u7 Z714 7),(R Z5449 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2012 71),(R Z7172 u119 119),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3427,(R (R Z4767 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5062 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 Z1202 56),(R (R Z5759 u106 106) u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2420,(R Z7626 u119 119),Z2420,Z2420⟩,Z3726⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1603,Z6811,Z1603,Z1603⟩,(R u56 Z2832 56),Z4046⟩,⟨⟨(R u44 Z559 44),(R Z5329 u90 90),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1831,(R Z6970 u119 119),Z1831,Z1831⟩,Z3231,(R Z4367 u91 91)⟩,⟨⟨Z779,(R Z5489 u91 91),Z779,Z779⟩,⟨Z2078,(R Z7250 u28 28),Z2078,Z2078⟩,Z3472,(R (R Z4859 u106 106) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5852,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 Z2459 44),(R Z7733 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3763⟩,⟨⟨Z387,(R (R Z5176 u20 20) u84 84),Z387,Z387⟩,⟨(R Z1657 u80 80),Z6858,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R u56 Z2904 56) u64 64),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨Z626,(R Z5371 u90 90),Z626,Z626⟩,⟨Z1863,Z7028,Z1863,Z1863⟩,(R u126 Z3306 126),(R Z4478 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5551 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2207,(R Z7322 u28 28),Z2207,Z2207⟩,Z3534,(R (R Z4914 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4958 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1098 u21 21) u30 30),Z5630,(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R u44 Z2262 44),(R Z7481 u80 80),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3615⟩,⟨⟨Z288,(R (R Z5107 u20 20) u84 84),Z288,Z288⟩,⟨(R u85 Z1481 85),Z6515,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2620,Z7777,Z2620,Z2620⟩,Z3868⟩,⟨⟨Z462,(R Z5237 u106 106),Z462,Z462⟩,⟨(R u114 Z1757 114),Z6898,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u57 Z3029 57),(R (R Z4187 u20 20) u84 84)⟩,⟨⟨Z687,(R Z5429 u91 91),Z687,Z687⟩,⟨Z1961,(R Z7118 u28 28),Z1961,Z1961⟩,Z3380,(R Z4742 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5012 u106 106) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),Z5691,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2384 126),(R Z7595 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3675⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1566,(R Z6754 u28 28),Z1566,Z1566⟩,⟨(R u56 Z2672 56),(R Z7852 u119 119),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3974⟩,⟨⟨(R Z541 u107 107),(R Z5272 u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1816 u107 107),Z6930,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z3121 u108 108) u122 122),(R Z4271 u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5456 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2030,(R Z7197 u80 80),Z2030,Z2030⟩,Z3443,(R (R Z4803 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5066 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1229 u84 84),(R Z5766 u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2426,(R Z7689 u28 28),Z2426,Z2426⟩,Z3733⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1614,Z6832,Z1614,Z1614⟩,(R u56 Z2879 56),Z4067⟩,⟨⟨Z575,(R Z5335 u90 90),Z575,Z575⟩,⟨(R u44 Z1836 44),(R Z6992 u28 28),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z3247,(R Z4383 u106 106)⟩,⟨⟨Z811,Z5509,Z811,Z811⟩,⟨(R Z2082 u120 120),Z7258,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3491,(R Z4869 u107 107)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5088 u20 20) u84 84) u91 91),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1358,Z6029,Z1358,Z1358⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7740 u28 28) u119 119),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3823⟩,⟨⟨(R u65 Z415 65),(R Z5196 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1674 1),Z6866,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z2944 57),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z635,(R (R Z5377 u90 90) u106 106),Z635,Z635⟩,⟨(R Z1870 u108 108),(R Z7036 u119 119),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3325,Z4523⟩,⟨⟨(R Z940 u20 20),Z5564,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z2245 44),Z7378,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3566,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4966,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1103 85),Z5658,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z2295,Z7496,Z2295,Z2295⟩,Z3619⟩,⟨⟨(R Z294 u69 69),(R (R Z5114 u20 20) u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1496 u125 125),Z6715,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2632,Z7788,Z2632,Z2632⟩,Z3876⟩,⟨⟨(R Z488 u106 106),(R Z5249 u107 107),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1773,Z6908,Z1773,Z1773⟩,(R u57 Z3033 57),Z4203⟩,⟨⟨(R Z701 u80 80),(R (R Z5434 u91 91) u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u7 Z1984 7),(R Z7134 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3388,(R (R Z4756 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5024 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1161 71),(R Z5712 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2396 u106 106),Z7603,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3692⟩,⟨⟨(R u71 Z328 71),(R (R Z5136 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1583,Z6761,Z1583,Z1583⟩,(R u114 Z2695 114),Z3995⟩,⟨⟨Z546,Z5287,Z546,Z546⟩,⟨(R u44 Z1820 44),(R Z6938 u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4311 u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z5466 u91 91) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u56 Z2047 56),Z7220,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3452,Z4813⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5789 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2437,(R Z7695 u28 28),Z2437,Z2437⟩,Z3741⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1633,(R Z6840 u28 28),Z1633,Z1633⟩,(R u56 Z2888 56),Z4091⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5347 u90 90),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1847,(R Z6999 u28 28),Z1847,Z1847⟩,(R Z3260 u125 125),Z4423⟩,⟨⟨(R u65 Z845 65),Z5519,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2126 121),Z7273,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3501,(R (R (R Z4905 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1439,(R Z6097 u119 119),Z1439,Z1439⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7749 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3830⟩,⟨⟨(R u65 Z424 65),(R Z5206 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),Z6881,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2956 121),(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨(R Z649 u69 69),(R (R Z5385 u90 90) u107 107),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u117 (R u101 Z1909 101) 117),Z7048,(R u117 (R u101 Z1909 101) 117),(R u117 (R u101 Z1909 101) 117)⟩,Z3335,(R Z4559 u106 106)⟩,⟨⟨(R Z966 u84 84),(R Z5588 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 Z2249 44),(R Z7418 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3572,(R (R Z4937 u90 90) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4947 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 (R u85 Z1056 85) 117),(R Z5612 u106 106),(R u117 (R u85 Z1056 85) 117),(R u117 (R u85 Z1056 85) 117)⟩,⟨(R u44 Z2254 44),(R (R Z7446 u28 28) u80 80),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3591⟩,⟨⟨Z247,(R (R (R Z5100 u20 20) u84 84) u91 91),Z247,Z247⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z6363 u28 28),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u114 Z2602 114),(R Z7761 u28 28),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3858⟩,⟨⟨Z440,(R (R Z5213 u91 91) u107 107),Z440,Z440⟩,⟨Z1723,Z6888,Z1723,Z1723⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4162 u20 20) u84 84)⟩,⟨⟨Z657,(R Z5418 u91 91),Z657,Z657⟩,⟨(R (R Z1945 u37 37) u46 46),(R (R Z7072 u28 28) u80 80),(R (R Z1945 u37 37) u46 46),(R (R Z1945 u37 37) u46 46)⟩,Z3353,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4990,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1110 85),(R Z5670 u106 106),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u101 Z2323 101),Z7581,(R u101 Z2323 101),(R u101 Z2323 101)⟩,Z3642⟩,⟨⟨(R u7 Z306 7),(R (R Z5119 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u126 Z1542 126),(R Z6738 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2660 u113 113) u119 119),Z7801,(R (R Z2660 u113 113) u119 119),(R (R Z2660 u113 113) u119 119)⟩,Z3881⟩,⟨⟨Z493,Z5261,Z493,Z493⟩,⟨Z1789,Z6919,Z1789,Z1789⟩,(R (R Z3069 u91 91) u107 107),Z4223⟩,⟨⟨(R u7 Z707 7),(R (R Z5444 u91 91) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1997 7),Z7153,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3420,(R (R Z4761 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,Z5752,Z1182,Z1182⟩,⟨Z2411,Z7616,Z2411,Z2411⟩,Z3715⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5141 u20 20) u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1600 u91 91),(R Z6788 u80 80),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u62 (R u56 Z2787 56) 62),Z4022⟩,⟨⟨(R u44 Z553 44),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u44 Z1827 44),Z6964,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u126 Z3209 126),(R (R Z4335 u91 91) u107 107)⟩,⟨⟨Z761,(R (R Z5474 u91 91) u107 107),Z761,Z761⟩,⟨Z2071,Z7243,Z2071,Z2071⟩,Z3469,Z4842⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5801 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2452 u107 107),Z7705,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3757⟩,⟨⟨(R u71 Z367 71),(R (R Z5170 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1654,Z6849,Z1654,Z1654⟩,(R (R u56 Z2900 56) u64 64),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z620,(R (R Z5363 u90 90) u106 106),Z620,Z620⟩,⟨Z1856,Z7019,Z1856,Z1856⟩,(R u126 Z3294 126),Z4439⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z5544 u106 106),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u44 Z2194 44),(R Z7299 u80 80),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3530,(R (R (R Z4911 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4955 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5618 u107 107),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u44 Z2258 44),(R Z7458 u80 80),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3596⟩,⟨⟨Z270,(R (R Z5104 u20 20) u84 84),Z270,Z270⟩,⟨Z1474,(R Z6495 u28 28),Z1474,Z1474⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R Z7768 u28 28) u119 119),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3862⟩,⟨⟨Z456,(R Z5226 u107 107),Z456,Z456⟩,⟨(R u114 Z1744 114),Z6893,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u57 Z3020 57),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z683,(R (R Z5422 u91 91) u107 107),Z683,Z683⟩,⟨(R u101 Z1954 101),Z7090,(R u101 Z1954 101),(R u101 Z1954 101)⟩,Z3373,Z4647⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5002 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),(R Z5678 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u101 Z2339 101),(R Z7590 u28 28),(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3649⟩,⟨⟨(R u7 Z316 7),(R (R Z5126 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1554,(R Z6749 u80 80),Z1554,Z1554⟩,⟨(R (R Z2665 u113 113) u119 119),Z7830,(R (R Z2665 u113 113) u119 119),(R (R Z2665 u113 113) u119 119)⟩,Z3885⟩,⟨⟨Z518,(R (R Z5268 u106 106) u107 107),Z518,Z518⟩,⟨(R Z1813 u107 107),Z6925,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3115,(R Z4259 u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z5452 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u101 (R u71 Z2016 71) 101),Z7181,(R u101 (R u71 Z2016 71) 101),(R u101 (R u71 Z2016 71) 101)⟩,Z3428,Z4779⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1203 u20 20),(R (R Z5760 u106 106) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2422,Z7630,Z2422,Z2422⟩,Z3727⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1604 u91 91),Z6813,(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R u56 Z2833 56),(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u44 Z561 44),(R (R Z5330 u90 90) u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u44 Z1832 44),Z6985,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R Z3232 u64 64),Z4371⟩,⟨⟨Z780,(R Z5492 u91 91),Z780,Z780⟩,⟨(R Z2079 u120 120),(R Z7252 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3475,(R Z4861 u106 106)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5083 u20 20) u84 84) u90 90),Z163,Z163⟩,⟨(R (R Z1310 u28 28) u30 30),Z5987,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2461 44),(R Z7734 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3787⟩,⟨⟨(R u1 Z389 1),(R (R Z5177 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1658 u80 80),Z6860,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u57 Z2938 57),(R (R (R Z4131 u20 20) u84 84) u91 91)⟩,⟨⟨Z629,(R (R (R Z5373 u90 90) u106 106) u107 107),Z629,Z629⟩,⟨(R Z1866 u108 108),(R Z7030 u119 119),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3318,Z4483⟩,⟨⟨Z917,(R Z5552 u107 107),Z917,Z917⟩,⟨Z2215,Z7346,Z2215,Z2215⟩,Z3550,(R (R Z4916 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4961 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1100 u21 21) u30 30),Z5636,(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨(R u44 Z2264 44),(R (R Z7482 u80 80) u119 119),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3616⟩,⟨⟨Z290,(R (R Z5108 u20 20) u84 84),Z290,Z290⟩,⟨(R u85 Z1484 85),(R Z6551 u28 28),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2623,Z7779,Z2623,Z2623⟩,Z3873⟩,⟨⟨Z467,Z5239,Z467,Z467⟩,⟨(R Z1760 u106 106),Z6899,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u57 Z3030 57),(R Z4191 u90 90)⟩,⟨⟨Z695,(R Z5431 u91 91),Z695,Z695⟩,⟨Z1963,Z7123,Z1963,Z1963⟩,Z3382,(R (R Z4751 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5014 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),Z5692,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2388 126),(R (R Z7596 u28 28) u119 119),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3677⟩,⟨⟨(R u71 Z321 71),(R (R Z5130 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1571,Z6756,Z1571,Z1571⟩,Z2674,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z5275 u106 106),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1817 u107 107),(R Z6931 u119 119),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z3123 u108 108) u122 122),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u7 Z723 7),(R Z5457 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u56 Z2036 56),(R Z7199 u80 80),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3445,(R (R Z4804 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5068 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5767 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2430,(R Z7690 u28 28),Z2430,Z2430⟩,Z3735⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6834,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u56 Z2882 56),Z4071⟩,⟨⟨Z580,(R Z5339 u90 90),Z580,Z580⟩,⟨Z1837,(R Z6994 u28 28),Z1837,Z1837⟩,Z3256,(R Z4387 u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z5511 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2086 57),Z7260,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3495,(R Z4874 u107 107)⟩⟩,⟨⟨⟨Z185,(R (R (R Z5089 u20 20) u84 84) u91 91),Z185,Z185⟩,⟨(R Z1363 u28 28),Z6031,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2482,(R Z7741 u28 28),Z2482,Z2482⟩,Z3824⟩,⟨⟨(R u65 Z418 65),(R (R Z5198 u90 90) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1675 1),Z6867,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z2946 57),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z644,(R (R Z5380 u90 90) u106 106),Z644,Z644⟩,⟨(R u117 (R u101 Z1900 101) 117),(R Z7038 u80 80),(R u117 (R u101 Z1900 101) 117),(R u117 (R u101 Z1900 101) 117)⟩,Z3326,Z4551⟩,⟨⟨(R Z942 u20 20),Z5565,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u44 Z2246 44),Z7389,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3568,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4971,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1104 85),(R (R Z5663 u106 106) u107 107),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R Z2316 u37 37) u46 46),Z7515,(R (R Z2316 u37 37) u46 46),(R (R Z2316 u37 37) u46 46)⟩,Z3620⟩,⟨⟨(R Z295 u69 69),(R (R Z5115 u20 20) u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u126 Z1530 126),(R Z6716 u80 80),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2634,Z7789,Z2634,Z2634⟩,Z3877⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z5250,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1779,Z6910,Z1779,Z1779⟩,(R u57 Z3034 57),Z4211⟩,⟨⟨(R Z702 u80 80),(R Z5435 u91 91),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u7 Z1986 7),(R Z7135 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3390,(R (R Z4757 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5027 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),(R Z5716 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2401,(R Z7604 u119 119),Z2401,Z2401⟩,Z3696⟩,⟨⟨(R u71 Z329 71),(R (R Z5137 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1588,Z6762,Z1588,Z1588⟩,Z2700,Z3999⟩,⟨⟨Z547,Z5290,Z547,Z547⟩,⟨Z1822,(R Z6939 u80 80),Z1822,Z1822⟩,(R u62 Z3181 62),(R Z4315 u91 91)⟩,⟨⟨(R u71 Z746 71),(R (R Z5468 u91 91) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2052,Z7222,Z2052,Z2052⟩,Z3454,Z4825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5791 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2448 u107 107),(R (R Z7696 u28 28) u119 119),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3750⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1637,(R Z6841 u28 28),Z1637,Z1637⟩,(R u56 Z2891 56),Z4095⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5350 u90 90),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1848,Z7002,Z1848,Z1848⟩,(R (R Z3261 u119 119) u125 125),Z4427⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5531,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u121 Z2128 121),Z7275,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3503,(R (R (R Z4906 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z6099 u119 119),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7751 u28 28),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3831⟩,⟨⟨(R u65 Z427 65),(R Z5208 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6884,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2957 121),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩,⟨⟨(R Z651 u69 69),(R (R Z5388 u90 90) u107 107),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u117 (R u101 Z1914 101) 117),(R Z7058 u28 28),(R u117 (R u101 Z1914 101) 117),(R u117 (R u101 Z1914 101) 117)⟩,Z3339,(R Z4562 u106 106)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5589 u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u44 Z2250 44),(R (R Z7434 u28 28) u80 80),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3574,(R Z4941 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4950 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 (R u85 Z1058 85) 117),(R Z5615 u106 106),(R u117 (R u85 Z1058 85) 117),(R u117 (R u85 Z1058 85) 117)⟩,⟨(R u44 Z2255 44),(R (R Z7450 u28 28) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3593⟩,⟨⟨Z267,(R (R (R Z5101 u20 20) u84 84) u91 91),Z267,Z267⟩,⟨(R Z1470 u30 30),(R Z6409 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R Z7762 u28 28) u119 119),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3859⟩,⟨⟨Z446,(R Z5214 u91 91),Z446,Z446⟩,⟨Z1734,Z6890,Z1734,Z1734⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4163 u20 20) u84 84)⟩,⟨⟨Z663,(R Z5419 u91 91),Z663,Z663⟩,⟨(R (R Z1948 u37 37) u46 46),(R Z7074 u80 80),(R (R Z1948 u37 37) u46 46),(R (R Z1948 u37 37) u46 46)⟩,Z3355,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4991,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1119,(R Z5671 u106 106),Z1119,Z1119⟩,⟨(R u101 Z2330 101),Z7583,(R u101 Z2330 101),(R u101 Z2330 101)⟩,Z3644⟩,⟨⟨(R u7 Z309 7),(R (R Z5120 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u126 Z1546 126),Z6740,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2661 u113 113) u119 119),Z7810,(R (R Z2661 u113 113) u119 119),(R (R Z2661 u113 113) u119 119)⟩,Z3882⟩,⟨⟨Z503,Z5263,Z503,Z503⟩,⟨Z1790,(R Z6922 u28 28),Z1790,Z1790⟩,Z3071,Z4227⟩,⟨⟨(R u7 Z710 7),(R Z5446 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u101 (R u71 Z2007 71) 101),Z7165,(R u101 (R u71 Z2007 71) 101),(R u101 (R u71 Z2007 71) 101)⟩,Z3422,(R (R Z4763 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5060 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 Z1191 56),(R (R Z5753 u106 106) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2413,Z7624,Z2413,Z2413⟩,Z3716⟩,⟨⟨Z334,(R (R Z5146 u20 20) u84 84),Z334,Z334⟩,⟨(R Z1601 u91 91),Z6799,(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R u62 Z2792 62),Z4030⟩,⟨⟨(R u44 Z555 44),(R (R Z5325 u90 90) u91 91),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1828,Z6968,Z1828,Z1828⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z4339 u91 91)⟩,⟨⟨Z770,(R (R Z5476 u91 91) u107 107),Z770,Z770⟩,⟨Z2074,(R Z7247 u119 119),Z2074,Z2074⟩,Z3470,Z4847⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5810 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2453 u107 107),(R Z7717 u119 119),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3759⟩,⟨⟨(R u71 Z370 71),(R (R Z5171 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1655 u80 80),Z6851,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R u56 Z2902 56) u64 64),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨Z621,(R Z5365 u90 90),Z621,Z621⟩,⟨Z1857,Z7020,Z1857,Z1857⟩,(R u126 Z3302 126),Z4443⟩,⟨⟨(R u114 Z897 114),(R Z5549 u106 106),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u44 Z2196 44),(R Z7300 u80 80),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3531,(R (R (R Z4912 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4956 u91 91) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,(R Z5624 u107 107),Z1076,Z1076⟩,⟨(R u44 Z2259 44),(R Z7461 u80 80),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3613⟩,⟨⟨Z285,(R (R (R Z5105 u20 20) u84 84) u106 106),Z285,Z285⟩,⟨(R u85 Z1475 85),Z6503,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2613,Z7769,Z2613,Z2613⟩,Z3864⟩,⟨⟨Z457,Z5227,Z457,Z457⟩,⟨(R u114 Z1750 114),Z6894,(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u57 Z3021 57),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z684,(R Z5423 u91 91),Z684,Z684⟩,⟨(R u101 Z1955 101),(R Z7097 u28 28),(R u101 Z1955 101),(R u101 Z1955 101)⟩,Z3375,Z4671⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5003 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1137 7),(R Z5679 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2344 u125 125),(R Z7592 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3651⟩,⟨⟨(R u7 Z317 7),(R (R Z5127 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1557,Z6750,Z1557,Z1557⟩,⟨Z2666,(R Z7831 u119 119),Z2666,Z2666⟩,Z3886⟩,⟨⟨Z519,(R Z5269 u106 106),Z519,Z519⟩,⟨Z1814,Z6927,Z1814,Z1814⟩,(R (R Z3118 u108 108) u122 122),(R Z4263 u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5453 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u101 (R u71 Z2018 71) 101),(R (R Z7192 u28 28) u80 80),(R u101 (R u71 Z2018 71) 101),(R u101 (R u71 Z2018 71) 101)⟩,Z3430,(R Z4799 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1210,(R Z5761 u106 106),Z1210,Z1210⟩,⟨Z2423,(R Z7631 u119 119),Z2423,Z2423⟩,Z3729⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1605 u91 91),(R Z6829 u28 28),(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R u56 Z2834 56),(R Z4059 u90 90)⟩,⟨⟨(R u44 Z564 44),(R (R Z5331 u90 90) u107 107),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u44 Z1833 44),Z6987,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z3233 u64 64),Z4375⟩,⟨⟨Z783,(R Z5493 u91 91),Z783,Z783⟩,⟨(R Z2080 u120 120),(R Z7254 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3488,(R Z4866 u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5991 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2463,(R Z7736 u28 28),Z2463,Z2463⟩,Z3789⟩,⟨⟨(R u1 Z392 1),(R (R Z5186 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,Z6861,Z1659,Z1659⟩,(R u57 Z2941 57),(R (R Z4135 u20 20) u84 84)⟩,⟨⟨Z631,(R (R Z5374 u90 90) u106 106),Z631,Z631⟩,⟨(R Z1868 u108 108),Z7034,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3319,Z4486⟩,⟨⟨Z935,(R Z5557 u107 107),Z935,Z935⟩,⟨(R u44 Z2243 44),Z7350,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3563,(R (R Z4919 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4964 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1101 u21 21) u30 30),Z5637,(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u44 Z2267 44),(R Z7486 u80 80),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3617⟩,⟨⟨Z291,(R (R Z5110 u20 20) u84 84),Z291,Z291⟩,⟨(R u85 Z1487 85),Z6713,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2629,Z7780,Z2629,Z2629⟩,Z3874⟩,⟨⟨Z477,Z5247,Z477,Z477⟩,⟨Z1765,(R Z6900 u119 119),Z1765,Z1765⟩,(R u57 Z3031 57),(R Z4195 u91 91)⟩,⟨⟨(R Z699 u80 80),(R Z5432 u91 91),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1976 u118 118),(R Z7128 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3385,(R (R (R Z4752 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5019 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),Z5701,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2390 126),Z7598,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3689⟩,⟨⟨(R u71 Z322 71),(R (R Z5131 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1572,Z6757,Z1572,Z1572⟩,(R u56 Z2683 56),Z3982⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z5276 u106 106),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1818,(R Z6935 u80 80),Z1818,Z1818⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u56 Z2042 56),Z7208,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3446,(R Z4806 u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z5071 u20 20) u84 84),Z88,Z88⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5772 u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2431,(R Z7692 u28 28),Z2431,Z2431⟩,Z3737⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6836,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u56 Z2884 56),(R Z4083 u106 106)⟩,⟨⟨Z586,(R (R Z5343 u90 90) u107 107),Z586,Z586⟩,⟨(R u44 Z1838 44),(R Z6996 u28 28),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R (R Z3258 u119 119) u125 125),Z4391⟩,⟨⟨(R u65 Z840 65),(R Z5512 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2089 57),Z7262,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3498,(R Z4875 u107 107)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5090 u20 20) u84 84) u91 91),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1364 u28 28),(R Z6063 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2488,(R Z7743 u28 28),Z2488,Z2488⟩,Z3826⟩,⟨⟨(R u65 Z421 65),(R Z5200 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1689 65),Z6875,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2947 57),(R (R Z4146 u20 20) u84 84)⟩,⟨⟨(R Z646 u69 69),(R (R Z5382 u90 90) u107 107),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u117 (R u101 Z1903 101) 117),(R Z7043 u28 28),(R u117 (R u101 Z1903 101) 117),(R u117 (R u101 Z1903 101) 117)⟩,Z3328,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z943,Z5571,Z943,Z943⟩,⟨(R u44 Z2247 44),(R Z7396 u119 119),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3569,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4977,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1105 85),(R Z5664 u106 106),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R Z2318 u46 46),(R Z7522 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3632⟩,⟨⟨(R Z296 u69 69),(R (R Z5116 u20 20) u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u126 Z1535 126),Z6731,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2635,(R Z7796 u119 119),Z2635,Z2635⟩,Z3878⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5258 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1782,Z6914,Z1782,Z1782⟩,(R u121 Z3045 121),(R Z4215 u106 106)⟩,⟨⟨Z703,(R Z5436 u91 91),Z703,Z703⟩,⟨(R u7 Z1987 7),(R (R Z7136 u28 28) u119 119),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3412,(R (R (R Z4758 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5040,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5720 u107 107),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2402,Z7605,Z2402,Z2402⟩,Z3708⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1589,(R Z6764 u80 80),Z1589,Z1589⟩,(R u114 Z2706 114),Z4002⟩,⟨⟨Z548,Z5312,Z548,Z548⟩,⟨(R u44 Z1823 44),(R Z6941 u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4319 u91 91)⟩,⟨⟨(R u71 Z748 71),(R (R Z5471 u91 91) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2058,(R Z7238 u28 28),Z2058,Z2058⟩,Z3455,Z4837⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5794 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2449 u107 107),Z7698,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3753⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1643,(R Z6843 u28 28),Z1643,Z1643⟩,(R u56 Z2894 56),Z4119⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5353 u90 90) u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1850,Z7004,Z1850,Z1850⟩,(R (R Z3263 u119 119) u125 125),(R Z4431 u106 106)⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5532 u106 106),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7276,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3505,(R (R Z4908 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z5094 u20 20) u84 84) u91 91),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6103,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z7752 u28 28),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3832⟩,⟨⟨(R u65 Z428 65),(R Z5210 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),Z6885,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2963 121),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨Z652,(R Z5392 u90 90),Z652,Z652⟩,⟨(R u101 (R Z1919 u69 69) 101),Z7060,(R u101 (R Z1919 u69 69) 101),(R u101 (R Z1919 u69 69) 101)⟩,Z3341,(R Z4563 u106 106)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5597,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u44 Z2251 44),(R Z7437 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3575,(R (R Z4942 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4952 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 (R u85 Z1064 85) 117),(R Z5616 u106 106),(R u117 (R u85 Z1064 85) 117),(R u117 (R u85 Z1064 85) 117)⟩,⟨(R u44 Z2256 44),(R (R Z7451 u28 28) u80 80),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3594⟩,⟨⟨Z268,(R (R Z5102 u20 20) u84 84),Z268,Z268⟩,⟨(R (R Z1471 u21 21) u30 30),(R Z6411 u28 28),(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7766 u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3860⟩,⟨⟨Z452,(R Z5220 u91 91),Z452,Z452⟩,⟨(R Z1738 u50 50),(R Z6891 u28 28),(R Z1738 u50 50),(R Z1738 u50 50)⟩,Z3018,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5420 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1950 u46 46),(R Z7075 u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3357,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4992 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1128 u118 118),(R Z5672 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u101 Z2332 101),(R Z7588 u28 28),(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3645⟩,⟨⟨(R u7 Z314 7),(R (R Z5122 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1547 u90 90),Z6741,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2662 u113 113) u119 119),Z7824,(R (R Z2662 u113 113) u119 119),(R (R Z2662 u113 113) u119 119)⟩,Z3883⟩,⟨⟨Z514,Z5266,Z514,Z514⟩,⟨Z1791,Z6923,Z1791,Z1791⟩,(R (R Z3093 u28 28) u64 64),Z4251⟩,⟨⟨(R u7 Z713 7),(R Z5447 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2010 71),(R Z7166 u119 119),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3425,(R (R Z4766 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5061 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 Z1197 56),(R (R Z5754 u106 106) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2418,Z7625,Z2418,Z2418⟩,Z3725⟩,⟨⟨(R u7 Z335 7),(R (R Z5147 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1602 u91 91),(R Z6808 u28 28),(R Z1602 u91 91),(R Z1602 u91 91)⟩,(R u56 Z2830 56),Z4042⟩,⟨⟨Z557,(R (R Z5326 u90 90) u91 91),Z557,Z557⟩,⟨(R u44 Z1829 44),Z6969,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z3211,(R Z4343 u91 91)⟩,⟨⟨Z774,(R (R Z5480 u91 91) u107 107),Z774,Z774⟩,⟨(R Z2077 u120 120),(R Z7248 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3471,Z4848⟩⟩,⟨⟨⟨Z141,(R (R (R Z5080 u20 20) u84 84) u90 90),Z141,Z141⟩,⟨(R u121 Z1280 121),(R Z5816 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,Z7725,Z2454,Z2454⟩,Z3762⟩,⟨⟨(R Z386 u80 80),(R (R Z5173 u20 20) u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1656 u80 80),Z6856,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R u56 Z2903 56) u64 64),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨Z625,(R Z5368 u90 90),Z625,Z625⟩,⟨Z1860,(R Z7021 u119 119),Z1860,Z1860⟩,(R u126 Z3303 126),Z4467⟩,⟨⟨(R u114 Z909 114),(R Z5550 u106 106),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u44 Z2198 44),(R Z7302 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3533,(R (R Z4913 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4957 u91 91) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,Z5625,Z1088,Z1088⟩,⟨(R u44 Z2260 44),(R Z7472 u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3614⟩,⟨⟨Z287,(R (R (R Z5106 u20 20) u84 84) u107 107),Z287,Z287⟩,⟨Z1476,Z6513,Z1476,Z1476⟩,⟨Z2619,Z7771,Z2619,Z2619⟩,Z3866⟩,⟨⟨Z459,Z5236,Z459,Z459⟩,⟨(R u114 Z1754 114),Z6896,(R u114 Z1754 114),(R u114 Z1754 114)⟩,(R u57 Z3022 57),(R (R Z4186 u20 20) u84 84)⟩,⟨⟨Z686,(R Z5424 u91 91),Z686,Z686⟩,⟨(R u101 Z1957 101),Z7102,(R u101 Z1957 101),(R u101 Z1957 101)⟩,Z3376,(R Z4741 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5005,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),Z5685,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2377 126),(R Z7594 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3672⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1560,Z6753,Z1560,Z1560⟩,⟨(R u56 Z2671 56),Z7846,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3923⟩,⟨⟨Z520,(R Z5270 u106 106),Z520,Z520⟩,⟨(R Z1815 u107 107),Z6929,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R Z3120 u108 108) u122 122),(R Z4267 u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z5454 u91 91) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2021 71),(R Z7195 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3441,(R Z4800 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5065 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1222,(R Z5763 u106 106),Z1222,Z1222⟩,⟨Z2425,(R Z7688 u28 28),Z2425,Z2425⟩,Z3732⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1606,Z6831,Z1606,Z1606⟩,(R Z2851 u53 53),(R Z4063 u91 91)⟩,⟨⟨Z574,(R Z5332 u90 90),Z574,Z574⟩,⟨(R u44 Z1835 44),Z6989,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R Z3234 u64 64),Z4379⟩,⟨⟨Z784,(R Z5508 u91 91),Z784,Z784⟩,⟨(R Z2081 u120 120),(R (R Z7256 u28 28) u119 119),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3489,(R Z4867 u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z5087 u20 20) u84 84) u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6001,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2472 44),(R Z7738 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3818⟩,⟨⟨(R u1 Z398 1),(R (R Z5192 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1663 1),Z6864,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2943 57),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨Z632,(R (R Z5375 u90 90) u106 106),Z632,Z632⟩,⟨(R Z1869 u108 108),(R Z7035 u119 119),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3323,(R Z4515 u106 106)⟩,⟨⟨(R Z938 u20 20),(R Z5558 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z2244 44),(R Z7360 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3564,(R (R Z4920 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4965 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1102 u30 30),Z5652,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u44 Z2268 44),(R Z7491 u28 28),(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3618⟩,⟨⟨Z293,(R (R Z5113 u20 20) u84 84),Z293,Z293⟩,⟨(R u85 Z1490 85),Z6714,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2630,(R Z7781 u119 119),Z2630,Z2630⟩,Z3875⟩,⟨⟨(R Z487 u90 90),(R Z5248 u106 106),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1771,(R Z6907 u28 28),Z1771,Z1771⟩,(R u57 Z3032 57),Z4199⟩,⟨⟨(R Z700 u80 80),(R (R Z5433 u91 91) u106 106),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1977,(R Z7130 u28 28),Z1977,Z1977⟩,Z3386,(R (R Z4755 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5022 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5709 u106 106),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u126 Z2394 126),Z7600,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3691⟩,⟨⟨(R u71 Z327 71),(R (R Z5133 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1581,Z6759,Z1581,Z1581⟩,(R u114 Z2694 114),Z3983⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5280 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1819,(R (R Z6936 u28 28) u80 80),Z1819,Z1819⟩,(R u62 (R u57 Z3130 57) 62),(R Z4283 u90 90)⟩,⟨⟨(R u71 Z742 71),(R (R Z5465 u91 91) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u56 Z2044 56),(R Z7217 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3451,(R Z4812 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5072 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1232 u120 120),(R Z5782 u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2435,(R Z7694 u28 28),Z2435,Z2435⟩,Z3739⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6839 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u56 Z2885 56),(R Z4087 u107 107)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5344 u90 90),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1845,(R Z6998 u28 28),Z1845,Z1845⟩,(R (R Z3259 u119 119) u125 125),Z4419⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5514,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u57 Z2095 57),Z7265,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3500,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨Z189,(R (R (R Z5091 u20 20) u84 84) u91 91),Z189,Z189⟩,⟨(R Z1365 u28 28),Z6083,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2501 u108 108),(R Z7746 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3829⟩,⟨⟨(R u65 Z422 65),(R Z5203 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6876,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2948 57),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R Z647 u69 69),(R (R Z5383 u90 90) u107 107),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u117 (R u101 Z1905 101) 117),Z7046,(R u117 (R u101 Z1905 101) 117),(R u117 (R u101 Z1905 101) 117)⟩,Z3333,(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5586,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u44 Z2248 44),(R (R Z7413 u28 28) u80 80),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3570,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4978,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1107 85),(R Z5665 u106 106),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R (R Z2319 u37 37) u46 46),(R Z7526 u28 28),(R (R Z2319 u37 37) u46 46),(R (R Z2319 u37 37) u46 46)⟩,Z3635⟩,⟨⟨(R Z297 u69 69),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u126 Z1536 126),Z6732,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2647,Z7798,Z2647,Z2647⟩,Z3879⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5259 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1787,(R Z6916 u119 119),Z1787,Z1787⟩,(R u121 Z3046 121),(R Z4218 u107 107)⟩,⟨⟨(R Z704 u80 80),(R Z5441 u91 91),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u7 Z1995 7),Z7145,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3413,(R (R (R Z4759 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5056,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5723 u107 107),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2404,Z7613,Z2404,Z2404⟩,Z3710⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1594,(R (R Z6783 u28 28) u80 80),Z1594,Z1594⟩,(R (R Z2717 u84 84) u120 120),(R Z4010 u106 106)⟩,⟨⟨(R u44 Z550 44),(R (R Z5313 u90 90) u91 91),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1825,(R (R Z6945 u80 80) u119 119),Z1825,Z1825⟩,(R u126 Z3202 126),(R (R Z4331 u91 91) u106 106)⟩,⟨⟨(R u71 Z749 71),(R (R Z5472 u91 91) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2061,Z7239,Z2061,Z2061⟩,Z3456,(R Z4839 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5797 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2450 u107 107),Z7700,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3754⟩,⟨⟨(R u71 Z364 71),(R (R Z5165 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1650,(R Z6845 u28 28),Z1650,Z1650⟩,(R u56 Z2897 56),(R (R Z4121 u20 20) u84 84)⟩,⟨⟨Z599,(R (R Z5354 u90 90) u107 107),Z599,Z599⟩,⟨Z1851,Z7006,Z1851,Z1851⟩,(R u126 Z3291 126),(R Z4434 u107 107)⟩,⟨⟨Z864,(R (R Z5542 u106 106) u107 107),Z864,Z864⟩,⟨(R u44 Z2151 44),Z7285,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3506,(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z6151,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z7753 u28 28) u119 119),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3833⟩,⟨⟨(R u65 Z430 65),(R Z5211 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6886 u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R Z4158 u20 20) u84 84)⟩,⟨⟨Z653,(R Z5395 u90 90),Z653,Z653⟩,⟨Z1924,Z7061,Z1924,Z1924⟩,Z3351,(R Z4587 u106 106)⟩,⟨⟨(R Z969 u91 91),(R (R Z5608 u106 106) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u44 Z2252 44),(R Z7439 u80 80),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3579,(R (R Z4943 u90 90) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22989 ok22989)
