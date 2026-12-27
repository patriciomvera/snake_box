import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s9521 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 101166076002340) (lf 77978150488493595035746308)) (node (lf 162730942472228) (lf 327691) (lf 162730942472228) (lf 162730942472228)) (node (lf 7449862223) (lf 1116994970222805032) (lf 7449862223) (lf 7449862223)) (node (lf 7449960551) (lf 12483067962) (lf 7449960551) (lf 7449960551))) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 11215908654132681343016) (lf 1008906378532012056) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122610245066907) (lf 819240) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056439) (lf 7114358860) (lf 2056439) (lf 2056439))) (node (node (lf 120407060603027) (lf 3457381) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925158) (lf 1035951066443415576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555735073) (lf 11543543852) (lf 53332555735073) (lf 53332555735073)) (node (lf 16577781943) (lf 126458467762266) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476983971) (lf 3473785) (lf 11476983971) (lf 11476983971)) (node (lf 12685107357) (lf 94561490010152) (lf 12685107357) (lf 12685107357)) (node (lf 1603345246266892324) (lf 15435874356) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 893021) (lf 765694402843820044) (lf 893021) (lf 893021)))) (node (node (node (lf 188423) (lf 3408169) (lf 101166210220070) (lf 188423)) (node (lf 12483657899) (lf 3489988632) (lf 12483657899) (lf 12483657899)) (node (lf 1794259) (lf 6711509032) (lf 1794259) (lf 1794259)) (node (lf 13503516619794991923246) (lf 105559827857472) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10470203538) (lf 3547567) (lf 10470203538) (lf 10470203538)) (node (lf 12550856883) (lf 105559827677208) (lf 12550856883) (lf 12550856883)) (node (lf 6510321755) (lf 94563771777068) (lf 6510321755) (lf 6510321755)) (node (lf 1126035161941164210) (lf 119853479051350) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 18143888236565) (lf 3457383) (lf 18143888236565) (lf 18143888236565)) (node (lf 12886417590) (lf 819224) (lf 12886417590) (lf 12886417590)) (node (lf 12986944727638820388896) (lf 12214255668) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1693419988264583256) (lf 126458870415456) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 55528357437477) (lf 3219847) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356244535) (lf 94564711235624) (lf 35738356244535) (lf 35738356244535)) (node (lf 109412288176133265261609002) (lf 100061330112566) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 17249018081) (lf 738672808166719510) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9961593105864873558022) (lf 3375413) (lf 12348751920) (lf 9961593105864873558022)) (node (lf 24741897609229) (lf 94561490010136) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 6711590952) (lf 52232641372183) (lf 52232641372183)) (node (lf 202317387923504) (lf 123158187999296) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 12215050386) (lf 3375457) (lf 12215050386) (lf 12215050386)) (node (lf 1387172460461703204) (lf 7114162200) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826911) (lf 864785693166534700) (lf 1826911) (lf 1826911)) (node (lf 2023543) (lf 15033172054) (lf 2023543) (lf 2023543))) (node (node (lf 6375612447) (lf 3457393) (lf 6375612447) (lf 6375612447)) (node (lf 16644571321) (lf 85765396955164) (lf 16644571321) (lf 16644571321)) (node (lf 6778806339) (lf 622644) (lf 6778806339) (lf 6778806339)) (node (lf 16712122552) (lf 136347495776356) (lf 16712122552) (lf 16712122552))) (node (node (lf 1409189) (lf 3441021) (lf 1409189) (lf 1409189)) (node (lf 175926223028272) (lf 5771788328) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315742765) (lf 12214517814) (lf 7315742765) (lf 7315742765)) (node (lf 3326211) (lf 10067050518) (lf 3326211) (lf 3326211)))) (node (node (node (lf 14161191059) (lf 3522869) (lf 720976) (lf 14161191059)) (node (lf 3288719401) (lf 123151745187864) (lf 3288719401) (lf 3288719401)) (node (lf 66526963769369) (lf 123152013983784) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007715) (lf 6711590988) (lf 1007715) (lf 1007715))) (node (node (lf 10330573015638421454868) (lf 3514795) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11437512784544503578662) (lf 119853479051288) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 1008900881242652716) (lf 1843297) (lf 1843297)) (node (lf 7986798647) (lf 868438) (lf 7986798647) (lf 7986798647))) (node (node (lf 53328528777241) (lf 3375481) (lf 53328528777241) (lf 53328528777241)) (node (lf 9224227824150620029082) (lf 774704904525938716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007331) (lf 123152013983796) (lf 15504007331) (lf 15504007331)) (node (lf 1007675) (lf 16643981418) (lf 1007675) (lf 1007675))) (node (node (lf 15436529831) (lf 6711083015) (lf 15436529831) (lf 15436529831)) (node (lf 140750441906360) (lf 426024) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693645) (lf 12214681654) (lf 7315693645) (lf 7315693645)) (node (lf 3162383) (lf 393248) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335443) (lf 3244315) (lf 90165859631140) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 868359) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223437) (lf 105559827677224) (lf 6510223437) (lf 6510223437)) (node (lf 7449960527) (lf 136351925076026) (lf 7449960527) (lf 7449960527))) (node (node (lf 29139004497941) (lf 3408193) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 100062269456408) (lf 3691421747) (lf 3691421747)) (node (lf 137453853434066) (lf 868392) (lf 137453853434066) (lf 137453853434066)) (node (lf 2023651) (lf 819276) (lf 2023651) (lf 2023651))) (node (node (lf 120409073885339) (lf 3506533) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925142) (lf 123152416636952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287299617) (lf 1116987273641803820) (lf 53332287299617) (lf 53332287299617)) (node (lf 2039929) (lf 14630600794) (lf 2039929) (lf 2039929))) (node (node (lf 8338730055520019054755) (lf 3506553) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953559213) (lf 864785690750451752) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 868404) (lf 61029808136231) (lf 61029808136231)) (node (lf 1711434936395595868) (lf 82466593488908) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 319495) (lf 3457321) (lf 101166210482214) (lf 319495)) (node (lf 1417261) (lf 5771690008) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 7114162216) (lf 1728659) (lf 1728659)) (node (lf 7449747505) (lf 12885606464) (lf 7449747505) (lf 7449747505))) (node (node (lf 47832447000599) (lf 3490125) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 12885426200) (lf 12282388643) (lf 12282388643)) (node (lf 6241869901) (lf 1008900880973856812) (lf 6241869901) (lf 6241869901)) (node (lf 991349) (lf 119853881704534) (lf 991349) (lf 991349))) (node (node (lf 12617752730) (lf 3441003) (lf 12617752730) (lf 12617752730)) (node (lf 136352328261814) (lf 868376) (lf 136352328261814) (lf 136352328261814)) (node (lf 2097377) (lf 105558217064500) (lf 2097377) (lf 2097377)) (node (lf 206716307144792) (lf 15033253984) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 55528894308389) (lf 3375485) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691405495) (lf 1116987273641295912) (lf 106115691405495) (lf 106115691405495)) (node (lf 893035) (lf 981884780365398070) (lf 893035) (lf 893035)) (node (lf 17249018049) (lf 765694403246637078) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1812127763) (lf 3391797) (lf 1507376) (lf 1812127763)) (node (lf 26941055082509) (lf 1008900880973791256) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769431) (lf 704552) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007735) (lf 12885721152) (lf 1007735) (lf 1007735))) (node (node (lf 1491095) (lf 3408225) (lf 1491095) (lf 1491095)) (node (lf 1387172460461703188) (lf 622616) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034775) (lf 9150449846254446313516) (lf 53332690034775) (lf 53332690034775)) (node (lf 8121147495) (lf 819286) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (node (lf 11585104751532957909018) (lf 85768618180636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778806307) (lf 6711590964) (lf 6778806307) (lf 6778806307)) (node (lf 17181909176) (lf 868452) (lf 17181909176) (lf 17181909176))) (node (node (lf 56628540153895) (lf 3506557) (lf 56628540153895) (lf 56628540153895)) (node (lf 175926223028256) (lf 123151745187880) (lf 175926223028256) (lf 175926223028256)) (node (lf 893029) (lf 119858981978166) (lf 893029) (lf 893029)) (node (lf 3482023) (lf 999889283538255904) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10403111059) (lf 3359031) (lf 14898937936) (lf 10403111059)) (node (lf 3288703017) (lf 6711312408) (lf 3288703017) (lf 3288703017)) (node (lf 104576584825608357357961290) (lf 1117015860944044072) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007667) (lf 704588) (lf 1007667) (lf 1007667))) (node (node (lf 1261056276323049494) (lf 3375461) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 11437512784544503578646) (lf 119853881704472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690018385) (lf 123156845821996) (lf 53332690018385) (lf 53332690018385)) (node (lf 7986667575) (lf 16643981398) (lf 7986667575) (lf 7986667575))) (node (node (lf 53330676293657) (lf 3408249) (lf 53330676293657) (lf 53330676293657)) (node (lf 9224218816401005428890) (lf 85768618278940) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1603345246266892386) (lf 15033172020) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 2056411) (lf 11006861348) (lf 2056411) (lf 2056411))) (node (node (lf 26940786663461) (lf 6711083019) (lf 26940786663461) (lf 26940786663461)) (node (lf 56630687948871) (lf 100062269456424) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693613) (lf 136351656640566) (lf 7315693613) (lf 7315693613)) (node (lf 3293455) (lf 655392) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1327250) (lf 3178785) (lf 999889283538616356) (lf 1327250)) (node (lf 102815948431523) (lf 868363) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 1116998268757737512) (lf 6107619411) (lf 6107619411)) (node (lf 7449960495) (lf 105559827775552) (lf 7449960495) (lf 7449960495))) (node (node (lf 29138736029701) (lf 3440961) (lf 29138736029701) (lf 29138736029701)) (node (lf 3959857203) (lf 100062672109592) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331868826) (lf 16643981352) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023635) (lf 868428) (lf 2023635) (lf 2023635))) (node (node (lf 119857237680274) (lf 3539301) (lf 119857237680274) (lf 119857237680274)) (node (lf 9076653868811560468630) (lf 15033171992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517712) (lf 11543593004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1693419988264583256) (lf 136354072559706) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1351717) (lf 3539321) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 94563771711528) (lf 12953559197) (lf 12953559197)) (node (lf 13208400242012121219142) (lf 16643981364) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 1941693) (lf 6272631657866327261206) (lf 1941693) (lf 1941693)))) (node (node (node (lf 221195) (lf 3309867) (lf 101166210727974) (lf 221195)) (node (lf 26941055131685) (lf 6711214104) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 136347495530536) (lf 14698569875) (lf 14698569875)) (node (lf 202317522370640) (lf 119859653066816) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 84023517438318590189256710) (lf 3359067) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 5771984920) (lf 12550824099) (lf 12550824099)) (node (lf 6510321741) (lf 1116987273641361452) (lf 6510321741) (lf 6510321741)) (node (lf 958565) (lf 14630469718) (lf 958565) (lf 958565))) (node (node (lf 12617752724) (lf 3342703) (lf 12617752724) (lf 12617752724)) (node (lf 16644513974) (lf 16643981336) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 1008911876090232884) (lf 6913040483) (lf 6913040483)) (node (lf 17181909238) (lf 136354475212896) (lf 17181909238) (lf 17181909238))) (node (node (lf 55528894341157) (lf 3391869) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819316918) (lf 11543085096) (lf 12819316918) (lf 12819316918)) (node (lf 7315742821) (lf 100062269718582) (lf 7315742821) (lf 7315742821)) (node (lf 17248821441) (lf 101165136805910) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134659219) (lf 3424565) (lf 122052099637296) (lf 10134659219)) (node (lf 3288719403) (lf 94564711235608) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348761) (lf 119853881704488) (lf 53332287348761) (lf 53332287348761)) (node (lf 974947) (lf 126456722931776) (lf 974947) (lf 974947))) (node (node (lf 18143619768341) (lf 3440993) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363716796102272647188) (lf 6711590936) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15034212570) (lf 94564711497772) (lf 15034212570) (lf 15034212570)) (node (lf 8121147479) (lf 126450951569494) (lf 8121147479) (lf 8121147479))) (node (node (lf 35736342749209) (lf 3359091) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015911211163) (lf 10469310492) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 704564) (lf 7181492323) (lf 7181492323)) (node (lf 1007723) (lf 16643981412) (lf 1007723) (lf 1007723))) (node (node (lf 56628540137507) (lf 3539325) (lf 56628540137507) (lf 56628540137507)) (node (lf 175926222913568) (lf 6711312424) (lf 175926222913568) (lf 175926222913568)) (node (lf 893005) (lf 123157516910646) (lf 893005) (lf 893005)) (node (lf 3514795) (lf 11006148640) (lf 3514795) (lf 3514795)))) (node (node (node (lf 14161240211) (lf 3522871) (lf 14898937944) (lf 14161240211)) (node (lf 4362477613) (lf 426008) (lf 4362477613) (lf 4362477613)) (node (lf 104576584825608357357895706) (lf 15033172008) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 811059) (lf 14630469708) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 3391845) (lf 1269787) (lf 1269787)) (node (lf 11437512780695877238806) (lf 14630469656) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690018337) (lf 94565114347564) (lf 53332690018337) (lf 53332690018337)) (node (lf 16712130791) (lf 123159932829786) (lf 16712130791) (lf 16712130791))) (node (node (lf 10625756950164884652056) (lf 3424633) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953559227) (lf 10469802012) (lf 12953559227) (lf 12953559227)) (node (lf 13134604257418382426148) (lf 136347495727156) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 2056379) (lf 12349038640) (lf 2056379) (lf 2056379))) (node (node (lf 1333091880732508196) (lf 6711214091) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 58829979623499) (lf 12214255656) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 1116994970222952506) (lf 7315497005) (lf 7315497005)) (node (lf 3227927) (lf 720928) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 2483200005) (lf 3211559) (lf 999889283538681892) (lf 2483200005)) (node (lf 11544125602) (lf 94560953106456) (lf 11544125602) (lf 11544125602)) (node (lf 5839151171) (lf 12885426216) (lf 5839151171) (lf 5839151171)) (node (lf 61030076833871) (lf 12885524544) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10537312403) (lf 3522881) (lf 10537312403) (lf 10537312403)) (node (lf 3959873587) (lf 12482723864) (lf 3959873587) (lf 3959873587)) (node (lf 137453652033690) (lf 864785690750517292) (lf 137453652033690) (lf 137453652033690)) (node (lf 2023603) (lf 16643981388) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 3359079) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 7114358808) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944728738600452128) (lf 100061329932340) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 206716307161204) (lf 15033204832) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 1008900880973791272) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219110) (lf 105565330604086) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 140754267504828) (lf 738672805482364950) (lf 140754267504828) (lf 140754267504828)))) (node (node (node (lf 352267) (lf 3178801) (lf 999890383050309670) (lf 352267)) (node (lf 26941055131661) (lf 327704) (lf 26941055131661) (lf 26941055131661)) (node (lf 1720468) (lf 622632) (lf 1720468) (lf 1720468)) (node (lf 202317522370608) (lf 1008911876358930496) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1237138) (lf 3318163) (lf 1237138) (lf 1237138)) (node (lf 12550824083) (lf 6711509016) (lf 12550824083) (lf 12550824083)) (node (lf 6241755165) (lf 11543150636) (lf 6241755165) (lf 6241755165)) (node (lf 958517) (lf 123152416637014) (lf 958517) (lf 958517))) (node (node (lf 4228128799) (lf 3408241) (lf 4228128799) (lf 4228128799)) (node (lf 136352328261814) (lf 774704900767809564) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 105559827677236) (lf 7181475939) (lf 7181475939)) (node (lf 140754200477880) (lf 15435874404) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1351842) (lf 3416479) (lf 1351842) (lf 1351842)) (node (lf 1581121) (lf 105557411659816) (lf 1581121) (lf 1581121)) (node (lf 7315742797) (lf 100062672371766) (lf 7315742797) (lf 7315742797)) (node (lf 3195139) (lf 12349259798) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10403094675) (lf 3473717) (lf 14898937926) (lf 10403094675)) (node (lf 4228243495) (lf 5100699672) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882073) (lf 14630469672) (lf 66526426882073) (lf 66526426882073)) (node (lf 974899) (lf 136352327729216) (lf 974899) (lf 974899))) (node (node (lf 48929945346069) (lf 3490145) (lf 48929945346069) (lf 48929945346069)) (node (lf 1387172460461588500) (lf 704536) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1835231) (lf 94565114150956) (lf 1835231) (lf 1835231)) (node (lf 8121147447) (lf 15435874390) (lf 8121147447) (lf 8121147447))) (node (node (lf 35736342732825) (lf 3252619) (lf 35736342732825) (lf 35736342732825)) (node (lf 9224227824150620029098) (lf 774704901304713244) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181459523) (lf 14630469684) (lf 7181459523) (lf 7181459523)) (node (lf 1007707) (lf 136354877866086) (lf 1007707) (lf 1007707))) (node (node (lf 88859811084653856798556166) (lf 3383707) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922748) (lf 136347495333928) (lf 140750441922748) (lf 140750441922748)) (node (lf 892973) (lf 12214632502) (lf 892973) (lf 892973)) (node (lf 3547567) (lf 11140382752) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220629) (lf 3391803) (lf 14899069022) (lf 1220629)) (node (lf 4362477609) (lf 100061329932312) (lf 4362477609) (lf 4362477609)) (node (lf 104576584816600607743361050) (lf 136347495727144) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 111830139851395718072385586) (lf 15033172044) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590831888008332066826) (lf 3424613) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091751) (lf 123152013983768) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332689952801) (lf 1116987273641754668) (lf 53332689952801) (lf 53332689952801)) (node (lf 16712130743) (lf 14630551642) (lf 16712130743) (lf 16712130743))) (node (node (lf 2617548835) (lf 3449251) (lf 2617548835) (lf 2617548835)) (node (lf 12685107373) (lf 136349911810076) (lf 12685107373) (lf 12685107373)) (node (lf 1603345245797105700) (lf 819252) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 1007725) (lf 738672804676943884) (lf 1007725) (lf 1007725))) (node (node (lf 162730472685604) (lf 327687) (lf 162730472685604) (lf 162730472685604)) (node (lf 12249124504285802504266) (lf 102261292744744) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1941676) (lf 123157785346106) (lf 1941676) (lf 1941676)) (node (lf 3408153) (lf 14898937888) (lf 3408153) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p9521 : Prog := (q (q (ReplayFast.packedGroup 6 0x63211dc0a7037503e60f680e501f105c611d81c68127045c144408d812602341f040238056008a0afc06b035e057a0b7c06b05c9024e04683e501260faa01cc17902de0f4a011c023007205c4126418d820606320ccc19908490ade0b9804a818706fc00d80c284af039407b4091828604ec1f9408f86ee0e4c0748380811b023c048808d07c5023e1ef808f07cd092e17782d70605047e0b7811e810704b4041414982060522059c269047e09140cb80b2833b0784025403f8496067401f41e585e60d64034832a835306a416d833883730674058412582da06e206dc2b7058901760aa818100b901f612b807c810b021406d404b80d608c200cc1e50095005e00b801902490d1618f82f700da0baa173c06700d20d720fbc1f7041d034e05380d2848f07b40a5418983d2052a080c10103110026004800b017908c612381950461091e12381c684d305b413442d1825607c2135c16b04d508f6072804c821b04b411e4041821a0104093407d80ce01f2013c421000a009c08742b7857a04cc15b42b580da0d12144c02b07d908d60de82348483044c1204267847a0eca120c119056908f60d58266823f0754095811e84630b9c0ae40b7816e05720fcc3c3075a053c0da81f9062d07fe024825482bf07c4114842f016206740ae40ff81fa03fa05bc241016d02560af81ca801f0254007415f847a057a041c103010506e60ea82d082f701a41444171842607fa0a2c15503720604039816681af05c40bd40bf813e085a030c061017e035a09fc09d031d04860ea83d8805b048410c80b10336065c016405d80ba071a08ec41907fa04fc20e40af82520514118811c815b02b40578004847304b411c4343835e10aa090c2650241047e10e822d023d08960b58224834b06940e6433d80ce09da112c1770685030611280eb01810cde08983b8848f109412d819d049505860368177048e0584173c197009106a6036806b05cd05660e0815903510cd6036806b05d50c6618c8129025a0e7218cc39f02560ef2171c1b507590b6e033831885b30f1c09683a2847f05b411f826885af01b403582e285a310b413442cf829a06cc21240c180c2030213bc0a3016105c60b6817082fb037405480eb01b105ee0be817b02f20cda0bec33d02fa0e820b8c17102de0cd20fec06b03f909d600b802881e703a40794267836a099a139c0a3016909c60da83b284df053c0174231845a08c2136c1b506a902ce10c80b281e703cc211426b82e60f42133c113005908be0b98266805f05cc117401b803600ba11cc1030289030605480c0845f01ac0ae4217832208e40e5408782d605d40b983a080c30184043420d841a085c16b806b05b1085e033806905b5083616782d300da0b42105c1b3029a09ac0e34083845e0522007c083041a003a05bc261039501fe05b8073042e082c03f4255829e05b40ae424b842602c20b0c06d02f605820b1c09f01e9014e125804984aa02c201ac41702c6107a009c0dd01ed00360298013009200d4006422581ba0892135c25b0392056a134c14f02b5099e133824102ba06540ce81c7086202d2133c21704c202d40cb81c684bf093c0c84215835e085212ec15d04ab090410b42538146008c059424d814602ca10ac215040908060db81fb835609aa0ddc1bb040102ee0db80ba83ef08640fd40bb817607140fb826483f709940e3400f801e02540fd424b82e607f2123c161047f08f40e3415f829e057202ec05d02bd08ee0c7823983e60982117c237045d089607580a901ad07f60a6815c83c7091c11d40f3844a03ca090c1e30326071202ec251049500b612e81c4803b048400e401180220172006c02d03fa00320b4c42d02b9057e0ea8168823b075c08e403f835a057a006c00d007d01de0058076805b002401640ff820603fa05ac1af016902ce0d780b2816f06bc05b40b1835e02c20e3c1ab038d034e0ec80d2839706ac0e54161835a05820adc1ad02b505760d6815c8453097c11f401184ce0042113c229044d08661148218846f08e411b422b847208aa124c253049109061298240833f09dc0cf424784ee091a110c221049907be13481ee83c709d40f1422f84e6078a0f8c27103c5067e12a819e800307c400041ef83de0002102c1af0409080e0de81cc81b3077406c412583b60492093c1db024d048e0ed812281af077406b41f980d61092008c1f9002107f60fe8202841b08bc1064083801e020a10fc26f043d0896128822484d7071c12ec1e304b609bc1364257842e082e129820a802b0054018425184be09720fdc1fb0021083e0d780a50165081605280b083fb095c0fe405d840a0172050c0a10022083c13381f883e707cc128421d84d6078a0fbc1f7043910c612d821384de084a119c109021d051e0f18147046609b20e7c1bf03d6031c0e7421b84ee086a119c26f046510ae059821583c610ac10a4201805602ea0fac1f5040108b613b822c885f097c10a423583d207320e9c1c5028a097412f823481bf07a40e9406f8052000c03740db83ba037c06d442d83c608fc215c25f04e110a60de81d0884f03940f344258356071c0ae823d84b60726137823c823f075c09580fd023d01160d581b5022e072200ec01d0089108e0d581b7039110860858004823704a40eb8133020a046a07fc175025a03fa0e2c1ab0389) (ReplayFast.packedGroup 6 0x19c03480b306a901a601480110212076c06283b480cf045c0da829d03ee0a9a008c06900ce04ac0088117073500461588011055901a6033812b0745019e03382e3047e0eac08b82ba80cf0ea408b82b880c30fd41fb807b07f1002e0a6800b00d6097202ac12d02bd00fe0e4806b007d006e030801a80a701ac04f808103720822028c173035a07c201cc03900cd01360b9806b02be066c029400f80e20154028800f009a0584047809d01360bba026c05500a205cc007804d00e20344200809f04620c9a026c23105c1003e02a800f00d2027404f80510122096c0e48269009902460e381b505c901a6048805100aa01a40b0816e8123014402a80d10072045c208406985e201a41944067852a0a6c033828c80a30144068841280ab01c402a8075011f034420040218042050c08e408b881a102c0c5840880fb0acc08182c480eb0d1403a82e7066a0cb203ac31f05ce0cfa036c09b00e601f419e405180a20c0c04d8330801f003c125834f00ce0cc202fc407082a01ec2074051813e0274174404f83ae051a026c2b506c500e601c828700d60a42025c0a901d6030c0be404781221012022c3cd025a0e9a01cc06d02f500c60008006805b06840f34029805201141d14029808a017a012c17300ea0d42010c1310275005e00b82328003011c016808b0052012c000830f05120e92000c03901de0004140827f063a0c8c02781030396085c130826303e608dc0c68239029206140c18051014100060358001029e09542128243048a065c0da822b043202d400f823305c603fc1d8400180d60b3c0ce83cb05060a14081822f00620b2c0e580b7042e00840128261032a05440a9809903e6074c000818d04420402025c3a303660f1c16c803904cd00a6014804b064600441894045808a011a025c047056e00a2022c17300960c3c16a8323025e0492014c04700ee00a41c082c90766011412d8213009901de1d1805f807206cc02f827103f501d6025830e809b083c00f823c8053070c0148092808f0d7c1b1826d047d00a6075802880630cdc026402d805a00c406b816100960bb2018c02d01ae0be41a882c7048e0d6c0968031008e07ea016c0d706be0c841a08067048e0f1c16c82410059006e054801b01b1015e13a810e80ab0bac04f809b0665013e08c8113051501361d781170585011e0ca803b835a05a201bc3b3022e0b22006c109024d001e003800d006e0a9408b836e806f00341658007001a06dc0e18015038e096c10980cb06c6093401b83ee802306d411f400d8022003414f81b5047e0a8a008c007001a045c0ea82f3068e05b41b4809702560dac119801f0165003600681b7038e096c10981c904a206ac14e824d003e08cc13482af02ea0ae2006c007022e06dc006823f06a500360db81c704b6084c12881ab049a08fc00f8399046605d41d44007800e0de40038363036e071412d8213000e003400583d2801b06dc0e2825b0426001c043824d003e09440d5830b03ca08cc18a400b80d609da003c007001a0d240058376801b072c12d81c904d20bea005c14f02da01ac05b40078076001c1648055036e0714132822704b6084c005809f00ae0b72005c2d304a60bd2003c03b00ea011c0038139036e0714132822704c207cc0068159001609e413d809f02c6063c078804f030a060c008400d80ea00ec0db81c504ca089c12c821b04b6087c1098251009a003404f808f01e100360d582ff05ea0c2405380e901a603cc107823b02ea0032026c1c3019e038403b824d003e013203bc07706a501d601d80558552070c0678077071100ee0db80bd0389001e01d8007036e0714132822703aa0564005820100aa0afc05f805d8282058a02ac04b053204b414b400b836e071412d81c904d20a32003c007007606dc0e28265044e096c0e4809f01ea016c13483c6800f00ec06681b7038a06ac13e831105ea002c003403b807606dc0e2825b039201540ea80cd071205ac086838504de0d2a02ac38f04de0d3201dc1b7038a096c0e482690605003e16b824b00d20c9a005c02b0846096410d823b04c607d413081f3049206dc0aa80c7027e01740c0817102ce002c03a800f00aa00ea063c155030e03ec0b2400784b6084c12c8277000e0932018c193006101760b5805c8187031c061403183be0662004c1d90429001e003821b014600240ea8030819b072c05ec25b039209a204bc1ab03e207ec1148195036a06dc0ad836c8127033407c4077802a024a018c0210061017e1d1812f05b900c610d802b037602f402f809700ee081c0f78157020e067a00ac031002a042c08742f386da045c15141ed83da109a168c1d5064505d60ba81e4818b02ac013401b80360312020c1db021202ac0208004810705d404141b383aa0f4a014c1ed04ad008e02c81150045005e00b8028828f04cc0a34095846202541b1405780ae03d209fc181027d05c60d981708373072410981b9005d05c60b5818102e107960eb82d0835306a40f2414387fe050c20d42eb85d60274182405d8366017216dc1d9070504ee16d83fb0276047216dc13d02390b1e034806b065d04960d68124851305b402540bb82e6057a006c00d0175034e07480d282ef029403581fe82b305cc0b582c6827f05dc09f402d835e00b2055c0ab02b105260968148847703a411d418d82ea)) (q (ReplayFast.packedGroup 5 0x53c009802f00b1003e03a8050800b001400a400b804a002c02c4005800a000c0bf400583ba07b400780038062000c00c8047020a000401e81ad023e0132001c0050006009a00ac02b00fe0052015c045008600c402680fd0002004c0eb804d02f200ac116811b008d01fe00c803d009a00c407e808500d2010c03f8047022a02ba042c10300850206000806b002500560088014803f007c008810e80ff010c0998046805b00440164015824e005203dc1db0029013e094804e80ef04b402e4075807204bc026406f82ee00c2036c1250061000600083d480530004014406980020b32033c00107ad01960008074808b0004022406380020b6a030c0010241017e000822480bb000418d405980020c9202bc001072d013600083a6809300041c1404780020eea021c00107990106000837c807f0004180403980020b7a01bc001061900d600082f680670004135403180020f62012c00106f5004e00083648023042400a4007813e0d9a000c01100ee0004003801304a2004401281ab07a60e8c1c9809f02e205d41e780410029009619080118022004c12d81c904d20d8c0358322802300940bc8011012900b60918014805706bc10e402986ca02941c14021807e027c12f401d80d605cc04f81b90176088c127805d0321006e0f081fd00d6012200cc0430029005e06080a901d6037400d4015862e0efc1ab801506e6028c03581ff0785005600a83c5002e073c1c6401786ae00541e2801707820efc18b804d03120c6200bc3bf002a0f1411a83bd057a016c1ab831702c600fc111401586ae0efc0b981f8802700440e54005800a02b4042400d8026003407281eb039e07340d381a3037a00b412b801900f2009c07680d500c5004e0f58203034a043c00f806500ce04dc0338015039e00841ad837500fe0f22006c1eb001a01bc018400d801a00540f581cf0066080c0d2807900c200ac00980e7021e007c00b802100ce00541ad806b078d005e00a806103d607340d8800d002e019c01481cf003a011c1ad837504e6028c108821b037602e406d8035058100ae0e78079001a019c00a802903d603b407b80e3011200e400e804706b60dd401b802b011a0cea023c13d008d00e60d4803900b2083200ec05f07d20444201400d803a00340338134803b007402b406783d6052a01bc2a1058201b41494031834a043a00ac029051e00540f5811502960c7200ac1cf002a0fc4014828f0056073c17e4029862600a40f581cd037a0eda014c355039e0dc41d983b9029a00bc0f18144802300dc0148011024900a61658117077100460088029001a010c01b80110466007c0f080310416) (q (ReplayFast.packedGroup 4 0xf1c009835f010e040c02d81af009e0022000c00d004a000c0088361000a00041e4809f07ba00741e74003800601e400d8014800700140458073002a006c2098003000d000606f8000804b10a40004023839a000200fc1e90001006e0df80008033000c1c3401780060aaa00ac1d10001004e00183928023000c1ca400f80060e42006c0030191002e001838a801300040c481370059001600182d106260c1c17c81af000a0c74147805b022a020c187400583120002001c00d0003003c000800300d10006000804d025601b2001c0050052004c001804900c600040268179008e01ec008801f004e0d0c1078211043608ec01280ab00ce006c02c400380ae091c00980330002000c01880090032002a004c14f0026000c03180090075002e1bf812d008100260358058800700540018013004601a2001c00b038200240018016803305dc03b8036801300240408058801300cc004803700ba04b400c4009800200241ad806f06fd0026009803300560114004402b8066000403180550081008e02380430072008c012400b848e019c000814d0056004c02c802f010205cc1228219040a0124001800a805700040a6806500e2017c00983db02ba00ec12280750432005401480b0803300d4004803e8007012c001800f80c2000400782290062) (ReplayFast.packedGroup 2 0x30002006c01140038012001c001801f000a003c0058018800b007c002835106b6002e08a81030831001602980048013000c0b9801f053a0a3c03e8021002d001e001800b02e6007c00283b107360d54081802080070ecc164801f0746))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9521 : (runProg 5 (evenMask 217) (s9521,get4 s9521 0) p9521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h63 h64 h68 h76 h84 h90 h98 h106 h107 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u72 := (R (R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76) u84 84)
  have u100 := (R (R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76) u84 84)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u97 := (R u106 (R u100 (R u98 Z1740 98) 100) 106)
  have u102 := (R u106 (R u100 (R u98 Z1749 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have u99 := (R u100 (R u98 (R u68 Z1848 68) 98) 100)
  have u108 := (R u100 (R u98 (R u68 Z1859 68) 98) 100)
  have u116 := (R u100 (R u98 (R u68 Z1860 68) 98) 100)
  have u101 := (R (R (R (R (R Z1920 u69 69) u97 97) u102 102) u103 103) u117 117)
  have u119 := (R (R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120) u127 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s9521 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z3437,(R (R Z7512 u28 28) u88 88),(R u1 Z18 1)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u7 Z1997 7),(R Z5113 u84 84),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2826 56),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z443,Z3613,Z443,Z443⟩,⟨(R Z1203 u8 8),(R Z4806 u76 76),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2334,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z2334,Z2334⟩,⟨(R u121 Z2954 121),(R (R (R Z5739 u102 102) u114 114) u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z632,Z3780,Z632,Z632⟩,⟨Z1389,(R Z4884 u76 76),Z1389,Z1389⟩,⟨Z2469,(R (R (R Z5302 u63 63) u114 114) u127 127),Z2469,Z2469⟩,⟨(R u121 Z3059 121),(R (R Z5831 u63 63) u127 127),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z849 65),Z3862,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u126 Z1536 126),(R (R Z5057 u84 84) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2586 u34 34) u52 52),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,⟨(R u62 Z3191 62),(R Z6905 u70 70),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3509,(R (R Z7578 u28 28) u88 88),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2851 u63 63),(R (R Z5619 u107 107) u114 114),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R (R Z487 u66 66) u76 76) u90 90),Z3620,(R (R (R Z487 u66 66) u76 76) u90 90),(R (R (R Z487 u66 66) u76 76) u90 90)⟩,⟨(R u121 Z1274 121),(R (R Z4832 u76 76) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2351 62),(R (R Z5199 u90 90) u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z5790 u107 107) u114 114),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z653,Z3789,Z653,Z653⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R (R Z4893 u63 63) u76 76) u114 114) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2480 u64 64),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z5846 u63 63) u127 127),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z877,Z3868,Z877,Z877⟩,⟨Z1554,(R (R Z5067 u84 84) u114 114),Z1554,Z1554⟩,⟨Z2741,(R (R Z5455 u102 102) u107 107),Z2741,Z2741⟩,⟨(R u126 Z3302 126),(R Z7211 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),Z3563,(R (R (R Z7693 u28 28) u88 88) u108 108),(R (R u7 Z317 7) u8 8)⟩,⟨Z1082,(R (R Z4768 u76 76) u90 90),Z1082,Z1082⟩,⟨Z2207,(R (R (R Z5159 u84 84) u107 107) u114 114),Z2207,Z2207⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R Z5637 u63 63) u127 127),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z3758,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z4855 u76 76) u102 102) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2401,(R Z5241 u114 114),Z2401,Z2401⟩,⟨Z3018,(R (R (R Z5801 u63 63) u107 107) u127 127),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z714 7),Z3829,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4905 u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2515 57),(R (R (R (R Z5372 u63 63) u90 90) u102 102) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z5858 u114 114) u117 117),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114),Z3876,(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114),(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2781 62),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3327,(R (R (R Z7288 u52 52) u108 108) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z422 65),Z3570,(R (R (R (R Z7844 u52 52) u104 104) u108 108) u116 116),(R u65 Z422 65)⟩,⟨(R u56 Z1189 56),(R (R Z4792 u76 76) u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2261,(R (R Z5172 u84 84) u114 114),Z2261,Z2261⟩,⟨(R u57 Z2942 57),(R (R (R Z5719 u102 102) u107 107) u114 114),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z569 u28 28),Z3763,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1363 u28 28),(R (R Z4877 u76 76) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R Z5292 u114 114),Z2454,Z2454⟩,⟨(R u57 Z3033 57),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z771,Z3858,Z771,Z771⟩,⟨Z1496,(R Z4931 u114 114),Z1496,Z1496⟩,⟨(R u121 Z2548 121),(R (R Z5397 u90 90) u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z4025 u76 76) u114 114),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u62 Z2789 62),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3382,(R (R (R (R Z7442 u52 52) u80 80) u88 88) u116 116),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3445,(R (R Z7548 u99 99) u108 108),(R u65 Z31 65)⟩,⟨Z1044,(R (R (R Z4717 u63 63) u117 117) u127 127),Z1044,Z1044⟩,⟨(R u56 Z2044 56),(R (R Z5121 u84 84) u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2828 56),(R (R Z5586 u63 63) u127 127),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z452,Z3615,Z452,Z452⟩,⟨(R u57 Z1239 57),(R (R Z4807 u76 76) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2342 u101 101) u110 110),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R u121 Z2955 121),(R (R (R (R Z5742 u63 63) u102 102) u114 114) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z635,Z3782,Z635,Z635⟩,⟨Z1390,(R (R Z4885 u76 76) u117 117),Z1390,Z1390⟩,⟨Z2472,(R Z5308 u117 117),Z2472,Z2472⟩,⟨Z3071,(R (R (R Z5834 u63 63) u117 117) u127 127),Z3071,Z3071⟩⟩,⟨⟨Z859,Z3863,Z859,Z859⟩,⟨(R u126 Z1541 126),(R Z5060 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z2632,Z2632⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6906 u70 70) u88 88),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3512,(R (R Z7592 u28 28) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R (R (R Z4759 u76 76) u84 84) u107 107),Z1076,Z1076⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u56 Z2888 56),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z503,Z3677,Z503,Z503⟩,⟨(R u121 Z1276 121),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2356 62),(R Z5201 u90 90),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z5792 u107 107) u117 117),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R (R Z702 u70 70) u80 80) u110 110),Z3805,(R (R (R Z702 u70 70) u80 80) u110 110),(R (R (R Z702 u70 70) u80 80) u110 110)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110),(R (R Z5341 u90 90) u102 102),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z879,Z3873,Z879,Z879⟩,⟨Z1580,(R Z5071 u84 84),Z1580,Z1580⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z5473 u107 107),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨(R u126 Z3303 126),(R Z7227 u88 88),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3564,(R (R (R (R Z7695 u28 28) u52 52) u88 88) u116 116),(R u1 Z398 1)⟩,⟨Z1088,(R Z4777 u76 76),Z1088,Z1088⟩,⟨Z2248,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z2248,Z2248⟩,⟨(R u57 Z2938 57),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),Z3759,(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R (R Z4858 u63 63) u76 76) u102 102) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2402,Z5245,Z2402,Z2402⟩,⟨(R u57 Z3020 57),(R (R (R (R Z5806 u63 63) u107 107) u114 114) u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z716 7),Z3830,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1470 u30 30),(R (R Z4915 u84 84) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2516 57),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z926,Z3878,Z926,Z926⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5081 u84 84) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z5487 u63 63) u127 127),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3335,(R Z7408 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z424 65),Z3572,(R (R (R Z7846 u52 52) u104 104) u116 116),(R u65 Z424 65)⟩,⟨(R u56 Z1195 56),(R (R (R Z4793 u76 76) u90 90) u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2316,(R Z5176 u84 84),Z2316,Z2316⟩,⟨(R u57 Z2944 57),(R (R (R (R Z5724 u63 63) u102 102) u107 107) u127 127),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),Z3775,(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R Z1364 u28 28),(R (R Z4879 u76 76) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2459,(R (R Z5297 u63 63) u127 127),Z2459,Z2459⟩,⟨(R u57 Z3034 57),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z777,Z3859,Z777,Z777⟩,⟨Z1498,(R (R Z4946 u90 90) u114 114),Z1498,Z1498⟩,⟨(R (R Z2581 u34 34) u52 52),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6395 u52 52) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z971,(R (R Z4027 u76 76) u114 114),Z971,Z971⟩,⟨Z1782,(R (R Z5096 u84 84) u114 114),Z1782,Z1782⟩,⟨(R u62 Z2790 62),(R (R Z5508 u63 63) u127 127),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3388,(R (R (R (R Z7481 u52 52) u80 80) u104 104) u116 116),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3469,(R Z7558 u104 104),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨Z1054,(R (R (R Z4719 u63 63) u117 117) u127 127),Z1054,Z1054⟩,⟨(R u57 Z2095 57),(R Z5125 u84 84),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u56 Z2829 56),(R (R Z5602 u102 102) u114 114),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z454,Z3616,Z454,Z454⟩,⟨(R u57 Z1242 57),(R (R Z4809 u76 76) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2344 u110 110),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z2956 121),(R (R (R (R Z5749 u63 63) u102 102) u117 117) u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z3783,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1393,(R (R (R Z4888 u63 63) u76 76) u127 127),Z1393,Z1393⟩,⟨(R Z2475 u64 64),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z5837 u63 63) u127 127),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z864,Z3864,Z864,Z864⟩,⟨(R u126 Z1542 126),(R (R Z5064 u84 84) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2634 u52 52),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R u126 Z3208 126),Z7203,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3524,(R (R Z7596 u28 28) u119 119),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R (R Z4762 u76 76) u84 84) u114 114),Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R (R Z5146 u84 84) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z5631 u63 63) u127 127),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z515,Z3733,Z515,Z515⟩,⟨(R u121 Z1279 121),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2362 62),(R Z5206 u90 90),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R (R Z704 u70 70) u80 80) u110 110),Z3825,(R (R (R Z704 u70 70) u80 80) u110 110),(R (R (R Z704 u70 70) u80 80) u110 110)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z4903 u63 63) u76 76) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),(R Z5345 u90 90),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z5852 u63 63) u127 127),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z882,Z3874,Z882,Z882⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u62 Z2777 62),(R (R Z5475 u107 107) u114 114),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R u126 Z3306 126),(R (R Z7253 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z415 65),Z3566,(R (R Z7727 u88 88) u108 108),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R (R Z4778 u76 76) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2249,(R (R Z5168 u84 84) u117 117),Z2249,Z2249⟩,⟨(R u57 Z2939 57),(R (R Z5646 u63 63) u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z547,Z3760,Z547,Z547⟩,⟨(R Z1312 u28 28),(R (R (R Z4870 u76 76) u107 107) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R Z5262 u102 102) u114 114),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨(R u57 Z3021 57),(R (R Z5807 u107 107) u117 117),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z764,Z3833,Z764,Z764⟩,⟨Z1487,(R (R (R Z4920 u63 63) u84 84) u127 127),Z1487,Z1487⟩,⟨(R u57 Z2518 57),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z932,Z3879,Z932,Z932⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z5493 u63 63) u127 127),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3337,(R (R (R Z7409 u52 52) u80 80) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z431 65),Z3579,(R (R (R Z7849 u52 52) u108 108) u116 116),(R u65 Z431 65)⟩,⟨(R u56 Z1197 56),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2319,(R (R (R Z5177 u63 63) u84 84) u127 127),Z2319,Z2319⟩,⟨(R u57 Z2946 57),(R (R (R Z5731 u63 63) u102 102) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,Z3776,Z599,Z599⟩,⟨(R Z1365 u28 28),(R (R (R Z4882 u63 63) u76 76) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2461,(R (R Z5299 u114 114) u117 117),Z2461,Z2461⟩,⟨(R u121 Z3046 121),(R (R Z5822 u63 63) u127 127),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z780 u8 8),Z3860,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R u126 Z1530 126),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2582 u52 52),(R (R Z5406 u90 90) u114 114),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6495 u28 28) u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z4167 u84 84) u114 114),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1879,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1879,Z1879⟩,⟨(R u62 Z2792 62),(R Z5540 u102 102),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3425,(R (R (R (R Z7484 u52 52) u80 80) u108 108) u116 116),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3500,(R Z7561 u108 108),(R u1 Z43 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z4751 u76 76) u84 84),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2097 57),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2837,(R (R (R Z5607 u63 63) u102 102) u127 127),Z2837,Z2837⟩⟩,⟨⟨(R u106 Z473 106),Z3619,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 Z1248 57),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2346 u101 101) u110 110),(R Z5195 u90 90),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨(R u121 Z2957 121),(R (R (R Z5752 u63 63) u102 102) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z652,Z3784,Z652,Z652⟩,⟨Z1427,(R (R (R Z4890 u76 76) u114 114) u117 117),Z1427,Z1427⟩,⟨(R Z2478 u64 64),(R (R Z5318 u90 90) u107 107),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z5842 u63 63) u114 114) u127 127),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z875,Z3866,Z875,Z875⟩,⟨Z1553,(R Z5066 u84 84),Z1553,Z1553⟩,⟨(R Z2635 u52 52),(R (R Z5442 u63 63) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7204 u88 88),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3545,(R Z7627 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),Z1079,Z1079⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R Z5147 u63 63) u84 84) u102 102) u127 127),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z5632 u114 114),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),Z3756,(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u121 Z1280 121),(R (R (R Z4853 u76 76) u102 102) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2368 62),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z5798 u107 107) u117 117),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),Z3827,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4904 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2512 57),(R (R Z5346 u90 90) u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R (R Z5856 u63 63) u114 114) u127 127),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114),Z3875,(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114),(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114)⟩,⟨Z1606,(R (R Z5075 u84 84) u90 90),Z1606,Z1606⟩,⟨(R u62 Z2780 62),(R (R Z5477 u107 107) u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3319,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z418 65),Z3568,(R (R (R Z7830 u52 52) u99 99) u116 116),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z4788 u76 76) u90 90) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2252,(R (R (R Z5171 u63 63) u84 84) u127 127),Z2252,Z2252⟩,⟨(R u57 Z2941 57),(R (R Z5652 u63 63) u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z550,Z3762,Z550,Z550⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R Z5264 u102 102) u117 117),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨(R u57 Z3022 57),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z770,Z3854,Z770,Z770⟩,⟨Z1495,(R Z4921 u90 90),Z1495,Z1495⟩,⟨(R u57 Z2524 57),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z5868 u63 63) u127 127),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z940,Z3881,Z940,Z940⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5086 u84 84) u90 90),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3339,(R (R (R Z7421 u52 52) u80 80) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z440,Z3591,(R (R (R Z7852 u52 52) u116 116) u119 119),Z440⟩,⟨(R u56 Z1200 56),(R (R Z4804 u76 76) u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2320,(R (R Z5181 u84 84) u114 114),Z2320,Z2320⟩,⟨(R u57 Z2948 57),(R (R (R Z5737 u63 63) u102 102) u127 127),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z621,Z3778,Z621,Z621⟩,⟨Z1372,(R (R Z4883 u76 76) u114 114),Z1372,Z1372⟩,⟨Z2463,(R Z5301 u114 114),Z2463,Z2463⟩,⟨(R u121 Z3048 121),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z814 1),Z3861,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1535 126),(R (R Z5056 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2584 u34 34) u52 52),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R (R Z2584 u34 34) u52 52),(R (R Z2584 u34 34) u52 52)⟩,⟨(R u62 Z3181 62),(R Z6903 u70 70),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R Z1945 u34 34),(R (R Z5109 u84 84) u114 114),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R (R (R Z2821 u102 102) u114 114) u117 117) u120 120),(R (R Z5571 u63 63) u127 127),(R (R (R (R Z2821 u102 102) u114 114) u117 117) u120 120),(R (R (R (R Z2821 u102 102) u114 114) u117 117) u120 120)⟩,⟨Z3433,(R (R (R Z7486 u52 52) u80 80) u116 116),Z3433,Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9521 ok9521)
