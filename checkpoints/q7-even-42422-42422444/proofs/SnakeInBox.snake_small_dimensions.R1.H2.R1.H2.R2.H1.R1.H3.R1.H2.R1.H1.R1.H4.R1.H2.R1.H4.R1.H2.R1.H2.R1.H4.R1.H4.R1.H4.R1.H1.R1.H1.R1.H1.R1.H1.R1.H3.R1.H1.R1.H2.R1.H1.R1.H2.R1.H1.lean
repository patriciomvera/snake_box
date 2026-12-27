import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s25302 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139650191573046) (lf 548869) (lf 548869)) (node (lf 12819226795) (lf 138001058758704) (lf 12819226795) (lf 12819226795)) (node (lf 6510288969) (lf 936856486981271620) (lf 6510288969) (lf 6510288969)) (lf 3195163)) (node (node (lf 3422773267) (lf 136352864600136) (lf 3422773267) (lf 3422773267)) (node (lf 105016045559979) (lf 738671705165299720) (lf 105016045559979) (lf 105016045559979)) (lf 53332690018385) (lf 3506533)) (node (node (lf 121506572230797) (lf 134701180551176) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 8781316788803793485836) (lf 13356277955) (lf 13356277955)) (lf 1630363545496207402) (lf 126454307012636)) (node (node (lf 100067236438178) (lf 1130514567211335702) (lf 100067236438178) (lf 100067236438178)) (node (lf 5436465223) (lf 972878684648833046) (lf 5436465223) (lf 5436465223)) (lf 16712130743) (lf 119859653066816))) (node (node (node (lf 2483134469) (lf 9371810782835944980538) (lf 2483134469) (lf 2483134469)) (node (lf 12953460881) (lf 138001864130628) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930389) (lf 972881979425620030) (lf 136904298930389) (lf 136904298930389)) (lf 3457325)) (node (node (lf 85771907383428) (lf 125358553464916) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992669) (lf 891802890870751240) (lf 12684992669) (lf 12684992669)) (lf 15369789603) (lf 3359091)) (node (node (lf 1302683) (lf 138002668584968) (lf 1302683) (lf 1302683)) (node (lf 1026937276696404162) (lf 7969885229540465754124) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16040911023) (lf 136350985551916)) (node (node (lf 102815948431523) (lf 1130514567479771162) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 7969759141945038684196) (lf 1712209) (lf 1712209)) (lf 2056379) (lf 1867876))) (node (node (node (lf 1206988890464952324) (lf 9150566947541339553850) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 11437512784544503578662) (lf 1130534361105285182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 12765570287955624935450) (lf 3547567)) (node (node (lf 5972877321) (lf 9371927890719907987540) (lf 5972877321) (lf 5972877321)) (node (lf 140200686117039) (lf 108863999754248) (lf 140200686117039) (lf 140200686117039)) (lf 56631493189671) (lf 3416479)) (node (node (lf 123158188507280) (lf 1103489670241091596) (lf 123158188507280) (lf 123158188507280)) (node (lf 1646665) (lf 6494001592850987663380) (lf 1646665) (lf 1646665)) (lf 2007267) (lf 123156845821996)) (node (node (lf 130304007577771) (lf 1130517866685792292) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916691) (lf 855785095410728998) (lf 14295916691) (lf 14295916691)) (lf 1720444884563640414) (lf 126458870415456))) (node (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 1130522267282505802) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832853205) (lf 3359063)) (node (node (lf 120409073868947) (lf 9372063005305799114848) (lf 120409073868947) (lf 120409073868947)) (node (lf 21475369022) (lf 118753564753928) (lf 21475369022) (lf 21475369022)) (lf 16711999717) (lf 109961632350236)) (node (node (lf 1351717) (lf 1130514567077117972) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 6125057705276382412822) (lf 14027399367) (lf 14027399367)) (lf 958549) (lf 123157516910646)) (node (node (lf 1433647) (lf 1103500667102363686) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 882806693846089776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3449251) (lf 9371783759039157452854)))) (node (node (node (node (lf 1161964990027153412) (lf 8486511180285328752694) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16040583343) (lf 1130512369932877872) (lf 16040583343) (lf 16040583343)) (node (lf 729161) (lf 909835988728627270) (lf 729161) (lf 729161)) (lf 3326235)) (node (node (lf 12013707411) (lf 9371900862525073948744) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 855765297221763080) (lf 105015911211163) (lf 105015911211163)) (lf 15101305049) (lf 3424615)) (node (node (lf 12684861581) (lf 138000118136840) (lf 12684861581) (lf 12684861581)) (node (lf 13624729795) (lf 6493929530858903093260) (lf 13624729795) (lf 13624729795)) (lf 893029) (lf 8486529180390187106332)) (node (node (lf 1035927981531652258) (lf 134700241502230) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6375989323) (lf 972859989193064470) (lf 6375989323) (lf 6375989323)) (lf 1144050661371723958) (lf 136352327729216))) (node (node (node (lf 13221601413) (lf 8265042167208377647162) (lf 13221601413) (lf 13221601413)) (node (lf 12550856883) (lf 138002669437008) (lf 12550856883) (lf 12550856883)) (node (lf 123159866671304) (lf 891820484667686980) (lf 123159866671304) (lf 123159866671304)) (lf 3359031)) (node (node (lf 954848892909928580) (lf 123159932829786) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956091) (lf 101166210138120) (lf 69823350956091) (lf 69823350956091)) (lf 1876069) (lf 3252619)) (node (node (lf 12819095707) (lf 16845094920) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276495052932) (lf 7969669061156398088212) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1144045712428351662) (lf 7822257251347178405932)) (node (node (lf 102266125508770) (lf 1103473179177041956) (lf 102266125508770) (lf 102266125508770)) (node (lf 12396644407632502259728) (lf 855785095276511268) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2056413) (lf 119860995244116))) (node (node (node (lf 85771571798148) (lf 9150620990736868098106) (lf 85771571798148) (lf 85771571798148)) (node (lf 105015777091751) (lf 1130517868833275972) (lf 105015777091751) (lf 105015777091751)) (lf 1126020867820241098) (lf 3227975)) (node (node (lf 1269787) (lf 9150611997831264501844) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 12348801032) (lf 140200551866543) (lf 140200551866543)) (lf 13208400238163494748198) (lf 3539325)) (node (node (lf 2885984291) (lf 1103496267310956556) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 7969759133148945661972) (lf 48933703852103) (lf 48933703852103)) (lf 2023651) (lf 139649520484396)) (node (node (lf 103915728511141) (lf 1130534359360454692) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 936849888703545382) (lf 1744981) (lf 1744981)) (lf 140204511772910) (lf 136354743648356))) (node (node (node (lf 3288473609) (lf 8265096213702441074752) (lf 3288473609) (lf 3288473609)) (node (lf 12886417590) (lf 1130522267685158992) (lf 12886417590) (lf 12886417590)) (lf 14832803997) (lf 3490139)) (node (node (lf 981886983818403986) (lf 137999850315814) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115691389105) (lf 6051198665889813790732) (lf 106115691389105) (lf 106115691389105)) (lf 16711999689) (lf 125354795368476)) (node (node (lf 125905692565637) (lf 1130488178931875862) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564335817) (lf 7969732112650693017622) (lf 14564335817) (lf 14564335817)) (lf 2023543) (lf 105565599039546)) (node (node (lf 7449485359) (lf 1130534359494672422) (lf 7449485359) (lf 7449485359)) (node (lf 6376071191) (lf 1071957878195994672) (lf 6376071191) (lf 6376071191)) (lf 3195149) (lf 8043645207327418089526)))) (node (node (node (node (lf 1335443) (lf 9371981917422762115126) (lf 1335443) (lf 1335443)) (node (lf 3288702993) (lf 1103500667773452336) (lf 3288702993) (lf 3288702993)) (node (lf 6510288981) (lf 1071965575314260038) (lf 6510288981) (lf 6510288981)) (lf 3309863)) (node (node (lf 14161207443) (lf 9150593976835685220424) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 792716001010696200) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1859683) (lf 3441003)) (node (node (lf 8117414155484147122316) (lf 16845832200) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 828755799320117260) (lf 15235375299) (lf 15235375299)) (lf 1941677) (lf 105564659515436)) (node (node (lf 3288637449) (lf 1130494776270176282) (lf 3288637449) (lf 3288637449)) (node (lf 7449862223) (lf 936849887898239002) (lf 7449862223) (lf 7449862223)) (lf 1693419988264583256) (lf 123158724870216))) (node (node (node (lf 882795696851353733) (lf 126456320278586) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12550824083) (lf 134706147819630) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454554312) (lf 936857580453101638) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244351)) (node (node (lf 450583) (lf 139652607492186) (lf 450583) (lf 450583)) (node (lf 96114251527134608856825886) (lf 792726996127137800) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 13134604257418382180388) (lf 3449251)) (node (node (lf 15101075615) (lf 1130485979237498892) (lf 15101075615) (lf 15101075615)) (node (lf 6912794691) (lf 828752501322055700) (lf 6912794691) (lf 6912794691)) (lf 1958065) (lf 8412580083304722071596)) (node (node (lf 26941055131661) (lf 134702523777060) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399313) (lf 972878685588357156) (lf 14027399313) (lf 14027399313)) (lf 2007229) (lf 136353669906516))) (node (node (node (lf 1216014783430770704) (lf 7822320312737077985344) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 100617327796375) (lf 1130534361507938372) (lf 100617327796375) (lf 100617327796375)) (lf 1810525) (lf 3342667)) (node (node (lf 10404369013426501156891) (lf 9150593986731289870426) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 7084410014100092207262) (lf 936856480001851400) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16040911015) (lf 3441023)) (node (node (lf 12013838499) (lf 1130485979774369812) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 882806691967041556) (lf 44535120437257) (lf 44535120437257)) (lf 2056403) (lf 9150620983040286703660)) (node (node (lf 103915460010125) (lf 134702523793446) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307530437) (lf 7969849215037097885734) (lf 119311307530437) (lf 119311307530437)) (lf 3162371) (lf 139654620758136))) (node (node (node (lf 11879456909) (lf 9150593972437638709312) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 1103512765085892696) (lf 136352328261814) (lf 136352328261814)) (lf 8523620447) (lf 3408225)) (node (node (lf 51129237069837) (lf 138002266234954) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953559225) (lf 828743704692031500) (lf 12953559225) (lf 12953559225)) (lf 136354878750920) (lf 7084369465202851627036)) (node (node (lf 125355399856260) (lf 1103478675795738646) (lf 125355399856260) (lf 125355399856260)) (node (lf 1486237360290619458) (lf 7305658333195195957270) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 8121147447) (lf 119859250413626)) (node (node (lf 4228243495) (lf 1130507971483648042) (lf 4228243495) (lf 4228243495)) (node (lf 7986733127) (lf 7969885249331675054128) (lf 7986733127) (lf 7986733127)) (lf 3326221) (lf 9150449851752004452406)))) (node (node (node (node (lf 872488965) (lf 8043645209526441345082) (lf 872488965) (lf 872488965)) (node (lf 12953460911) (lf 1130534360165761072) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769417) (lf 114361558089808) (lf 66526963769417) (lf 66526963769417)) (lf 3522857)) (node (node (lf 1220629) (lf 9371981927318366765128) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 101165404733448) (lf 12685107373) (lf 12685107373)) (lf 6913024067) (lf 3285391)) (node (node (lf 6375596059) (lf 134703462531080) (lf 6375596059) (lf 6375596059)) (node (lf 11953940559313576148996) (lf 891813890684928012) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8523735119) (lf 119858310889516)) (node (node (lf 1400875) (lf 138001058578458) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 7305658340891777351716) (lf 13893198023) (lf 13893198023)) (lf 16711884985) (lf 139651399532616))) (node (node (node (lf 598025) (lf 9371900854828492554298) (lf 598025) (lf 598025)) (node (lf 34638307680279) (lf 1130514569895690302) (lf 34638307680279) (lf 34638307680279)) (lf 52232909905947) (lf 3375425)) (node (node (lf 12215107735) (lf 126459138850916) (lf 12215107735) (lf 12215107735)) (node (lf 140200686117051) (lf 936845484885409800) (lf 140200686117051) (lf 140200686117051)) (lf 15906676901) (lf 3187075)) (node (node (lf 15101075601) (lf 1130500272888872972) (lf 15101075601) (lf 15101075601)) (node (lf 1035941177416278210) (lf 7453223277486374420500) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1712305) (lf 9150485875051465343020)) (node (node (lf 11068532859376786292772) (lf 1103490771363348516) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 828755801064947750) (lf 6107603027) (lf 6107603027)) (lf 1126034063100707004) (lf 126458467762266))) (node (node (node (lf 1433759) (lf 9150485886046581620800) (lf 1433759) (lf 1433759)) (node (lf 135801968320663) (lf 1103500669249847366) (lf 135801968320663) (lf 135801968320663)) (lf 6510321749) (lf 3342673)) (node (node (lf 102814874558611) (lf 9372063002007264231514) (lf 102814874558611) (lf 102814874558611)) (node (lf 9371810785588483047582) (lf 972886377069330440) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 135805726941383) (lf 94568469331996)) (node (node (lf 15235080355) (lf 134702523645972) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614661) (lf 101165002637332) (lf 114912455614661) (lf 114912455614661)) (lf 1728691) (lf 109963377180726)) (node (node (lf 8707655931444491223180) (lf 1130512369261789222) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510599237781) (lf 828759099868315690) (lf 121510599237781) (lf 121510599237781)) (lf 3227907) (lf 8043618185729653817398))) (node (node (node (lf 14027202705) (lf 116561655005256) (lf 14027202705) (lf 14027202705)) (node (lf 34638576115739) (lf 738667307118723080) (lf 34638576115739) (lf 34638576115739)) (lf 8523604047) (lf 3375461)) (node (node (lf 12684861595) (lf 134700240912392) (lf 12684861595) (lf 12684861595)) (node (lf 1597507) (lf 7453151215494289850380) (lf 1597507) (lf 1597507)) (lf 7449894955) (lf 116558702215196)) (node (node (lf 10847144912193109418018) (lf 1103486372377247766) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14631395522) (lf 828759098526138390) (lf 14631395522) (lf 14631395522)) (lf 7986798647) (lf 139650460008506)) (node (node (lf 11879702695) (lf 1130517867088445482) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 972881985465417790) (lf 1777753) (lf 1777753)) (lf 3260687) (lf 9371846809433940754486))))) (node (node (node (node (node (lf 286739) (lf 8486457137089800208438) (lf 286739) (lf 286739)) (node (lf 16040452267) (lf 1130507971886301232) (lf 16040452267) (lf 16040452267)) (node (lf 8120967257) (lf 972885284000301124) (lf 8120967257) (lf 8120967257)) (lf 3244315)) (node (node (lf 5570256915) (lf 139651399532616) (lf 5570256915) (lf 5570256915)) (node (lf 105016045559963) (lf 747678904554258440) (lf 105016045559963) (lf 105016045559963)) (lf 12986944728738600517712) (lf 3539301)) (node (node (lf 10537312397) (lf 137999715434504) (lf 10537312397) (lf 10537312397)) (node (lf 13624713411) (lf 6051207673089068548108) (lf 13624713411) (lf 13624713411)) (lf 1630362445313294378) (lf 136349911810076)) (node (node (lf 126455515504802) (lf 1103496267982045206) (lf 126455515504802) (lf 126455515504802)) (node (lf 6376005711) (lf 101165136855062) (lf 6376005711) (lf 6376005711)) (lf 17114783975) (lf 123158187999296))) (node (node (node (lf 4630618117) (lf 109963645616186) (lf 4630618117) (lf 4630618117)) (node (lf 864788446912544912) (lf 138001998348358) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136903762026697) (lf 8781623061066245931070) (lf 136903762026697) (lf 136903762026697)) (lf 3522861)) (node (node (lf 954848892909928580) (lf 126458065109076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864795044787617948) (lf 936838887815544840) (lf 864795044787617948) (lf 864795044787617948)) (lf 15504007363) (lf 3391859)) (node (node (lf 1302679) (lf 134704670638088) (lf 1302679) (lf 1302679)) (node (lf 954873085387358340) (lf 6124994653782087483412) (lf 954873085387358340) (lf 954873085387358340)) (lf 17114718415) (lf 139649520484396)) (node (node (lf 837765199746654370) (lf 1130517866014703642) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12396644407632502259728) (lf 828759099465662500) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 893021) (lf 1884262))) (node (node (node (lf 95117487743109) (lf 9371927876426256826426) (lf 95117487743109) (lf 95117487743109)) (node (lf 11437512784544503578646) (lf 1103490773510832196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 12765561280206010400794) (lf 3178821)) (node (node (lf 5972860937) (lf 8486511196778003169364) (lf 5972860937) (lf 5972860937)) (node (lf 140200686117023) (lf 111063023042568) (lf 140200686117023) (lf 140200686117023)) (lf 61029808136231) (lf 3441021)) (node (node (lf 123158188490896) (lf 1130511268005314572) (lf 123158188490896) (lf 123158188490896)) (node (lf 44535120453701) (lf 828753600833699860) (lf 44535120453701) (lf 44535120453701)) (lf 2007251) (lf 125355869110316)) (node (node (lf 103915460059301) (lf 1103500666968145956) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569923) (lf 882806693175001126) (lf 14698569923) (lf 14698569923)) (lf 1720444884563640382) (lf 136354475212896))) (node (node (node (lf 1140957193) (lf 125357211287616) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 138002266046538) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832853149) (lf 3359067)) (node (node (lf 837756402579759250) (lf 9372063008604333998182) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 175926223028272) (lf 1071975465952673800) (lf 175926223028272) (lf 175926223028272)) (lf 15504023753) (lf 1277980)) (node (node (lf 6778363941) (lf 1130517865612050452) (lf 6778363941) (lf 6778363941)) (node (lf 14564270279) (lf 6272631657866327261206) (lf 14564270279) (lf 14564270279)) (lf 2040053) (lf 125356540198966)) (node (node (lf 3288719403) (lf 1130522264866586662) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 891813893100847152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3514795) (lf 7379562420672666271798)))) (node (node (node (node (lf 1204357) (lf 8486529194683838267446) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 1130514568956166192) (lf 1450033) (lf 1450033)) (node (lf 991321) (lf 936857586492899398) (lf 991321) (lf 991321)) (lf 3391773)) (node (node (lf 14161191059) (lf 8412697192288196706376) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 972858889278226440) (lf 102816351084699) (lf 102816351084699)) (lf 15101305041) (lf 3457383)) (node (node (lf 14832345229) (lf 134701985955848) (lf 14832345229) (lf 14832345229)) (node (lf 14161600707) (lf 7305649320498383061004) (lf 14161600707) (lf 14161600707)) (lf 892973) (lf 9371972895929856196636)) (node (node (lf 3288653861) (lf 137998776385558) (lf 3288653861) (lf 3288653861)) (node (lf 7449731147) (lf 828753601236353050) (lf 7449731147) (lf 7449731147)) (lf 2039929) (lf 139650862661696))) (node (node (node (lf 11074183301) (lf 9371846811632964010042) (lf 11074183301) (lf 11074183301)) (node (lf 12282388643) (lf 134704671424600) (lf 12282388643) (lf 12282388643)) (node (lf 136354476007636) (lf 7969930296323065118788) (lf 136354476007636) (lf 136354476007636)) (lf 3424567)) (node (node (lf 116558702747780) (lf 125358956118106) (lf 116558702747780) (lf 116558702747780)) (node (lf 69823350956087) (lf 891803990382395400) (lf 69823350956087) (lf 69823350956087)) (lf 13134604257418382426180) (lf 3375481)) (node (node (lf 12819095703) (lf 138004682096648) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276696404100) (lf 6125057704176870785044) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1958125) (lf 8043618180232095678508)) (node (node (lf 102266259726498) (lf 1130494776941264932) (lf 102266259726498) (lf 102266259726498)) (node (lf 14027448521) (lf 882806693040783396) (lf 14027448521) (lf 14027448521)) (lf 2056381) (lf 123159530176596))) (node (node (node (lf 94567664820356) (lf 9371981919621785370682) (lf 94567664820356) (lf 94567664820356)) (node (lf 105015777091735) (lf 1103500669115629636) (lf 105015777091735) (lf 105015777091735)) (lf 1126020867820241050) (lf 3342663)) (node (node (lf 50031738724379) (lf 9372062998708729348180) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866527) (lf 130854232637448) (lf 140200551866527) (lf 140200551866527)) (lf 15504007367) (lf 3359103)) (node (node (lf 2886000675) (lf 1130517865075179532) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 828759098391920660) (lf 44535120453641) (lf 44535120453641)) (lf 2023635) (lf 9371900847131911159852)) (node (node (lf 97318390243469) (lf 1130496976098770982) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632900) (lf 972878685722574886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1148555360443678910) (lf 139653278580836))) (node (node (node (lf 5435957257) (lf 9150539929242110165056) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 138002668699728) (lf 136352328261814) (lf 136352328261814)) (lf 1008927827197329564) (lf 3277151)) (node (node (lf 981886983952621714) (lf 138000118751274) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575609) (lf 6124985642184786214924) (lf 12953575609) (lf 12953575609)) (lf 2040037) (lf 126454307012636)) (node (node (lf 94569074278532) (lf 1130493676490096662) (lf 94569074278532) (lf 94569074278532)) (node (lf 972891882211819716) (lf 6494001593950499291158) (lf 972891882211819716) (lf 972891882211819716)) (lf 8523817079) (lf 109963645616186)) (node (node (lf 3154468903) (lf 1130500274902138922) (lf 3154468903) (lf 3154468903)) (node (lf 5973270551) (lf 7969849220534656024624) (lf 5973270551) (lf 5973270551)) (lf 3244301) (lf 8265006136212335362102)))) (node (node (node (node (lf 1597587) (lf 9372062982216054931510) (lf 1597587) (lf 1597587)) (node (lf 4362477585) (lf 1130522265537675312) (lf 4362477585) (lf 4362477585)) (node (lf 66526426865737) (lf 936859785516154954) (lf 66526426865737) (lf 66526426865737)) (lf 3408169)) (node (node (lf 12013756563) (lf 9371954905720602493000) (lf 12013756563) (lf 12013756563)) (node (lf 9224218816401005428890) (lf 101165136265224) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 6913040483) (lf 3457387)) (node (node (lf 1302559) (lf 134702925594632) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7969759128750899150860) (lf 1613893) (lf 1613893)) (lf 15906676909) (lf 109962706092076)) (node (node (lf 162730942447652) (lf 1130496975293464602) (lf 162730942447652) (lf 162730942447652)) (node (lf 14027448523) (lf 972878684917268506) (lf 14027448523) (lf 14027448523)) (lf 206716307144792) (lf 125357748158536))) (node (node (node (lf 73733) (lf 136351925076026) (lf 73733) (lf 73733)) (node (lf 837769598262853778) (lf 138004682702958) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 972886377472131142) (lf 1794139) (lf 1794139)) (lf 3277119)) (node (node (lf 100066162565266) (lf 125359358771296) (lf 100066162565266) (lf 100066162565266)) (node (lf 96114251527134608588390430) (lf 101166478606344) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15369789637) (lf 3473785)) (node (node (lf 12953297041) (lf 1130488178260787212) (lf 12953297041) (lf 12953297041)) (node (lf 12027736546106405347394) (lf 7010501419716539875348) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 16040730801) (lf 8486367059599694495788)) (node (node (lf 59926672416811) (lf 138001058660388) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101206673) (lf 1071957877390688292) (lf 15101206673) (lf 15101206673)) (lf 1941725) (lf 139652204838996))) (node (node (node (lf 1302673) (lf 8043681241621995257920) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 1130514570432561222) (lf 105015642742935) (lf 105015642742935)) (lf 6510321755) (lf 3178833)) (node (node (lf 10404369013426501148690) (lf 9371954915616207143002) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9371810785588751548590) (lf 972885277557686280) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16577781959) (lf 3473791)) (node (node (lf 15235063971) (lf 1130494775867523092) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 891813891221798932) (lf 48933166948361) (lf 48933166948361)) (lf 2056371) (lf 9371981911925203976236)) (node (node (lf 130303739076749) (lf 138001058676774) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530389) (lf 7969876236634862157862) (lf 119311307530389) (lf 119311307530389)) (lf 3187075) (lf 7379535399074901999670))) (node (node (node (lf 14026940557) (lf 9371972915721065496640) (lf 14026940557) (lf 14026940557)) (node (lf 16644571321) (lf 1130534362850115672) (lf 16644571321) (lf 16644571321)) (lf 6510338079) (lf 3440993)) (node (node (lf 1279072873654419468) (lf 138004682154094) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953559217) (lf 7010429357724455305228) (lf 12953559217) (lf 12953559217)) (lf 7449976907) (lf 102265050841116)) (node (node (lf 125355869642884) (lf 1130500273559961622) (lf 125355869642884) (lf 125355869642884)) (node (lf 119860593516738) (lf 7674593214670058078230) (lf 119860593516738) (lf 119860593516738)) (lf 8523800679) (lf 125356808634426)) (node (node (lf 7449468967) (lf 1103489672254357546) (lf 7449468967) (lf 7449468967)) (node (lf 6375923735) (lf 7969930285327948841008) (lf 6375923735) (lf 6375923735)) (lf 3162383) (lf 9371810780636921724982)))) (node (node (node (node (lf 1409359877) (lf 8412580091001303466042) (lf 1409359877) (lf 1409359877)) (node (lf 106114751766673) (lf 134702926594110) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967257) (lf 118759604600920) (lf 8120967257) (lf 8120967257)) (lf 3195179)) (node (node (lf 5704491029) (lf 9372062992111659581512) (lf 5704491029) (lf 5704491029)) (node (lf 12685107357) (lf 765702099425329160) (lf 12685107357) (lf 12685107357)) (lf 6913024035) (lf 3309935)) (node (node (lf 4228112407) (lf 138001997414408) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 936849886958714892) (lf 125908377182403) (lf 125908377182403)) (lf 13503584176538181550126) (lf 123156845821996)) (node (node (lf 3959791659) (lf 1130507970409906202) (lf 3959791659) (lf 3959791659)) (node (lf 16040714443) (lf 7969741127546529169444) (lf 16040714443) (lf 16040714443)) (lf 1121531563521802424) (lf 1736788))) (node (node (node (lf 1155085) (lf 8265123232001670463546) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 1130517868430622782) (lf 34638307581975) (lf 34638307581975)) (lf 52232909840411) (lf 3408193)) (node (node (lf 100066162565266) (lf 136354743648356) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115691372719) (lf 972874282441244680) (lf 106115691372719) (lf 106115691372719)) (lf 15369543845) (lf 3219847)) (node (node (lf 105563720745104) (lf 134702523580428) (lf 105563720745104) (lf 105563720745104)) (node (lf 126457260597442) (lf 7674584206371291693076) (lf 126457260597442) (lf 126457260597442)) (lf 130857723101360) (lf 9371846803936382615596)) (node (node (lf 11068532857727317475340) (lf 1130512369127571492) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 745555) (lf 828759099599880230) (lf 745555) (lf 745555)) (lf 2089087) (lf 136354072559706))) (node (node (node (lf 1695903) (lf 9371846814931498893376) (lf 1695903) (lf 1695903)) (node (lf 7010591510958326464662) (lf 138001997611078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321693) (lf 3391829)) (node (node (lf 120407060603027) (lf 9371972933313251541088) (lf 120407060603027) (lf 120407060603027)) (node (lf 9371806279240076607646) (lf 108857959956488) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 131407143297191) (lf 100066027552796)) (node (node (lf 12013887651) (lf 138001058529300) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 1071957876316946452) (lf 119310502125765) (lf 119310502125765)) (lf 9224480056518695862450) (lf 1490998)) (node (node (lf 8707709976289488486540) (lf 1130514568285077542) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311307415701) (lf 7969786166841337839658) (lf 119311307415701) (lf 119311307415701)) (lf 3252619) (lf 8412553067204515938358))) (node (node (node (lf 1204243) (lf 119860189937736) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 765688905285599240) (lf 34638576050203) (lf 34638576050203)) (lf 105785658228184424664121374) (lf 3391845)) (node (node (lf 14832345243) (lf 137998775795720) (lf 14832345243) (lf 14832345243)) (node (lf 4765294659) (lf 7674512144379207122956) (lf 4765294659) (lf 4765294659)) (lf 7449698347) (lf 119857237147676)) (node (node (lf 127005338427555) (lf 1130507970141470742) (lf 127005338427555) (lf 127005338427555)) (node (lf 119860593516738) (lf 7969786155846221561878) (lf 119860593516738) (lf 119860593516738)) (lf 974903) (lf 109964048269376)) (node (node (lf 12819243183) (lf 1130522265135022122) (lf 12819243183) (lf 12819243183)) (node (lf 6510288981) (lf 1071961177267748926) (lf 6510288981) (lf 6510288981)) (lf 3293455) (lf 116560447045686))))) (node (node (node (node (node (lf 548883) (lf 9371900852629469298742) (lf 548883) (lf 548883)) (node (lf 12819226791) (lf 1103489672657010736) (lf 12819226791) (lf 12819226791)) (node (lf 794713) (lf 107764488323140) (lf 794713) (lf 794713)) (lf 3277083)) (node (node (lf 10134659219) (lf 8265096218100487585864) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276715) (lf 792714901499052040) (lf 105015911276715) (lf 105015911276715)) (lf 1585320401457348696) (lf 3359079)) (node (node (lf 12684861589) (lf 134701314785288) (lf 12684861589) (lf 12684861589)) (node (lf 14161584323) (lf 6124994649384040972300) (lf 14161584323) (lf 14161584323)) (lf 1630363544824922154) (lf 139648446742556)) (node (node (lf 126456052375714) (lf 1130517865746268182) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449747535) (lf 1071957876451164182) (lf 7449747535) (lf 7449747535)) (lf 17114783927) (lf 125357211287616))) (node (node (node (lf 10000375941) (lf 7822320309438543102010) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 138002266783818) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 7674737355146901635140) (lf 136904298930377) (lf 136904298930377)) (lf 3244337)) (node (node (lf 116558702747794) (lf 136353669906516) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564735) (lf 972867685371379720) (lf 1564735) (lf 1564735)) (lf 15504007331) (lf 3424627)) (node (node (lf 1564831) (lf 138003205521416) (lf 1564831) (lf 1564831)) (node (lf 1026930679425286276) (lf 828744804740546580) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 17114718383) (lf 9371765739143089799212)) (node (node (lf 95669055742114) (lf 137999044821018) (lf 95669055742114) (lf 95669055742114)) (node (lf 1513254010252492816) (lf 7305703376888051138596) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 208914994790492) (lf 2031736))) (node (node (node (lf 95118293082253) (lf 8486511182484352008250) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512780695877238806) (lf 1103492972534120516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 121510733439179) (lf 3195205)) (node (node (lf 153937533648904) (lf 9150593983432754987092) (lf 153937533648904) (lf 153937533648904)) (node (lf 105015911309471) (lf 114361557975048) (lf 105015911309471) (lf 105015911309471)) (lf 13208400242012121219142) (lf 3473789)) (node (node (lf 1335331) (lf 1130512367516958732) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 7969741118750436147220) (lf 48933166964805) (lf 48933166964805)) (lf 2007219) (lf 126455380754476)) (node (node (lf 95119232770189) (lf 134701181026340) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 891813892429758502) (lf 14698569875) (lf 14698569875)) (lf 1720444884563509310) (lf 139653010145376))) (node (node (node (lf 3288473613) (lf 126456722931776) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 1130534361910591562) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305045) (lf 3391835)) (node (node (lf 981871590655615122) (lf 137999045009434) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 21475369008) (lf 5534689831825006821388) (lf 21475369008) (lf 21475369008)) (lf 2040039) (lf 119857237147676)) (node (node (lf 10773348923200854310916) (lf 137998642167828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027399365) (lf 6493992586751244533782) (lf 14027399365) (lf 14027399365)) (lf 2007269) (lf 126456051843126)) (node (node (lf 3288719399) (lf 134701315244070) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 936849889374634032) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3383707) (lf 105565330604086)))) (node (node (node (node (lf 1335429) (lf 9371972910223507357750) (lf 1335429) (lf 1335429)) (node (lf 3288719405) (lf 1103496269726875696) (lf 3288719405) (lf 3288719405)) (node (lf 53332287332425) (lf 972886383511928902) (lf 53332287332425) (lf 53332287332425)) (lf 3227941)) (node (node (lf 10403111059) (lf 9150566955237920948296) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029098) (lf 738672804676943880) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15101272273) (lf 3359083)) (node (node (lf 103914386137229) (lf 138000520839176) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235342531) (lf 7969732107153134878732) (lf 15235342531) (lf 15235342531)) (lf 7315693613) (lf 100067101294636)) (node (node (lf 2617548809) (lf 1130534358420930582) (lf 2617548809) (lf 2617548809)) (node (lf 6375989319) (lf 882806692369694746) (lf 6375989319) (lf 6375989319)) (lf 1693419988264583256) (lf 1638472))) (node (node (node (lf 13221666949) (lf 116560715481146) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 138003206307928) (lf 12282388627) (lf 12282388627)) (node (lf 136354006204616) (lf 936856480941473860) (lf 136354006204616) (lf 136354006204616)) (lf 3391803)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 936839987327189000) (lf 69823216705591) (lf 69823216705591)) (lf 13134604257418382426148) (lf 3408249)) (node (node (lf 12953313437) (lf 1103463281961631756) (lf 12953313437) (lf 12953313437)) (node (lf 1630279) (lf 6272631656766815633428) (lf 1630279) (lf 1630279)) (lf 16040960177) (lf 8264979109117012951084)) (node (node (lf 1417261) (lf 1103478676735262756) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 891813892295540772) (lf 15101206735) (lf 15101206735)) (lf 2007277) (lf 125358553464916))) (node (node (node (lf 94568470151309) (lf 9372062984415078187066) (lf 94568470151309) (lf 94568470151309)) (node (lf 101717107859607) (lf 138001863393348) (lf 101717107859607) (lf 101717107859607)) (lf 1126020867820175514) (lf 3457353)) (node (node (lf 10404224882845128286226) (lf 8412724223781565628506) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 140200551833775) (lf 972881979022753800) (lf 140200551833775) (lf 140200551833775)) (lf 15504007335) (lf 3383707)) (node (node (lf 11208532131) (lf 137998105296908) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 7969786154746709934100) (lf 48933166964745) (lf 48933166964745)) (lf 2023603) (lf 8486484153190006341676)) (node (node (lf 103915728511117) (lf 1103478676869480486) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400632852) (lf 101166210596902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204511772862) (lf 136354877866086))) (node (node (node (lf 5436219409) (lf 9371900858127027437632) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 1130534362313244752) (lf 136352328261814) (lf 136352328261814)) (lf 6510338139) (lf 3318163)) (node (node (lf 1286173) (lf 138000521404464) (lf 1286173) (lf 1286173)) (node (lf 12953575601) (lf 6272559594774731063308) (lf 12953575601) (lf 12953575601)) (lf 1876169) (lf 136349911810076)) (node (node (lf 125355869642914) (lf 1130494776001740822) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 828753600967917590) (lf 1663051) (lf 1663051)) (lf 8121147495) (lf 1523770)) (node (node (lf 4228243499) (lf 134702523826218) (lf 4228243499) (lf 4228243499)) (node (lf 6376022087) (lf 7305793455477668479024) (lf 6376022087) (lf 6376022087)) (lf 3260685) (lf 8412580088802280210486)))) (node (node (node (node (lf 1597603) (lf 7379562422871689527354) (lf 1597603) (lf 1597603)) (node (lf 11215908654132681342992) (lf 134701986332720) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973385289) (lf 972888582535184458) (lf 5973385289) (lf 5973385289)) (lf 3424553)) (node (node (lf 14161240211) (lf 9150611991234194735176) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 855766396733407240) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 827491) (lf 3506539)) (node (node (lf 2080595991) (lf 138001460477960) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 828759097855049740) (lf 55531042054213) (lf 55531042054213)) (lf 1957999) (lf 1409068)) (node (node (lf 162730942447624) (lf 1130500273828397082) (lf 162730942447624) (lf 162730942447624)) (node (lf 14027448519) (lf 6272640672762163413028) (lf 14027448519) (lf 14027448519)) (lf 16712130777) (lf 126457259802696))) (node (node (node (lf 139273) (lf 139650460008506) (lf 139273) (lf 139273)) (node (lf 1499191) (lf 1130511271360757822) (lf 1499191) (lf 1499191)) (node (lf 52233044189259) (lf 8781623065464292442182) (lf 52233044189259) (lf 52233044189259)) (lf 3309887)) (node (node (lf 10604437650) (lf 126458870415456) (lf 10604437650) (lf 10604437650)) (node (lf 96114251522628260181950494) (lf 101166881308680) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15369789605) (lf 3506553)) (node (node (lf 15100780689) (lf 1130494775330652172) (lf 15100780689) (lf 15100780689)) (node (lf 127007486189767) (lf 7231862348601457147924) (lf 127007486189767) (lf 127007486189767)) (lf 1941713) (lf 109962706092076)) (node (node (lf 24741897609229) (lf 1130507971080994852) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322158224) (lf 7969885242734605287460) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1941693) (lf 123159932829786))) (node (node (node (lf 1433745) (lf 8265042170506912530496) (lf 1433745) (lf 1433745)) (node (lf 135802505322663) (lf 1103496271203270726) (lf 135802505322663) (lf 135802505322663)) (lf 6241869909) (lf 3211601)) (node (node (lf 87421711769747) (lf 9371972930014716657754) (lf 87421711769747) (lf 87421711769747)) (node (lf 9371810785588751548574) (lf 107758448312328) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15503777959) (lf 3506559)) (node (node (lf 11476983971) (lf 1130496974890811412) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 936849887495585812) (lf 48933703852041) (lf 48933703852041)) (lf 1859795) (lf 9372062976718496792620)) (node (node (lf 6936768500368374268044) (lf 1130507971215212582) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 117112149942421) (lf 7969885243834116915238) (lf 117112149942421) (lf 117112149942421)) (lf 3195139) (lf 102266795671606))) (node (node (node (lf 1450129) (lf 9371981922920320254016) (lf 1450129) (lf 1450129)) (node (lf 1531963) (lf 138004682096734) (lf 1531963) (lf 1531963)) (lf 6376087631) (lf 3490145)) (node (node (lf 10537361557) (lf 137998104625160) (lf 10537361557) (lf 10537361557)) (node (lf 12953526449) (lf 7231790286609372577804) (lf 12953526449) (lf 12953526449)) (lf 7449976875) (lf 105563585773596)) (node (node (lf 1368103) (lf 134702523662358) (lf 1368103) (lf 1368103)) (node (lf 13826089154) (lf 7969741119849947774998) (lf 13826089154) (lf 13826089154)) (lf 1040503) (lf 126456320278586)) (node (node (lf 7449600047) (lf 1130512369530224682) (lf 7449600047) (lf 7449600047)) (node (lf 7986733079) (lf 972874282844225584) (lf 7986733079) (lf 7986733079)) (lf 3211535) (lf 109963377180726)))) (node (node (node (node (lf 2483101701) (lf 8486367067296275890234) (lf 2483101701) (lf 2483101701)) (node (lf 12953460909) (lf 138001461477438) (lf 12953460909) (lf 12953460909)) (node (lf 8120901705) (lf 1071975470918910040) (lf 8120901705) (lf 8120901705)) (lf 3260715)) (node (node (lf 117108525670547) (lf 119860995244116) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 792723697592205320) (lf 12953559213) (lf 12953559213)) (lf 15504023779) (lf 3342703)) (node (node (lf 6375596055) (lf 138002265882632) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 972878683977744396) (lf 125908377215173) (lf 125908377215173)) (lf 17114718439) (lf 125355869110316)) (node (node (lf 10994520702001000833058) (lf 1130511268944838682) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 16040714439) (lf 828755800930730020) (lf 16040714439) (lf 16040714439)) (lf 2089211) (lf 1785946))) (node (node (node (lf 9887652997286160605188) (lf 8412697184591615311930) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 65425170161703) (lf 1103500668712976446) (lf 65425170161703) (lf 65425170161703)) (lf 12765570287955625001034) (lf 3440961)) (node (node (lf 1543675913) (lf 139653278580836) (lf 1543675913) (lf 1543675913)) (node (lf 106115691372703) (lf 104465953177608) (lf 106115691372703) (lf 106115691372703)) (lf 9003074083391570215076) (lf 3375485)) (node (node (lf 123155906789520) (lf 138001058463756) (lf 123155906789520) (lf 123155906789520)) (node (lf 126457663258823) (lf 7969732111551181389844) (lf 126457663258823) (lf 126457663258823)) (lf 13651122103079349665842) (lf 116559775957036)) (node (node (lf 97318390292645) (lf 1130514568150859812) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 7305703377987562766374) (lf 14698586323) (lf 14698586323)) (lf 69826975096895) (lf 139652607492186))) (node (node (node (lf 1695919) (lf 116561118134336) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 1130534361642156102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820701) (lf 3473749)) (node (node (lf 120409073885339) (lf 9150621011627589025888) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 972891874627551240) (lf 1581121) (lf 1581121)) (lf 9076870067985174806694) (lf 102265050841116)) (node (node (lf 15235113123) (lf 1130507970007253012) (lf 15235113123) (lf 15235113123)) (node (lf 13490512069) (lf 7969849205141493235732) (lf 13490512069) (lf 13490512069)) (lf 991349) (lf 116560447045686)) (node (node (lf 8707709974640019669132) (lf 1103496269055787046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 972878685991010346) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3318163) (lf 8486340043499488362550))) (node (node (node (lf 1812111379) (lf 123158724870216) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814629418) (lf 792710503452475400) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1843297) (lf 3424613)) (node (node (lf 86322065875085) (lf 134700509380616) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 7969660049559096819724) (lf 5033730115) (lf 5033730115)) (lf 6644391979) (lf 123155772080156)) (node (node (lf 127005875298467) (lf 1130511268676403222) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 855785094336987158) (lf 1695823) (lf 1695823)) (lf 17114800375) (lf 1572928)) (node (node (lf 16040468655) (lf 138000118562858) (lf 16040468655) (lf 16040468655)) (node (lf 8120901717) (lf 891820490707484740) (lf 8120901717) (lf 8120901717)) (lf 3326223) (lf 125356540198966))))) (node (node (node (node (node (lf 548899) (lf 9371927874227233570870) (lf 548899) (lf 548899)) (node (lf 16040452263) (lf 1103490772168654896) (lf 16040452263) (lf 16040452263)) (node (lf 8120901705) (lf 1071964475802632260) (lf 8120901705) (lf 8120901705)) (lf 3293467)) (node (node (lf 10403094675) (lf 9150539933640156676168) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 101165002031112) (lf 105015911276699) (lf 105015911276699)) (lf 1585320401323098192) (lf 3408231)) (node (node (lf 14832345237) (lf 137999849668616) (lf 14832345237) (lf 14832345237)) (node (lf 15235326147) (lf 6272568601973985820684) (lf 15235326147) (lf 15235326147)) (lf 1941613) (lf 8412697168098940895260)) (node (node (lf 126456052433063) (lf 1103500666028621846) (lf 126456052433063) (lf 126456052433063)) (node (lf 5302214727) (lf 7969849206241004863510) (lf 5302214727) (lf 5302214727)) (lf 16577781943) (lf 126456722931776))) (node (node (node (lf 11074117765) (lf 8043681238323460374586) (lf 11074117765) (lf 11074117765)) (node (lf 3959873587) (lf 134704134553680) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454554312) (lf 7969885260326791331908) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3309873)) (node (node (lf 116558232961156) (lf 139652204838996) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244535) (lf 90166262005768) (lf 35738356244535) (lf 35738356244535)) (lf 1035953273856082082) (lf 3473779)) (node (node (lf 10671579287) (lf 16442441736) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 7010438369321756573716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203773452495) (lf 7379535393577343860780)) (node (node (lf 102266259734699) (lf 1130534358689366042) (lf 102266259734699) (lf 102266259734699)) (node (lf 1513262256791076880) (lf 7969786163542802956324) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2056429) (lf 2080894))) (node (node (node (lf 774704907479523460) (lf 9371972912422530613306) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101717107957927) (lf 1103496271069052996) (lf 101717107957927) (lf 101717107957927)) (lf 121510733373595) (lf 3227973)) (node (node (lf 153937533632520) (lf 9371954912317672259668) (lf 153937533632520) (lf 153937533632520)) (node (lf 140200551866551) (lf 118759604551688) (lf 140200551866551) (lf 140200551866551)) (lf 13208400242012121219110) (lf 3506557)) (node (node (lf 2617548835) (lf 1130514566540247052) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 6494019607249497178132) (lf 40136939708425) (lf 40136939708425)) (lf 2056439) (lf 136350985551916)) (node (node (lf 130303739125901) (lf 137999715909668) (lf 130303739125901) (lf 130303739125901)) (node (lf 981901281160872082) (lf 909828290939273254) (lf 981901281160872082) (lf 981901281160872082)) (lf 140204310388927) (lf 126459138850916))) (node (node (node (lf 5435957261) (lf 139650862661696) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 1103500669920936016) (lf 136902151184567) (lf 136902151184567)) (lf 15101304989) (lf 3440987)) (node (node (lf 981886983952629915) (lf 137999716098084) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575613) (lf 5682263784414951669772) (lf 12953575613) (lf 12953575613)) (lf 1892553) (lf 123155772080156)) (node (node (lf 125905692565667) (lf 1130534358286712852) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270277) (lf 828752501456273430) (lf 14564270277) (lf 14564270277)) (lf 2007253) (lf 139650191573046)) (node (node (lf 4228259887) (lf 137999850127398) (lf 4228259887) (lf 4228259887)) (node (lf 6376071239) (lf 972878686393663536) (lf 6376071239) (lf 6376071239)) (lf 3178765) (lf 7822284278442500816950)))) (node (node (node (node (lf 1597573) (lf 9150620988537844842550) (lf 1597573) (lf 1597573)) (node (lf 4362477613) (lf 1130517867491098672) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769429) (lf 108863999950918) (lf 66526963769429) (lf 66526963769429)) (lf 3227943)) (node (node (lf 12013723795) (lf 9371927884122838220872) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 747680004065902600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 123709823844560) (lf 3391851)) (node (node (lf 121506572181645) (lf 16443179016) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 828753600296828940) (lf 14161633475) (lf 14161633475)) (lf 1941733) (lf 102266124582956)) (node (node (lf 3288653833) (lf 1130493676758532122) (lf 3288653833) (lf 3288653833)) (node (lf 7449731143) (lf 891813891624452122) (lf 7449731143) (lf 7449731143)) (lf 206716307161204) (lf 116561655005256))) (node (node (node (lf 13221798021) (lf 123157785346106) (lf 13221798021) (lf 13221798021)) (node (lf 12550824099) (lf 16845832286) (lf 12550824099) (lf 12550824099)) (node (lf 136354476007624) (lf 7969930297422576746566) (lf 136354476007624) (lf 136354476007624)) (lf 3211583)) (node (node (lf 253975) (lf 136354072559706) (lf 253975) (lf 253975)) (node (lf 96111964126363120197550110) (lf 972868784883023880) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 13134568224772871192612) (lf 3424633)) (node (node (lf 15100797085) (lf 1130484879725854732) (lf 15100797085) (lf 15100797085)) (node (lf 6912811079) (lf 6493992585651732906004) (lf 6912811079) (lf 6912811079)) (lf 1958097) (lf 8486340038001930223660)) (node (node (lf 26941055131685) (lf 1130500274499485732) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206729) (lf 936849888569327652) (lf 15101206729) (lf 15101206729)) (lf 2007261) (lf 126458065109076))) (node (node (node (lf 94568470126724) (lf 109964048269376) (lf 94568470126724) (lf 94568470126724)) (node (lf 135802102669479) (lf 1103512763743715396) (lf 135802102669479) (lf 135802102669479)) (lf 9224362949183415074970) (lf 3195211)) (node (node (lf 10404368998033204142098) (lf 8486511200076538052698) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 140200551833759) (lf 891820483057057800) (lf 140200551833759) (lf 140200551833759)) (lf 16040911047) (lf 3408255)) (node (node (lf 11476967587) (lf 1130534357749841932) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 855785094202769428) (lf 48933703852101) (lf 48933703852101)) (lf 2056419) (lf 9150611975841031946284)) (node (node (lf 130304007577741) (lf 1130500274633703462) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400518164) (lf 1071957877524906022) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140204511707326) (lf 139653412798566))) (node (node (node (lf 1187981) (lf 9371927879724791709760) (lf 1187981) (lf 1187981)) (node (lf 16644513974) (lf 134704670687320) (lf 16644513974) (lf 16644513974)) (lf 69825498701915) (lf 3342687)) (node (node (lf 15944730714125) (lf 138001863581764) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 6493920523659648335884) (lf 106115557171377) (lf 106115557171377)) (lf 2040009) (lf 139648446742556)) (node (node (lf 1026915284114751620) (lf 1130496975025029142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107521091) (lf 7231871356900223533078) (lf 6107521091) (lf 6107521091)) (lf 991351) (lf 116560715481146)) (node (node (lf 7449468971) (lf 138001058709546) (lf 7449468971) (lf 7449468971)) (node (lf 6376022039) (lf 7969876242132420296752) (lf 6376022039) (lf 6376022039)) (lf 3293453) (lf 8486367065097252634678)))) (node (node (node (node (lf 106663500726404) (lf 7822284280641524072506) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879702701) (lf 138000521216048) (lf 11879702701) (lf 11879702701)) (node (lf 8120901717) (lf 972891881070067792) (lf 8120901717) (lf 8120901717)) (lf 3457321)) (node (node (lf 7748434236364146507923) (lf 9150620998433449492552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559227) (lf 972859988789870600) (lf 12953559227) (lf 12953559227)) (lf 843875) (lf 3162479)) (node (node (lf 4228112411) (lf 138001863180296) (lf 4228112411) (lf 4228112411)) (node (lf 11953868501719538221060) (lf 7969786150348663422988) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8523735143) (lf 116559775957036)) (node (node (lf 162730942431240) (lf 134702523695130) (lf 162730942431240) (lf 162730942431240)) (node (lf 16040730831) (lf 828753601907441700) (lf 16040730831) (lf 16040730831)) (lf 16712130745) (lf 136352864600136))) (node (node (node (lf 4899086345) (lf 8265096210403906191418) (lf 4899086345) (lf 4899086345)) (node (lf 34638307680295) (lf 1130512370872401982) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189211) (lf 972891875030270032) (lf 52233044189211) (lf 52233044189211)) (lf 3350935)) (node (node (lf 12215050386) (lf 136354475212896) (lf 12215050386) (lf 12215050386)) (node (lf 106115691405495) (lf 891809487940616200) (lf 106115691405495) (lf 106115691405495)) (lf 15906676933) (lf 3539321)) (node (node (lf 15101075613) (lf 1130496974353940492) (lf 15101075613) (lf 15101075613)) (node (lf 113263121064130) (lf 7305649324896429572116) (lf 113263121064130) (lf 113263121064130)) (lf 1941681) (lf 7822320301741961707564)) (node (node (lf 26941055082509) (lf 1103489671851704356) (lf 26941055082509) (lf 26941055082509)) (node (lf 696403) (lf 972867685774458916) (lf 696403) (lf 696403)) (lf 1810621) (lf 125358956118106))) (node (node (node (lf 1695889) (lf 8486403099391829803072) (lf 1695889) (lf 1695889)) (node (lf 135802505322647) (lf 1130517868967493702) (lf 135802505322647) (lf 135802505322647)) (lf 6241869853) (lf 3244369)) (node (node (lf 102815008792731) (lf 9371981937213971415130) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371810785588751483038) (lf 936857579513495560) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 131407143526599) (lf 3539327)) (node (node (lf 12013854883) (lf 1130500273425743892) (lf 12013854883) (lf 12013854883)) (node (lf 12101460469257547055112) (lf 972878684514615316) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1859763) (lf 105565330604086)) (node (node (lf 8707709976289488486564) (lf 1103490771497566246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510599237829) (lf 7969930279830390702118) (lf 121510599237829) (lf 121510599237829)) (lf 3219847) (lf 7822257256844736544822))) (node (node (node (lf 1712273) (lf 9372062987713613070400) (lf 1712273) (lf 1712273)) (node (lf 34638576115755) (lf 666609712007053320) (lf 34638576115755) (lf 34638576115755)) (lf 8523604059) (lf 3514795)) (node (node (lf 10537361549) (lf 137998641561608) (lf 10537361549) (lf 10537361549)) (node (lf 869299194305118384) (lf 7305577262904345001996) (lf 869299194305118384) (lf 869299194305118384)) (lf 7449894987) (lf 109961632350236)) (node (node (lf 6912663591) (lf 138001058545686) (lf 6912663591) (lf 6912663591)) (node (lf 14631420107) (lf 6494019608349008805910) (lf 14631420107) (lf 14631420107)) (lf 974951) (lf 136351925076026)) (node (node (lf 11879702699) (lf 1130514568553513002) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856315781142) (lf 882809992917844030) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3244303) (lf 7822320307239519846454)))) (node (node (node (node (lf 1409392645) (lf 9150449853951027707962) (lf 1409392645) (lf 1409392645)) (node (lf 11879686289) (lf 134703329247300) (lf 11879686289) (lf 11879686289)) (node (lf 123709622493385) (lf 130854232637534) (lf 123709622493385) (lf 123709622493385)) (lf 3309867)) (node (node (lf 117108525670533) (lf 123159530176596) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559197) (lf 101166075904008) (lf 12953559197) (lf 12953559197)) (lf 15369789635) (lf 3482023)) (node (node (lf 6375858207) (lf 134704133701640) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 1071957875780075532) (lf 125908377182341) (lf 125908377182341)) (lf 16040911055) (lf 126455380754476)) (node (node (lf 102816082665643) (lf 1130512368456482842) (lf 102816082665643) (lf 102816082665643)) (node (lf 1071971074416656582) (lf 7305676355290286866468) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2056411) (lf 1835104))) (node (node (node (lf 1206980094371930116) (lf 8486484160886587736122) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 65425170161687) (lf 138001460740158) (lf 65425170161687) (lf 65425170161687)) (lf 12765570287955625000986) (lf 3522881)) (node (node (lf 5972877333) (lf 139654620758136) (lf 5972877333) (lf 5972877333)) (node (lf 140200686117047) (lf 107764488110088) (lf 140200686117047) (lf 140200686117047)) (lf 1892455) (lf 3391869)) (node (node (lf 123158188507292) (lf 1130507969470382092) (lf 123158188507292) (lf 123158188507292)) (node (lf 126457663250626) (lf 738671709057744916) (lf 126457663250626) (lf 126457663250626)) (lf 2023669) (lf 119858310889516)) (node (node (lf 97318390292621) (lf 1103496268921569316) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 7969786164642314584102) (lf 14295916739) (lf 14295916739)) (lf 69826438225983) (lf 125359358771296))) (node (node (node (lf 113261375897744) (lf 119859653066816) (lf 113261375897744) (lf 113261375897744)) (node (lf 9076653869361651925142) (lf 1130517869235929162) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101305051) (lf 3490133)) (node (node (lf 120409073901723) (lf 9371981940512506298464) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028272) (lf 114355518177288) (lf 175926223028272) (lf 175926223028272)) (lf 1892581) (lf 105563585773596)) (node (node (lf 8338730055520019054755) (lf 1130512368053829652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013063) (lf 972858889681436692) (lf 119311039013063) (lf 119311039013063)) (lf 958565) (lf 119858981978166)) (node (node (lf 8707709976289488437388) (lf 1130517866820010022) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002018649834406036) (lf 855785096081817648) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3350935) (lf 9150422830154240180278))) (node (node (node (lf 1812127763) (lf 126457259802696) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814563866) (lf 101164465094664) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 53332690051153) (lf 3457381)) (node (node (lf 103914386186389) (lf 137999044263944) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 666609716973174796) (lf 5033746499) (lf 5033746499)) (lf 1630363545496207434) (lf 125354795368476)) (node (node (lf 127005875364007) (lf 1130512368188047382) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 882806692101259286) (lf 5436465227) (lf 5436465227)) (lf 16712130791) (lf 116561118134336)) (node (node (lf 11745452199) (lf 1130534359763107882) (lf 11745452199) (lf 11745452199)) (node (lf 729173) (lf 909834889216999492) (lf 729173) (lf 729173)) (lf 3490073) (lf 136351656640566))))))
set_option maxRecDepth 524288 in
private def p25302 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16842ce82eb05a608d465d820103d233541b68ce300a217dc2ed860f031e242468b8d218296130c0bc4cd599aa063c48e4cfd8d52183a66ac0ed197608040928d1903d2348466984fb19a9337e0c788fb11fe01fc2ebc0510bea063c2eb88ff0c0231540674cd592de335467e8cde9a4303b40f48d1d09f625bc66a8cdf01ea347e4b78955017a242268ec06900ca23d268dc18b031e240a68cc12b049602e268bc59f123a31b448d4d15996624f44b685a7024a32ec17580550282279c1f489e3091a14ea689c9db18da2762688c39113cd343e1f989e69a1b01dc246814099c733dc6714cdf99be264c02885f50bae18040678d0b887627f267eccb719f9342607680ce9a0f16842ce85530a8e049465d826105b534164ed84c314a5340e35d85e8989f167c4c889a1098631b44cf46a18a7a169462786a08d7b1af42e24d018aba1af464a4cff804e011a67ec069121133ee35d861a99f317cc35c85e699ef0e4c677464b87160e3c52945df8c9601442ef85fc99eb17dc0284cf38d521922678c145035533be2cf837699d708040d54cd78b3e0e2c1c78a0b18da2822668cc6d14b524f66688ccd196e335c49e89ee99b70e444fe4cd580f601fc6588992927b336c16a8cd119ae333410285a10b3a049416b82db04a624f44bb8cd5022a01940d882dd03de33ac02f8ced86fa189a675c5a719c301dc29d4cd59332327c005801102d6335266dca0119af081465d4cd1840a335c0a68cdb024a08140378cd719a20b542d0859d05ae0b6c02f82dd04a6334c67081ad19d628040f4837d19da01a43134ced86fa2424676839309f62472676c1e919c6189e02885fb042a17762ee862699d725dc08a899899d3339c4d2811d12d1339e08a81191315339627d898099c701b4034892099c30534013816a99af049466b4cdf932604544b74cad820632b266ec20519b709240c04cd98d32181266bc2050b42167416d824919ab26cc5008191122133462d08155035517862d0859d05d2092416942d585aa330c50c42d58bc20b542d585a70416075c1008cbb146517860928cd105aa072c50c892b0b4216742f082d7040a063c4f44cd381ee32fa668c2d519863332667c6bb0c0133362d585a70b42076c0ef82011991332e0ef8cc9829e06aa663c601198b1aec2fa4cc3824a16842ce81fb19830bb416b42d585aa28ca65fc5a10b3e039a16ac2d5197532f60298222997716842ce812505d60b5a658c129193d0b562d0859d05aa32c265cc08501650b5602a8cb713fe0b540fd8a19035e27240d8894f004e011c125898d0206259c05e892a85ab32ec51982e91432049416a85a10b3a05b44e4818b13d232e412482da997704942d0859d05ae32e616a820503f627a450c818b02da272265bc5a102e518462ee8610996b1b3c347c6c10d1d32be2d0859f195d05ce10081a682db05b40068172996716842ce824b19630bac1694caf811a03aa656c025008d32ae2cf838d071232a652e8c6d14c91d562d0859d00a6015416d4753840a1d460a6818085ab0b542d0859d05a617861758a3285ab178416a8599146517960a681828bc313b42f2859d0eaa0a9439c892b09be1d4424b85730ea61a242f086d10b851d4e2628ca9098d17962b782a505aa0fe4653859d09da1cec2c686ab0bca1a1426f8753092e1314263892b19530d2c0c78a6d0a722862653c56b0b863116622858c85ab13ac16a4ca586020cea651c00f002a05aa16ac2d509da29cc2ce87390eaa137c3a88573092e328c36885e10d1213141a6892a994716743aa82a50b8532862b985c30d7b1b2c2f284e38d7a169216ac2d509c5327e2d0859f01d5138e152898d14e623cc2ce8c47193e1cec2718753092e15b42c786ab0bca1a141f584c4993f101c5394c478ad6311a16ac24b14650b4e16a805905a532762d0859d041214a464dc05b05ad178e0ab81590ab516461e6865f0b22178c35a4c9988b6121264bc56d0b1932562b585c499271abc2f0863d05bd174e2e98653074932461d0853a84cf16042b182670b35323e62e8016991b18e4314c6cd0c51322e2f0863c848702c412146a58d4a14f2644c59d0afa172a559cabd156609ec54c45ff8bc617fa643c03908122a5a331c6cd0cc5321633186cd0d55320e03a82228c5717843158242990314f433386b10d491986366866098ff16841478291045e0692253c4a70ab531f6110821900bd14ae29585b8894f004400984a687ef15ec20280b107ed31ee14f85b898f307fc0d24c778b1a120c339c6af0d6219ca63ac00b00260c8a639c28f18ce053c638c2010349070e0a781c3034531be15c828e98db0e64184837a98d702140504c69814200440b842938b420a641494c678b420a4a632c59d18c70a742dc4c6180ae016c09e44d38996134c2ad4c5f8b4a19f435886c298bb05440a9855a98b70e6419b4143824604f209fc14300a604fa62cc5630afa166a62bc48b0b71315648e843b12510dce181839306e5314e2b8841b0b2131462d28663189f1b3435e4c4d8406069a625c55d0b1e12b4624c6ad0cf71b0433d462183721694310869f0d89311e2c785c3188b1aac621c6cd0d9531062ae856f0816164261fc55d0ae2164261ec3bf0782005a13ec227054e09f261dc15503fe062261cc45308da0eec21e419382ee064a2c6c55d0b19) (q (ReplayFast.packedGroup 6 0x3392056c5530a8e02b44108a130c6a0a9413286308de325dc0284631847607c4090811300b6063c0c686f1134a26544c78d691a9e18c44c946f1831a063c11d86f119be28bc17a8a168de301642ce893504f626bc4d982f50fd21fcc065846f0de204bc3f549b393de35a44d949358b3e168449a87d89427284c31ac821015a01640c7818d1a0e280c31a89b49a271b0467fc6a30a79284e16e8821015a04842a98547054a099450989a519bf07c4089805300b2063c0c68a17138e088c6b48d530a6206b429c89fd129a29d4535814b04f6018c1c28cdf0339284e11d8a1308ee167440049358b3a168423b87e0904302b409080590b3e154c2a389911a0e09944ea89e7104221bc21d89db18da0fcc4ec486f8b3e16742d08a13054e0aac421482193ce344c02c80ad1a0e27542a9854704ca04844c8811300b6167c2d08821139606ac0d38015035a0dec4ed843b0fd208744e7806903ce189a3f4c59f0b3a16843f4886f055a2062410c9e700b202b468389d5024226442cf859d0b4209ec49a882108ee206249ac059015a341c4ea81ed13ce344c0968935139e0bd44e949358226014c0348627035a06c40d7893519fe26aa6cfc27b055d367625f85289b3727fc6b489c89b330fcc4d24d9780b633ba6cac1ed03c6280a6c9c05b00b216741c3838b14b629d46c8c4db0a51363e27d8a629a27167c6894d8d86ee294a6c5c1f513fd36262cf89bd18da0fcc4dd4d818b3e28e463683f3146d25f602d80590b3e31b41bd897f002a0be4181818912fa12fc6bfc3470665331625f81829967016c02c859d145b13442944a21872232aa509c59f0b3a168440382a90fb125de2fc86990c6518d66b489f100b6167c2988a4109f60ddc51c461f85ba06b411140338b3e154c2a38039006a00cc659818f031a18d44d98a011ad227bc30f805900ba07ec0fe8a1d04ba28cc50989770166004c1bd84fb1449284e0f5814b047602f4060895b145a284c51089988c3f35a44f781eb0296154c2a38cc300ea287412e861f12ee08ec05e80c112b628b45098d7f1331288607a8cbe9427046c2d0807f04f61f4c1b3836906c628845148a2305f60e040048051198a175230fc0ad024634dc059811704f60044005805f06fa05ac02881ad0bf60674336861e8c6b32cc0c6818f0c6a07840f881eb135e284c66189b4942735a466189f0935f16844d78cc913d518d6659858b142518c60a58631055e0acc13d85bf0a62269a318c59d0c6218d4354866d0c1e17ec0bc8051097e0e4465581fd0a5135ce6b989a69ad3053c6b44a13831a063c0198035007235bc5094d7384f627fa509c9af1426280c1758272942736044ab80c3017a284c4b98caf0246265403e82a50b4209cc13782dd046a35cc49c806f038a35b430380ed013604f43b5841f0edd35ce08b807d054a168407786071ada053c0d481ab035a080c01e8a190bd2335c6b94607822e181a6c0c2a51b01191e35486469b0f053c0ed4d2783ee272a659c9d31966330c6934cb39966274c2c58d819b0236160428d83824602d26c0c5530a8e09941374d7f8b3e168404380f501d135f62d081bf034d35ee1b3842c9af301c40128d7782060122635c10318d532ce4e9858b1965181e15780cd0c6a19b43034cb392a602f44b68caf132216ac2d48cb3126a044407786e29aeb33e40284cb392a602f44b68caf132232cc4ea81170186278c01a80390b4235bc4e7819103ce26ac139826f05ba08d40e289cb04f61dac157836906c618d44ef89d90cda0e0469d41c5804e07140a7816a9ae71aec6b8c5f500a1331e13d8051198e03326b7c2f504e535b64f5827b140535ae31e82e49ad316840de81a899bb053466e4d67817a256a6b2c27b0339358e22983bb08da10fa6b0c46d11b534fe2ae8d3e9917083c1724615991618526afc5a11a9518b6360862c9abb137c0b84d5b85ea09726acc6590c6e17c26abc3951aab0c0419b4d4f80d6353a6a9c0710396088a6a8c3610679353e29c89a29a9b01c40e58cfe8c7b1abc31e4d4b82aa07fc0d54d49931616fc4c64d4783f206026a2c58f1a87169435686c10d7d185e34f86168b23021405b44178aba0ee420b84550b2135060fc87509a7f15ac2c74d3d89aa061a332c6c10cc91abe35886ae9a7717ec0284d39933632bc4bd4d3792ee34d665789988cb71b0432d4d338aea11c42e24d3194720e2c5204ce98b4206a40d3801100b2327a657c127195d32b60378cac8d971b343658c949963264c27d89a08baf082c658893d0bae33a2658c5d7196233a64e9818f1221315662a88fe99631684104859d024a0b6c2eb8cb704a61344294818306fa0e5c0088cb119d216742d082d705ba27bc51481e300da189a697c1e303ca272a696c9fd07e627d22ebc20b0bae349e6938d149a270e341c48d129a5716742d0812b04960b6a694c087196133b62ce8ced0a51175e2eb8d27841232ea692c37b1a470e4c29d45d78bae0b5465b8cb319760174691818f1211348e27d818f0226167c47d891d022a0dec47f8013193d175e10585d699bf0144662861a99ab169c64845db8b3e27dc63689f48baf345416a8d1903d2167c0928cbb05d6015402e8201027603b466a85db199a334c1bb85d719be01a427d89088baf26844c0891d00fe01a42eb4cd587160e446778a628bb7) (ReplayFast.packedGroup 6 0x33bc09187eb047e298c52483e914c12926158805b019a01ac677823f14be2924529423f8562016402d80ad019a01a4035823f1952357c27d84f29493014c1af848d076908fe3f9823f14ad0ac60928123019a01ac0568d5f0b3e16742d082b1149233146a0827b1086352427d85bf14d2342c4c54d4994ea0fcc4c64d41928e28fa524c2b102460494066806b015a357c31a87eb128609ec6858a4914d1342e1f98cdf99ee29aa668ccf714d929a65328a630b7e362a524c0ad1abe03340358635056210ec4bec4fb14e9250e51f8a3b0876337a3f5ccab19ee261231ac9fd13f210ec67b89f68563048c066806b00d21fac158853307e6285a158c3f314d508fe2998a1719ee18d2066c0ad0242016c02c859f056203344cf8c6d0fe6354a066c2b1047e02b46af811300b601640668123024a29244be80510bea17e435d86990c0219ac53487f30b3e29a46368cd11286339403f80d304f624c24a1c98d12862902668c8eb13e2176c4b789fd04f227fa534c97f13ea28dc4a1c07f04f6034a2fec5bf1b1d0fd62fe8050819b0ac411f80ad1abe044c02d80590b3e048c0928935149213cc4be827b00a217d42fc86bb0d3218043198a6907ea31b46548cab128601fc066494384f6115c27d8a6311e210e42df8943056932ae4c5843b130132a653a843b12a10fd66af84f304f6167c52e8a5b087616fc52982b506f608d41fa4a69815a016402d82b10b3e1fcc52d843b1b19292652481ed03de28dc3f98a409493357c4f889f50fe632ca49bccb3126d25f602d80590b3e25f45108a5b1b2635fa4bec7f30a66296c1c18a5692a3167c65449358b3e28dc51f8c6d087628e2279cd0b0bb50ac627982b1024a24d44a3c3f312f524de4f881ef148113ce1588cd1015a357c09589f1148213cc498c4fb147113ce0568d5f12fa044c1588cd1148227c40f7805100b601642cf837b19560c0c51a42b192fa334411f80ad1abe044c02c82a5196601442fa86bb0c02186c4a381230c3e0ac427980cd198a000c03e807f033a25440d68d97195a25ac0da893089e7048c0568d5f09e5187e2cf859d0b4213cc42180d300fe3522279c27b19890ac607680ad1abe25f40898cd1196601444a381230bf21a6431985f50d76186c300823f01963314158861f126e292453481ad033a13cc0a4896a94d3014c0264a499b220fcc49849379abe32cc6a68d411b22253c11a85bf0569187e01d80ef1b220fcc4a842b1822602b46af897d19a232cc0288947056224da279c19d029227244e384fb1b110ac602c80ad047e0a946af81231b2e014c2d585a700760774158813104450ac62d58059015a08fc66882a51abe25f40898cb30246365c2d3803b03ba014c66281450c3e0ac41a0834d069629a452483db08510ac60568d5f12fa044c6688cb300a217e434c86330bee1aa4324823f00a6016409f82af05ba12fc158847709e5365e2a98547029a35040c1825f05ea1394139494792fa3344056812100b601642cf8d5306f632ac181899c928713d427c8238926f24dc02d80530b3e0ddc02489470876253249bc0ad1abe3344659897d047e044c0298059005a009449b81451285187e29c823e855f061c111823505ba0aba0a2c0510bf21a6431985f70d5219242fa86bb0c360d1c17d8333097e060c0c38145046a067430f82ae9b23262c4b2894d00fe03bc0664d8b8b3e16742d088431b0310ec6b9c3f31301354e0568d5f0242336e65889a6998b25bc1f989fc996707b46c54cab8bee1aa432482f9002a0d1c662833292fb33441c7838d14e913ce19982ff09e524d60928a3e89ef1784517423f815a08fc27b8a03196624f227bc0ad047e016c02c859f09ee335c50c87f314120e1c1bb8a0a8fe716746c8436f84f600141b780d289ef02b46af823f13d607b408980510bf21a643198121047e2654056811300b601646598a19142e357c4f581ed04f6167c2ce85a10b7e210c15a843b046a282c1bd83f5802a060211fc0ad196608fa1f7ccef14a508fe0568d5f127a293409081130b3e354c11f89a71ae6048c4c68a7500fe32ac02885f50d761804069843b14ca31b41f98a5c847f0484056893d1abe29346a981130b3e0fbc27a84fb09f20fd402885f70d52192427b823f134a26840918c6d12d20fcc4cf44f787ea16fc28b84f380b6167c5318c6d06f6296c17c83030fe50fd62cf8391126908fe2ce827b0b42167c421811300a217d42fb85f90d761aa434c86010c9218cc15a823507ea048c11f807f019a115c1dd8238847f02b44be8980847308fc11c86a087eb016c2cf837711e10fbe089899311d6336c091805112de27f42fa85f90d761a64300866b04f20fcc2ed42798b7e01fc21d84f709e6034c067847b04f2116c1fa83ef0d4135fe6368a629aa7357c52089f1147e048c4bd84fb1b01192e3258a5d070e29926a7c5f300a1337e67b8a3899a332cc0564a4d9b2a079c4f840ad824602b2509c4cf141125de4bb81f303ea27524bbc9e903e2290249ac38f1043334453147f39afe293231ac43b141518c629c89f8847b167c2ce85a10b7e09ec42182b5087610e421b84f909ea276c4788237847a08dc35040ad815a01642d0896d0c6225bc0d5814f031a25aa318c0ad12da18c431a898c8fd701a403589730a66261231ac18f0a6225ca318c0ad1b2e))) (q (q (ReplayFast.packedGroup 6 0x1684425803709ce20aa655c1ed195633dc21c4cbb847a3622648c5a719223342655ca2100a217ec336869b0bf21a643198cbb0b7e0ad411a8cab0a3532ee0568da51442167c6368a5d197629b2655c4bf030d10de0668d51019a34b421b806900d6250c6618caa886f08e441a8d2d148207bc2cf80cd18da288408c80510bee1aa430784371b2e36ac6d48dad87260dda6d5ca21023229040f78cbb80a217cc35c86531975345668a89d29b2f27640c78a08886f20d451082391a5a29042cf80cd18da11dc08c81ef00a2365c21b8d909b2f02b42ce85a113aa365c16b44378bf619b434d81ef086d36a60f780ad0b3a16844ef8a3b0296130c16d823502f136466618a369a5b20d42a3859f019a31b42a784dd047204642ce85a104f607b469685bf109633dc6d4806b1b2136a62df8a2100a217cc2fc86b90d32194c31982b50b3e0ddc2df859d0b42151c2cf8c6d0a9e13744258a21072636a42618a7313bd36a60bb89d89a5b34b40358cd09a5b27a40f685470b3e31b42a784dd144201442fc86990c6634b26d3c30306f134b623b8d2c9b4b0e4c6d1c07900bd34b62ce85a1109605dc15a423d85f20de211cc835047a08e46af8d8113e108e611e8d2d047208040fb8da193aa063c50142399a5a08e40664d9785d2274a11cc59f0b4208e26c8c9df0986295a520c2d5148134b611e859f019a31b44f88d2d019a35462cf8d509a5b34b44b78d2b13dd08f6066859f047a354602e83769a1701a40358cab99ee283a21cc5a70a7508f60668835087223c411e42378b42167441584e7046d23c66af8a21023232cc02885fb0cda1a6c4ff85bf0a3618d625f82378b3e08dc0c14439815a0184034806300d618d402f8393141e35f44a5423d906a167c06685a1047a08e421c44f38032010221cc5bf106a288408c82a512ee01442fd866d0d3613cc4e584378986146a11ec59f0b4227fc11cc1ab046f00541bc40cd887603346c8843b047a27dc06681e1106a299447884370872288408c80ad04f616fc27a84f9046e07e4505806900a217e434c8633056a08d411c8caa846f20d421d8a65047a27dc06681e11442046411b803500a132ae05c8caa846f10ec4ed85bf04f613e427a88f1086e10e408c85f90d3218cc11b82b4847b20d45108119019a078421d81f7141601a46af8a65040228e42df805d047a25f425f8d511a0925f602885fb0cda1a6c28d40cd847a02b44be88350876299406689f703de08f451081191a16014403485391415342e41a843b019a27dc11e80ad0b3a16845348a3905ae34f46c089da94d317e434c8633072a294c53281ef023209ec2df82b514d2289611a80b8847b20d421d8a210232297c0358a2503c201442fc86990c66342c4fb823d1b2328e410281fb1a9908f62d3823d03f214ea11ec43b047a2992685c5a703ee14ea512c835015a28946854d81998624f2685c5a700be01d429d4a258876297c035883514ca288408c80ad0b3a16841cf832d019a27dc0f780510bf21a643198d0b126a0b6c16b8d3d13b609245124d3d831e28941748a0a9a1710ec53281ef023209ec2df82b5046a34f411ec11903de08f2066c43b0b42033241ac59f047e20d2654c39b19dd20d62978835195207f41038d8c995320d453580ad0b3a16846858d8113fa32a408b8ce7147e0b6c66182531b1b285c0c789e69953167429484bf106a298c6c88a3f195236346c9c37f05fe36226c8c59d0a5212fc1bf806b03da01442fa85f70d761aa4300864906de36246c6c4cf14b536261a583329b0320d46a94d0b906a298c535839d14b6360451f8d5313fa36246858ce69b131684056859d05ae0d2c41a8a6300d636240f18a171b170ba45174d8986fe174a654ca6306fe01ac32486a90bee01440f18ca89b0320d41ce8a5b06960dfc03581171aa627f40f685d380a2174c2f94d538b42357c4e3493980d2018c49c4835906a081c0fe805d0876167c1bb8d4d941629860c789da906b167c6a683770b3a35342948835087628e453084d11a0d353641a843b073a0e6c5298a611b0120d60568835137b0e5c4bec07700bd20d64de859f12fa07b411f843b0232167452f806b070601442f986b90ca620d42948cbb099e294a65dc38300d629ce1a5846d075120d621d8a5f00d604641c180510be61ae4329839d14a60d2c52f83830b3a168441a846f074503366af80cc937b26f465d820914e628fa65dca73147e32ec51749bd8b3e08fc4de4d41835e175a4dec9bd087628e41048cbb1449342e6958a2e9953330c50b4a738b4209ec4fe8d5f0406271e0d589e7029e06344e34a61947208246958a2493f7168410181ab002a167c1cd837a937b09ec4bec43b0b3e08fc158c5a113ee357c10180cc847f0e6c1bb40cd8356276c0a7818d137902b609080cd00d201ac0568995134633dc2998d52815b03340358069015a016c02c82b119de1fac4fd823f12fa298a11fc9fb047e016c67781250b3e16742d08a61108629cc2df893094e7167411f85a10b3e2984421805900b602b4066806900d60ac43f58123131a29b41f4847114e6123441d4a6193f6016402d80ad019a01a403582b10fd633bc092827b126229024fdc05b015a033403582b10246357c4fa896f13fa27e41f489fb06be292626a833c8fd71fcc504853314ad08fe066806b00b6) (ReplayFast.packedGroup 6 0x294241ac00703f223c2318c24d1a8e004405d460f822e046451f45fd8bee1aa432485f50d7618046c98d8919be28e2260c3810bf903c62998a28800f330c00380f10a7228ea078c037015a130407845bd8b3e0df41bb864a89830df42cf8531144229d41c7838b1afe28d2078c007006e02b42cf859d0b42183c29880f113ce277c4f485bf00f2210c02f827b1a4d03c608b80070c1e14c44bb8051006e167c2ce85a101e20cb463684c11a1616f2198c079066116f6056807500be07dc31844c1822e01442fa86bb0c9e180401b883506de2542078c977006e02b42cf854f0a8e16742d084dd146a03c4261883f11ae09ec2df89b513f903c62fa86bb0c36180408b80370b3e16742d08a7511e620d413d814b10860344069819d107e16f403e8083010206b428584c10d42259c0788cad129d183e00380370b3e16742d0853112ee183c4dd839514d6277c53685bf108609ec4fc8d69031a2702307c0370b3e153c2a3859d065a137430789e713be27a44f1c5bf11ae0f9c19789e306d2223a307c11700a217dc354860f00ba00dc2cf859d0b4228cc261883f11ae09ec15685bf13fa33c40bc4a33822e01442fa86bb0c9e180401b80ad14ea29b441a839314d20dbe1b78370928b1aec327433183ee017a003c0370b3e0cc42fe8007147e275451b811918da28e4298897700a217d435d864f128a0dc22fec59f07060dfc4104007800e0cc401b80ad0b3e16742d0853112ee28d42fe89e713d216fc421827b139607dc4d9c07500bd17f608b80510b3e31b42fa86bb0c02045c01b859d0b4226cc6a8827b1086034407685fd015a29945194d518bea1aec3278037015a26d41b885da936717d435d8601022e00dc056800501a6033c0c6827b01da26cc532c07514c928d62cf859d0b42296c52e85bf108609ec4fa89b583ee16840d3896b843e017a49fc0750279001e19880370b3e01741be8007147e28dc08c8c6d073a28e44bb8a4100a217cc2fa86b90d76179c3278371000224fc27d89f0927f168421b81a712d624fa4a2c59f18da28e417c82fd146a06344da835d097623a60178324800f0df419880370b3e045c4a2897700a217d435d864f137631b4682800711d1342e13d84fb108616fc53148e98b3e167447485bf116123a61b88a62800f0cc401b894506fa045c4bb80511a0a26ec05685f50d7618042fc86990cd6167c63688e91aa20d042fd866d0d3617dc354860f05f2001400380d3067612fc0bc82ad0a3534162fa86bb0c02045c4a8883506de3412474c11706fa23a44f389db13d216fc23d847d04f2342c4b64d518be61ae4329837d074934162fa86bb0c9e0df401b837112a1299617a813a937700dc2cf859d0b42296c4ec8a5d0b7e210c13d89f51ad206344dd4945822e0df402e85a107360e7452989d903e201442f985f50d721aec2f386010c9e0dc4000836f13ea10dc0d3894512d706b40204331806e167c2a785470b3a0cb41c0834b0a6225dc26e8331147e275452081191aa10cc64b5853112ee0e0401b80ad0b3e045c02885f50d76180403a833106f6004c02f81f7016a187a198c5f70d5219242fa86bb0c9e151c196854f09ba0e0401b83311b1229941b88d0494cb0e0401b8547065a153c26e83310bea1aec327837114c90cc62cf859d05fe0cc45318a650b7e235a4b5c34b07020cb401b859f0a9e151c2ce896b147e275408c8531148225dc26e8d518986014446b85f30d72194c23883a892d70e0419683a1015a14c44bb839f12d6167c05a8d2d80260de24b5c11700a217d435d860100ba00dc30f8d531ad20fcc4b5818d12d9342e02b85530a8e02e46ad814099bf045c01b800505fe034c13d82b099ab167410485291427133c5098cd1831e276265dc25305b532ae2cf837a9063145c41849c783f2017a4d5c35107451fce10387f2928716744a1494d831e284a4a1c207145924d60c889aa906b27fc6af89e9031a366a31ac63514a60dfc2978a568c6b0e1c1c0852f14bd13de0f381f1139d03362ce8203099e14a201bc835006e033431a823d147e08e627b8935047108f64a1811704f608f24a1c06b19bd08f62cf823d19aa36b4535423d8b3e31b453a8a5b071e07bc02885f70d52192430789430bf21a6431980ad03f23694535823d1b1212fc0c382350a2e0ad211ec59f0479250e53a81ef14b602b44f3814b098605e411a823b0172262a31ac03713fa357c4f3823903ee354a066c037019a01a450b806b0a7229aa21bc1f71af9033641a803714ea298c0668a3f0c6a10da27bc9e709ee24f249ac0ad0b3a16840fd8d8b05ad18d62d08d5f0402271a066c835006e29d40668d5f086d033641a803714ea033421bc4fb13f9033601b89e7106a29d41c5811703ea01440668239831e285a066c5f30d72179c01b85a103ee35f40d3894d035a13ca01bc835019a08e421b80370c6a01ac6c089428c6b08e441a80cd086e00dc52081ef144204642cf80510be61ae43298635127a24d45398dad147518d641a8a21023208e40668437006e29040f780510be61ae432980ad03f2369431a859f18da29cc6c84c918b3e32ea31aca3b0bc228a201bc11904f600dc0fc8d0b0b3e00dc02e837b002a07e40f68a2100a232442fc85fb0b7e1a6433686330d360ad428d8235097e061201bccab00d633442df86350b3a)) (q (ReplayFast.packedGroup 6 0x6cc6af803713f227bc1f7883513ea12be1b08a4887df06cc6af89f104f2183c0418005149a01442fa86bb0c0200dc05683ef0172187a1f7cd5f049a331213cc0070c1e020c00281b31abe293402885f50d76186c300859d040e0fbc2578279147512be003803704f6034c068800300fa03b40ce81ad036206bc2978963129627044a1802b00ae011a1f7c2071abe16744fc8279872e28b20d9c08307de12bc003860f036625dc02885fb0cda1a6c15889e913b2277c1ca827913cd13f60398046895f020c1f78037000a06cc21c85470a9e0cb426e859f0b3a0ac44f489e313cd0ac60c78082836714bc0418007031e277a041c007000a283c04181b3127a273c50c818d056213ec67b8a0a856327ac10089ae8107001c0028a0f1406045c0d98a1903ea01442fd866d0d36020c5048395140628640fa8a1704f316fc28d8361097e0cf2041c0051406045c0d980370a66357c04141b3800a001c2978a0e81070ac44f540078982001a040c27b04761f62003c3a1000a169c003853a8067063c68a400784f202b42ce85a1000e082416d8033128609243184033800a00cc2fe8cd4806728241ce87f319a9001e13c8005006e13f40038d5f128629341cd839d0c1e294c51b89f500a217d435d86010c9e0dba003c60f04f213f41f7827909fa145400280370b3e16742d081e700a217d435d86010c36001c13d88430066034c1a88003010602040ce81b3035e284c41f84970ae6131434286870d9a1b0433c86a3095e14f441e88e7097623ba003c00504f213f42fe8007019a365a2fec39d19a113f628a8005006e167c2ce85a114062824476811718da0e740668a0b0fe627ac6b689cf09ee210c4a6805109fa20fc2fa85730d761314300868701a61b04041808119fd09e61d080050b4e09e429d4533865a151c2a784dd0b3e167450189cf1432285c157c5bf0986235a13cc279069600dc2cf859d0a2a0abc15282090a52139c26f84e5111e222c446855f188d0abe13c89430c1e0d2c15782b1006609ec1f7c18f13a900ce01b859f0b42209c277803310810ac60028d9500a217d435d8601033200dc0568d6d01a601ec03f88f2855f001415782b109ee07944ea42b1855e09e42ce8051000e27ec1018d9d0bf90abe0028a0313d627ec1584279874200142d3853b04f20174056859d0b420abc3078cbb19cd0abe1cd82791abe017400280ad0b3a16841f782d705b60b741248253198a0abc0f18532855f00142998a2f055e35ca299ca1707e625ca1f7c34b000a0fbc1cd82791abe001401b89f113d627dc0f387ea84f30e8400285a70a76001413c81191b1909e60028d8d000a09e40cc85331a5e07ac4e7453384f202b42ce805d0b4214cc16b82dd0736001447582af1a7a276a157c0510bee1aa432485f30d72194c1a580371b2612fc676819b075211f415748eb80ba28041f98d2b12e509e62d0805d0a66001413c81ab029e23c447581e5126923ae02e800511d523ce05a897291e301742d080ad0b3a0b5c16e8279034e06b41cd80510bee1aa432488f119da12fc0c78d9313b523c602e88eb939e06344d74533873600142998da10563001401b84f705621fae02882ff128d14ce1a5800507df36542e9427993d6001e0c789ca800b02b410580071abe07e4002837d04f20fbc3f58a2111d50fbe13c837d03f20cb41c383ef1b4a14cc32543ef99de297a13cc37d07020e141bf89510fe60fba002c8f31986001413c800703f2357c1058037015a20d43f589bb11e224c44bd49bb9b4628ea498c5e1126125ee6d189f8906b03c40a28239106a1784475483594760e5451b45e18b3e16742d0827b0b7e210a11cc0f114da0e5452e414593f20e544fa40f1872e0e7452b400584f2001c00285e101e20b540a283f3047105160028007015a16740fc85a105b6094c13c8d5f130a25bc6d28ce4800b09e400381f91abe02b42988145106a001c6af81f904f20014298893700a200dc056859f0b3a16844dd827b108616fc498c05f00f229b2002c005147e09e441a8373872e29aa002c279000e07e46af8037015a25ec49b8005028b27c451d8a411b4a24c2002c0510bea1aec327860100ae09e400381f9006e02b42cf859d0b4226ec13d8843028a034c2df8a51000a29b41b9837114d126ee2fa86bb0c9e09e400381f91abe00dc05689f91b4a27dc17f837092f70e6c1cb8a5f147627e417f81ed00a2251e2fa86bb0c9e0dc2479ccc30c1d23c66af88eb8b3e296c4fe8a7518da363a41ac0071abe08f653a89fd047a363a13cc00703f209e405689b284f3330c13c4631873a288a157c59f0b3a16844218471107509e630782af000e357c298859f04f227c451b8a4118da24c213cc0071abe14c449b80510bf21a6433585f50d7618041578057006e02b42cf859d0b42341413c89fd04f6210c28b883f09aa296a13ccd5f0b3e16742d085bf108611ec13d847d0bb623ac13c896f016a04f403d8d08855f001c05682af022e0454318897a855f001c6af8531126e20d451f80071abe14c449b80510bf21a6431985f70d5219242fa86bb0c36180441a805703f200dc478827b01a600140018d89033a12fc0d682ae91e3357c4fe48358a62001c0568835128e18c63188a1c906b0e84196839f00ae001c0fc80370b3e16742d0883504f6210c0a285bf1b4e) (ReplayFast.packedGroup 6 0xc495838b0199051629885470a9e1374001859f0b3a241c495891b18aa0abc49440cd8006241c490890311ea07c40108067015b35d402040838b7e201a040c5530a8e0994001859f0b42241c47d891518aa020201ac0070a62000c48e84fb1255006e32786010876000c1b78914800f2424001c0070006006c0418ca91279006e00180ad0b3e168406680eb00260dec02e81448007001c00d80351a52001c056859d0b42081416d82491ace001c056859d0b42081416d8249000634da041ccc3000d00d6003801b015a16742d0820505b6092400189988037020c00380cd028a0804104801b05aa00d427d8a60828b32bc6838006819b06cc041c007000602b42a985470b3a16840fd82d705b60ba469a8260800f000c0038d391336167c2d080ad0199001e04180071952167c6368003015a169c2d08145133e03ac0098d24828b167c05685a1028a08dc69680ea846f000c6cc8968828b02b40a28cab002602d20a2c5a71a45001e003823d1abe05142cf85a1015a03ac0438caf04ee001c11e8d5f028a167c2d080ad01d6021c6578d5f046e0dcc27d8d1e847b020c0d9859f0b4202b40758087195e08f40c7896d017a254a11ec973017a255a11bc2791319006e50589eb09f62862003c0071286020c003801b036602b42cf85a101d6004c11b89d90473133c19f42378106001c00d81b3015a167c2d080eb0026063c0418a09129a0cfa00dc0071286001c11b82b1010608f411c820300363532158c003006508f60568cd31271006e17f838709ee32bc02885f50d76175401a801b1a1e25b200dc59f0b4202b4075808700f6052c004801b031e255a11cc0ad0b3a14a402f84bf00c214bc27b8003006635341c3800513be063c5074237800e250c04181b380062654001818f1321001e04180ad0b3e16841ce81b3195e03ac04383f10106168402e859f015a06cc0758011000e00de2688182800f16842cf80ad010606cc0758087195e0e5c0038985017a258a003c37d010613dc0018033072e00dc00341b3800600cc1cb8037073a0df44ca89a3133e079c0034083800602b42cf85a10106266c69c80cd81d6021c05e895c810702b404180cd03f226ca066c083000602b42cf85a103660334636837b133e004c07540cd836614c404180ad0aa6151c11b8caf136609940fb85a1195e167411c823d0bb603344ed89810b7e08ec3f0819b042e1c9211ec59f0b4202b40758087195e13ec4aa80bd12dd08e62cf85a1015a03ac0438caf07d908de05689b5028906ce29889770106000c056859f006606cc1b6837b00260be41818c9f133a269c6278347071e0ccc32486a90bee014467b80368367151c2988083015a154c11b8239195e26cc13281f7036608f427d8d7314c508f66578d488473000c05689a30662051211bc531000600cc4bb8083015a167c2a985470b4208dc65780eb1366099404381f7036608f41f683f319c908de035832d0c96000c4d389911342130c00241458006336a041c0ad0b3e017404182371abe0ac411c814509f611fc529839514bd0ac602e85311abe0fbc65780ad065a0e7c6d282b114d50e7e29c839e87df000c05689a3134e369465842378006020c02e8531015a167c2d08237087232bc0758011010e06ac1f7847f98da369452b443993460e544cf42378106017400180ad046e36944d18a6b195e0ac61f98984846f14c402e80ad0b3e16841588caf01d6004404381ab07dd06ce2a3854f065a13744fe823703650ac600189a7132232c46b4818d131d020e02e8531000602b42cf85a1010600cc23f8d5f19660ac465780eb0022021c0c18439074213541cf447f8006020c019853112ee0174056859f0b420ac465780eb0022021c0d583ef087331b41f8c97f017a257a1f7cd1f07da13ec13b43ed931a0dce05e8966856301ac1be805d0006167c2d0899f134e31b46588d69086e069c4c78933035a014400e8cf9008109de4c080bd12c1020e2988277010509e627d896e84ef0cb42d0859f015a03ac00983a106f20e7a11ec98b017a259211bc9ff0986272a0d9c59d13fe272c4b785bf04762042041c34b00d60df402e800311ca269c0fa80831abe264c65884f909ea00cc4d280510b7e17cc2fc86b90d32194c3358a73046e11ec13b847f07e20fb435040838006269c4c884c3065a07d403583a106fa00cc1cf80510bee1aa43248c90806f000c056806300d6252c66989a2806b32bc4b7859f0b4202b40758087017a2552019c11b023e262c65789a4800f0d2c2e940058bbe364a001c035000a000c019800705aa24f4041818f1a2100ce00180370b3e16742d08033000e28840d9827b1086146453a41b38006001c2cf8d3118da16f2003c52f0006001c2cf81b314ae31b452f838914d506ce0018007071a29aa078c86f0fd100ce0018033144229d41c7838b019b167c410408399ae2862019c0030066020c2ed838913f9020e1c689fc80670df44fd80cd0c69000e0028083000603c449e803281e3000c00380ad0b3a168410482db056214bc4ef82531286261407883f306e5000e1f78279000e167c0018a3b148213ec6d68a3880070fbc13c860f010600140d98d5f149a01442fa86bb0c36180401b827b01a60344001807d01da06740d681b1035e10e427e85e1047913f64b3894f139200ac27e43ef800e)))) (q (q (ReplayFast.packedGroup 6 0x156a479c127011a02ea41fc399107d23c628082a503320a32477c2d7050e1942476c1cf11d701c402548e7820e16e2472c2b704520a32447c493095922362e786d4911711942dc486f88ca0e9a421c08701c50296055800b014921061de83a6907f0c2419c483d8b3e16e241ac50f0b7120862b1832b854214442dc43218642003c195481980520c0c19148078b9613da400c461077a0f7a3f9c3bd073d09fe154827e8a0712bc2e485028fd70a9414747e988c61f9606e83f0888311bc22047e18d6a16323ecc56b0b1913f627e86548fab128424f80168e4b0ef41f246f1842e25aa366c2990b71110e22a84428d93149429186c48d8f149402f463d8c7a0b82362c135025e017a361c3fd0d511b0615282e08d7f087429d46bb84061ae60a781a48d631abc34846a99a861632353c6670d5e1632352c4950a05110e1dc84428d4701bc02f469f801605aa34ec30106b60cda23dc4c70b7a11ea34dc02900910ad613d82b48d3300ac0b846978d2e2fc41a98bec8d2f0d1c1a68bee81cf019c0118040812b038c073809507c91a4e09182ed02811a3609281408a5b14b42dc44d9825602d226bc4d709b2156a345c4690b710c36186830b0ab51a260f68cc68d0b0bcc2dc467f872a0ce233ec523087119de0fd807505da088a33ac011014119be09581fb05d2092c168465185ae0b6414d86508cdb016409d466b80ba0ed2334c0250091193e03880270c9d197e092813a8cb30b64328c22918cd193e0e5804a8c9b0e5419b464b8216074e29a85b883a3074c0e885b8821f01cc08780488c9313ac0b64645802a0c92320c5630b7118d631a82d08c7f0c0419f4637804e012231ac209087118ce17d833283b30bac13441d583b216d40ea4631804e01bc0e880478212011a311c06f0095187e01380730091186e039804a8c330c04193460f80ee04f2182c307060a156a306c0270c19051601381448c1b074c025460b80ee0ed21c3c3630679098e01281030289096e12d854d04c500161c380048c0b01ac4d54601805631a22fec5a118e517ee1c08d888bf3168463743cf8ac20f3a1e6c5610799163e2ae858e8b2715742c943cb8ac20f2a258c55f096112ae2af84aa895b157c25645f78d621a922fac6b10d1117ce358867c897b1b0425e45e98d82182a004c6a900111786354860c8bbf1ae46a744758d7211d22edc6b90d2d1766320863e8bab190431145d18c8218622e7c6770ce9173633b86688b9719dc32f45c98d3e1a4a2dec69f0d15169634f864c8b371a7c33f453d8d9a1a32299c6370d39146631b865889fb1aec32244f98d92169227bc6c70b4912f635f85a4895f1b142d2447f8d86169223dc6a70a7900262ec800888eb1744004444f84020ae40d5444d872a12ba225c59d0b9d11262ce85ca851f168414744398b3a172221bc59d0b990f7e2b383de87e3167c22543ef8b3e11321f6c59f089d0f962cf844887c7159425e43e18ace0f921eec56707c10e9e2b383dc873f159c1f143898ac6166a14ac5a105290a462d08290851b16841464033822e00ca001c0031a2d0dce1848c5a86df000c494433180062492196c00312410be6001891a85ab000c48b42b38006240a158c00311f50abe00188f484ef0a740eb41c5824602e20a2c06f009103c632983a6815b11dc23a86f1056901462cc842e806b18dc328401f9986006e01a801b0006247448a8121197e03d40768cd3195e000c48688fb1a3a23d447b81e70236007c056803d0bd21aec2fa8050815b000c0d681b119d22422028c051071224a201ac03503f2357c00d8caf0006167c2a985470b420484669807500f232fc07589b301ea00441be8d470306097c17a822309a214e40d6893711f6248447a88f70236019c00f80ac806b006c65785530a8e09940018915195e00d4066c003122100d617a8003120e23ec11d80350fc9006e0668079028a09ec078801b1abe09dc0e24211829a084213cc00318a909de00d8d5f000624342d5859f0b4e1684108814d1206075c0d78c550e5508461038036828b006c6af800681e3006c2988d5f038902ce091805e8037033400d80788107080c29440358b3a08440a2401b8006247404180b3006a000c109823d003624a41c584f7022e154c2a3843b0b7e03c41328123000609dc037813b028203b4081847d11ee11ec03e866f019e18dc3044277833a347402a8051028217e423e86990cd611ea0e2c2130006242462a85e11251020e001891d006a02cc001801b120e084c11e82dd0106071468d4083871608f427b8117033a016400189291a3a16fc02885f90d3218cc15982350172020a109c003125508461548800833b16ac2d385a11996069a040c081047902ce01a801b047a168410181ab029e02060018d1b120d006e00d81230102001a00dc003123a00d4003823d04f6167c01a84f7022e000c2d0890701023154494814b0712006c35d85f50c5e01440598213103102ce13d811705ba367c11a80b300f6034c30286990c3a08440ce423d8006243211bc5f900a100d600189150aa6151c01a82650a62020e001859f0b3a241c47d892b18aa24a411d8082806b048c01a41458b421f5201ac035019b000c47f4035806a01e60018914806b14c42d0803503ee069c0d684371ad2045c0a280790006033448e407980f206ce1ca805e819b) (q (ReplayFast.packedGroup 6 0x11144c64d4d858e35262c284369a830db469bc1991a6d34f61fe858c91ef168411488f69a730c241cc83749a6f32ec3d04cd388c60374669465981ca19625f6cbed086d321664284429a6b142425e4d318a2a2602697c5650d9934b624a85091a57317c2564d298a1232ba4c0c4950a122602693c52f0871349661e83a707be0c0c04e80168d9b16843664d2388da240a68bca490ecd31be00b80a118dd33be68b8cee9a43016c16c4d1f801e0c0c1cf8d1b810e028268bc55d0abe1f2268ac2ab19a134462b78ca09a1f004c00780a69a1735ac2c64d098332140a352c5090d49332e13989b08d4f1a9c4b546d399961b4234ac5730a2e141434a85c9054a1b4a34ac3b9092e15cc28286910d2a17dc2e682251a12110a093c127011a03925dec56b177a1a42684c0c9136524864908a86990f02c4643496b877225aa683c57d0cf934166218d3299cf339c33e447b8ac21edc3e587c70ec60ee424b85730a2e11ea67fc5a10ab60a1421b4cf98b420b2c6744cf180da174a492c925158d33be28187b70f7e24d43e44ced801e05c2674c43719cf14fc2dc4ce5873614ea66fc059028119ce339859299b70cbc2624505892e145c2824cd7829e0f8a66acd33111a27da669c3f10a86167c36646d38da6170a668c63d187d2d6e0b483e296b32d3c5ad85bf16b1332e3578d3e998f15742b087b0998b048402f4cbf897a1ab469f4a698ad6145c24b8a690a091ac63588c969977157c2814cb189be14a2281c509092a140a657c56b0d5132a66a185929943100c3544c9f8836263a344c1170d110ad60f682b4800b01ac002469380ea1a4a020c0210081266608c899892e714244b94c9180ce00fa494c1fb12511106229844098a707b46b24c4f83de3482623c55d188d254e23289529747118c6274a6d88c22e8a0abc15714d929760178a5c85fb0dfc17e49af811a26ba279c06309e517e614b85f89493157462944cd899a29220e1c2010385043e012810e838f071c63c4c8d8a2231e46468057009a012c622800f06f132362888c7906ee0dd4622800f009d31e65f78c69009531ce1bb8375077a31be181839e8fcb0ddc1ba8015061e1f940d44c69801a003c62dc1a500ba0dd262ac5b30872112c2a5828907e1313e06e83ee988b16d42d98c0181ba0fc42ac8c66883f16cc20f4bef80aa015c0d2801506e92fb62a6828c883f107c2474bbd8d5e163a5d1c0dd14b52e66210838897071a9c61c4b61857e2672588c1630a1a223a53ac1f9030d184e33d861294e700440058170808f01bc0234a6d848e0612535c14d030929a6358858c94cb0bd45264a6380e601320bcc14b02f11bee22a845d0df5298623283de91c715dc2b7857511c5297e63381bd0bf929760de84bb029e05ba52dc3bd07e1295e2528016947315ac51c42fd85fa0dc2529c4cf134928b60aa8c7893c7278c0c78a2c94a31b640b186e8949b01d409d814104460cae233832a949315242a0854f0aaa178c0fc818289fb0e0417d834f0046019c1ff8405062e13f41d148c587fe101420588c49483318c09d4a3f86862b7a51dc45507720f2a51ccc450b81070e14081c2946f05ac1f14a358a9615641324a33819a16e2517c2a90d9528b60c68ba4945315541cf4051891a0142020c1b70081288e07b804884fb066c13e4a21950e2d4c1a58b54943b2874560835317f928761a68345157d286617885b8942f0d2c60b4a1386aa302a365c6cb1a7d03c62ef80f0941f35040034a0b81ba08a4147494f88aa253a504c4950a1212b234cc4bb0d31280e1a38c009403159441a49ff8ad617024fec2a9192927e64fa8ac093ef1164242495f8a1a257a4fac34b06a22ff24f8c51318c927be1a58c0e93d7144c2dc49e9876e0f2a4f3c3eb16c1278e5cc81911779277e0c5818d1575276e0c780c3165d276654880bf150927565648b83017a2d6236bc2df0bb21b5a4e7c1bd0445272e23185b89393063c0c68ba2938313ac0b849bb991a0b824dac22913670a6414749af824e02d24d5c469074d269e0078015187a0f724d2c39d0671268e26a85e49343016c02b8140933f0c0c1bd499d8b0a11224cdc5e30301266621d80d2932b0bac178828c82f307ac0bc4993812202ea4c8c31f00560f8a4c7c63d0b2526362ad898b87360c441ba498586da0fba4c0c4af0b9213fa4bfc0b504c9239614b88e492f71ba404d87ac92ef168414b85b88a3b14742c1843892e70c544b7c495095525b62c282bf086d25ae229846f087925a6014804e92cf117c1f749658afa10da4b1c45d013625324b0c1b71621257e0b184b088f705dc23d495d8a6210e24abc2330ab5240e48184848d8715bc3614955814e04424a9c41f074d254624a84ac929f0ee41e642438af6090a4a6c3b707fe0f32315c62b0da1252e237843e900f201c1e549478aba1aa24a1c1ff02aa060a49ec1f90bc924e628585171941056e0ad815d0ab524d661c840308da19943388484926701d417a8222926301c40df804a925715cc2e1492980ea049402f492598060d4460b492196aa0d445a8491d873a0cf20d1c1f7037a053c0d1491b824a07ec17682d08d971b2c35549179892163a48acd43187d244657e80c115c924361348388921301dc0378afa920f00ac05349038b9e13da47fc02f097605c247dc02f002d23de25188f58b0e) (ReplayFast.packedGroup 6 0x11fc4558561116622e44b5898d116922e6284856118a122ce4c688ac915722ac45988b908de15cc28286cf0b8111fe23f88b098ab35b43d387a118aa19e46344c558cc614f462a443d82ba1a9c21e89810aca36b414c86cd08ce0ddc1bc805d00b60e6c672801306220c0c35f8659037a0f8a21ec43d0d4e11ec0ae836d06ee0de402b83930026003c02587a70f3a1e94371829b08ce123c05383f902221f640648c84887b057421e85f388aa1e7221ec5f30d4e11ec0ae836d06ee0e4c3718467091e0fe43d2879d07721f64356866508ee10f22f9c15d0be6115445845f382ba0ddc1c9839b19ca1afc10585f30ac212f431d82e510cd11fe2f9856108fe13dc0cc85cd0cb2110c0648651052117ce28488bc8a0b125c1dc85610cca1a3c68984430be61412625c7191a7a1ee22e0c5170ae61702403c3b9100d19760b18c4a879735cc32e83ca9977194463f4c79854a089414646a78f4e05741b686a70f4922a622a845911511a9e3cf856b081e1a9c3ce48d388aa1164469498199a20de2398ccd306ed17ce0cc85f28d2b142c398447f997622f223dc15d08f611fa2f9c0c9044a319a23dc29708ba03b4636836d06ee0de402e805b07260e6c00a801306221afc0d280e519a223946338181044a153426e8c7908f511fe34a850908ba15841b6898108fe17cc6c4465981ca196234ac15d0d29315627f87b912d61f02622ccd119a60dea34ac36d01da0ddc02e805b06f2004c34a845d0ac20db4271853d0f4e1e8427f8d5a8d2b03942b08d6d1a161e9c3ce84df05321e8c34a81990cb31964148495587e62bfa0aec79b02ba25546988d748fcb16cc62287e5073631526bac5b30b5a363428e850f06da1e943d086e31272311435681991ae92fbe28885b508962fb41cd852517de017a6c6c5a10afa2594683843906ea262c18783f1050e156a698c15d12aa0db422e851d0ac2143c28384bd0d5a24e46984d2d82c634b2534c5610a1e1e9c371845d14d125560ae851112aa3634287836d0dc6117463c4d8d8a1e1e826c5c4710b8125562d98955188936263d385170f45360628887149aff0cbc203858d0d6616f42624c97987e325a6bec40f0f8135d634786a499b7125c28b8cda99ab11c466a4d6580ea19b411148078ac2201a6a8c7d10a2e1f3267fccff0f15300628b87c0888b15f421c415d888a05746a88ce918021e6a674ccd119d13006222815d1aca1b8c2d084630536300467387e49acb05742228d649ae7166c4b74d51852e35426b2c51d06da359422e85611a631e943d0857d1a6210e26b2cc5b08ba158425e86ad12731e8c2b6858e82bb24e40ae879b1802357622e86e2927324e43cd4d418e0a13fc3804c0188c60a6c6004d3d8a1612bc2e484fe99d3334c1ba4c5b8a1233a249cc56102ba111462d8cd106ea350469e85b7088e0a4427584df054a1c843e889390f993506685856106da12bc2e484df09da1e9c27f8caf08261e5269ec56512ee334a668c015001e3342669c05d00ae334a27fc4970a2e13fa685c50b0e29316e62d836d0ac21e9c3d284e514d131e66b68c7898b735b462d836d18f315843d38a6908fe17ce2f984e718d325cc3c64c5b8ac235cc3e5415d82ba1e6a4aacc5b18d231e44aa415d888a057463c8c6918b6114422e89550dc533e614b8229056e0a3a674c50b0e85255614d80dd12a933862a583f099a7088c672415d888a316c0ae8d4098b700440098c5a82bb31a40ae801519a30c441818a3682bb005c0ae814f11430f8c2768322888b111422882990b42334c4508ce919f21b34164854307e20a246ba89c18dfa1be422d889e8dfb116422e86fc9143334c2d08299088a1144320836d1382342c67088a510ba1be414c85a308b6227c4538d650a8a159414688a1054a12546688d3e99c3168414c84510c82168c22c845d0dfa1c1438186f51aca15ac2a28565051a1bfc15284951a7a334635686b70d1e176427f82df0a2a082c29d81d703b60ecc31b49c199a611141b681990b420a6422886411382229437c845b113e229c6b2856511422ef435249c18b420a64228864108b2117437e87050e0635942b585650dfe1a9434886af1a79111614c85a119a611146688641088e0a44633822f045233846ae8d0706ea003c37889c103ad35766ae8d0b05b13386029805b06ea003c02489c103b933463cd85a1053211146698d5d19c22fb41658cd11aeb117c67386f10d46076a668cce1088a0a646a8877d05322fb41528d4d0f4a1e7c2078cd10eb5325e64b876499c333846b285650ac21e943d38d6d1ae70ff46574d6d8a121e82670cce10f3d357602a805d042e0dd40ed800f0091342e10e8ce503ae076c1ba8027002a012402a80730d7e35742944cff8a2e1e1a670c7a5081e1e9c3f0c56b0fc2173c238848494d31e843d1898d8a2e2602222c2991a8215946b28a69131a35443668445088e1e6c3d2851d19c2082c3cf877d0f4615b46854ce18aca067c6728375062233fc2a689b30596171c670805e94d335042758a690f3535a62df82de9acf33941ba4d6588be1b32685c40f1a1529a66a0856503321b3422f8a6899cb0e4c6724a6986da1e9c3d2879f081e29a46adc4df0f45354e1e280e107e135462d082b919d210dc22385f98a9a17e26a7c39306e926362d085630afa25943208439050a))) (q (q (ReplayFast.packedGroup 6 0x10143e148f1885e0e9a45bc47108da1ef245ac55d195120d6229879c858f08bc1474231853611fc06c829b08fe0b1c06b80b4845f08bc11880168cc70a3c2a688348bf317e43e244e389c6198c6b1487d83ee069241ac2b918fe0a441018448858f08a41638585130209923e2c2b9086d1d2618183748e17142c3a44709892e145c478892a8dcf142c3a346d788d21abe14d85650b4220d2353c6d70b85170615b822912fd131623b89fe886b34fc65f86ab188610d42e044a58ae232820b5cc5d02d511fe11482c7051d11062388c9885c730b4618834715bd08fe28886cc81bf057417180df08ca108424783931b5a0dd41de830310dd037e17180df06ee139427784eb1a0e0db43d085090f4e11043ce846f047e1e8a06fc15d077a11841f880df14da347c1ba80570279110645a84c510f90b8e17187a4883f22bc22988b68623161c252855a861f01c429d42e3883e05742d0837706f20e6c00a830f06060b8c33e844b0a9a15a415282b906221194348839f01ea0a6c3da851119cd0c461bc8303061e003c009801506ee0c44284844108d234941fc894710be327c3cf44418a12016c2ae836d0dca039438587090f690c462b385a106da0c44234829b0b72143c3df86e7126a1eda188c3030622004c02d836d0dca039420b8511052633940cc81bd07c633ba20bc55d1a163512171c41f06f20c44187800f002600541bb839b07260174636815d06da23dc14b86590bee24e46b681a511ca11fc2348d2507f21104171841714d215744b58d2885c71ef43e282e31a2d11063df87b70f961d8c2378a49047e1abc22087c688ff0ddc02e8379002a0e6c1c985f7034a239432c8d6d052e0c44009805b18da0db437280e518fe11fc1528a51122e1a9c3e087b908de3402528c7cb0d4e1f1a47bc41f06f20c0c187801506ee016c02e815d0ace168447b8a5094d3139c2174a51883e26364d08376930328b4146496b8f82114c3dc447f8f6a153426e847f145a081414847b598ce31c414746e78f6e114c3df46e58dca1b9c22b87b48dcb114c22d86e49273119409b8c6e888311fc2a6844091ef1194348839f01ea0a6c2dc8511034a32ea42fc86108a6217a385cd0905251c262db83a707f2251a348c05b0e11107e20f87a4898b15d424a851709fe0cbc34885f50989107e385841f02ba159c2308d8112ed12162e78484883f0574230856712ee143c20f88f70f41245e39188f78aba34b23f5cc490b19107e0ae83bd08c20fc406f8a6d0ace25dc37f850f083e23dc1fc87a1092a1fac28885070f4e1c542b5858d0d5a19ec0b184ac91ef11841de83a7100222e618188b3805a0c92455cbbd09fd107e1d7841e8fd70ae45f747318a1e33a2385c15d077a11841f880df1aa629b438546958a121a52385c70906ea00540078c6e8e13015c09d47078e06116c45b46ff8f3e116c37146cf88c20ef4333c02f00560e7a220c46f0cce1b4422086bf992a03243f546b18a1e3342353c51709fe32d4495447b88f6069232cc50f06ee0de41c9839b0d7e33422fbc5110d7d13e6649858e888708a414a443d8a12245c4b744178a121ac427f42e38d5a199461c415d82ba1e6a11fc4ff196a17020aec417047e057421e844305c6159428785f705321b341bb837908ce016c33e8ce500260c44181854d01ca297c1f1444382ba19621e5c31507950b8e0ae843d1b5a105c1bb837900ba005400986a7034a316c33e854d1a9a14742b0836d0be60b8c2d985b5091e319c1fc80c90ac213dc25e85cd0d5a110c64b87ba85c70e6c22582a50cfa15a42a6805b0b42339410582e30536119c67342e381ca319c27c84bd0b6e1764356848f07f20b8c2c687888d4f105c0ae837706f219f429f854d087a004c02d836d0a221b34228846701ca34dc14945f78a1e311221ec5f70879196668383768bef105c2fb823f82ba0ae411f844a8bef143c2b2841702ba0ddc1bc8ce90cfa3394188830305321b342a683e308d603ec52f443d882e14740ae8377073619f4683844b0a9a14fc2b482b90879140e08081dc887b0de4007801506ee0174454856106da35b421e81a509ee173466985b518ce0324221879c887b0db428882990d9a11ac0b8843d0a061a44352819903ba040463345038d5e24e43d2443d8f7e1f243db840f1705105e0ae843d0a06105a282cc5f12dd140e1bb837909ca144402e8015034a0db42f985070a221e9c2da85f6882f05742f9836d02ba10f428385b50a220ddc1bc805d002a06941c985b30a0a123c646850f0f4e16b4187805b082e04dc21684e714d1105e24783f9082e125400780130ac219643ce85f7077223dc3d280a705b215ac088828d019208946408442882f1f243db856b0a061f1c47b87631a2a1e1409b897b082d14160ae843d0d4e1394287836d0a0917de2b08c4b0a061e8a23fc18109b911ee2508cd6887b10f423d815d06da11fc4c085f70e620a5c09b837706f2316c02e801509ca069452886cf092a12b433c853d1a811b3e38587070a061c222fbc36d09ca14162778c548a070ee42b084970a2e15cc27f85050d221b3c2fb8c790b8511fe21e856308f615840ae836d05321b34228837706f2017402d83930736004c27586bf08fe119c32c81990a061bfa23fc5630d9a114414c836d06ee0de402e805b07260e6c00986bf09ca) (ReplayFast.packedGroup 6 0x143c2b2881f0b420a6c34584df103e1684287856505361cdc06c881f0b42143c2b2829b0c9600a41918301002a20642d0829b0e6e2d7429d8217126223dc0c1810105260a4411488ef04d6044c21888c517ba2f2c6068c1d182a305c56381ef11110016462800496bb206414d810b1309207e26f881e915322a45ae49c98b0e1fc6524855a8fbf1f7c3f847d385521f4a412c2a9194d205e40b8a9f13922e5a3dec3bd0f791a8620c88248c7718ec3504b8784c228be048855a85af015402982d691d7295c29d481f8052207c4758a2e89f30aa427c47338e6628e2524c22b149126164c285b8945f207c517850f170e14ea517c0290c351cce3998a2f1873145c3974b87903e00a40258a5780aa015c29448598d7a260240bc859102d207e25d881e949308b400b49ff840e060a4c2cc9d0035251645b8790903f0a842878565103e20641818469107a0de2469c73704e6033240fc8d308d20a84287856504e628ca07ec469077a0fb407e88008fe3207c15687f091a700a4150850f0aca0c8c00a810b11ee075c46981ab0e6e080400d48f7803e16e2469c0290646005415081d7035601640228140919709cc463cbcb176206345634005982e30545e58bf9181a2b1c60e8b9303e6130c08b8004912733fc3698788906328e436582a910612226261800490e30ed429d48498a2e2122435c6ad0cb627a242cc19103162aa242ac469187a005c04e83de90a3231c4498888881b214442c886b081a21c2428c8510826103c42a48c79136232c20688e09127104c207889291532e1c05e8acc902f2eec4e48ab48fcf205c15687e68fbf0aac15487de900f16043f440898112022c2ad47e9845a09723f2c12505ad1ef623183e48f7716242ad47a988de22ba3c0c3c507e11d861548c468e6f119c2dc46d38da627fa10dc2a1008a086c0ed471987860dd2354c3ff0d511afe20387988d7b0ff420387368d53102444346a584e6096a16cc05500a60b6232ec39b00bd181e0588b808b9b00e455244f7928a1952252c315110111fe3648438844b157468840d98fca129411280d904521c6c3b08571095d0fde03e8606844b13dc25280d904520fdc41a822487ef1c6420183f6844b13dc25280d90452089446988f708fd13de27b80d88947128c52b450788ee141a06cc0d90816173206cc5cd01b21c6c2b788c68b9b036435445078d5a1aac3328c430d7e10fa257c4950a12197206cc0d9044a23da06cc0d90a12114c2af8d2287ef1c3423683bb187e1aac33083f688ff142422985cc81b311fc2528225095e159c2348a6d0a0e1eec06c88350f7a157c69440d98e320a6c15c80d9051a1d7c0cc8c3f0d5a19ec34785010a2a11242c18b110f7112be23f879d0536037463380dd08c61fa42a1850703321abc23184ae88ff12942af822508fe16ec3528a6d0e321eec2868835100d1a9623f85bb094a157c11286a50e321eec524850d100d1a96252829b01ba0a3c15286a50e2e100c66a46a585360374633819908c6143435784af8abe12bc2e489850d4911fe35e847f14da35343de46bd8d7a129411287a914da1eec3c08d150ebd1ea6252822518721ea4454871911a71eec4694c3981ba118c61c46bd88fe12941128a6d0e321eec41a88d28a0f141c4bb447f88fe1e9a27bc5590fd111fe23f86bd188a11fc27b87ad08b2157462d86c2988b11fc27b82250f9125466ac83a2922b01b41d248d38a1a157c48a875e918323042c948c78a12058c463447f88fe1e7a354c2250f8511fe27b8c5b08fe12942b7840f08b21aa22e6c55f0b99129611287a488ff08943d8850908fe353452484a488ff142414d80dd08fe1abc252c55f0949231e2c688c198922542354c55f0d511af627b87be8d43234c46342258f3e13dc11287a08c77116422988c0844b13dc31d86a10536316c112879c8d43037c5d1463b8c761e9a271c315114d089623784530abe12542ba83bb0d7a138c35082a5019208941474b7b817a2dea399c5170e65140624a8500987305741f74a4988b2292248bc177098d18ee48b863b0fcb13dc3d0463b8fca18ea61ac0b101891f962d08563053611442dc84530fca1e7231dc4f718b61df42af84bd0c761b044b24c2d862a1e321e5c40d07952fbe186833e8fcb118c06e87e507dd13de27584f6977b016c1da4b838406112a528c091016d22ae2ae8cae886b10d4455494b877611b41fb487d84920a32434c011002a0f1a252c4a50eb91abe22c879a89ef1abc27b46638572198a357c4630d5d201e65787bc8f6b145421c46d78e7e32ba321c14f10f911d623a86430631036614d80d88bfb22a452844f78f4a1b5c27b879f118a20d46638d0b0b9b24543ad45c18a161cf206cc47f01ae03642e044f79a9a1b5c4628b830f3e331c2f98d0b045213dc2e585cd0f3a342c14d83b91296201c1e680c90626026443485fd0f6a0f8c00685b314d1252e4a587a697071b5c3cd4a698c460442516c00d002a0c8a2e0c8e5145a16142e04a51913e2926229889c91eb159424e88f48e7f142c39f494b8772252a51bc50b0e8122264638419111121a62ab84a10f692146428886885bf083c16f49818f2e1f0c20687b090a3106442848dd9122238446e832f0a2e30d24bfc22f051924e605a825a926b0054007849f146d1eee20187ba922f15f43e248f78816)) (q (ReplayFast.packedGroup 6 0x28ca0cfc05519bd03ae09080ea800b000c13980d50542012c287846308ce00142e081670e5606f44c6820b086214c40cf840d10a22604414856b09f11706150850f0e6500162338431000609cc06a82a10096143c00281db128617044c088dc8b8310c413988dd02bb0ff42e0400581aa00140ae800308ce10c413981bd0a6223140cfcbdd182a13ec60e4005800a03542338431000609cc150804b0a1e07740ef83e3128614e42ab863f033e2604492419f833e0a9407d828e833f119c325400581aa000c025850f0aca12ec0ae8273054207740ef819f08ce16a452689a10c4214a4002463f8862214446540059286119c21885a901f629344d081250c7e00123bbc88910ed1d365e0818d15791d061bb801a8e7f03542878d2e8e6717cc373c4a10dcd1cae0ed81ab00aa017410188708c73143c0ee81df07c6085c25081aa8be707740ef82170355170620d889e81ab03543d241b9833606e21abc2a90c790b7e2f9879a81ab102c06a87a6852300e41ab40d581aa1e92003c23d000e0aba06ac0d5000615ac2c686b70bb2159428782130eda1c5416f877c8427168414d873681ab1e9c26f80d9000603543c487770552207c31c8c430f9a354449540d58b82036406a80030426234c14845c181b2000c39580d500061cfc3de80d905231df42e087d90d6e176441882df0aba0a4451b883b086a21122e0c7330b820aa4653874d08de1d0239fc0030a1e1cb666987488e571e243e18777055224c4682863885bf0aa416f40d581aa1e92373c50f11411b5e0b9853a8d832f644b08b9c8d432f745f381b1163918ee31d8bdb162e06d45d3465d8a1e14ea31dc63b035e06dc589463b961a06c45d045c18e561cb206ac7a701aa000c06c85c1042618ec07c83ee8c77035400185930d6e176426f82130a1e15944c2865d0d82109c31d465d8aca143c00184df01aa084c4c284270c760a9467f8ca68c7709cc41e40d581aa189e2878ce50bf9035606a820b1ad6164a06dc0db0f01035600184df10ce035444945fd8d620dd20b9c05d02e517062fe84df0b8118860298bbc8b8318ec2e0877c842711a4109800308ce118c22884df0c761df446285c1998e1b5c1548833106216fc2e045d7841e065a1fbc0591979084e23380d882e7015c1114003826e0a7c16e804b0a1e15941fb846912ee16e40b981ad043a2e8c66681db02ce006c0d589fb06da0784109823d00f2000c1c78d1d034700cc31341738aca143c14f84690b72167c4bb80ed026604b41578173034608f4003801b19ca1ac41bd4007996e175c0d88006834708640d18cc3003601e432e805f19ee32cc1be832d0066019c25d8d7105aa340c159c023192105ce2cf82b31802006c176817304790fde14f850f0aca0fdc4784487829e06a21fbca0f053e012c28781330c420fdc10e816703b606ac02e820312690fde231845107ee143c66388b7198e1e9c24386e70f861ea448144878fb21ad42e784870a2a170639f8c1687ef188450780fb020e04b422880ed05ea0bb42e082dd07ed170642c898107fa170435043f78d3e068c2188837046a2e4c5ee8b5707ee2fe241bc0bb0ea72b1c5ab80bd1701188650780fb053e33e45ae80d9043a0bdc3a988c5086223722e0c55d02c2082c2e0819b0c411a863508836924b24944404c2380aa0174438469f80221a7a507c29f0096143c2b28ba3141e25dc2dc843106620abc1598859036e06d411e80070432069a610c303002d121e29d83a1090e28dc4554c17946e32fa39fca3908de1cfc65f48298d4220a420988368d43103c3504c0186f2127c18183e28daf331c36b8a37195e1f0a36bccc70dae1e92507c8c50f4e143c025829f174611446638a0f0f491b5e365846f0dad2286006801511412e8e10e81de96bb33e413748b790a2216445b8980941f342c657472b98721cac23786d282e705cc50748f18b7210c446283308097012c08588f0926b0ed42fb48f1853e143c2b285b90b3e033432c82eb0035188e655801a89b3098426c825c8097159428786230095043623488f0820330f4478404b8aca0404025850f021a10bc23483a711ef15442dc48d3877a23c2086c04b08d20404086842f07c1234623b847111a1012e02588d30a1e159408586cc8c97311c36580df1746192c60048dd958e2f9c0c78bca91a71684287856505361cdc06c46238212234a025c6230202143c2b2804b07c6153c08487368e9b145c3a643f783da0fda40fc2a912611e0e10281828c47207c311878287ef09ec1fb47d1841214a2311c0270c451e0e08087d10a1e0f8c2aa846301ee0fc206ac4710f05025e06a8123012d222642682a710251f463e8804b804e207c26f850f0c36012c417c07111d51f463be84df103e23dc3e8882f0a1e040426f88f707c6042c2a78565111214ec08481d291130de40848984905f082c0388531044607ec462805d0672109c41788dd08e22222417cd3f10621adc2ec8d69105e308a3e8c81f0c77214431d870b116a1f42498c2df0e4123de40f81010a1e24d2477c55d116f142c65f488990660aa4610483d97f2306c2df8c1c85c3164c41886b70bb20b8240fc2a10a1e159446985650a1e137c08582a1107a207a170c2e1105f0aa4238882e903f1e9c3be87a5118a20c440cc8b70f3d192e23785170f710a4623787708203) (ReplayFast.packedGroup 6 0x21ce4398af28f7b13540c1453394ee1ef45728059070e2c045788533049a1d423deca77070e2c04299814d15fe1ef41f98af6961314e4577453395d206445844387870e048c488438797b2048c0928ae515fe2bcc5de81f50b7e044c02d83f50a660fcc28d8af7097e0e1a5ecc39115fd2ef6034806b15de2e8629c8afa972701d4577493d83f224f40c38a4715d12c7603a80b2961314c45774b038a362b4e2df8afe945f023c5174ab195f2222457b4a6786c22bea52ac1ed19e9293e484838106fe0e1457b8af91602133c4444a47831a2bc41268aea91f70c1447d4a458a622c02514cae5135e2b9a473c1e103c607940f48aed15d6239c5804a1b832229da506c2e915e102ee05d8ae493db049452645db85ea2bc2223c20307360dd41bb8015088e06ac11f81a488e701b42ed8653071e0d2c23983a88ba7093457844738696174c2398afe909707dc11181bd10962bac574818d14ed21ce1248af09097250c272827315e1206e0c78a769023047c57f45d383d201b41c085d2901b044c05c47ef86ba294a3f6c67d00bd1f7e3ef8ad3069630aa3efc343068e2b723eec7ef10960a9c40847db901a21cc15388468f871f0c3f682ad10351f0e15582a90fb51dde3f782ab05521f7226dc7df0eed06be26d81b5035e2c2226dcb0303622d920eec6d901361c5a0dfc21d037e2c5a0e5c39d0f7a136c00a833e837f158c10e8273039606fc2b3821d03ba2e4c6c180bd12e9192e2158a2a842f283453341dd8206286a0e5c2170a2216c40e585630ace0874139818d13a207742738a290816192a2f8c3910bbd085e0e585650ac6159c1a0853909e2085c0c689dd09aa087e52a83471639085e2b183410ace08741aa82730c95072e3e18a470742072c1a8853113d9072e0e5821d148a291c3e181bf043e085c10e81ad00d6158c2b384f30be209cc4838b930a3202f41d2897506fa02ca523c21d037e1f0c2b1856704e6241c5c98a27018602f45158ba112e929162b182731275286e01280a893db0d040de8ab1148e27cc527834b148634e427d8a44865300bc1944997846a313a3e1c21d0ca1072e10e81cb0ca3158c66541bf8ac6087413981bf0f86002c10f865100c635dc49d46518ca21bc40df87c30aca29cc4d8801d043e08740d6801300160df42b28567014a35e40a080ed127611f41d6803d144e17c428c83a906820d441938a1e8ca31f0c2b28a73136206fc04280110a7e151410b805b1252097c0c0818d13a106fe3e1821d0ac609cc5c98539144e01ac03d85af0a7e16c410f8217017a25d404680b30246265c1be89a1027603b423f8111037e27b4328868914352e860918d0c9727158c139895896bb0fe42d7848f0f551f0e10e8b168f57158c2b387ab07f6100c3d847ab8ac61f0c3d54b5b873a0cfa3e1c3fd0f852d3e6ac83a483bb250c49e81dc963b0c845234b178ac609cc48746198c3210b452549418642250230cc0290c312ac62b28567064121b6245860a8ddf026c37748398126038a3e9c2ab0fa520164028839054e21b254ec0b10eb1228e22e88a2879b0edc1fe83cc9537119c5894a7d836a06c45974a7b817a2d3a21fc3bb087d29e653d8a9b14f206bc53e4a9b836206d454e4a7b94f62a6c0db8ab08467005400982328fd71fac3c44b138b3a16e2586c513063e2d6a52dc1dd00e20122519c565146528de2b18567085928361a58a588f7f01ac0348a0c8e371efc0b1871a9467072c0b647ab8ace1eaa514c5630f2d141628485048b8315c42e046198aca159c30c48c38836230a48bc579122d283e090893e93f704842fc468b8ace0a8434549db82c628224c6c25d04c204ac5c380b48c8b0034322424182ee09024bfc015001a0a6c4bf49858ace167c23085b89303117c23380e492e716cc2db81da882725cc20987ea92df00b41d34961805a028243ac08701160fc240ec469073d1fbe43a881d055a1fba49ac203035520c62bc8177106124c61ca833c924b01dc247490382c61f22478c76302c61c32473c155006d234e21980e4916f0c9400980a086b30d646ab48a187261d2244fc00b00260c92449c15503fe0602446c57f030e016405c488987320c2419f44cd899a24f41f142778a2209da43bc45f07e121c6103818690530dfc1d243cf88ba026c1e745c98aaa0fc223cc479046d125624a859b0b9220a425648598a2225da42bc12101c521460928cc0908b178c0c2484185ce16e241dc46114b520de2888c64906b0a9421b462b8aea18ac69940cb8196358a120c227048120ce2348c7a9063089c1538240905314040b0819903ad207e51483e28f7b136c4ff42b5822e0ad2280c5090a011ea62ce8a008f1314244b7404180ca010206dc46301b51e0623088408e7f0a7c4734733831a276a395c21301b11716241888d0b891b1e0168c750145192e2168a2a8c7f0eec065843e8c7b0cbc6064323805a0c8a31cc13906f1170631e858e89f3148c363440d8a4a112a1bcc2c30582017a0b4cc1b07e63032080c8350f3d0356154876a8097145c42b40058aae152412f400381aa0a84001850f0aca09cc00280cd0e6d001606a804b054210341bc863902ce00140b4846902010de606a82a1000a012c234831b0a1e159425d81df0b72167c1bc801e881b0014234873e800b137c001827301aa0a842878565000a))))) (q (q (q (ReplayFast.packedGroup 6 0x34c5778af1048e093c0a38a1b15d1051e0a688fa81a701d4028403780a229dc03a80368177133c48e40518176051c05d8a7702aa0784103820516022bcc0288afb070a05bc57b847301a612fc58140d394ee02ec0aa820700a20644574820b01a62bc40a585990cba13c20b7c0d302aa07fc57682071602135441f8a4481a702ec0aa81e100a22bec1498af702f22bd453b80bb15e205540c88ae900a22bec17d816f01a629aa0b7ca7700120e1c25f85fb016a33cc1178ae480a305541038b01017629dc028819115d22bc41b0836906ca2bdc57e8af50a6605ba028c051089a2bda0bcca7703222ba40a688fe80a329dc0bc80bb03222ba4578805102dd05e60aa8207160207fc1028af303c202ec0bd81b315f2228457a82fb02f106ce5068b0082f312fc1c78bbd14ee00241c3819115d223fc57a8347066633cc05a8cf502362b920aac0bb14ee055457b819115d22bc43a880d3849a034a0aac15515f60e1c0d94155817629dc0aa8af7070205e425f84d1160207a40c88ae915e211cc66e851b15a62bca0bcc0bb14ee17940c88ae881772bbc0f780bb15d607e40aac4d502a902ee5848afb15de0e1c14080bb070a2c040fe805e81772bbc0f9828915da07ac5848afb17ba0a5467a8cfd02f208d41408009070e017c0fd80bb15e50a561408aef070e20440fd805e85030a245768aef03de0e641ce828115f10a2653b8af1031a2ba457782f5051107be29c81ee850313ec58040bb847602ea0f7c1ef070e271c5758af718fa29dc2988b0115f606345748281051307dc4e741ef95ee29dc14485310a722c0457d8aff03de212c5764289843a176c0b9428185122bb20f9c5db070e24bc49681f303ee29320f9c53116020a0457584c315ee12fc0f9883f141a2be20f9c28115d614c458081f306c22bec149caff06c62bf41a08a77067e0c22140cba1097e250c576853116020a0457b8a77051307bc57f428183f2055213ac5e3030508de1c083430c6505560aa87bc845f2f74102820715e62c0408d899682df051c0a5ca6b049a24420a3c81b15d5047618087ee803b24f4004c00915ee0074069c95515c900de0c78aee8013007457280b1003a2b940048013006e0df41cc839515fe2be457d811d17ba0fd428c80d306760d0441440d3806e2bfc00e8ae506fa04741ca8afb17ba00241f48afd1a76184425f833514ee2bc426a859915d610bc2168179031a12241e08aed031e2ba41cf8a5d15dd00de0098337003a29dc1b18910803b007401b8b01040e2bac0fe88f4806f051c048808f001224bc496803715de034c0a5816f09a62bda0b7c38f1ae22f745d0414b81a6051c004816f045e35c2069c08d15ce007401b8aef03f62bcc0fb8aed04f6051c02e807b0026333c06984fb08660dec57c403790362bac578824d006d051e046823715cd00760a3814b15e60074575881b12522bba111c43306f5051e0a58af3003a2bac046808f00ae08bc0a3881b15de2bc433782e90526088a11bc11915fd08be5ee8afb17b629da0a3c14b15e6051c578824b1019051e0a3801101be06aa0a3c08d15ce00241be823719b201ec0088aff15f2051c4cc414b811a2b9c047807b00220a940a5827519b20a041cd822f15fd0a060468ae70026023c13a8cd9054a01ec0088aff06ea08be57c899904f608ba13ac013011e02440a5808d15ce045c0048275046e2bfc497892d07060e3457b84d714ce269213ac38700c22f7402f839715f5052e04682a5011e00441c38b01029601845ee805f15f60e4c57c84fb045f0794576414b9602052c0468ae70012045c00e8aeb02de0fd401a8d3b0c22004c57f822f09862bdc444833b0c9a2be41ae8afb08760bf457a422f854a0074575808f011a00441c381e515da28940bc416f871e0e2c558414b870e052c2c380b882972c040468ae7022e0a9400e8aeb0122023c0058011125e24b42ad849d03ca2bb414a814b04f608bc62981ad02de2ba40b18aff089216fc423422f801201ec30e8cfb19b235c4069838f071610cc57b8c6d15f107960d589b3034900762e9801c828f09d40d54037870e02e200ec0110301002600481e100220604004801d160207d4439401d80120784008803680130784008838715d607940f58aef15da002437881a480132bac0f58aed03c200440d581f316020e6c57c839d15ee0bfc57f81eb15da079457781f115e601ec009800b04ea08bc144828115ce26643018a5f15d2051c004801d14ed0cfe08e811914510c2624083f907062f741c3892f125a177c32983a312220c241cc8c6d067e291c05c84cb00160f144e44a47870e0fa405a8ae4948b13ec57c4155802a22245ad8af91602291457581551419291653b818d15d2053c506c4fb15d919361b0864c932f0e140fa8cf490232044579493d870e02d21d1cbdd15f20dfc1d145338a662bac29c88f590362bba299c2fb071e0d1425f833319e60fe42998aef00d20644574891119ba09345798893101a29545764533870e24bc49681f914c907be0f7811f15e628340fd8387125e24b452641ef83de0e3c2998bdd1a7618441c383f315ca24f45758997017114ce1c3892f07e62b9405a80b9045a024452388f514e62ba21c3c53315d629dc0c78387148a2bba5eec06b14ed2f6e0348b0882b7056c0d54bd986be24c25dec06914ed) (q (ReplayFast.packedGroup 6 0x27e2166c2cd0a4a2672384c2290e110e1e2a485570a9e15542b28387010a02d402c812b13d927e60c181f903ad27de22b88ac800f001c00d49ed8942060c01a49eb80aa01224e7c63703b527262c282cf086d233622f85b882f705ec13a481b903623324e3c3bd08c203a6074808707d9174e14e85d28763159c2cf83bd0ab5001e00f800687570eac1d8805e93770f0c1e2837510ae0fba4d1c1d7004e076a4ccc1bf07ed25be4b783de92fb15ac229846f18ed0e561ca8294922b11dc4fe4815935e09923f1c1e700390af615e805e8fb325f437b47d3922a21e224ac01310ad0a9e2848494846f0a9c3f182a7046e2052153c7d9054e1f4c3fc4127824e0992419c5671065265e2f180d89327066c280498b8cf214f4280497d88ae21ea3c9c1630f2525565bc8b6703222a4a075c0eb022124f6205879684870a9c4dd82428f23100c3c8492f84660a52496c2b9026604b427c844a924b11242a688108ba315bc1b8419382c62c4410786830ba2064a48bc54908711c6643b871907dd0c3e531830f0099245622e86f69223161423f4909812a0fba482c1ab126a080422441b9941206e434148958ada0dc2443c31f13220e7a252c887094a2252223c7c50a7e152c15c844b052e2fb42fc845f088e0f9247fc12101ea04ea47ac2ed13d9239e51780b4862f0bec18b43b7853a13ea1b2c3b706c923860c5890491b72ab4551818b157123665a08a85031a2cba468c4651625233e04d8b228fe711843f948c396f62d32448ca8f03162a32446c18d16d5222e14d8a0a910b0a840eb487387e62b0242dc57f07111266232848e88eb126423a485183222aba0adc20102b5212e23483e0879b117404d83cc908f159c04483d504b118be3178b1b00da2c52317c06500ce2f920dcc5d503710ad621c82da851b0a641464117822e0ad413d862f199e034241cc59f0ab60f141e180168e071be438186fb0ac1009e013817090570ecc29d482994f62af2143c39b06e904a609482871071206e23b88da90230ae4406c29705191fbe06f86628fd7058c39147df94fa00223edc40b080a22423a7c5090a161d3a286c50d0e291bb615086ec8a0b157c28247d98fa620aa3e8c497122d1f0e092824e8f6b2a240608b268f67060c4a181f903a91bbe37787b28153004c00780a88f63048c3a9c92502751d4615085b70b6216ac2da892502422902392c6ed01361ec2361cc4312551aa62ab838683e316dc2da85c907c507b60f881ed17711a2e4c583e48aa71f0c3ed415b8a9a15142a9855902b503a607483ec8ce7234446c450788c2141a240c57309010236116808c8aeb15d46c545ed8b0222320dcc50b037115061c2891484a715042f6424784a6091a003cccd000d09de10e82768cdf07ec428466d8b16238a315c5110c55198e23087248cbb01cc34d44358aba10d22b0c5610d8518d61168b86879711641e5463385822e0a315c29d1745187620586a88c230a5c331431184560c42185c30106160e7a304c06f0d35181e0378a2284b300ac6474251802602dc12882590619047e08f85bf12f905560aa87df069a0d241a28ad082ab05543038353069e2b5a303cc2506aa2b3a0aac155184d180e4fc8c0a8bf71194210848e8bdb15242ab854f03fd128e04f809d0945179610281868837106c3398c98867f0cfc0ef45e38a221a2a24dc2a7048511d6249849b08e909062bc82408bb70d8c52945c1816217022e2c46f0b89174e288821d067e2e8a227c44f043506560bb81948b830ab4113862a882310444fb4243844e090a299c421016a02140488a608a4f264c65c83de8a37157465f45078f02228439244fb8aca27aa26bc40b0c0d12462b784910a921ed46bf44cf8a22318a265c3ad07660de4297844a897f159c44544ad9a16251a0aac155185d05e614e8178893b19ec32d84ad0b462532049c2290126215a240c4970a2e131a239c42b075e10b21ddc40507fe102444242ff891a182a0d7c2ff035e2c1a1d1c07502810e66119830c871b05dc0588244814f00b41ed8c75014d0e2e1c28cf0870f097c130820504e90dee102818886e315746a24365844e344a1abc3570fb10cfe0b681710a22361a19ac4d110e10c262c18527087103a61f280e885ff00ec0d78b63036e2dda14ac30d066d0a4e02a866c851306dc0d88b9485031bac04d87ae84bb01bc026424f8c6a10da123c12b040a0b4211bc2a7055a216a117c02b004e0442041c0830fa20a3201bc29d006d07fe186833a83e72344470408d99f2239415b808d128609920f7c2a70b8107ae009800f014107866be88c283b316d417b41b388e2233a0c0c75303022c940618a928303030405f8a8682f7152c2ac825e82f3087417b416f95c22b8c2df8acc82ab1f7c1a88ad882970a7c14b80e2828f0ef42b58801073e0fe418987ea81a7144c1f140cf8776141a028c42f07bd00de2888984806b155c2a4825c803b0e0c08f85de80030e0c033843b019e182466c80350bda0dc4000803e80130024028807511ce2bba004c051149e00dc575800915e209240ec400980a22e4c0048a770322063c00e8ae9029a2baa00ec05100aa29dc0c7818115d50026579803715d60074572811b00a2018402a8a7719ea33cc0a380d300122bbc57a819115d2268c2f28af7097e08da0a3c90900a10026004892f125a) (ReplayFast.packedGroup 6 0xa7c10047558a1e1d544b486c718ea28b40ce850f0aca1f040d482e585ca25da3e0c58b085a1f023e8c2f114011f0631d81dd169a2a2c0c88b3c8eef13b430e4755853a18240ef42e599f204844c041ef853e29520cec75b033a03140f785130aca12f4632810b0c5507be0ce80c503de0a7c17246338c66069a172c58b14a907be17285711a1607ba25ec58b10c90b960ce858b04020a7c06242219a16200a100c50f0aca2a6c432419d833a1e6c3ad822109be06743738185018a162c685821d040108860ce822102ba0b92110c0c5033a282c1fe85710b1a1ab432d86b30b7a137c25e87a30a1e1f4428a89e906260f8c2a484490cfa0de4110882a897b067450583fd11561e9a20ec40f148d0676276819d018a10662c58277043a224c100c26f102d06760ce82011a16137c20c856d0dfe0dc2100c55d033a342c2c986ad0dfe12f20cec4ed08ca03142b2841d053a144c27d88c30aa2153c600888701a6006c3f3875504021a6c00f819c883b1074062858b0a1e1594232826f0b130334342441d89be10742c5826f0eea061440b441d8b121072265cbb1158e06445f3441d818a143c2b2846512ee25a42658d0b093222844fc838d0a361e64391841d11a9132e26587768b1303142c5826f019a143c2b2898b0b12205a3bbc53b0e0304c43804589908a16240c388710582112a20cc79508321f021cbc397091d08de11b832f0eed21f64f4882c824f049c4d9486589da000a427c94310f90c3e0268a57061d0f362b583e507991c2e38588b485232194427832f05211d363a68ba883c3078445a48398a5e05523eac7d51071078644a81e09397156c0af8c3c92e7187c4b9498b8aaa0f8c1e88d7a91bf0e5c22548d793c62aac0c58ab6901f262c504422f845e29a2401c8b510060dc21d5c2c105860eac2fb457b8af615dc40748d58e32224c31d48cf8586038a466c1770162233a252c315094923261cd84388df7286c42b43cd928e1bec1e648a58fbe2cb2263c493098d200e2b685711005213652b882a81530f6c054418980ba06220d7c1af017a29e2382c5290a7502a605487048a4f048c29340b7816e0602424c05d1a412016424884c8ce7167c4e541b3836619ca3f3ca5b03ad0c56452831511911f5e40287e705520aac3eb4315862a22ea452c3151149230e2cf88cc8abf157c69548b19ac223520d9c1b308da235a339c1b311bd07ce0f9846d0ce522b628783e2905320a45be489d897613c243dca8103162a0a428c0bd16bd1936234832089bb193426e47758a1e12841f146cd8d9a1dd2397c72f155120c62da878c903f318430547db88121f6a3c8c46518c51dee5e580c116d9132650e84c88eeb303450b8ac68e5f2f141a58bc88e4f2b5451f8ada8e331c644ef8aa5031e2e9a38ccbbf10a22e6a382c02d064d1c0e5db8bf503222b82380c13909f11be637c818f11851be65a280bd16e91a5e19081548c1f315c30746438d2e063c5e9834717a9180e02a8059027905a60b48b80837b06f432142d5865a0b541a182f88b6b180c2da8a0315891b363668ac506922b02366c34d14251ade1f98c108c2f247422244c98992300a2ecc45f0e3116d64fa8343157d135e4f78c1889932b1c1a38c0c8937167c23184fa88af1f642b784c90936336c22b8704899327dc380449b916221ec66d88ac879b227437c438d94461b8a1bac9c90b0a117c6a6843912120e6c1ba87190026038a13ec50b116909c62d18702848b16dc2da881e844f101c3c841ef8d5e0dc2094c1290ab506562ae8d34818b102c3ad8195018a297c0f782270ae2163435b85d919161c52113c77b007215c42c686b50bfe30d20f7c13f0b1609c40f7858b085a135a0f7c2270a1e159423286cd0ae2163435a85ff03de1dac01c8c34844f15c42c686ab0c521ab432d83cd0a1e15942b884650d9a1da411380b1048a137c52e41958b1603141388a450aca143c1098a6709da137c2b8858d0d5618a435985bd0c2e1ab4316838d0936083c13e876b0eea00e40ca449b8992126c39744c9892e05dc41884c9065e1c9a53bca7510e214ea1c6c5710b1a1aac31487690f0e089c1c64a678aca03341954a45818a162c276842f1489299604f809d0fa9298e53a818710e2308a530c4ed085d297e27680c494ab11a452a4a5d82ee1e1a52ac4ed0f51293e0c78bde818b1e84062877c85cb282c45a40c58ae21634356867b141215c42c686b70bb20b942b8858d0d6a17fc05881910189291e22d88b4948b162c13884d6879b1b7c1e6877e945f058c3884a2985261a8a26bc1c509ad28962ce85e2812f02dc05c808f012d265e2d0899682531534094415b850a056a1ecc10707b202921c5c1e90715000608c8000879714241e54a2388ae1e724e3c511097d0c8e4e3837500b6210c41d41298ab204a443b43058ab60c141ea83228f871f0c21b43c1816e16441e08a609437004c1ba47038df61c0c44ec4571139228e451870090370e5c15a480b88e2206a404c5710ada202a3eec0df07dd1dde3bb87dc836711dc0d948039012103c40146af8d5e1e7a506c26f05ed2176382845d114d1bd642e845d0de9047e1c8811e941735743cd468b88be1a2a4e7c9cf03ad1a2e2a4868a8f531ea400149fd80de076a4fcc9c710011cd62858734825304a421b468b8aaa1a2c21c49ed9286))) (q (q (ReplayFast.packedGroup 6 0x16045cc416b877a167c2b386cf02d5036e06d8818861f0c7c1e8831b0fe105ee2c0856302f6096a182c0090fbe06dc5a342ef900e24e2174c5550ab22632172c4770c7d0ade02c805b0a510966153825883df07bc52c42a7802a33b20afc1e10b1612a40af80810522087406a892d05820b0c15385830b8e0eac27842a78a221fb410d814f1209057e04081610f4e057c69f429182da020213fc6dd08ba1dba138c26f02f1089644786c30cf107863ad85710353031c0b0858f02bf1ab40a3c67b1411031e0af80c70a1204a637f82250f3d031e06381a904e214243d3859d0f4e1614094838d0ba1031e0d485090a3634fc35a85ff0ad60e341de8147087a0264189878112a60fe406341a983521b8c3cd879f0a1210720d4c2710b1606a413f81e110b909fe3cd85090ac104a62b383bd0d1604a2138c0810189091e34d836a848b101c49e422787be25bc45b83a683e3330c0f842198b3a20ca08fc1f5023d051e230814683e307ec47a41ef868e292a0f1cce108710206040896d0832078a0bac56f02e9078e2b7815f02eb12bc38a40f3924628440c889c281031e9c0ba815f010234fc359856b053a144410e813701e60a9c28b87a309ce1e6c209878c81e734fc359829d0a22087401b82a70a2a145c29d83a10f3e1e743d1897d09ce089a040c0f3010200dc371879f0f3a11bc20d40f381021bfc69f86ad0bd21b8c3cd862b007603ca040c29d0a22087413b81a9097e357c04041a99a7e1ab432d86e312c61e6a079c09b01e505d63d3815f0e2a34fc356867b13b5031e3c68039018d057e00b87a0829314dc4194143985a1e6a070c1e901e1035614f8a0c811b0a7c33940658542126a00bc4df09da03540468065002e162c070859d0bc623142ce85e30dce0a8428789ed024f10c446540e18a1e0194070812702920f8a093c19d00ca0354070808d01b20b340d3858b002e09cc18f831b01aa023403280d9033a16142ce8565149210bc42a84b302be0c146a4824703010386046858b118a1abc0a140d5824e0192046c065011a24440ce40d384522054147408d897a019600b8065027d010e1de84611002010c4b780e1014101960ce801701a6019428785650b162344046831b063e161433e89c908ca0b3402f80d507660f4424740d58b0a16742b28a490966156a032c40b0f4e19b42c686b50b9e06a406a854f01a6143c00b819d0b16019425f808d84e6023206ac66d0b1a1ad42e7850f07c606a4032c0d30626019400b84ed0aca119411f866d0b1a1acc2de85a505221e8c28b8cdb01aa311a032c19d002e19b406984ed03c601942c686b30b7a05d40f740658a9215942c5846503e217244d7806483e319b42c686b30b7a05d422b851a82eb05d439a41ef8dfe146a0f1c0d309da143c1f180170cda163435985bd0e5a342c28d866308ad0386070883a82eb142c66d874480cb09cc03240d38f3605d40ce858b01a61bf40f0c37504e1034e1fe80d302ea144c2c986ad0cb627a418984ed07c61e3424887a283531e7c22086e282eb102c069866d02ea0a640d480170efa16343558c430eda1e7448a87a68353034c0ba82990cda005c0d481f10192282c2c686ad0c5a251c3be876d0f4e0aa413f84f5194d06a606981750532005c0d481e10dea21741ab882c83c30c4c0698175053219b42c686ad0cb6005c3be887d06ae229a0d4c66d03521bd4451885d08ba145c41286f283530c4c435858c82eb034c373851313da162c00b84ed04e610b446340d381a6162c3bb850f002e06742b2858b1a16050c22888a304e2164c46183750d5a1acc151885d0d1e16f41148517090213fc653817506da0a941e683ef0a9620520d0c05d193505964f188d7154105262aa8a65103901962aa854f0d51005e2768016808727e4400878106060c8a00fc659003d005e205819d00ca010c00b406580ca049e2c5800280cb137c00b821d002e067402180170a1e01942b28127028611442c441439a1622d2093c50f0aca0ba417789850cb2006c2dc8451095a15ac3854065802e08740ce801700ca049c28786e704320f8c0c182ed0069049e17a801680cb0194069c9c11a160782032c01705ea0bcc51685650a1e086446181831b4e007c5008489118d010e2988b60806328b43ba401789be162c00b81ef002e0674018896d0086144c03240438a260a740ef85650f22153c0214031833a25b4018408d915a0e1c12240658c06318430587048063005c01886270cc500c6685866d071a0dc2010cc010035005e00b819d0b1625b40014017802e06740108513053a075c0ef806500621524021c60901a500862c5819d0086023400b842712da0082046c297056e0bda021c017033a010c1148297056e239467c884f135e09942a488ad145a180c0d240658dce180c0d540218dce06a428780208087143c2c58017033a10c437381a900420b340c1871880430b7418780a5095218ec0ee8009167a2d245a680210292078c03282150c4a17840b2403191ca0684289808d052e0adc114856513da049c13287d50086050a00bc58b0fce143c3aa819d0aca0f8c2a7854909420b9400b829d03ae318c49a848b0a75005e3aa8565033a0f8c2a484a105ca06a405280170016013c3e040178eaa06744b680a507c6127c250830f0062005a172c08d05c91d562c587550fcf) (ReplayFast.packedGroup 6 0x2445e580a3085a10bc2328bcd000204645e380850152095c5e080ad03ee0792054c7e908720bb4337813b05360442051c123016a004c00580b90b2a0bbc31a8693096614cc19340919b0a2d0c00e8bc301860d9c5e5408583fa0e6c0594023955200fc00e8bc3074227444e9809116da048c01183410e5e0c042e9833b01720ba42694023902e00745e18023178e0c0c2de4023810a03b45878aa900320dfc0114091803a2f0c55480bd16860f6c1b385c90641021600e8bc3155202441b38084812300745e18aa9012202165e5877b01862d0c04289608123018400e8bc3155227444e98817097602a45a180bd16da048c09e813b09120106267816c807f2f2c3bd80c31b0a2d0a011c067169e00fa00ec5a5161e008c08b8067003a06b45a780e6803b045c033801d01da2d3c159401d93a207c45e0811700ce35941d286550ca6146468182b300820bcc03383a113a2274c0488bcf03ea00745e640918a5a021e24480088083359417989d103e22f0455489d3127e283c089812317160fd43bd80ef03ea2d0c5e783d90a59008e5548b0f177601043238aa917762c3c01180418bd6195c27980410a8206b40d88b970b262f3a011cbbb1552008c6798817032202445a1802b010e028c5e28d8516da1dec1b180af0716163a051cb4305f60e041998317063215dc1e484930146361424e80f516da1a1c5c581150716131a043cb43002601ec042808716da1dec5c5811507162f3c2ed8bc505f60e041998317063215dc23a84c7093a1a1a048c9d113a6030c05e8bcb16da07b45e283630ba6360c009809109a60cea0f6c2fb063212a45398d82822f0e0c5e640d190760292056cbb903da09ec056827b01a2045c66c84788ba7023c6c145cd92a20aca2e4c4bb102d01860308bcc8b7b12ec2cdc36711d10186029805500ae1a8c5878075177616f4029805500ae01dc5e486a3161e2aa41c1859b00c22d3c27945c78866267a2e2c0c3168516f60d681b703622e5c35c8bb88b3701dc5e480570682166c5e5834f06922f0c6aa8bc48b37166c02b85bd0d3a2f0a2dec077179216961a88aa88b3701dc39745938d762ee22c7c0bb179d1626651869f078d161e3a085b885970b2c225445388a617122bcc0d901f621622bacc1f0d6e2e122b8c5790ae6204a194c55d09da137c12287351a8504765eb8bf3031e2b72004c0090f1a123c0048467023a031c24c844100120ca226bc6e101361e3a220c4bb06410ca605d8838823b01bc004811d0f19091e2208718823b002405d84990d2d01be27587a48013126424784670652002405285b70b66047429881df06ae13bc03782030d4602cc098820d84e6060208ec48f08be12642338329023a0dac636853109da0294063847d09de1c942518b31165e2cec59f8a8116722cd43a3827305d601a426b820d16660074329400989da0294063851500ae0e7434884ef048e18ac39285310012128c45d8747165e06c4407411d891e119c3048499014a0ca406385b70b6614c427681df09de047439284a3166e2cf41f38b3e8653126427682a709ce0ca45ad836a8ad714444424561835e0c1618288a48a43003433a451f814a20f43778b5689bb2ecc5f481b7163d12c6099805e8947240c39040d38452213c06943bf881217321cfc10505450bfe17f886d14321322122c58f1a7e0912188c0b30d4909663698798848b15b444c417f912e145c44d417d945e1e1204fcbeb17a2063c5664045890a161c022409d805e00a42f940458816011418985930d5a19ec3c44045813a0a84288804508d2159c47b839e813b02740b18714813b12a462d80450b16139c04e83130962166c35982450b25027642583f911810116082817d07aa159c242858b0952011413980cd013e0f6c23484e703a60c9418086cd0f19011604e809f0ace128c290851f008905f624284690952162c0bf83a70aa205f404085e302d905f623483a7077e154404f856704e60ba40be885482ff139c04f848504b2162c25483d3094609cc0668567062205c423481d309ba05fc3de883089bb159c2c58273019a043439b8537102d128e04f808102da0a9c0b884a30bee05f426e42598b160f4c28f85210d8a139c0864045810205b412c82a70ba6188c02282bc89ff03640d3448582be031222ccac3159210ec54c41c388b2119c324816d0aca143c00187a90426070c626844a88b3036424343fb87f611c422c8575090a1b5227bc92f066d0bf626b84f705f913d602a805305a1135e1bf8604897b21a462e422f83a208ba257c8bd0ffa0aac43144ad901622c2220c441095a12bc0c588d707d62a3a257caa107d62a32256c9e30322063c4f344a7824a2592250c0c30e660304591444188820fac5b2888d1521127e42b8876852b0a540aa449b9342182a248c8a90f6a030c05f8a948903224c53a81d488bb0154335445796422ed40db8bf08883235c5d2443d8bca21c464444318fea1bdc43c88cd10fd10760bb80b11645106e54c8b9106962e3a1c8cb1914fe0d2c58d438f87220e3c6074419923a10e2203c4d7159108b611684a685d3152c17443fd826e23121e6c931067a247436b42e385c61c9c1a5835118510eae28984a102ce0f8a1c3c555161a30f21b6c1eb134d0d5e4fe89ce861f16142ce856509660c3a00fc50f0aca1a142cf801e8637)) (q (ReplayFast.packedGroup 6 0x18dc01a83b70066143c00f8ca31ace15944bb869f10ae280417884bb075a259c29d8a53072e16d41fc87350fb222ac44140358b3e1964003403389d60084276801f0a1e001425d8ca30066123429d8a530f2e16d416a87d08067123c01081370aca143c276800509d6328c09c86370976137c1d6804b0cfe001c17f8796804300cc297848d07660eb400284ed0976137c275850f0aca00840268213194619fc03080ad09da220401a83290a0e1f62030c2cb08960b2402f404d8aca143c019804d000a0084025800718ae123427582a3025e0414139869f016a0602025c3ad0bf90086019804d0aca08fc010804a809b13ac002861f0c620802010cdad1a9e019424a80208097159400280330a5e123427684bb09be13ac287800718ae0cac498804b0872161413580c509921e5a025c03309be13b449880050aca08fc24684bb09d609cc3a884c907de137c27684eb0f2e1f6447180db06e21e6402580a9104500ce275850f006614ec13984ed0176001425d8830806b21942768035110100ce00284eb08fa06f4298864f006628040e48677089621946b240358fa60ca2019ccc3126e0cb403c82af098200cc03380f0800b13ac002402189160eb43ee89bb10ed00160028d6f004214e400240218042001403a8565006a07c40268691052604ec6b28cc5024601840028565006a01d4010804d0276048c28780cd0b7212fc24480a503010186225850f09da137c2db81cd0532123c19e80170dda018418884cd014e021c0bf8574810f0e4420d80ef1441018653a84db0e990136002856503e2112c43240358a620012010c4ed0042001417682f3012a04dc2878565019a16e425f848900c21b1c392879716ae2d541aa8a868043001417682f30a1e04dc26f83e3099a153c2a48531006a12fc224819d014a1c945ac88be800b0014010801700990086287856505d60bc446180950a76021c0108a00812b159428788c3075a122c2c3404d89da001409b84df0262143c2b2803d009a14ec1d6848b12ee03341db88410bfa025440b8943016620140bf8039156502ce5f48bb303222b2a026c04d040e205a026c0050262137c01e89bd0aca143c276808712ee14a409b839d027203341db804d189a205c0c1800d002202846c180b3004606bc39c403d8e02167428785650a76112c2458840800b13b42878565007a14ec24680050426080400182a1073e09cc21c858501cf07140c040058a1e00f429d83ad1056137c2b2829302763314092812304e6039c30483e3000a061c40b40e7852609cc0668c5701ce205c081c1871286110a073c2a303aa352c40b403d89be039c29185250d8a137c073852504e600f43ba8183102d00f626f80e702060ecc04380530a4a09cc27687530b3a159421683d1061e00f440b410389be039c09d89c904da0cd440b40e789da143c001884d056e04ea06dc797048a1aac6218799098a214c3b088268167101c01c887312a902be24580090a7502b613984c88157293c55e40a98552311c28b850901471e8c26f87a0812f1fac3e54091894626c2047c25504e9022e2c88a51012d021614f860280ff026c3ae407d906a263a035c1770001018e1ae8ca480c3119c063403f8d8a10e41048436807b061c2c1899a804b2d6c1198bee80472cc45a58191150d00762b6857080330ed4232832080032aa401f8001179201842468019027a048c5e68b6d003a0d7c011401d80c200045e4848d0032188409e4019804a03b400e8b0f155200640318001179214bc29c8bcf177607a4035803d0bce17bc2ee821505ba343408985f1179901ae0d681b1036e2ee40e18b96809f0294050808b074d007600e8109021600045e489d113a6074a012c00106d22f2200ec00117920184554801d027a12345e5877b018600945a1401d9552048c5b680bd00fd0006554804f00d60004030801d027a12245e586690b89013e030806b003a013c09d401d803a2f140918b6d07e62f32027c07d00d600040988aa9010a32b40278b43001602f405a8b6c810b274c4e88061000201ac03e813103a229040e7881680fb0184035813d02462db4092813f00022aa405e8b4302f232b2035c00100c2040c5a18aa9017a2db4091806b02822f3409180b9016a25b406d406b80020424085806113a2274c2dc806b178600a430688ed102d01ae00080f717162aa45e6847d00d62f1c21d82fc80d7274c000810b13a204242dc8aa900d6040c5a180f7171601f4076801d178a0e040e3822f1772205c34481f1178100960128c6a803b000400e807f84c62d0a00ecaa901862f2c00e8bc306c601ee1a8878c803b00044e889d304c62d0c05e80c316da2f2c09185d306b602e417484d31949000600e8bc300f6000402d8aa90ef61a7403d8b6d179a008e1f98bc4800301ec000877b1551000600e8bc3004601ec5b68b0f00ce01844e889d3155202f45a1802d03e22f04042813b11fe03b40828107171616e45e6807f070600043448bc717720c0c0fb81c1058e069a042c01d178601ec5b68aa9017a2d0c1ed802d010a04dc0554085804601ec5b689d100c22aa405e8b4303e22f04587806713a604f407680f50e7e2e2c03f8bcd07061a245dc81f7038213fa03dc023003a2f0c587806700c227444e981231b0a02e405a89af168608d4008807b011e2e2c0778aa90186) (ReplayFast.packedGroup 6 0x183c29d84df12da020a069c58101a5038e09684b0816f0aec15e40b18a2208741ab409f9b0e077a045c26b0f9a01ac3ff40718cce05c2023c2590f2d010e12486cc807b25ec0b181dc805f25644ad85b8804f0534013402389ca13ac0178113005e01c4133803d008613bc1dd845d0c42061c045802314e605b4483821d008e1be44de809f191205bc54b8aaf01f208ec3fc402384ce008c038803d008613bc498845d030e0bd4123408b804600bc68782a7016d010e05c84ef0c4100f613381c500e200bc27783bb04ce00f45358a7302da0a9c0718907010a1be40aa8a9d152d00f6038802f0776099c083813d16d22a9405880390eb100be038802f00861e0401e40438086099c04580eb09c212dc0318139106503ae133802301d6165c017807101ee13a40ab818502b20ec401e40f784ce03ac322811481d71394017804304ce022c03181390292091a017c04308d200bc07584bb074d03ae01780430aa212e4419402f808605b401789ab0aa2178a017c023054e05b4539804304ce0a7c234808b0ac600bc0b88325029e05440a9859706ba0ec409c884703a226540754043808603dc01784bb054e13bc19240f78046165c2758071008613bc2b1860107c20f742d485590f1a318430582948087010c01e8071804601c423282670782158c247811705e2074a038c13704ce071427284ef04ce01c408480a5086203dc643807e80e30294277826700e20a043ca8409165202c43b240f7807210245454071804601c409c856305e2315c05f8023014a01c4175849105ea03dc13380b71126044421e80d1021503de01180a504ce187c0398049001a061405b4071804602942778267026201c40aa84d705ea051407b825c80e328b434d818500e211041234131814a13bc1338131145a06140118441016d04c627781310301042e2b0810a8263008c052826714d605540bf841d05ea1fdc1ff81308303008c05284ef04ce055405b84d7112629d406883050e2505fe03f828102ee02c45ba8b7116de2c1427e8b72827b23c464387930e2500f6011879f080a0bd401e88190e0504e619882b107d60be2098c4d70df22a2a08bc36f06620fa4158411589ca0612089c4ef064102de17a80b681ef03dc0c2818701a200344f541119876055c2f2880c80ff01fc36d410b8e1a1c3c156872281c708740b640bf8972038a05bc0bf0e310216529867f0bed011e175802389de13ac05b80470712151c42d8267010a1e7c09b808902da008c035875911e20efa011c1850a42008a042c85b04ce11f404280b704ce01ac3ad402394d629d40114085822202140c3410986760cf400a81888113158c2678511043a022205bc85b0f45011e42d87a3071202642a58267008e0f7427784eb016d011e08581090712153442d8c5904ce044c0bb800118761794535818514ea0444406800d053a1de4023874b03361b02089c10b02120e242a6885b04ce01ac19a8c3b0bca29ac0c28a7502222034006829d008e145c5fd84dd055a1ca2088c5e514ea0bda085c10907120ffc058806b0bda2e0205bc89f016d0426133875a820f099c272821d012a1c6207cca6b0676087432180f1952e2b841f98ad880bf13e402f844903f614ea05fc0f7094203c405f889081ef236443d8191031e2caa078c4a113b103be30b85b481c714440b640db854216cc28140af841e00e40cb86151915013e02783e081131224057402d805a07ac05088b309660222068ca6b090102a602d80a8816715bc20940ad8ade15ea054c05d1035029e25d869b0c5502565358c3b04ed019e1eb8320809b15944f8404b8b322ad201fc51d08be013402580f510ee0fbc2a588c9007d012e22f804d10ea012c03380950f86152c24f4095809a1fbc0524067809a27246a6884301a1018603385cc809b01344888374809b012c22f859f009a158c2be8d07088a2594253824f0bb20a0c295404d80960314002845f08fa167c3e68095024a013421c80a70a9614fc1f2887701be222427a891b05a20174102813b00c209b407680f900020e3c0e984c30e9231cc3178c0b16322ff418a85cc809b0254092804b018a148c10486c912520b4413687ef030e0004392804c814f012c22f84390a960f9443b888911e609b42ba409588be10dc225854b0a4614941f288770d8a037c37d40878e4a07844bd406181ee28a2026cb4b031e2a1a025c04b026218e409c840d00bd012e184805b009625b4223845f026e24241cd88c90896152c24f82eb05da00441bd869f102d012e223845f0b3e0a7427d804b026e01341f2806100b60e6c071844b0022002c30382ed19d629cc0ea4061826e117c223804b009a1bec1f2404d8a960f1446784368097117c43b83ef03c60f0c143403d98b20bac4b2403585321c22019c4eb10c90086298844a803f0cbc3218ad8800b00142758273000a143c00f848b0912002429d846708ca01d409d80a502460602002c01f0916143c24480090a760014233846509da12ec27585f705da0bd4052844b0a3e00843cb87251241008623284510d7e23bc35e401f8042007c01e850f004213b400f8005027204dc31b8035076e328c6b3856512ee121c50082f1026212ec26f803300960ce44848137009a123417f87350fb2146c39d86bf0d4101362da87350fb2146c441404b804200142768139026e)))) (q (q (ReplayFast.packedGroup 6 0xf5c2954003807e000c01f8005007e005c018802509be25b43728220804b009401f401792da00fc00b84b5007e005c01684b9043100b6018803f002e00cc34f802d0aca167425e858912ad00ce3e2802d807e00140a7854d005a0ae43088811034a00444fd8106805b15a4205858d0d5a00fc01686af0b0a160c0198802807f00fc0968291009225b401f8041009a10dc054813306f101363e2804192da0104205856902be00c42c686ab0cc21e7c3b1894b0f6d012601f813309f217da023ca730101010609b803f8082147401f80310f3a25b40af8809081616343cf86ad0cca1ba4065877280831474018879d081625b40af8809018e01040af858b010e1634356865b129e1eb201fc0c7057227ec3e28a73020e17e2018c96d02be00c43d0402185720a5c0108436806715bc2ae805f0a16125c386870f06ca1c5a018c565002e00c425c808c806300c401f858b085600cc0188047014a162c4b6826f16ad00ce0188047007e01940194047807e0572019c6af04fa0772018c461009a009200ec00300de031400e840b003f161403e877c803b00cc002813f000700142898565053a087400f8065000613ac26f84ed0066007429d8031009202dc2c3846b014e10bc1b680850a2a10bc41c8945008d012626f801f0a26087400e88ea8063144c10e801d0a76000c075801f00660a7402b89cf126a0034024809e803b000c27680eb003e00cc10e829d000a144c04183ab08ba007402b81ab139d007627680050c15000e27684eb003a000c27582710116019400f80330a26159414e85b9006217dc00e84b501060eac26f84eb000a056c23583870f75007601885f701060eac1d0801f006613ac26f808b000a13b43cf8065053a144c2b2862b07c601cc2aa854f0aae16e4087804908d6031c22e862100160f743e681ab01ca0fe43d3801d051e0a9422988ae8107007c01984bb0cba18aa018c4eb04de00c400f808b09be080c2978033053a05e409282db050a020c52b839d014e16d2018c5150116137c4a184eb09da007c3ac803102f2000415281770f9a311c44c408b803e087414e851304ee076c26f80330c6e187c417406589da0194289801f043a001463086030c1632c429d403189d609ba00fc96d003e13ac138401f803e0ae4050401f89d6051415c84df043a001428984ed09d625b4045801f0a7609bc217891d0d9a1e5a00fc01f0aca20dc289859d106613ac0a2814f015a3324315865d0279007e4b6821d016224b400f858b0172035200fc14f12da0874289892d003e14ec27584ed0a4603541bc80310435007e0a7801f11be038a00fc14f09da24b401884df12da0254498821d000a09dc27584bb118a109c3e6801f110102e6050808a8163159407b8836815b08744b982768143019401b82c109da0a74058803199d63324018408b89be25b42c58145054a00143cf80ad09da102c2c686ab0c521ad42e786ad0cca159441b8451043a144c0508483074214ec48e821d0b160514289853b000a13b43cf801702ce12ec04582e30ed61b84065879c814311b4098408b8586113c27c4003843a144c2ce859f0cb2000c00d80f91999017e38f850b0b161744002879f0d5e116c375804310c90156512804280a729743ab40518b0a2724029896d00ae0142029c2cd0b0a1fb2028c4df0086143c00284ed09d6106421388c500a20ed402f8437059e04ac135816880a3010c276800509d6109c02980510d3e241c05a820c80a3015402184ed000a13ac26f86e703062314093404389da022c275802d004a143c00284df079a010c050816b1a4e14ec028842f1071014608080508143143c012804309d600141f18555021a04fa021c0250e62143c26f83cd09d6022c0168005063e227400b87cd0142039c4b4861b01fa02e429d841f10e20144021843681cf137c28783cd113a005c00287970f9a1c843cf832f0802115a05cc0170f2e0cbc0b240a189d60014217408b805a2572028c7350ba22202016c0250b0616142be850f09da0f3413580c5005a29ac045402d8f9a22041978bad158206340c8800114ea2f8a012c025063a0c7c2ce856509be13ac259889d005a152c2ac87c5029e18cc4e5896d030d00b62758025005a01441eb896d04de039a028c025000a13ac18e8051005b009418e84df09d622742878219000a16742b283db029e148401681830b0a1f6c13788c6804b143c10c8565004a11841de87f312ee03a43588322804b00140a780a10a46143c23d815102b20b0c276859d02a6137c2b282bf004a13ac17580b90fb610bc0b44159886e054e2878219000a028426f85690afa13b448e86e5082e1e5c0028a6110710546408854d0f890286287814f08f6028415c8924814300142878917115a13ac0a984390a96086434f80a102a1054e48b8b6109d6143c002814f13220564161815305690566002850f132213ac22481538a96054653083dc829f0b04206414b8cf6050c4af414982da031a0a3c161028e1ab4620414592da09c209ec3ab19d504e62cc85b482631d7c3dc82410ee1045e2978444822b008c48641138b320002088c42100450106002859d0ace1194020410b9a9a0312025c04b1575041e0a580218b0a15f4137802105ed03e631b861f09be20ba07bc00508d503ae002856519f215e42878229052e168410e812118c2) (q (ReplayFast.packedGroup 6 0x4fa072c0030671005e00b80450afa129c1274017802e011206fc1390171033e5cf8b0b03622e92064c0090089031e288833e803f007c3e440c5803e1f32061c01f0945027e00f874e80f3007c3924055803e1c1a022c01f0f4901061de879c806f16841148050806b224c0c285e512fd007e00f8035003a342a01ac58b006a007c01b85d100aa1aba01bc129006b001400fc01f0f4100c63f9879c803f00d40618175006e010400f851100fa01144338a6d006100de00f80c302ea00dc022877c8063218442f8030808b01e42f14037818605d4020801f0efa00dc3b6879d18821ab433287a70dc60e341724041818605d451280358ade06a200fc03505ba102c062801f0f4d00d601a8d3f0d5a19ec061840b008228240b080c7008a0b82020cd3f0d5a19ec06181750a1228240b080c70542144404f80450f3a10d43d14035818605d42d08299138e0b740628d3f0d56310c356868f0b76030c254817501be032436580350cc6010402281b28193030c0ba82dd018a08a469f86ab18861ab434786650cf60a944da828d0192066450480350a0205842df80c7008a03743ce896b087d030e0a380c30a12033a061c175018e0a8406140ad8aa202b2071c3e50f39035641d879c819f0b7c2e8402d868215f41978401083200b203cc0cd05ba0bac03c801b05ea167c0d6823d03ce338c1bb837d0345032e21280228187144404a40bb980a2ffc21d8b8c801300242128421018200242228117084a1e342cc80bb0b6903062758320801311142978008817305541b5878c80130024222405580aa219205bc88b0f39000e0018398811f000c04740b380060e52058c00309ed02b600182e88153000c11640a7800609d2050c00303fd027e00188c2812b000c33940918006239a046c0030655022e0018250810f000c47d408580062162041c0030e550206001884480fb000c1094075800618d2039c003149901be001899a80d3000c186406580061a12030c00303a5017e0018c5680af000c2dc40518006156a026c4e30f190126001823e808f058c2eb40358a1200d2020c6e50ba2052414c86e50216031c0b08c410d5a19ec1148041019e282445e40418a121eda017c34f0f19000e2b2856700ae011c3c6806100060c840f78353069a290a001c02f00c2015c0018041089a0142017c061008e1e3401785650ace28441908048808f000c2b1856708e6000c02383af0f55011e001852f14de01bc52c804d147a00bc508805700d229c4273811f098627844a1804700bd013629f806f00060ebc032852f08721eac5378a59009a0fcc4c3404d8b5e150c12588f307e20132037c3610005019600180410006158c2b384731455018600185630ace11ca02bc0030ac6159c0208473124501062b18567118a0ebc30e4003805e015c0018b5d0ac601045088a2b130e09bc1268051831e2782020c02f00ae1efc02083410006158c2b3842b08fa01444ba897113062624139838305d60ea44bc87e30ca5014601784e70b5a14ec2b28d83002229cc4ff805080af00bc020834100062d742b185671216247c49388f91246015c1c1842b135e243c23e88fd1a320ea408c89130ca6079c2ef404196ba00bc2d6853b0ac6159c05d80410f1a158c2b3842d042d000e01785ad0a76159400182a700ca08440308927142a063c4f2406187e60182032c39d047101860178a071232063c4eb400396ba00bc2d6853b0a2a15942d885630ace014426889430396075c03084a30006025c51c83f3140e064448c4061938a0fcc4dc405f805e03ca02bc02f0f7e01b4485405180a2015c480818f1351015e0c888e080a300bc48589ad031a2732023c02f0aca16c42d6814d008d0126017890b06a62812023c9a302d901062168922805f06fc020802f0f1a15942b185670e7a1d1c0598742808315940d6816d008214e402489010aca06b42b184a30ace000c04b8d3f0d5a00bc0234049805e1e342b28567009225241a88940809300bc2b2856309e201244df805109aa06344ee4051805e1e342b28567043d0126017878d0ac6159c1a5835106aa01242168a58809300bc2b185670c31010602881ad008207dc4998049081628aa028c02f146d010601785650ace0c84020802f0aca158c2b384a518821ab4023c14b0f4101064db81b513e500be2d785650a7e15142d885630ace16b402b80a500be014417a82ed008200bc12f8725008e02d202fc075133204ea02bc05701da01d42b1899904e62c5c0a085311462017c49d8a330ca2063400081f9037e320a02fc56304e6018402f8a2a80c311f41a0836306d20d9c1c78a2700c2287a02fc5af0b6216b406080c312ea361401740578ac6159c17a813707fa192a028c05b00b214fc2a282f505da2c74096825f008101362b2856303e6121425640498aca158c0b68090808316bc2b285b10ac6159c2d680a5010e00ba01fc5a31256089435386d1031617d426340338b322eaa018c4030fc100b60898bd4800700c40018c410d5a1abc0ca4003800600b400e8050800700c401280030f3e103c0194003800600943bf840b00f900ce001807d0f0900c6012847f000a031c0b08c410d5a19ec50487a0804b00942c2802d80060312012c57d0f49005e272801709de259417584450a5e03bc3c6401792ca008c17384450ac6167427583670642) (ReplayFast.packedGroup 6 0x2e44988063005205b404e83210c8a02bc0c28246804f02e40408087005d006604380b9004e00bc0408931013a00a429c85110a5e02fc01e882b0a960eb400c83210c8a01c440b4027812a018c02988930052021c05c8511004e042453b856b0cba027204ac063012a034204ec09d01c5025608880be80c7044c05f403d807a00a405c80bf005e152c08980810a6a24c404e8a6301821914015896f02e2205a01ec0b9007a021c29c802f010100f605f811311ba29ac265402f805e030c031803d181900be062802f012a2afa062cc0300f62b1a061c0d9018a2b1a057c02b0a4d027604e8ac1015e2ff204ec09d01862afa099c26104b608a409e404f809e04cc56d80d915c104ce04a80c518650476236879e806704740198718823b04740b280c311b504c60988c2d0265014e05c8a74800b001411b404b800a014a022c04b00890546002849a81a7034c022414f800a06820a6c0050cbd052e002819e829300142574147863601120a2c43d0089050e0bd8044828300141d1413f800a212209ec0050fc904ee4108044827317ec02241378a660112099c0050aa504c600287d6825b00140b9412b800a0fda094c00505b1049e00289a0824b00146864073800a01ca08fc005054504662128044822f165c02241158b2a0112089c581008904462bf8044821f108c022410d800a1dfa085c0050ef9041e00286de8203001416940f3800a04ea077c005027d03b60028786819f00143ab40c78b32011205fc389008902f62108044817700143b44093800a03ca042c0050d19010e015804100860382040cac5010e00e203ac0050f1501960028268806703640b2403180c62f645a8807b16a9008e5d58313153e008c03d8bd9175d008e5d68bab019e2a7a006c3391061001602284ef008a008c2cc8045001a00c405280230852001401c8a86806301140068023026e10a200eca87018a2d4a006c045004616640068031003a1822006c033008a008c01883d7053a13ac288821d018e0214006403380660114018802309ca13ac0b680cd07ae0f442ca8081102e14dc0324033808a1394018802312da160421180cd07b60f4400e811109d6180c05380330aae227c26c4033808a05b42c080cd00a201d40498d8300660352018c045017600c427280230b32007421180bd10620dcc19e833b00b6004c46980ec817b011408880230846007440f40bb808a0074088802318c2108c27281eb067616643058830806702f44ea809708de1c6a00ec0450046166406688330a6a0114011842308d21664272801d10620dcc19d80eb00660c2a03cc079017500ce022842310620dcc07a80e9006500760228469053e008c00e80ef0c81007602285a700460f442cc84e50a6e02fc0ec801d102d03f619d883081f31384022406f80722b02036c0450e9a03dc6a38a7503f200542bf806d00dd03de55e8ba903222f7a060c0c1008903ce07a813e80f31164067807881731394022408789de0112027cc31186e030c56f402b808a008c2348465027d00a62758044801303cc14c85ab0056011423281110012108427284eb044e191444f854b0ab230f4043811500521ec43d98a3505ae197a015c0450532119421083e1009e21bc05c85211b0a098c015854b09ca045429c87b303aa33ac51a40f3808a13ac022842108ca271c2a8822681c72b1c60180cf181900ce1e980f50066038a05eca9f16ce02f459840ed806603a605d807b08b1037601980cb88b2031403ccc0f171e10ec604406780ce2afc0628bfc80cf037403d8ac0808722cc1d3403d812a2b02019c0e918250086021803b00cd001609b80ed019603cc010813701da001403c8023007a05b44bd80790642050c01940f3826e03b403c802301df166406640cb819601e2076c111008903ae02080e281d3306421d8b9081cf228413c40e3805a038a070c041005a0f7a06fc393044503761a1878c81b30d243c640cf868e1e32062c34b0f19030e1a6878c815f0d4c3c6403980721e3204fc4150f1902761a2878c812b0d543c6408f88121e32044c32f0f1901b621983c680cf0fbc3ce405587da1e72021c0dd0f3900ee231879c805b11843ce40258b3e1e72010c08900890036006809c803f01b400f401d803a179200fc38501c10076102808e802f005c02284ef003a289427583210a3a032400f8617085202e200fc1170089005e02284eb0f421c5400b804509de1e340b180ae802f011400e801f125a25b400b401f803e144400e82a1012a1e7451284ef0f1a03243bf802107720f2c3cf402189d61e1200fc0c90a3a007427584ef003e0b34010896d004a00b40be816d09fe1a543c2888f0cf21a0c29e85d50ed21c440cd899303722e740dd820b049200ec14486170986033a016c01f12da13ac3c2801f004225b42758695133a1454012817d111e19e429e876913261c42012c51d0f0d0086118801c803f007406480d9002d0076016801f0f1a039c010801d0a3a032406284f104d6010c0128419084e231431e402d80aa007c3c680e70a3a0324275843d0f3e1d8c3e38177005901560738021003a14743be87a30eb6064c38a401f803a147406484ed09de027c0628055003e030c249855e8043039c0108016803b009407380170f8a039c00b804509de349c3c6851d0c2e012400e80df00ce2432073c0c912da))) (q (q (ReplayFast.packedGroup 5 0x44003800f0a6e015a008c001022e055c3c1801b00a1003e322869900650036070809301a9002e0328000800b2a841f38aa68003005c0028019023200a4000814700160c84007400b800a006408c80b9019a0cf419d82530016022c006400f8032001408c848d1061002e00080050032046405c80cd02260cf400580a0801b0004089800d006e016c0a7800e800b02e4002400f8122096a006c0ad0001002e114800100ba053c0a14005810e00143108005024a0062002c001003210a408980cd02960014008801504560cec26c883107a2029a002c183001a00040c1800b015a006421480cd000a12a408980a9135e02d402d80d5067a20c461080dc8017006421480810016003c19d8831001a26bc05a80d50196016c2e3400d8002044c09940058052021c00c84290f8e0014044811d01d620fc037400580722b22000c1c50001000e01d813a800302e400e80050f3e000c06780ed000201ac2e080350175000e0018019021e007c009800d0f5d004e00c810f0ff500360068012803f0014001801f0f3e006408786af082219c432d894d0132275200fc0050f3e11c4009c0130003012c03a81450001004e00e8013002e1f3c0358243006a1de2009c0170ecd00360bb82ab00260002001c01d0052033400c800302da0a9c288813b0b36003400f8831134a14ea00fc03b003200a42cd867f01be03ec03c400d803200a42cd853901f9000e002801d0052003406688170006193409d812b0281000e002801d0052003440b85390102006408a853700020334418801f025a04ec19d803b003220fc00180690046063422c828b01b5007e41f80e50042020c37880d701d100360c3818500ba117400a86450019007600280ee8027179453a8a6b01ed001605c8013003202f400280a5019220a4094814c8027006405e8005014a04640648013150e00c40648019017a001400980a502320074246808080271bbc03f82ab020e026c0864005800a004c03e8019017a046425b83208027032400280190232009c040883106e604bc0108013003e0cf407c81490072006405e811901922afc56484770099007e00c811910620204066847d00ba0e74039802f15262ad400f8aca805f0064040811908fa01ec5bf8be1180e007e08d801e8027006408c80c9002604fc55e807b17ed004e00c80cd017a046419b833d002603e415384d500da24a440b4027800a14d403e40058032123401380b90192040400c8119194a00bc5608005157900be00c81190071009e00c81190102019c0648101019a02f408a800301620cec02e805b01f213540398001015604c401c8abe8033021c00c80270a72) (ReplayFast.packedGroup 4 0xc01487ad002e1f2c28b83fa800b0004001802907fe1eb2001c0170f4e000404380b9021600e400180070e2e1ebc0028b10800f000c043800b007202e40858c2d013e001c38f84930ae6145c004850d0955002608586790d02310c2e585c314760f3c15282a90db202dc387400792be00163098046800702e43d18001010e000c3cd8c2d0a09000e28b85730216000c154803e8007000422880490ede09fc22a802500050006002800100ee003c09a899680030014003829b0016006401585a10172000404280610931001e0798121000a002c07982c500b208a400a80b90246040c1324005802e021c00c802b000a0e9c0068359000e0f7a002c0190056002c00681130aa215640598011000a002408f8060800b1544008808d0aa2002c089800d0ab202cc008812f026e004c00c802b00c204140148005012e023c23b8b8910a203c2002c02902da00e40028aa4802700b4020801912de0e9c070802501aa03ac68d80ff0606004c021400d801a04e43cf40118f3e003623e80b9024e0cf400c800d002211f40a8400181a6000200cc0c700010056089800a800f00a40034013896e015a008c139023a013a007c13901dd001e1ea802b1172089c08280f500aa001c07381510a6a017a003c3d50056089c08288b3060e22e413186450172)) (q (ReplayFast.packedGroup 1 0x21c000810b0012083c003879f000a000c014871d00720cc4046897b014a2a2a004c0070f3e0324002800300521f2c28b8039008a14c457140078002) (ReplayFast.packedGroup 0 0x2000c05140018032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25302 : (runProg 6 (evenMask 217) (s25302,get4 s25302 0) p25302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h102 h107 h111 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4788 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u20 := (R (R (R (R (R Z5077 u26 26) u38 38) u84 84) u90 90) u102 102)
  have u43 := (R (R (R (R (R Z5364 u26 26) u38 38) u90 90) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5369 u26 26) u38 38) u90 90) u102 102) u117 117)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s25302 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5463 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1169 71),(R Z6496 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2247 43),(R Z7743 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3443⟩,⟨⟨(R u1 Z404 1),(R (R Z5661 u38 38) u102 102),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1475,(R Z6734 u68 68),Z1475,Z1475⟩,Z2459,Z3782⟩,⟨⟨Z687,(R Z5974 u68 68),Z687,Z687⟩,⟨(R u65 Z1689 65),Z6900,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u53 Z2741 53) u61 61),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6212,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1984 7),(R Z7253 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3048 121),(R (R Z5344 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5520,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 Z1228 120),(R Z6540 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2280,(R Z7791 u111 111),Z2280,Z2280⟩,Z3531⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5711 u38 38) u102 102),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R Z6799 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2542 121),Z3833⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z6012 u68 68),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1759 u102 102),Z7018,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u120 Z2858 120),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨Z1054,Z6272,Z1054,Z1054⟩,⟨Z2030,Z7508,Z2030,Z2030⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z5564,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R Z1363 u28 28),Z6600,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2319 u61 61),Z3620⟩,⟨⟨(R u12 Z555 12),Z5767,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1588,(R (R Z6841 u28 28) u68 68),Z1588,Z1588⟩,Z2629,Z3875⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z6070,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1818,Z7096,Z1818,Z1818⟩,(R u121 Z2951 121),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨Z1106,Z6384,Z1106,Z1106⟩,⟨(R u121 Z2119 121),(R Z7588 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5398 u26 26) u90 90)⟩⟩,⟨⟨⟨Z334,(R (R Z5601 u38 38) u102 102),Z334,Z334⟩,⟨Z1391,Z6660,Z1391,Z1391⟩,(R u126 Z2380 126),Z3716⟩,⟨⟨Z644,Z5852,Z644,Z644⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z6878 u68 68) u111 111),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u116 Z2694 116),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨Z864,Z6148,Z864,Z864⟩,⟨(R u116 Z1850 116),Z7202,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5320 u26 26) u90 90)⟩,⟨⟨Z1129,Z6434,Z1129,Z1129⟩,⟨Z2186,(R Z7689 u28 28),Z2186,Z2186⟩,Z3333,Z5430⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5489,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1175 71),Z6508,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7748 u28 28),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3449⟩,⟨⟨(R u65 Z421 65),Z5671,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,(R Z6739 u68 68),Z1487,Z1487⟩,(R u80 Z2493 80),Z3787⟩,⟨⟨(R u80 Z692 80),(R Z5984 u68 68),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1698 65),Z6906,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u53 Z2777 53) 62),Z5042⟩,⟨⟨(R Z969 u67 67),(R Z6222 u111 111),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1992 7),(R Z7287 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3069 u107 107),(R (R Z5350 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5525,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1274 121),(R Z6552 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7800 u111 111),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3572⟩,⟨⟨(R Z491 u90 90),(R (R Z5725 u38 38) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1557,(R (R Z6808 u28 28) u68 68),Z1557,Z1557⟩,Z2560,Z3854⟩,⟨⟨(R u71 Z745 71),(R (R Z6020 u68 68) u111 111),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1763 u102 102),Z7049,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2877 u117 117),Z5225⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6350,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2055 u56 56),(R Z7522 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3198 126),(R (R Z5374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z5579,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1372,Z6612,Z1372,Z1372⟩,(R Z2342 u111 111),Z3645⟩,⟨⟨Z599,Z5777,Z599,Z599⟩,⟨Z1594,(R (R (R Z6845 u28 28) u68 68) u111 111),Z1594,Z1594⟩,(R Z2637 u52 52),Z3879⟩,⟨⟨(R u1 Z817 1),Z6082,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z7114,Z1823,Z1823⟩,(R u121 Z2955 121),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨Z1113,Z6400,Z1113,Z1113⟩,⟨Z2136,(R Z7592 u28 28),Z2136,Z2136⟩,(R (R Z3258 u111 111) u128 128),(R (R Z5406 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5610,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6676,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u126 Z2393 126),Z3739⟩,⟨⟨(R Z650 u69 69),Z5902,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1637,Z6887,Z1637,Z1637⟩,(R u116 Z2700 116),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨Z909,Z6172,Z909,Z909⟩,⟨(R u116 Z1861 116),Z7211,(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z3018,(R (R Z5327 u26 26) u90 90)⟩,⟨⟨(R u7 Z1139 7),Z6448,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2196 43),(R Z7696 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3373,Z5435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5502,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1194 20),Z6518,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u12 Z2255 12),(R Z7753 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3505⟩,⟨⟨(R u65 Z428 65),Z5691,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1497,(R Z6753 u68 68),Z1497,Z1497⟩,Z2507,Z3805⟩,⟨⟨Z703,(R (R Z5992 u28 28) u68 68),Z703,Z703⟩,⟨(R u65 Z1704 65),(R Z6972 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R u20 Z982 20),Z6244,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1997 7),(R Z7357 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z5356 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5537 u38 38) u102 102),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u121 Z1280 121),(R Z6566 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2294 u76 76),(R Z7824 u111 111),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3609⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R (R Z5731 u38 38) u102 102),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1577,(R Z6818 u68 68),Z1577,Z1577⟩,(R Z2586 u52 52),Z3861⟩,⟨⟨(R u80 Z794 80),Z6036,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u43 Z1779 43),(R Z7085 u28 28),(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R u120 (R u116 Z2911 116) 120),Z5241⟩,⟨⟨Z1079,(R Z6362 u28 28),Z1079,Z1079⟩,⟨(R u120 Z2075 120),(R Z7527 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u126 Z3206 126),(R (R Z5380 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5588,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1381,Z6628,Z1381,Z1381⟩,Z2348,Z3670⟩,⟨⟨(R Z623 u5 5),Z5821,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1600,(R Z6858 u68 68),Z1600,Z1600⟩,(R u116 Z2646 116),Z3883⟩,⟨⟨(R u65 Z845 65),Z6104,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,(R Z7129 u28 28),Z1831,Z1831⟩,(R u121 Z2959 121),Z5305⟩,⟨⟨Z1119,(R Z6410 u28 28),Z1119,Z1119⟩,⟨Z2164,Z7601,Z2164,Z2164⟩,Z3317,(R (R Z5417 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5636,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6698,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u43 Z2407 43),Z3759⟩,⟨⟨Z661,Z5930,Z661,Z661⟩,⟨(R u80 Z1644 80),(R Z6891 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u116 (R Z2716 u84 84) 116),Z4953⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6190,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1893 u5 5) u38 38),Z7220,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R u57 Z3022 57),(R (R Z5332 u26 26) u90 90)⟩,⟨⟨(R u7 Z1146 7),Z6460,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2206 43),Z7714,(R u43 Z2206 43),(R u43 Z2206 43)⟩,Z3380,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5513,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 Z1217 120),Z6532,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2259,(R (R Z7760 u28 28) u111 111),Z2259,Z2259⟩,Z3515⟩,⟨⟨Z440,Z5701,Z440,Z440⟩,⟨(R u126 Z1535 126),(R (R Z6769 u28 28) u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2521 57),Z3823⟩,⟨⟨(R u7 Z720 7),(R Z6002 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1735 u38 38),(R Z6994 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u53 Z2839 53),(R (R Z5200 u26 26) u90 90)⟩,⟨⟨Z1023,(R Z6256 u28 28),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z7494,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u116 Z3117 116),(R (R Z5362 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5550,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1353,Z6580,Z1353,Z1353⟩,Z2308,Z3614⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z5738 u38 38) u102 102),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1583,(R Z6834 u68 68),Z1583,Z1583⟩,(R u116 Z2599 116),Z3866⟩,⟨⟨(R u80 Z804 80),Z6060,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1814 u67 67),Z7089,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u120 (R u116 Z2923 116) 120),Z5256⟩,⟨⟨(R Z1098 u30 30),Z6374,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),(R Z7568 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u126 Z3210 126) u128 128),(R (R Z5392 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5596,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1387,Z6638,Z1387,Z1387⟩,(R u62 Z2360 62),Z3696⟩,⟨⟨Z631,Z5837,Z631,Z631⟩,⟨Z1604,(R Z6865 u68 68),Z1604,Z1604⟩,Z2656,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z6130 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1845,(R (R Z7134 u28 28) u111 111),Z1845,Z1845⟩,(R u121 Z2963 121),(R (R Z5315 u26 26) u90 90)⟩,⟨⟨Z1125,Z6424,Z1125,Z1125⟩,⟨Z2175,(R Z7633 u28 28),Z2175,Z2175⟩,Z3321,Z5423⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z5653 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1459,(R Z6717 u68 68),Z1459,Z1459⟩,(R u43 Z2418 43),Z3775⟩,⟨⟨(R u80 Z681 80),(R Z5962 u68 68),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1659,Z6895,Z1659,Z1659⟩,(R u53 Z2732 53),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R Z943 u3 3),Z6198,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z7238 u28 28),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R u57 Z3033 57),(R (R Z5339 u26 26) u90 90)⟩,⟨⟨(R u71 Z1161 71),Z6476,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R Z7737 u28 28),Z2242,Z2242⟩,Z3386,Z5453⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5468,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1171 71),Z6500,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2248 43),(R Z7744 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3445⟩,⟨⟨(R u1 Z405 1),(R (R Z5662 u38 38) u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1476,(R Z6735 u68 68),Z1476,Z1476⟩,(R Z2475 u64 64),Z3783⟩,⟨⟨(R u80 Z689 80),(R Z5976 u68 68),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1692 65),Z6903,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u53 Z2744 53) u61 61),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6214,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z7254 u28 28) u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3055 121),(R (R Z5345 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5521 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1229 u84 84),(R Z6544 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2282,Z7793,Z2282,Z2282⟩,Z3534⟩,⟨⟨(R Z488 u76 76),(R (R Z5712 u38 38) u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1547 u90 90),(R Z6801 u68 68),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u121 Z2547 121),Z3835⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z6014 u68 68),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1760 u102 102),Z7040,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u120 Z2859 120),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R Z1070 u69 69),Z6276,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2052 u38 38),(R Z7512 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u62 Z3191 62),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨Z285,Z5565,Z285,Z285⟩,⟨(R Z1364 u28 28),Z6602,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2320 u61 61),Z3632⟩,⟨⟨(R u12 Z561 12),Z5769,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1589,(R (R Z6842 u28 28) u68 68),Z1589,Z1589⟩,Z2632,Z3876⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z6072,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1819,(R Z7097 u28 28),Z1819,Z1819⟩,(R u121 Z2952 121),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨Z1107,Z6386,Z1107,Z1107⟩,⟨(R u121 Z2126 121),(R Z7589 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5401 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5602 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,(R Z6664 u111 111),Z1392,Z1392⟩,(R u126 Z2384 126),Z3733⟩,⟨⟨(R Z646 u69 69),Z5868,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z6880 u68 68),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R u116 Z2695 116),(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u20 Z877 20),Z6152,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u116 Z1852 116),Z7203,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5321 u26 26) u90 90)⟩,⟨⟨(R u7 Z1132 7),Z6436,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,(R Z7690 u28 28),Z2187,Z2187⟩,Z3337,Z5431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5494,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,Z6512,Z1182,Z1182⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7749 u28 28),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z3452⟩,⟨⟨(R u65 Z422 65),Z5681,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1490,(R Z6744 u68 68),Z1490,Z1490⟩,(R u80 Z2495 80),Z3789⟩,⟨⟨(R u80 Z693 80),(R Z5986 u68 68),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1700 65),Z6952,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 (R u53 Z2781 53) 62),Z5046⟩,⟨⟨(R u20 Z971 20),(R Z6224 u111 111),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1993 7),(R Z7322 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3071,(R (R Z5351 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5531,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1276 121),(R Z6554 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7808,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3575⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5726 u38 38) u102 102),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1560,(R Z6811 u68 68),Z1560,Z1560⟩,(R Z2581 u52 52),Z3858⟩,⟨⟨(R u71 Z748 71),(R Z6028 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1764 u102 102),Z7082,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u120 (R u116 Z2905 116) 120),Z5227⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z6352,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u120 Z2062 120),(R Z7523 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u126 Z3199 126),(R (R Z5375 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z5580,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1373,Z6614,Z1373,Z1373⟩,(R Z2344 u111 111),Z3651⟩,⟨⟨Z609,Z5788,Z609,Z609⟩,⟨Z1595,(R (R Z6847 u28 28) u68 68),Z1595,Z1595⟩,(R u116 Z2642 116),Z3880⟩,⟨⟨(R u1 Z823 1),Z6084,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z7118 u28 28),Z1825,Z1825⟩,(R u121 Z2956 121),Z5276⟩,⟨⟨Z1114,Z6404,Z1114,Z1114⟩,⟨Z2157,(R Z7593 u28 28),Z2157,Z2157⟩,(R Z3259 u128 128),(R (R Z5407 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5615,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6680 u111 111),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2396 u102 102),Z3754⟩,⟨⟨(R Z651 u69 69),Z5906,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u80 Z1638 80),Z6888,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6180,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1866 u68 68),Z7216,(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u57 Z3019 57),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨(R u7 Z1141 7),Z6452,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2198 43),Z7701,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3375,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1199 20),Z6520,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2256,(R Z7754 u28 28),Z2256,Z2256⟩,Z3509⟩,⟨⟨(R u65 Z430 65),Z5692,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1498,(R (R Z6754 u28 28) u68 68),Z1498,Z1498⟩,(R u57 Z2509 57),Z3806⟩,⟨⟨Z705,(R Z5994 u68 68),Z705,Z705⟩,⟨Z1712,Z6978,Z1712,Z1712⟩,(R u126 Z2816 126),(R (R Z5196 u26 26) u90 90)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z6248,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u71 Z2007 71),(R Z7358 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z5357 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z5540 u38 38) u102 102),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R Z1282 u90 90),(R Z6568 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,(R Z7827 u111 111),Z2295,Z2295⟩,Z3610⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5732 u38 38) u102 102),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1578,(R (R Z6819 u28 28) u68 68),Z1578,Z1578⟩,(R u116 Z2589 116),Z3862⟩,⟨⟨(R u80 Z798 80),Z6040,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1788 u3 3),Z7086,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u120 Z2914 120),Z5242⟩,⟨⟨Z1080,(R Z6364 u28 28),Z1080,Z1080⟩,⟨(R u120 Z2076 120),(R Z7530 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 Z3207 126),(R (R Z5381 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5590,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1384,Z6632,Z1384,Z1384⟩,(R u62 Z2351 62),Z3689⟩,⟨⟨(R Z625 u5 5),Z5822,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1601,(R Z6859 u68 68),Z1601,Z1601⟩,(R u116 Z2647 116),Z3884⟩,⟨⟨(R u65 Z847 65),Z6120,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R Z7130 u28 28),Z1833,Z1833⟩,(R u121 Z2960 121),Z5306⟩,⟨⟨Z1121,(R Z6412 u28 28),Z1121,Z1121⟩,⟨Z2166,Z7608,Z2166,Z2166⟩,Z3318,Z5419⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5642,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6700,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u43 Z2408 43),Z3760⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z5950,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1646 80),Z6892,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u53 Z2722 53),(R (R Z4968 u38 38) u102 102)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6192,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1919 u69 69) u102 102),Z7222,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R u57 Z3029 57),(R (R Z5334 u26 26) u90 90)⟩,⟨⟨(R u7 Z1148 7),Z6462,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2207 43),Z7723,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3382,Z5442⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5515,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1222,(R Z6534 u28 28),Z1222,Z1222⟩,⟨(R u12 Z2261 12),(R (R Z7763 u28 28) u111 111),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3519⟩,⟨⟨(R u12 Z453 12),Z5707,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u126 Z1536 126),(R Z6794 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2522 57),Z3824⟩,⟨⟨(R u7 Z722 7),(R Z6004 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z6996 u28 28),Z1746,Z1746⟩,(R Z2850 u56 56),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R u53 Z1032 53),Z6260,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u71 Z2019 71),Z7497,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3120 u128 128),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨Z247,Z5559,Z247,Z247⟩,⟨Z1358,Z6584,Z1358,Z1358⟩,Z2310,Z3615⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5741 u38 38) u102 102),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1584,(R Z6835 u68 68),Z1584,Z1584⟩,(R u116 Z2602 116),Z3868⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z6062 u28 28),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7090,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R (R u120 Z2928 120) u128 128),Z5257⟩,⟨⟨(R Z1101 u30 30),Z6376,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7578 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3211,(R (R Z5395 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5597,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1388,(R Z6644 u111 111),Z1388,Z1388⟩,(R u62 Z2364 62),Z3708⟩,⟨⟨Z632,Z5842,Z632,Z632⟩,⟨Z1605,(R (R Z6866 u68 68) u111 111),Z1605,Z1605⟩,Z2658,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z6132 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,(R Z7136 u28 28),Z1846,Z1846⟩,(R u121 Z2964 121),(R (R (R (R Z5316 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1126,Z6428,Z1126,Z1126⟩,⟨Z2177,Z7639,Z2177,Z2177⟩,Z3322,Z5425⟩⟩,⟨⟨⟨Z387,(R (R Z5655 u38 38) u102 102),Z387,Z387⟩,⟨Z1461,(R Z6719 u68 68),Z1461,Z1461⟩,Z2425,Z3776⟩,⟨⟨(R u80 Z682 80),(R Z5964 u68 68),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u1 Z1663 1),Z6896,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2735 53),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨Z956,Z6200,Z956,Z956⟩,⟨(R (R Z1923 u69 69) u117 117),Z7244,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u57 (R u43 Z3034 43) 57),(R (R Z5340 u26 26) u90 90)⟩,⟨⟨(R u71 Z1163 71),Z6480,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2243 43),(R Z7740 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3388,(R (R Z5454 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5472,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1172 71),Z6502,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7745 u28 28) u111 111),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3446⟩,⟨⟨(R u65 Z415 65),Z5665,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1484,(R Z6737 u68 68),Z1484,Z1484⟩,(R (R Z2477 u16 16) u64 64),Z3784⟩,⟨⟨(R u80 Z690 80),(R Z5978 u68 68),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u65 Z1694 65),Z6904,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u53 Z2745 53) u61 61),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6216,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),(R Z7256 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3057 121),(R (R Z5346 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5522,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R Z6548 u28 28),Z1235,Z1235⟩,⟨Z2285,Z7798,Z2285,Z2285⟩,Z3547⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5715 u38 38) u102 102),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1553,(R Z6802 u68 68),Z1553,Z1553⟩,(R u121 Z2548 121),Z3837⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z6016 u68 68),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1761 u102 102),(R Z7043 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u120 Z2860 120),Z5221⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z6284 u111 111),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z2053 u38 38) u56 56),Z7515,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨Z287,Z5567,Z287,Z287⟩,⟨(R Z1365 u28 28),Z6606,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2326,Z3633⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),Z5772,(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨Z1591,(R (R Z6843 u28 28) u68 68),Z1591,Z1591⟩,(R Z2634 u52 52),Z3877⟩,⟨⟨Z811,Z6076,Z811,Z811⟩,⟨Z1820,Z7103,Z1820,Z1820⟩,(R u121 Z2953 121),(R (R Z5263 u38 38) u102 102)⟩,⟨⟨Z1108,(R Z6390 u111 111),Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R Z7590 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5402 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5603 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,Z6672,Z1393,Z1393⟩,(R u126 Z2386 126),Z3735⟩,⟨⟨(R Z647 u69 69),Z5890,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6884,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R Z889 u26 26),(R Z6160 u111 111),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u116 Z1856 116),Z7204,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5322 u26 26) u90 90)⟩,⟨⟨(R u7 Z1135 7),(R Z6438 u111 111),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,(R Z7692 u28 28),Z2188,Z2188⟩,Z3341,(R (R Z5432 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1183 20),Z6514,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2253,(R Z7750 u28 28),Z2253,Z2253⟩,Z3491⟩,⟨⟨(R u65 Z424 65),Z5685,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1495,(R Z6750 u68 68),Z1495,Z1495⟩,(R u80 Z2498 80),Z3801⟩,⟨⟨Z695,(R Z5988 u68 68),Z695,Z695⟩,⟨(R u65 Z1701 65),Z6955,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2790 62),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨(R u20 Z973 20),Z6232,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1995 7),(R Z7354 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3092 u52 52) u64 64),(R (R (R (R Z5352 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5532 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1277 121),(R Z6556 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7809 u111 111),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3591⟩,⟨⟨Z493,(R (R Z5727 u38 38) u102 102),Z493,Z493⟩,⟨Z1566,(R Z6813 u68 68),Z1566,Z1566⟩,(R Z2582 u52 52),Z3859⟩,⟨⟨(R u80 Z787 80),Z6030,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1765,Z7083,Z1765,Z1765⟩,(R u120 Z2908 120),Z5228⟩,⟨⟨Z1076,Z6358,Z1076,Z1076⟩,⟨(R u120 Z2064 120),(R Z7524 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u126 Z3204 126),(R (R Z5376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z5586,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1375,(R Z6620 u111 111),Z1375,Z1375⟩,(R Z2345 u111 111),Z3656⟩,⟨⟨(R Z620 u5 5),Z5817,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1597,(R Z6852 u68 68),Z1597,Z1597⟩,(R u116 Z2643 116),Z3881⟩,⟨⟨(R u65 Z840 65),(R Z6092 u111 111),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z7124,Z1827,Z1827⟩,(R u121 Z2957 121),Z5287⟩,⟨⟨Z1116,Z6406,Z1116,Z1116⟩,⟨Z2159,(R (R Z7594 u28 28) u111 111),Z2159,Z2159⟩,(R (R Z3260 u111 111) u128 128),(R (R Z5410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5616,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6688,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u43 Z2402 43),Z3756⟩,⟨⟨Z652,Z5910,Z652,Z652⟩,⟨(R u80 Z1640 80),Z6889,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6184,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R Z7217 u28 28),Z1871,Z1871⟩,(R u57 Z3020 57),(R (R (R (R Z5329 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u7 Z1143 7),(R Z6454 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2200 43),Z7705,(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3376,Z5437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5509,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1206 u56 56),(R Z6522 u111 111),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u12 Z2257 12),(R Z7755 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3510⟩,⟨⟨(R u65 Z431 65),Z5696,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1499,(R Z6755 u68 68),Z1499,Z1499⟩,(R u57 (R u53 Z2512 53) 57),Z3808⟩,⟨⟨(R u7 Z716 7),(R Z5996 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R Z6982 u28 28),Z1726,Z1726⟩,Z2825,(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z6252,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u71 Z2010 71),Z7489,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u116 Z3105 116),(R (R Z5358 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5541 u38 38) u102 102),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1341,Z6572,Z1341,Z1341⟩,⟨Z2297,Z7829,Z2297,Z2297⟩,Z3611⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5733 u38 38) u102 102),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1579,(R (R Z6829 u28 28) u68 68),Z1579,Z1579⟩,(R u116 Z2590 116),Z3863⟩,⟨⟨(R u80 Z799 80),Z6052,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1797,Z7087,Z1797,Z1797⟩,(R u120 (R u116 Z2916 116) 120),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨Z1082,Z6368,Z1082,Z1082⟩,⟨(R Z2078 u102 102),Z7548,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u126 Z3208 126),(R (R Z5390 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5591,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1385,Z6634,Z1385,Z1385⟩,(R u62 Z2354 62),Z3690⟩,⟨⟨Z626,Z5827,Z626,Z626⟩,⟨Z1602,(R (R Z6860 u68 68) u111 111),Z1602,Z1602⟩,(R u116 Z2649 116),Z3885⟩,⟨⟨(R u65 Z849 65),Z6124,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R Z7132 u28 28),Z1836,Z1836⟩,(R u121 Z2961 121),Z5312⟩,⟨⟨Z1123,Z6416,Z1123,Z1123⟩,⟨Z2171,Z7614,Z2171,Z2171⟩,Z3319,(R (R Z5420 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u80 (R u71 Z368 71) 80),Z5646,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1447,(R Z6708 u111 111),Z1447,Z1447⟩,(R u43 Z2412 43),Z3762⟩,⟨⟨(R u80 Z679 80),(R Z5956 u68 68),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1649 80),Z6893,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u53 Z2723 53),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨Z917,(R Z6194 u28 28),Z917,Z917⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z7223,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,(R u57 (R u43 Z3030 43) 57),(R (R Z5335 u26 26) u90 90)⟩,⟨⟨(R u7 Z1149 7),Z6468,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2208 43),(R Z7727 u111 111),(R u43 Z2208 43),(R u43 Z2208 43)⟩,Z3384,(R (R Z5443 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5516,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u120 Z1223 120),(R Z6536 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u12 Z2262 12),(R Z7765 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3522⟩,⟨⟨Z473,(R (R Z5709 u38 38) u102 102),Z473,Z473⟩,⟨(R u126 Z1541 126),(R Z6795 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2535 121),Z3825⟩,⟨⟨(R u7 Z723 7),(R Z6008 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,(R Z6997 u28 28),Z1752,Z1752⟩,(R u120 Z2856 120),(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R Z1044 u5 5),Z6264,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u71 Z2022 71),(R Z7502 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z3151 121) 126),(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5560,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1359,Z6586,Z1359,Z1359⟩,(R Z2316 u61 61),Z3616⟩,⟨⟨(R u12 Z548 12),(R (R Z5742 u38 38) u102 102),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1585,(R (R Z6839 u28 28) u68 68),Z1585,Z1585⟩,Z2611,Z3873⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z6064 u28 28),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R Z1816 u67 67) u107 107),Z7091,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R (R u57 Z2948 57) u61 61),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨Z1103,Z6380,Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z7581,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3230,(R (R Z5396 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5598 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,Z6652,Z1389,Z1389⟩,(R u62 Z2367 62),Z3712⟩,⟨⟨Z635,Z5845,Z635,Z635⟩,⟨Z1606,(R Z6874 u68 68),Z1606,Z1606⟩,Z2665,(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),Z6136,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1847 116),Z7141,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z5317 u26 26) u90 90)⟩,⟨⟨Z1127,Z6430,Z1127,Z1127⟩,⟨Z2183,(R Z7648 u28 28),Z2183,Z2183⟩,Z3326,Z5426⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5656 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6720 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2454,Z3778⟩,⟨⟨Z683,(R Z5966 u68 68),Z683,Z683⟩,⟨(R u1 Z1666 1),Z6897,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u53 Z2738 53),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨Z958,Z6204,Z958,Z958⟩,⟨Z1977,(R Z7248 u28 28),Z1977,Z1977⟩,(R u121 Z3045 121),(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u71 Z1165 71),(R Z6484 u111 111),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2245 43),(R Z7741 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3390,(R (R Z5458 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5487,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1174 71),Z6506,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2250 43),(R Z7747 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3447⟩,⟨⟨(R u65 Z418 65),Z5670,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,(R (R Z6738 u28 28) u68 68),Z1485,Z1485⟩,(R (R Z2480 u16 16) u64 64),Z3786⟩,⟨⟨(R u80 Z691 80),(R Z5980 u68 68),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1695 65),Z6905,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2772,Z5030⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6218,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1990 7),Z7261,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121),(R (R Z5347 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1248 57),(R Z6550 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2289 u107 107),Z7799,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3550⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5716 u38 38) u102 102),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1554,(R (R Z6803 u68 68) u111 111),Z1554,Z1554⟩,(R Z2556 u117 117),Z3839⟩,⟨⟨(R u71 Z742 71),(R (R Z6018 u68 68) u111 111),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,Z7044,Z1762,Z1762⟩,Z2868,Z5223⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z6292,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R Z2054 u38 38) u56 56),Z7518,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u126 Z3197 126),(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5576,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1369,Z6610,Z1369,Z1369⟩,Z2330,Z3635⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z5773,(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1592,(R (R Z6844 u28 28) u68 68),Z1592,Z1592⟩,(R Z2635 u52 52),Z3878⟩,⟨⟨(R u1 Z814 1),Z6080,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z7107,Z1822,Z1822⟩,(R u121 Z2954 121),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨Z1112,(R Z6392 u111 111),Z1112,Z1112⟩,⟨(R Z2131 u107 107),(R Z7591 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3255,(R (R Z5403 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5607 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,Z6674,Z1427,Z1427⟩,(R u126 Z2390 126),Z3737⟩,⟨⟨(R Z649 u69 69),Z5898,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u80 Z1635 80),Z6885,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z897,Z6168,Z897,Z897⟩,⟨(R u116 Z1858 116),(R Z7205 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5326 u26 26) u90 90)⟩,⟨⟨(R u7 Z1137 7),(R Z6440 u111 111),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2194 43),(R Z7693 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3372,Z5433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1193 20),Z6516,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2254,(R (R Z7751 u28 28) u111 111),Z2254,Z2254⟩,Z3501⟩,⟨⟨(R u65 Z427 65),Z5686,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1496,(R Z6751 u68 68),Z1496,Z1496⟩,(R (R Z2501 u111 111) u128 128),Z3803⟩,⟨⟨Z696,(R (R Z5990 u28 28) u68 68),Z696,Z696⟩,⟨(R u65 Z1703 65),(R Z6961 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R u20 Z976 20),Z6240,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1996 7),(R Z7355 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5353 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5535 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1279 121),(R (R Z6560 u28 28) u111 111),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7823,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3608⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R (R Z5730 u38 38) u102 102),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1574,(R Z6814 u68 68),Z1574,Z1574⟩,(R Z2583 u52 52),Z3860⟩,⟨⟨(R u80 Z788 80),Z6032,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u43 Z1773 43),Z7084,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u120 (R u116 Z2910 116) 120),Z5230⟩,⟨⟨Z1077,Z6360,Z1077,Z1077⟩,⟨(R u120 Z2073 120),(R Z7526 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u126 Z3205 126),(R (R Z5377 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5587 u38 38) u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1376,Z6626,Z1376,Z1376⟩,Z2346,Z3663⟩,⟨⟨(R Z621 u5 5),Z5818,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1598,(R Z6856 u68 68),Z1598,Z1598⟩,(R u116 Z2645 116),Z3882⟩,⟨⟨(R u65 Z843 65),Z6100,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,(R Z7128 u28 28),Z1829,Z1829⟩,(R u121 Z2958 121),Z5301⟩,⟨⟨Z1118,Z6408,Z1118,Z1118⟩,⟨Z2162,(R Z7596 u28 28),Z2162,Z2162⟩,(R (R Z3261 u111 111) u128 128),(R (R Z5411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),Z5631,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6690 u111 111),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2404,Z3757⟩,⟨⟨Z657,Z5922,Z657,Z657⟩,⟨Z1643,Z6890,Z1643,Z1643⟩,(R u120 (R u116 Z2709 116) 120),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),Z6188,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u53 Z1888 53),Z7219,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 (R u43 Z3021 43) 57),(R (R Z5330 u26 26) u90 90)⟩,⟨⟨(R u7 Z1145 7),(R Z6456 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2202 43),Z7708,(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3378,Z5438⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5511,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u120 Z1212 120),(R Z6524 u111 111),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u12 Z2258 12),(R Z7759 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3512⟩,⟨⟨Z436,Z5700,Z436,Z436⟩,⟨(R u126 Z1530 126),(R Z6760 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 (R u53 Z2518 53) 57),Z3818⟩,⟨⟨(R u7 Z719 7),(R Z6000 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1734 u38 38),Z6988,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u53 Z2836 53),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z6254 u28 28),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R Z7491 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u116 Z3106 116),(R (R Z5361 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5544,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1352,Z6576,Z1352,Z1352⟩,⟨Z2299,(R Z7843 u111 111),Z2299,Z2299⟩,Z3613⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z5736 u38 38) u102 102),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1580,(R Z6832 u68 68),Z1580,Z1580⟩,(R u116 Z2598 116),Z3864⟩,⟨⟨(R u80 Z800 80),Z6056,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7088,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u120 (R u116 Z2917 116) 120),Z5248⟩,⟨⟨Z1088,Z6370,Z1088,Z1088⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7561 u111 111),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u126 Z3209 126),(R (R Z5391 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5593,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1386,Z6636,Z1386,Z1386⟩,(R u62 Z2358 62),Z3691⟩,⟨⟨Z628,Z5831,Z628,Z628⟩,⟨Z1603,(R Z6864 u68 68),Z1603,Z1603⟩,Z2651,Z3886⟩,⟨⟨(R u65 Z851 65),Z6128,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1842 u52 52),(R Z7133 u28 28),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u121 Z2962 121),(R (R Z5314 u26 26) u90 90)⟩,⟨⟨Z1124,Z6422,Z1124,Z1124⟩,⟨Z2173,Z7623,Z2173,Z2173⟩,Z3320,Z5421⟩⟩,⟨⟨⟨(R u80 (R u71 Z369 71) 80),Z5652,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1458,(R Z6713 u68 68),Z1458,Z1458⟩,(R u43 Z2413 43),Z3763⟩,⟨⟨(R u80 Z680 80),(R Z5960 u68 68),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1654 u128 128),Z6894,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u53 Z2731 53),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u20 Z926 20),(R Z6196 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),Z7227,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,(R u57 (R u43 Z3032 43) 57),(R (R Z5338 u26 26) u90 90)⟩,⟨⟨(R u71 Z1158 71),Z6472,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2212 43),(R Z7733 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3385,Z5444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5519,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u120 Z1224 120),(R Z6538 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2279,(R (R Z7767 u28 28) u111 111),Z2279,Z2279⟩,Z3524⟩,⟨⟨Z484,(R (R Z5710 u38 38) u102 102),Z484,Z484⟩,⟨(R u126 Z1542 126),(R (R Z6796 u28 28) u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2541 121),Z3830⟩,⟨⟨(R u7 Z725 7),(R Z6010 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z7000 u28 28),Z1758,Z1758⟩,(R u120 Z2857 120),(R (R Z5203 u26 26) u90 90)⟩,⟨⟨Z1051,Z6268,Z1051,Z1051⟩,⟨(R Z2024 u111 111),Z7505,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z5561,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1360,(R Z6592 u111 111),Z1360,Z1360⟩,(R Z2318 u61 61),Z3619⟩,⟨⟨(R u12 Z550 12),(R (R Z5752 u38 38) u102 102),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1586,(R (R Z6840 u28 28) u68 68),Z1586,Z1586⟩,Z2613,Z3874⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z6068,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7092 u111 111),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u121 Z2949 121),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨Z1105,Z6382,Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z7584,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3231,(R (R Z5397 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5600 u38 38) u102 102),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1390,Z6656,Z1390,Z1390⟩,(R u126 Z2377 126),Z3713⟩,⟨⟨Z641,Z5846,Z641,Z641⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6875 u68 68) u111 111),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2693 116) 120),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z859,Z6144,Z859,Z859⟩,⟨Z1849,(R Z7167 u111 111),Z1849,Z1849⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5319 u26 26) u90 90)⟩,⟨⟨Z1128,Z6432,Z1128,Z1128⟩,⟨Z2185,(R Z7688 u28 28),Z2185,Z2185⟩,Z3328,Z5429⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5658 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z6721 u28 28) u68 68),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2456,Z3780⟩,⟨⟨Z684,(R Z5968 u68 68),Z684,Z684⟩,⟨(R u1 Z1672 1),(R Z6898 u111 111),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u53 Z2740 53) u61 61),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨Z961,Z6208,Z961,Z961⟩,⟨(R u7 Z1981 7),(R Z7249 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3046 121),(R (R Z5342 u26 26) u90 90)⟩,⟨⟨(R u71 Z1167 71),Z6492,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7742 u28 28),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3437,(R (R Z5462 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25302 ok25302)
