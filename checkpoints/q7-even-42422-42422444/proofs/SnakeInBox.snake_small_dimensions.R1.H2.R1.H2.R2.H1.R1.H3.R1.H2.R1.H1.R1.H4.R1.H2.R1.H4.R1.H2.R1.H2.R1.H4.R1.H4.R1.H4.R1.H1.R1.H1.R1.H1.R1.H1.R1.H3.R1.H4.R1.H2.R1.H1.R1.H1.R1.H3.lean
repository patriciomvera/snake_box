import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s34495 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15033524276) (lf 999900283486847014) (lf 286739)) (node (lf 1053937981860438154) (lf 1008911881190506540) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5704933443) (lf 1117015867520909402) (lf 5704933443) (lf 5704933443)) (node (lf 991349) (lf 6272568599774962565128) (lf 991349) (lf 991349))) (node (node (lf 1695903) (lf 8043555121041219354652) (lf 1071984267011932264) (lf 1695903)) (node (lf 105015777091763) (lf 116554004594740) (lf 105015777091763) (lf 105015777091763)) (node (lf 52233044189259) (lf 1130534357749841932) (lf 52233044189259) (lf 52233044189259)) (node (lf 3547567) (lf 8191210127429340741640) (lf 3547567) (lf 3547567))) (node (node (lf 14563844233) (lf 8486484144393913319452) (lf 14563844233) (lf 14563844233)) (node (lf 869299194036617376) (lf 8634103147273783115830) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772475619) (lf 137999447359520) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 8560145011103226118156) (lf 3162439) (lf 3162439))) (node (node (lf 4362346525) (lf 136352327729216) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453641) (lf 1008926176184057920) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241481) (lf 134706147819630) (lf 15638241481) (lf 15638241481)) (node (lf 3473785) (lf 6494019610548032061466) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335443) (lf 128652189450298) (lf 7969876238833885413418) (lf 1335443)) (node (lf 97318390292621) (lf 8634031084182186917932) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 1103463281693196296) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 693629114774667272) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 7084369465202851627036) (lf 8191246189211708604484) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 126458870415412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 1103500665894404116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293467) (lf 972852292208951304) (lf 3293467) (lf 3293467))) (node (node (lf 1270064576834265106) (lf 116559775957036) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 15235375299) (lf 1035937872303685690) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 1130525563267301412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375445) (lf 828750302298767380) (lf 3375445) (lf 3375445))) (node (node (lf 3422871587) (lf 14630469718) (lf 3422871587) (lf 3422871587)) (node (lf 99135754527523827993837576) (lf 8634031099575349706824) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13355938164155175485482) (lf 134703462613062) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473791) (lf 828753601639006240) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11074117765) (lf 15033491542) (lf 8191327243009885143088) (lf 11074117765)) (node (lf 11745452199) (lf 864791188308672564) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 134702523547656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521933496) (lf 738665111048454152) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 46732801122309) (lf 1053928081825677340) (lf 999917870841004112) (lf 46732801122309)) (node (lf 105565801250972) (lf 7822284278442500816950) (lf 105565801250972) (lf 105565801250972)) (node (lf 14832803997) (lf 1103500666028621846) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 6125012663782550487052) (lf 3391789) (lf 3391789))) (node (node (lf 18143888187405) (lf 15301640244) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295834821) (lf 1026940568519524410) (lf 14295834821) (lf 14295834821)) (node (lf 61029808365607) (lf 1130534359494672422) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244383) (lf 972858889278717972) (lf 3244383) (lf 3244383))) (node (node (lf 10773348927598900822020) (lf 136354743648356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 9150620998433449492552) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 138004279394384) (lf 16040911055) (lf 16040911055)) (node (lf 12886007872) (lf 8191327234213792120864) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 1663115) (lf 109961632350236) (lf 909835988728627270) (lf 1663115)) (node (lf 3557187603) (lf 136347495383092) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882133) (lf 1130534357481406472) (lf 66526426882133) (lf 66526426882133)) (node (lf 7449862207) (lf 7305703361494888349704) (lf 7449862207) (lf 7449862207))) (node (node (lf 10671546515) (lf 8486403079600620503068) (lf 10671546515) (lf 10671546515)) (node (lf 35738356162593) (lf 8486457137089800208438) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095064) (lf 1103500666297057306) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473723) (lf 7010501415318493364236) (lf 3473723) (lf 3473723))) (node (node (lf 8117414157133615939732) (lf 14227767354) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1468229559387742274) (lf 8412616123096857378880) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 8781695141208057757862) (lf 138000521101360) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342701) (lf 972859988790345750) (lf 3342701) (lf 3342701))) (node (node (lf 819750800901554310) (lf 1008906383632285740) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120959836651660) (lf 8634112170965712289876) (lf 120959836651660) (lf 120959836651660)) (node (lf 2023669) (lf 7305541231908302716936) (lf 2023669) (lf 2023669)) (node (lf 16644137080) (lf 8191210142822503530532) (lf 16644137080) (lf 16644137080))))) (node (node (node (node (lf 1106053) (lf 900819990092513334) (lf 882796791798988838) (lf 1106053)) (node (lf 26941055131685) (lf 9150449846254446313516) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 9150639022727563657306) (lf 6107586627) (lf 6107586627)) (node (lf 2040053) (lf 7305586267904576503816) (lf 2040053) (lf 2040053))) (node (node (lf 270349) (lf 9150359765465805717532) (lf 8191237178713918963774) (lf 270349)) (node (lf 105015777091735) (lf 1035944469373550644) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905947) (lf 1130491477332590612) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178773) (lf 7453367386077380771848) (lf 3178773) (lf 3178773))) (node (node (lf 14564139169) (lf 1035951070067343388) (lf 14564139169) (lf 14564139169)) (node (lf 5033730115) (lf 105558888153146) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 1103509462792863776) (lf 15772442787) (lf 15772442787)) (node (lf 3293511) (lf 8191327223218675843084) (lf 3293511) (lf 3293511))) (node (node (lf 12953329823) (lf 15034024008) (lf 12953329823) (lf 12953329823)) (node (lf 48933703852101) (lf 1026943873228505152) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 138001460625470) (lf 1925227) (lf 1925227)) (node (lf 3219847) (lf 855785094605422618) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 1035933476740448320) (lf 8560262121186212380714) (lf 1089541)) (node (lf 97318390243469) (lf 1008926174841880620) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632900) (lf 1103466580228128776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 828750301493461000) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 1008906382558543900) (lf 8191327254005001420868) (lf 12013707411)) (node (lf 16711688377) (lf 1117021358502264884) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 1103472078725873686) (lf 6241869909) (lf 6241869909)) (node (lf 3195173) (lf 8191327221019652587528) (lf 3195173) (lf 3195173))) (node (node (lf 120407194820755) (lf 125355869110316) (lf 120407194820755) (lf 120407194820755)) (node (lf 55530236715075) (lf 981901273039798330) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108474425541) (lf 1130500274633703462) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490133) (lf 6493992585651732906004) (lf 3490133) (lf 3490133))) (node (node (lf 15235063971) (lf 15704342614) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125705) (lf 1053952271081717832) (lf 119310502125705) (lf 119310502125705)) (node (lf 1126030764498567338) (lf 1130525565549002822) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 774704907143184412) (lf 891813892027105312) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 13221798021) (lf 123159933182042) (lf 104465953325118) (lf 13221798021)) (node (lf 16040452263) (lf 981884780365135924) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 1130511267736879112) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056411) (lf 7010510420318724866056) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670547) (lf 864776896133988380) (lf 8560289168072744091736) (lf 117108525670547)) (node (lf 4362592311) (lf 8412580088802280210486) (lf 4362592311) (lf 4362592311)) (node (lf 192420910940246) (lf 1130534358420930582) (lf 192420910940246) (lf 192420910940246)) (node (lf 3391797) (lf 7010456379322219577356) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397517) (lf 12214288438) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111478853765) (lf 126458870415418) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214755541699262988326) (lf 1103490771766001706) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375461) (lf 6051225692985136201750) (lf 3375461) (lf 3375461))) (node (node (lf 125355869642914) (lf 819749693805723692) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698537163) (lf 1026937269984608340) (lf 14698537163) (lf 14698537163)) (node (lf 1949928) (lf 1103509466550960216) (lf 1949928) (lf 1949928)) (node (lf 14228185172) (lf 828755800930730020) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 95118293049477) (lf 15033663516) (lf 1044943977549987910) (lf 95118293049477)) (node (lf 100067571941522) (lf 981890277923356724) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709622493385) (lf 1130491476795719692) (lf 123709622493385) (lf 123709622493385)) (node (lf 210014103650366) (lf 882806691161735176) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10134659209) (lf 1008922875233206300) (lf 10134659209) (lf 10134659209)) (node (lf 106115691421881) (lf 123157516828726) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709823844512) (lf 1103472079396962336) (lf 123709823844512) (lf 123709823844512)) (node (lf 3309887) (lf 7010510422517748121612) (lf 3309887) (lf 3309887))) (node (node (lf 10805829787) (lf 15301640250) (lf 10805829787) (lf 10805829787)) (node (lf 927851487757353094) (lf 954868679890862144) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1908841) (lf 134702926594110) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 828750302701420570) (lf 3482023) (lf 3482023))) (node (node (lf 8486322024707295297670) (lf 864785690750566444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14765555852) (lf 1053962166686400598) (lf 14765555852) (lf 14765555852)) (node (lf 2007219) (lf 5682263782215928414216) (lf 2007219) (lf 2007219)) (node (lf 900814492534374444) (lf 972867685371740196) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 1597573) (lf 1035927979182309430) (lf 8781559997477323096102) (lf 1597573)) (node (lf 59926403964941) (lf 1008916279237083180) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916691) (lf 1053968771675144294) (lf 14295916691) (lf 14295916691)) (node (lf 991351) (lf 8191029983444245594120) (lf 991351) (lf 991351))) (node (node (lf 401417) (lf 900805692213329948) (lf 8560181067388035842110) (lf 401417)) (node (lf 135802102669463) (lf 125351037157428) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955625000986) (lf 1103475377126588436) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211543) (lf 8560172030501967134728) (lf 3211543) (lf 3211543))) (node (node (lf 972878685320429716) (lf 9150611967044938924060) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 13356277955) (lf 1035933474257109050) (lf 13356277955) (lf 13356277955)) (node (lf 57731139264549) (lf 1103475378200330276) (lf 57731139264549) (lf 57731139264549)) (node (lf 3162443) (lf 6125012668180596998164) (lf 3162443) (lf 3162443))) (node (node (lf 15100813469) (lf 136352864600136) (lf 15100813469) (lf 15100813469)) (node (lf 48933166948361) (lf 8634103152771341254720) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930564976683) (lf 1130534361105285182) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441021) (lf 999900282681540634) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483200005) (lf 981894678989979720) (lf 972878686393663536) (lf 2483200005)) (node (lf 792728653582860428) (lf 1026943871886327852) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726248130400518164) (lf 1103472077786349576) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13872496543863466164312) (lf 720650712538939400) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 972886377069412422) (lf 12013756563)) (node (lf 34638576050203) (lf 100061329965110) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 134702523662358) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 5903624713299868942348) (lf 3211559) (lf 3211559))) (node (node (lf 981870491076804746) (lf 12214255668) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11953868501719538221060) (lf 1053958868151468090) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099005867797004484) (lf 1103490771497566246) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424599) (lf 891813891221798932) (lf 3424599) (lf 3424599))) (node (node (lf 12013887651) (lf 128657491050586) (lf 12013887651) (lf 12013887651)) (node (lf 128106595131529) (lf 8634058121173113978952) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693613) (lf 134703731048522) (lf 7315693613) (lf 7315693613)) (node (lf 123155772432412) (lf 8191210140623480274976) (lf 123155772432412) (lf 123155772432412)))) (node (node (node (lf 1630343) (lf 136354475335800) (lf 1071961177267748926) (lf 1630343)) (node (lf 106114751783085) (lf 1116992771199516724) (lf 106114751783085) (lf 106114751783085)) (node (lf 47834326425623) (lf 134699301863432) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056413) (lf 747672310303211528) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670533) (lf 8486367050803601473564) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691372703) (lf 900819986804178998) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 765696606900404250) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 6272613637970259607564) (lf 3522869) (lf 3522869))) (node (node (lf 103914386186381) (lf 119858981978166) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369543813) (lf 1117018059967332410) (lf 15369543813) (lf 15369543813)) (node (lf 128108608413863) (lf 138000118448170) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539301) (lf 6272631657866327261206) (lf 3539301) (lf 3539301))) (node (node (lf 1368103) (lf 94563771777068) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 1008926177526235220) (lf 15772377291) (lf 15772377291)) (node (lf 1900720) (lf 1130534363923857512) (lf 1900720) (lf 1900720)) (node (lf 1835143) (lf 7010555471708161441828) (lf 1835143) (lf 1835143)))) (node (node (node (lf 774704907278172292) (lf 136349911810076) (lf 122058139484240) (lf 774704907278172292)) (node (lf 11363716796102272647188) (lf 1053947873035026484) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564368585) (lf 1130500272888872972) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 972878683709308936) (lf 3227907) (lf 3227907))) (node (node (lf 14563942551) (lf 981870486714236956) (lf 14563942551) (lf 14563942551)) (node (lf 106115691323553) (lf 1008926175512969270) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806339) (lf 1130500274231050272) (lf 6778806339) (lf 6778806339)) (node (lf 3440961) (lf 7010555458514021908492) (lf 3440961) (lf 3440961))) (node (node (lf 10671579287) (lf 109964048269376) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 8486457142587358347328) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738633) (lf 138002266783818) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473779) (lf 7969714100451206758426) (lf 3473779) (lf 3473779))) (node (node (lf 1342130966025822242) (lf 123156845510700) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14966972615) (lf 136354475212886) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 7231790284410349322248) (lf 2023603) (lf 2023603)) (node (lf 123156846174252) (lf 828755801064947750) (lf 123156846174252) (lf 123156846174252))))) (node (node (node (node (lf 1597575) (lf 9060401210) (lf 972878685991010346) (lf 1597575)) (node (lf 11068532857727317475340) (lf 8043735273822407524396) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1744981) (lf 137999045009434) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 828747002958528520) (lf 974951) (lf 974951))) (node (node (lf 663601) (lf 123155771719708) (lf 8191327250706466537534) (lf 663601)) (node (lf 9076653869361651925158) (lf 1026940568519524404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 1103489670777962516) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 8191246156226359771144) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 109956934729786) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971941) (lf 1103490771363348516) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293515) (lf 7305604288900155785236) (lf 3293515) (lf 3293515))) (node (node (lf 1335331) (lf 125358553464916) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 9150639008433912496192) (lf 57729796874249) (lf 57729796874249)) (node (lf 58830516477995) (lf 1130522266879852612) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359103) (lf 6272631663363885400096) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000343173) (lf 116557292945492) (lf 882802289357127728) (lf 10000343173)) (node (lf 11879702699) (lf 9150611975841031946284) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 1103475376321282056) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456441) (lf 8781370829800298774536) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29139004465171) (lf 981870486714007580) (lf 8560262136579375169606) (lf 29139004465171)) (node (lf 1414162721943142426) (lf 1035927976698921014) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 1130512368188047382) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 7305577262904345001996) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 14227767348) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 125351037157434) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 1103500667102363686) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 882786896194338836) (lf 3391835) (lf 3391835))) (node (node (lf 55528894275619) (lf 15705309290) (lf 55528894275619) (lf 55528894275619)) (node (lf 1044945627757707400) (lf 1053965471529648200) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 201218077835366) (lf 1130534361910591562) (lf 201218077835366) (lf 201218077835366)) (node (lf 1105972) (lf 7969885240535582031904) (lf 1105972) (lf 1105972)))) (node (node (node (lf 109960357789828) (lf 10469408796) (lf 972885284000301124) (lf 109960357789828)) (node (lf 105564995961004) (lf 5771837492) (lf 105564995961004) (lf 105564995961004)) (node (lf 103367511405016791359471638) (lf 1103503963624030216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1810621) (lf 7969759126551875895304) (lf 1810621) (lf 1810621))) (node (node (lf 152837887811602) (lf 900805693153017884) (lf 152837887811602) (lf 152837887811602)) (node (lf 105565935485086) (lf 954863182332723254) (lf 105565935485086) (lf 105565935485086)) (node (lf 122610177917086) (lf 1130507970409906202) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522871) (lf 720652911562194956) (lf 3522871) (lf 3522871))) (node (node (lf 103914386137229) (lf 128655075131446) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 7822320312737077985344) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 134702523875376) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539303) (lf 7305793441184017317910) (lf 3539303) (lf 3539303))) (node (node (lf 161635054829607) (lf 819749694074175532) (lf 161635054829607) (lf 161635054829607)) (node (lf 13624713357) (lf 1117015867118256212) (lf 13624713357) (lf 13624713357)) (node (lf 811091) (lf 5903588682303826657288) (lf 811091) (lf 811091)) (node (lf 15436144742) (lf 882806693040783396) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1302663) (lf 7084324429206577840156) (lf 1044953873154637912) (lf 1302663)) (node (lf 34638307581975) (lf 981894675969933364) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 134699570298892) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 7305766411889671651336) (lf 3318163) (lf 3318163))) (node (node (lf 10805747849) (lf 1053928081825906716) (lf 10805747849) (lf 10805747849)) (node (lf 106115288670369) (lf 1035951071812173878) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 1103490771094913056) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 101164465651724) (lf 3178821) (lf 3178821))) (node (node (lf 14966579351) (lf 15033958464) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 123158187917376) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016103) (lf 134705074077790) (lf 16712016103) (lf 16712016103)) (node (lf 3375481) (lf 828752501724708890) (lf 3375481) (lf 3375481))) (node (node (lf 129204361732267) (lf 7379562415175108132908) (lf 129204361732267) (lf 129204361732267)) (node (lf 22549241928) (lf 1117021358502264918) (lf 22549241928) (lf 22549241928)) (node (lf 1859795) (lf 8191020976244990836744) (lf 1859795) (lf 1859795)) (node (lf 9328607284) (lf 891813892429758502) (lf 9328607284) (lf 9328607284)))))) (node (node (node (node (node (lf 548883) (lf 126452897726516) (lf 1044936279760633894) (lf 548883)) (node (lf 1053936882281627786) (lf 8412580083304722071596) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6107619411) (lf 8634103167064992415834) (lf 6107619411) (lf 6107619411)) (node (lf 958565) (lf 828744803935240200) (lf 958565) (lf 958565))) (node (node (lf 1695919) (lf 1008900885000323100) (lf 7305793463174249873470) (lf 1695919)) (node (lf 101717107957927) (lf 981901273039798324) (lf 101717107957927) (lf 101717107957927)) (node (lf 52233044189211) (lf 1103464382010146836) (lf 52233044189211) (lf 52233044189211)) (node (lf 3383707) (lf 8560145008904202862600) (lf 3383707) (lf 3383707))) (node (node (lf 14564139157) (lf 8634058096983858167836) (lf 14564139157) (lf 14564139157)) (node (lf 869298094524989600) (lf 8634112154473037873206) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504007363) (lf 1103500666699710496) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 7305793435686459179020) (lf 3211591) (lf 3211591))) (node (node (lf 10805829789) (lf 116561655005256) (lf 10805829789) (lf 10805829789)) (node (lf 57730333745223) (lf 8412697187890150195264) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835899593) (lf 138004682702958) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506553) (lf 828755800259641370) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597587) (lf 136348770959418) (lf 7969885246033140170794) (lf 1597587)) (node (lf 95119232770189) (lf 9150539918246993887276) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133264076869) (lf 1130484879457419272) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986667575) (lf 8191047997842755108872) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 7822239228152575868956) (lf 8560181070686570725444) (lf 1812127763)) (node (lf 12953526455) (lf 136354475212852) (lf 12953526455) (lf 12953526455)) (node (lf 9224362949183415074970) (lf 1103509461987557396) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375389) (lf 999873890375827464) (lf 3375389) (lf 3375389))) (node (node (lf 87421711769747) (lf 11543429164) (lf 87421711769747) (lf 87421711769747)) (node (lf 8338874188302428700867) (lf 1053952271081603130) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678058756990325784612) (lf 1103509463061299236) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391829) (lf 7010483405318030360596) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 1835094) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 9150539933640156676168) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411765419) (lf 138001997496390) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539327) (lf 7305703374689027883040) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221601413) (lf 15033524310) (lf 8560262124484747264048) (lf 13221601413)) (node (lf 12819226795) (lf 900819985864507444) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834291348) (lf 138001058430984) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1121531563521802424) (lf 7969732104954111623176) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10182981046450943836164) (lf 1116978477548388380) (lf 1044953867785797712) (lf 10182981046450943836164)) (node (lf 1564735) (lf 864791189785149494) (lf 1564735) (lf 1564735)) (node (lf 1810589) (lf 1103503964563554326) (lf 1810589) (lf 1810589)) (node (lf 3440941) (lf 6272586616372495335436) (lf 3440941) (lf 3440941))) (node (node (lf 51129505521685) (lf 15435874356) (lf 51129505521685) (lf 51129505521685)) (node (lf 15369576645) (lf 1053962166686400570) (lf 15369576645) (lf 15369576645)) (node (lf 61029808136231) (lf 1130500274902138922) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 999880487445594132) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 128658296356966) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 9150639012831959007304) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040911023) (lf 138004682096720) (lf 16040911023) (lf 16040911023)) (node (lf 12886040640) (lf 6272640672762163413028) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 1155085) (lf 116558702215196) (lf 108863999836230) (lf 1155085)) (node (lf 3959873587) (lf 900825483422728244) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 1130484879725854732) (lf 66526426882121) (lf 66526426882121)) (node (lf 210014640652382) (lf 792708306576998408) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12282159251) (lf 8633977032190565351452) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028272) (lf 8634031089679745056822) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714764448) (lf 1130525562596212762) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506491) (lf 7305649320498383061004) (lf 3506491) (lf 3506491))) (node (node (lf 8117414157133615939724) (lf 704570) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113812943986883) (lf 8486403099391829803072) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076843046387410583718) (lf 1103500667773452336) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211631) (lf 8560262110191096102934) (lf 3211631) (lf 3211631))) (node (node (lf 1035923583015338118) (lf 8412535047308448284716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13557596300) (lf 9150639019429028773972) (lf 13557596300) (lf 13557596300)) (node (lf 2056437) (lf 630578719991365640) (lf 2056437) (lf 2056437)) (node (lf 94567328546860) (lf 8560145024297365651492) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 1138821) (lf 100064618528822) (lf 7969876236634862157862) (lf 1138821)) (node (lf 26941055131661) (lf 7822320301741961707564) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586579) (lf 1035953273654001764) (lf 6107586579) (lf 6107586579)) (node (lf 2007269) (lf 7453160220494521352200) (lf 2007269) (lf 2007269))) (node (node (lf 401421) (lf 819740897712701468) (lf 891817185193279550) (lf 401421)) (node (lf 135802505339063) (lf 1117009263874179124) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909840411) (lf 1103472078591655956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 882780299124572168) (lf 3195157) (lf 3195157))) (node (node (lf 14564139145) (lf 1053965468576858140) (lf 14564139145) (lf 14564139145)) (node (lf 5570601027) (lf 981890277923356730) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 1130531060557086752) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 8560262104693537964044) (lf 3342663) (lf 3342663))) (node (node (lf 15100813471) (lf 125357748158536) (lf 15100813471) (lf 15100813471)) (node (lf 57729796874309) (lf 1035951072483262528) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030211084363) (lf 1103500668712976446) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375485) (lf 882806692369694746) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483101701) (lf 1116998270033264704) (lf 8781623050071129653290) (lf 2483101701)) (node (lf 103915728511117) (lf 8412697176895033917484) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400632852) (lf 1130488177992351752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136356019617974) (lf 7231844327605877866504) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14161191059) (lf 8412535038512355262492) (lf 8560262135479863541828) (lf 14161191059)) (node (lf 136352328261814) (lf 864791188308705334) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 1103473178237517846) (lf 6241869853) (lf 6241869853)) (node (lf 3227941) (lf 8560262102494514708488) (lf 3227941) (lf 3227941))) (node (node (lf 711654513434574986) (lf 126455380754476) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042021443) (lf 123159530078266) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108474425509) (lf 134702523793446) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539285) (lf 828753600833699860) (lf 3539285) (lf 3539285))) (node (node (lf 11476983971) (lf 16643981398) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147913) (lf 1117002666804428872) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126029114627145898) (lf 1103509465343000646) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 819740903416971292) (lf 101165807829024) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1122439) (lf 1053962168901124186) (lf 972881985465417790) (lf 1122439)) (node (lf 16040583343) (lf 123157516566580) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 1103490769484300296) (lf 52232775720983) (lf 52232775720983)) (node (lf 958557) (lf 7231871349203642138632) (lf 958557) (lf 958557))) (node (node (lf 10537312389) (lf 8043645193033766928412) (lf 8781695132953935151192) (lf 10537312389)) (node (lf 4228341815) (lf 8486367065097252634678) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195727) (lf 1103469879971020826) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 7305604284502109274124) (lf 3424565) (lf 3424565))) (node (node (lf 103914654638235) (lf 105565330604086) (lf 103914654638235) (lf 103914654638235)) (node (lf 125907571875973) (lf 128657893703738) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643239) (lf 1130512369530224682) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391845) (lf 6272586621870053474326) (lf 3391845) (lf 3391845))) (node (node (lf 1026915284114751620) (lf 94561892728876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772278987) (lf 1035944469373567060) (lf 15772278987) (lf 15772278987)) (node (lf 15973810352) (lf 1103509466953613406) (lf 15973810352) (lf 15973810352)) (node (lf 1106006) (lf 7010528450110397169700) (lf 1106006) (lf 1106006)))) (node (node (node (lf 10537246853) (lf 125354795368476) (lf 1071965575314260038) (lf 10537246853)) (node (lf 29140480991253) (lf 123158187737140) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930389) (lf 1103472078054785036) (lf 136904298930389) (lf 136904298930389)) (node (lf 1720439936224313406) (lf 891813890416492552) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 12416376981) (lf 8412670146501176623132) (lf 12416376981) (lf 12416376981)) (node (lf 106115691421873) (lf 1026920777310191670) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 1130493677161185312) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 828755799320117260) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 15435874362) (lf 10805829783) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 8043735284817523802176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 138001461477438) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359091) (lf 7010483408616565243930) (lf 3359091) (lf 3359091))) (node (node (lf 1400875) (lf 900814488306401324) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 125359358771286) (lf 13893198023) (lf 13893198023)) (node (lf 2056439) (lf 5903624711100845686792) (lf 2056439) (lf 2056439)) (node (lf 954857688331354156) (lf 8191327236412815376420) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1138823) (lf 1053942377691824182) (lf 828759099868315690) (lf 1138823)) (node (lf 26941055082509) (lf 8486403088396713525292) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1117019166458445926) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 5903651732698609958920) (lf 8121147495) (lf 8121147495))) (node (node (lf 663561) (lf 954848888547082268) (lf 972881979022901310) (lf 663561)) (node (lf 105015642742935) (lf 126450683002932) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765561280206010400794) (lf 1103478675661520916) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227927) (lf 8781532959386884407304) (lf 3227927) (lf 3227927))) (node (node (lf 972878684649324680) (lf 8634112140179386712092) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13624713411) (lf 1053947873035026490) (lf 13624713411) (lf 13624713411)) (node (lf 59930162520133) (lf 134702523777060) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195211) (lf 6272586620770541846548) (lf 3195211) (lf 3195211))) (node (node (lf 123708011454621) (lf 14227783764) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259970569) (lf 9150611986836148224064) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076801099) (lf 1103490773510832196) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473789) (lf 1071957876719599642) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630683653) (lf 123158725189704) (lf 999900284157935664) (lf 4630683653)) (node (lf 846773498580123788) (lf 1035951071141085228) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119311307530437) (lf 1130493675550572552) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583272) (lf 7969714090555602108424) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161240211) (lf 864776894657544220) (lf 999907975236288582) (lf 14161240211)) (node (lf 1414164371814629418) (lf 981884780365168694) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853205) (lf 138001058545686) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 6272559594774731063308) (lf 3227943) (lf 3227943))) (node (node (lf 981871590588432522) (lf 475188) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11953940565910847266820) (lf 1117009263874179130) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1099005867797004452) (lf 1130512369261789222) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490135) (lf 101165002522644) (lf 3490135) (lf 3490135))) (node (node (lf 15235113123) (lf 136354072559706) (lf 15235113123) (lf 15235113123)) (node (lf 128107668906121) (lf 9150566955237920948296) (lf 128107668906121) (lf 128107668906121)) (node (lf 1639370194860933164) (lf 138002265931850) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 1035913685262712860) (lf 7305793446681575456800) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1122313) (lf 136354475368568) (lf 891820490707484740) (lf 1122313)) (node (lf 11879702701) (lf 105557411708980) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 137997836746760) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056381) (lf 8781397851398063046664) (lf 2056381) (lf 2056381))) (node (node (lf 954848892909928580) (lf 8633941003393546321948) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864796144030826654) (lf 1008916279908171830) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269373598) (lf 1130496975293464602) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359031) (lf 828750301761896460) (lf 3359031) (lf 3359031))) (node (node (lf 88521223348365) (lf 15033876534) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182341) (lf 1053968763756265530) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 1103500667370799146) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359079) (lf 828753600967917590) (lf 3359079) (lf 3359079))) (node (node (lf 56628540137507) (lf 123156845461548) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314768067) (lf 8412697198885266473044) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 5460866824533992112136) (lf 974947) (lf 974947)) (node (lf 1835147) (lf 792723699739787300) (lf 1835147) (lf 1835147)))) (node (node (node (lf 1302667) (lf 774704901304713244) (lf 127555697705040) (lf 1302667)) (node (lf 1387172460461588500) (lf 1116998268757737524) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711885013) (lf 1130507969470382092) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 999900281473581064) (lf 3260675) (lf 3260675))) (node (node (lf 12416376969) (lf 123155771998236) (lf 12416376969) (lf 12416376969)) (node (lf 106115557171377) (lf 8412697182392592056374) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181492323) (lf 134702523744288) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 7969786150348663422988) (lf 3522881) (lf 3522881))) (node (node (lf 12819095707) (lf 116561118134336) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 8634031095177303195712) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 16443179088) (lf 15638257893) (lf 15638257893)) (node (lf 3506547) (lf 6125057707475405668378) (lf 3506547) (lf 3506547))) (node (node (lf 1342130966965354539) (lf 1035922479140782124) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 16040714439) (lf 1035953265466703958) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 7305577260705321746440) (lf 2056419) (lf 2056419)) (node (lf 1035922481624170540) (lf 828759099599880230) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 1204363) (lf 119856096297018) (lf 999900283755282474) (lf 1204363)) (node (lf 11068532859376786243596) (lf 1008922876306948140) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48933972369429) (lf 138000118751274) (lf 48933972369429) (lf 48933972369429)) (node (lf 974935) (lf 7010456377123196321800) (lf 974935) (lf 974935))) (node (node (lf 1204243) (lf 1035913683047710748) (lf 8560262132181328658494) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1035947767908483124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 1103490770289606676) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 8560181037701221892104) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 11543199788) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 981894675969933370) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 134701180911652) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342667) (lf 693635711844433940) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745161) (lf 8043735289215570313288) (lf 57730333745161) (lf 57730333745161)) (node (lf 13355938164705535475786) (lf 1130525565414785092) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3383707) (lf 7305649331493499338784) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 123159530528852) (lf 891809488611885104) (lf 11074084997)) (node (lf 11879702695) (lf 8634112148975479734316) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406084) (lf 1130496974085505032) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775325369) (lf 6125057697579801018376) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46731190509587) (lf 123155771768860) (lf 8781623065464292442182) (lf 46731190509587)) (node (lf 12953559213) (lf 1053942375476838454) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 1130514567211335702) (lf 1843421) (lf 1843421)) (node (lf 3244331) (lf 666609716033650700) (lf 3244331) (lf 3244331))) (node (node (lf 51129505521691) (lf 704564) (lf 51129505521691) (lf 51129505521691)) (node (lf 14295802051) (lf 128649974693946) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616135) (lf 1103503965637296166) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 891794095449096212) (lf 3440987) (lf 3440987))) (node (node (lf 55528894341157) (lf 16644833400) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262138234951729288) (lf 1117015866312949832) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943847) (lf 134704670638160) (lf 16040943847) (lf 16040943847)) (node (lf 1138740) (lf 8191246169420499304480) (lf 1138740) (lf 1138740)))) (node (node (node (lf 1155211) (lf 100066027552796) (lf 999906881764573252) (lf 1155211)) (node (lf 1466419) (lf 119852807700532) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 1130525561388253192) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 137455329837244) (lf 8191120055436793167880) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1252047979033059346) (lf 8043681221830785957916) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 864796144030826654) (lf 8043735279319965663286) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025212065) (lf 1130512368456482842) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359035) (lf 7969714092754625363980) (lf 3359035) (lf 3359035))) (node (node (lf 121506572181645) (lf 136351656640566) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468220762355195970) (lf 900825484362317888) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 131407143297191) (lf 1130507971886301232) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 882787995705966614) (lf 3391851) (lf 3391851))) (node (node (lf 1324114369164140578) (lf 7379517379178834346028) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14832722061) (lf 8486529211176512684116) (lf 14832722061) (lf 14832722061)) (node (lf 811059) (lf 828739306377019400) (lf 811059) (lf 811059)) (node (lf 15436177510) (lf 101166076264484) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 1433735) (lf 7379472334386467536924) (lf 1071975470918910040) (lf 1433735)) (node (lf 11437512784544503578662) (lf 123158724673588) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 137998105182220) (lf 16711885001) (lf 16711885001)) (node (lf 3326211) (lf 7453340364479616499720) (lf 3326211) (lf 3326211))) (node (node (lf 12416458901) (lf 1116978477548617756) (lf 12416458901) (lf 12416458901)) (node (lf 869299194305118384) (lf 1053965470321688630) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772459235) (lf 1130512368859136032) (lf 15772459235) (lf 15772459235)) (node (lf 3227973) (lf 972878683977744396) (lf 3227973) (lf 3227973))) (node (node (lf 14966841503) (lf 125357211287616) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 1026926274868330560) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 138003608961118) (lf 15638257865) (lf 15638257865)) (node (lf 3408249) (lf 7010501423015074758682) (lf 3408249) (lf 3408249))) (node (node (lf 129204227498147) (lf 7822284272944942678060) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728595) (lf 1026943874973335642) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 8559955857719852957704) (lf 1859763) (lf 1859763)) (node (lf 105562444922932) (lf 909828290939273254) (lf 105562444922932) (lf 105562444922932)))))) (node (node (node (node (node (lf 548899) (lf 136348770959412) (lf 1071957877524906022) (lf 548899)) (node (lf 1053937981793255562) (lf 8486367059599694495788) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839151171) (lf 9150612001129799385178) (lf 5839151171) (lf 5839151171)) (node (lf 958549) (lf 7010438362724686807048) (lf 958549) (lf 958549))) (node (node (lf 927837191354269830) (lf 8412490002516081475612) (lf 882809985938522174) (lf 927837191354269830)) (node (lf 101717107957911) (lf 123159530078260) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398212635) (lf 1103466581033435156) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 8781505937789120135176) (lf 3178761) (lf 3178761))) (node (node (lf 12416458889) (lf 9150566931048665137180) (lf 12416458889) (lf 12416458889)) (node (lf 1597507) (lf 900825483422728250) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1130522264463933472) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 7969885229540465754124) (lf 3227975) (lf 3227975))) (node (node (lf 106113677910173) (lf 13422477384) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166964745) (lf 8486484164185122619456) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712016073) (lf 1130512370872401982) (lf 16712016073) (lf 16712016073)) (node (lf 3539321) (lf 7010528444612839030810) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597603) (lf 900825487650652224) (lf 972870983906623530) (lf 1597603)) (node (lf 103915460059277) (lf 123156845740076) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972254741) (lf 1103464381204840456) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 6051252706886319079432) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 819740899860201500) (lf 972885277557784644) (lf 10134659219)) (node (lf 136902151184567) (lf 1117018059967332404) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 1130488178931875862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473693) (lf 1044909887320621064) (lf 3473693) (lf 3473693))) (node (node (lf 120407194837147) (lf 119858310889516) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 1117002666804314170) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1130534359360454692) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424597) (lf 7305631310497920057364) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 15301640278) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147973) (lf 123158724788296) (lf 128106595147973) (lf 128106595147973)) (node (lf 1126030764498763978) (lf 1103500669249847366) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 10470088732) (lf 792721500716531744) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 11074183301) (lf 136348770959446) (lf 8781623053369664536624) (lf 11074183301)) (node (lf 16040452267) (lf 954863182198259764) (lf 16040452267) (lf 16040452267)) (node (lf 48934106587207) (lf 1130507969201946632) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121530463204868280) (lf 6272640657369000624136) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10537312403) (lf 7379562406379015110684) (lf 1071975465952673872) (lf 10537312403)) (node (lf 35738356244535) (lf 8043645207327418089526) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 1130525562327777302) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 6493947545257412608012) (lf 3457325) (lf 3457325))) (node (node (lf 10478164982626875817996) (lf 15704342580) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13490495621) (lf 1117012562409111610) (lf 13490495621) (lf 13490495621)) (node (lf 108203214782563847118798918) (lf 138001058709546) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342687) (lf 1044916484390387732) (lf 3342687) (lf 3342687))) (node (node (lf 125905692565637) (lf 136354877866086) (lf 125905692565637) (lf 125905692565637)) (node (lf 181425458995266) (lf 981901273039814740) (lf 181425458995266) (lf 181425458995266)) (node (lf 1076488969238724782) (lf 1103503968992739416) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 13422878792) (lf 828753601907441700) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 3020136461) (lf 10469687324) (lf 972886383511928902) (lf 3020136461)) (node (lf 12282388643) (lf 954868679756480564) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 1103466580496564236) (lf 66526426865737) (lf 66526426865737)) (node (lf 210014640652350) (lf 7969786148149640167432) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12282224791) (lf 9150485866255372320796) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028256) (lf 9150539923744552026166) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709958095008) (lf 1130531060154433562) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522875) (lf 7969732107153134878732) (lf 3522875) (lf 3522875))) (node (node (lf 8117414155484147122316) (lf 14630469690) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007083520195) (lf 8633977051981774651456) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266164902) (lf 1130525564072607792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3285391) (lf 6125039693076896153626) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981061849222) (lf 8633895976193365557292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14765605004) (lf 123159932780630) (lf 14765605004) (lf 14765605004)) (node (lf 2007267) (lf 7969624018563054534664) (lf 2007267) (lf 2007267)) (node (lf 819749699509993516) (lf 891802891542118436) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 1204357) (lf 981884783653765174) (lf 7453376409769309945894) (lf 1204357)) (node (lf 24741897609229) (lf 900814489246040108) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 1053967672163516516) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 675614716265152520) (lf 2007253) (lf 2007253))) (node (node (lf 663565) (lf 85765799706652) (lf 7969885257028256448574) (lf 663565)) (node (lf 101717107859607) (lf 119852807929908) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 1130493676355878932) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326229) (lf 7969876220142187741192) (lf 3326229) (lf 3326229))) (node (node (lf 828750302433935496) (lf 1117015863360159772) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 5033746499) (lf 123158187737146) (lf 5033746499) (lf 5033746499)) (node (lf 59930430972003) (lf 1130534359092019232) (lf 59930430972003) (lf 59930430972003)) (node (lf 3424585) (lf 8781623033578455236620) (lf 3424585) (lf 3424585))) (node (node (lf 123708011454623) (lf 126457259802696) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 1053965470992777280) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030211084331) (lf 1130522266477199422) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391869) (lf 891813891624452122) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1409392645) (lf 954873081225707592) (lf 855785096081817648) (lf 1409392645)) (node (lf 103915460010125) (lf 8634058105779951190060) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974708232082422267924) (lf 1103469878763061256) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2039929) (lf 7305631303900850290696) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 8486322014807327686684) (lf 8781623064364780814404) (lf 10403111059)) (node (lf 34638576115755) (lf 900819985864540214) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820701) (lf 1130496975025029142) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 8781623031379431981064) (lf 3309861) (lf 3309861))) (node (node (lf 8043492070650799079562) (lf 128654404042796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 1026937269984591930) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 138001058676774) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 7969741118750436147220) (lf 3359063) (lf 3359063))) (node (node (lf 12013854883) (lf 15034171482) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906181) (lf 1008926176720928840) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742821) (lf 1103512763877933126) (lf 7315742821) (lf 7315742821)) (node (lf 85770967367708) (lf 972878685319921696) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1237127) (lf 125359359090788) (lf 999903583229689918) (lf 1237127)) (node (lf 1450033) (lf 1026920777309929524) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1130512367248523272) (lf 48934106488855) (lf 48934106488855)) (node (lf 893021) (lf 7305658325498614562824) (lf 893021) (lf 893021))) (node (node (lf 14295474325) (lf 1008911880116764700) (lf 14295474325) (lf 14295474325)) (node (lf 1432179870104240182) (lf 8633941017687197483062) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 123710025195679) (lf 1130491477735243802) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473717) (lf 693631313797922828) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 109963377180726) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674949) (lf 136354475212858) (lf 15369674949) (lf 15369674949)) (node (lf 131407277777095) (lf 1130514568553513002) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424613) (lf 828747003898052630) (lf 3424613) (lf 3424613))) (node (node (lf 125355399856260) (lf 864785690750517292) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698504387) (lf 1053958868151484500) (lf 14698504387) (lf 14698504387)) (node (lf 1949872) (lf 1130531064717836382) (lf 1949872) (lf 1949872)) (node (lf 1138774) (lf 7969759141945038684196) (lf 1138774) (lf 1138774)))) (node (node (node (lf 11610988677) (lf 126454307012636) (lf 111063023091786) (lf 11610988677)) (node (lf 1387172460461703204) (lf 1026926274868150324) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272277) (lf 1103473177566429196) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 909828288926007304) (lf 3162371) (lf 3162371))) (node (node (lf 10805764233) (lf 8486457122796149047324) (lf 10805764233) (lf 10805764233)) (node (lf 106115691389105) (lf 1053942375477067830) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 1130494776672829472) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 7969759128750899150860) (lf 3375425) (lf 3375425))) (node (node (lf 12819112095) (lf 15704342586) (lf 12819112095) (lf 12819112095)) (node (lf 1035937878814244998) (lf 1008922877649125440) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498697) (lf 134703329247300) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391859) (lf 7305631313796454940698) (lf 3391859) (lf 3391859))) (node (node (lf 58827831877675) (lf 954857684640153644) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 126458870415446) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 6051198663690790535176) (lf 2023651) (lf 2023651)) (node (lf 94567328825388) (lf 8560262117887677497380) (lf 94567328825388) (lf 94567328825388))))) (node (node (node (node (lf 1204359) (lf 1116992772475125814) (lf 7969786166841337839658) (lf 1204359)) (node (lf 59926672416805) (lf 9150485875051465343020) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569875) (lf 1117021365481701482) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 6125012661583527231496) (lf 8121147479) (lf 8121147479))) (node (node (lf 401441) (lf 85767678754844) (lf 999903577189777470) (lf 401441)) (node (lf 135802505322663) (lf 136347495612468) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 134702523645972) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 891787498379329544) (lf 3277079) (lf 3277079))) (node (node (lf 972878685320429704) (lf 9150638988642703196188) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 14161584323) (lf 1116998268757737530) (lf 14161584323) (lf 14161584323)) (node (lf 59930162520101) (lf 1103486373316771876) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244363) (lf 828747003763834900) (lf 3244363) (lf 3244363))) (node (node (lf 15101075617) (lf 119860995244116) (lf 15101075617) (lf 15101075617)) (node (lf 57730333810761) (lf 8634112159970596012096) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076801067) (lf 134703328395332) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506557) (lf 972862187813601306) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630814725) (lf 123158725222472) (lf 7969849220534656024624) (lf 4630814725)) (node (lf 846771849111306380) (lf 1053965469650599980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 117112149942421) (lf 1103473177297993736) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264583256) (lf 8191075019440519381000) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7748434236364146507923) (lf 900805692213379100) (lf 1044943972181082182) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 123157516599350) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810651) (lf 1130507970141470742) (lf 1810651) (lf 1810651)) (node (lf 3260711) (lf 828743704692031500) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 12885426228) (lf 1286173) (lf 1286173)) (node (lf 13490495683) (lf 119852807929914) (lf 13490495683) (lf 13490495683)) (node (lf 1099004218327990436) (lf 1130514568285077542) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277145) (lf 972878684514615316) (lf 3277145) (lf 3277145))) (node (node (lf 8338730055520019054755) (lf 15302656100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874296258756) (lf 1026943873765376072) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 1130522267282505802) (lf 1957999) (lf 1957999)) (node (lf 1053928084040663068) (lf 882793493264105504) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 145140366778372) (lf 1053968765970890854) (lf 909834889216999492) (lf 145140366778372)) (node (lf 12953460911) (lf 109955995090996) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151174) (lf 1103500665089097736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007261) (lf 7010528434717234380808) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 9150449837458353291292) (lf 1237015) (lf 1237015)) (node (lf 105565935550638) (lf 8486403093894271664182) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926708908190) (lf 134702523695130) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408183) (lf 7010483400919983849484) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638221) (lf 125356540198966) (lf 103914654638221) (lf 103914654638221)) (node (lf 8412670170696942895236) (lf 1117019159478976570) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 1130525563669954602) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408231) (lf 999900282413105174) (lf 3408231) (lf 3408231))) (node (node (lf 161631833481250) (lf 1026915279751774252) (lf 161631833481250) (lf 161631833481250)) (node (lf 8634058124478159274122) (lf 1026943874570682452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974931) (lf 5534653800828964536328) (lf 974931) (lf 974931)) (node (lf 15301927012) (lf 7969786163542802956324) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1433739) (lf 6715389547731715719196) (lf 130854232637520) (lf 1433739)) (node (lf 1499191) (lf 954873077803057204) (lf 1499191) (lf 1499191)) (node (lf 136904298930377) (lf 1103490769752735756) (lf 136904298930377) (lf 136904298930377)) (node (lf 3285391) (lf 1044936277747367944) (lf 3285391) (lf 3285391))) (node (node (lf 14563860617) (lf 1026906483659030556) (lf 14563860617) (lf 14563860617)) (node (lf 106115557171361) (lf 8486484158687564480566) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913024067) (lf 138001058627616) (lf 6913024067) (lf 6913024067)) (node (lf 3547567) (lf 855785093665898508) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 12885606464) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 9150539929242110165056) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835916005) (lf 16845832272) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539315) (lf 6272631660065350516762) (lf 3539315) (lf 3539315))) (node (node (lf 1342130966965346338) (lf 1053936877918699564) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 16040845519) (lf 1053967664244621398) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 666607517010395144) (lf 2056403) (lf 2056403)) (node (lf 1053936880133685292) (lf 855785095410728998) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 1335435) (lf 15033524282) (lf 1071957877793341482) (lf 1335435)) (node (lf 97318390292645) (lf 8412670155297269645356) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132995625029) (lf 1103458883646619656) (lf 51132995625029) (lf 51132995625029)) (node (lf 974903) (lf 7305604282303086018568) (lf 974903) (lf 974903))) (node (node (lf 1543675923) (lf 1116978477548339228) (lf 891820483728162884) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1117012562409111604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675210) (lf 134700107169812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 8781541966586139164680) (lf 3244315) (lf 3244315))) (node (node (lf 1270046982634954770) (lf 105564659515436) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 15235342531) (lf 123158724673594) (lf 15235342531) (lf 15235342531)) (node (lf 59930162274341) (lf 137999715794980) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178833) (lf 7969687075554907602964) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 128657088397396) (lf 2885984291) (lf 2885984291)) (node (lf 99135754527527676485877828) (lf 1008922878185996360) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13355938164705535475754) (lf 1103509465208782916) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3408255) (lf 738678305187987488) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221568645) (lf 1035944471588290644) (lf 7969885249331675054128) (lf 13221568645)) (node (lf 12819243183) (lf 9150638997438796218412) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406036) (lf 1103478674856214536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136904835801273) (lf 828752500516749320) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46732801122323) (lf 1026906483658801180) (lf 8560289158177139441734) (lf 46732801122323)) (node (lf 12953559197) (lf 1116992771199549494) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 134700241387542) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 5682272791614206427148) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 14630469684) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543875) (lf 136347495612474) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616103) (lf 1130525563401519142) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 7969885233938512265236) (lf 3490139) (lf 3490139))) (node (node (lf 55528894275589) (lf 126459138850916) (lf 55528894275589) (lf 55528894275589)) (node (lf 1044953874296258696) (lf 9150611991234194735176) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943823) (lf 138003608223824) (lf 16040943823) (lf 16040943823)) (node (lf 12214951990) (lf 972865486348484640) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 1269899) (lf 10469457948) (lf 1044942878038360132) (lf 1269899)) (node (lf 3691421747) (lf 15032860724) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1103509461182251016) (lf 1777753) (lf 1777753)) (node (lf 7986864191) (lf 828759097586614280) (lf 7986864191) (lf 7986864191))) (node (node (lf 152837888065559) (lf 1008916278163341340) (lf 152837888065559) (lf 152837888065559)) (node (lf 105015575691422) (lf 1008922876978036790) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025179297) (lf 1130514567479771162) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391803) (lf 6272631652368769122316) (lf 3391803) (lf 3391803))) (node (node (lf 6936696433977169445004) (lf 12885426234) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1468229558448218178) (lf 8043681241621995257920) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9076870068535266394310) (lf 1130514568956166192) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3441003) (lf 891795194960723990) (lf 3441003) (lf 3441003))) (node (node (lf 127005875298467) (lf 7822239236948668891180) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832672909) (lf 8634103163766457532500) (lf 14832672909) (lf 14832672909)) (node (lf 679987) (lf 7010393326728413020168) (lf 679987) (lf 679987)) (node (lf 15704612970) (lf 972878685588357156) (lf 15704612970) (lf 15704612970)))) (node (node (node (lf 1695879) (lf 7822194192156302082076) (lf 1044957171689521246) (lf 1695879)) (node (lf 11437512784544503578646) (lf 1026930672914726964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454554312) (lf 1130525561656688652) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3449251) (lf 855758701360300040) (lf 3449251) (lf 3449251))) (node (node (lf 14563942549) (lf 1008926173768138780) (lf 14563942549) (lf 14563942549)) (node (lf 869299194305118368) (lf 1117015865104990262) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789635) (lf 1130514567882424352) (lf 15369789635) (lf 15369789635)) (node (lf 3260741) (lf 1044936278015803404) (lf 3260741) (lf 3260741))) (node (node (lf 8191210140627843104918) (lf 126456722931776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933703852103) (lf 1053947873035206720) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835915977) (lf 134705745166440) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424633) (lf 6272640667264605274138) (lf 3424633) (lf 3424633))) (node (node (lf 783720904639398026) (lf 864785692227010604) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 1035951074228093018) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 5682272789415183171592) (lf 1728691) (lf 1728691)) (node (lf 9060401204) (lf 101166210482214) (lf 9060401204) (lf 9060401204)))))) (node (node (node (node (node (lf 1161964990027153412) (lf 100064886734902) (lf 7305793449980110340134) (lf 1161964990027153412)) (node (lf 1417261) (lf 8633941012189639344172) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 8634112174264247173210) (lf 5839151123) (lf 5839151123)) (node (lf 958517) (lf 7231799291609604079624) (lf 958517) (lf 958517))) (node (node (lf 106505) (lf 8633850931400998748188) (lf 7969876249829001691198) (lf 106505)) (node (lf 105015777091751) (lf 1026937269984591924) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905995) (lf 1130488178797658132) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195149) (lf 7305793433487435923464) (lf 3195149) (lf 3195149))) (node (node (lf 14563942537) (lf 1026943870812586012) (lf 14563942537) (lf 14563942537)) (node (lf 4765294659) (lf 954868679756480570) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 1130525562998865952) (lf 15772442819) (lf 15772442819)) (node (lf 3260743) (lf 972854491232206860) (lf 3260743) (lf 3260743))) (node (node (lf 123705863954589) (lf 119860189937736) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729259986953) (lf 8634058116775067467840) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 1130514569895690302) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3187075) (lf 7969786158045244817434) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 1026926277485690944) (lf 8191327239711350259754) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 1116987273641639980) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132995510293) (lf 1130485978969063432) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 6125039683181291503624) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 8043600157037493141532) (lf 1044942872669454404) (lf 10403094675)) (node (lf 16711622839) (lf 1117019159478976564) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 1130491477466808342) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 1071931485487497224) (lf 3178789) (lf 3178789))) (node (node (lf 120407060603027) (lf 15033794604) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734143692867) (lf 116554004594746) (lf 46734143692867) (lf 46734143692867)) (node (lf 107598678076773038304034852) (lf 1130496976098770982) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473749) (lf 720657309608706068) (lf 3473749) (lf 3473749))) (node (node (lf 12013838499) (lf 15435874390) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 1026930672914841672) (lf 110514274869385) (lf 110514274869385)) (node (lf 1126030764498763946) (lf 1103503967784779846) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 10470121500) (lf 855785095008075808) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 13221666949) (lf 123159933149274) (lf 891817192172601406) (lf 13221666949)) (node (lf 12819226791) (lf 100061329932340) (lf 12819226791) (lf 12819226791)) (node (lf 48934106587159) (lf 1103489669972656136) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056427) (lf 828753600028393480) (lf 2056427) (lf 2056427))) (node (node (lf 14295408787) (lf 7822284264148849655836) (lf 1044957166320730192) (lf 14295408787)) (node (lf 4362592315) (lf 1008911881861595190) (lf 4362592315) (lf 4362592315)) (node (lf 6376087639) (lf 1103509462121775126) (lf 6376087639) (lf 6376087639)) (node (lf 3375413) (lf 828747003226963980) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397525) (lf 16643981364) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377215173) (lf 125359358771258) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 1130507971483648042) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3514795) (lf 5903651740395191353366) (lf 3514795) (lf 3514795))) (node (node (lf 94569074278532) (lf 136355146301546) (lf 94569074278532) (lf 94569074278532)) (node (lf 181426532737090) (lf 123159530094676) (lf 181426532737090) (lf 181426532737090)) (node (lf 16040927409) (lf 1130525566756962392) (lf 16040927409) (lf 16040927409)) (node (lf 13422911560) (lf 747687703466000420) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 1206988891270258692) (lf 119857237147676) (lf 999907981276201030) (lf 1206988891270258692)) (node (lf 12282388627) (lf 105558888153140) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248486494280) (lf 1130488178260787212) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 210014640521278) (lf 855785093397463048) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 819742003734659206) (lf 954848888681562140) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926222913568) (lf 981884780365398070) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709958062240) (lf 1130534358689366042) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244351) (lf 828753600296828940) (lf 3244351) (lf 3244351))) (node (node (lf 8117414157133615890572) (lf 1835066) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486189767) (lf 9150485886046581620800) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 1130534360165761072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342703) (lf 6272613645666841002010) (lf 3342703) (lf 3342703))) (node (node (lf 1035927981531652230) (lf 9150404810258172526636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120959836651660) (lf 1026940568519524438) (lf 120959836651660) (lf 120959836651660)) (node (lf 2007251) (lf 8190984947447971807240) (lf 2007251) (lf 2007251)) (node (lf 94567328596012) (lf 7969885242734605287460) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 1335429) (lf 123157517262902) (lf 891803991053746214) (lf 1335429)) (node (lf 59926403964965) (lf 8043681230626878980140) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916739) (lf 1117018066946818148) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 7969669054559328321544) (lf 2023543) (lf 2023543))) (node (node (lf 270345) (lf 864776894657495068) (lf 8191246185913173721150) (lf 270345)) (node (lf 135802102669479) (lf 15033090100) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625001034) (lf 1103473178103300116) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162391) (lf 8191237149027105013768) (lf 3162391) (lf 3162391))) (node (node (lf 972865490509791368) (lf 8634103132980131954716) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 97322144410151951708749891) (lf 1026926274868150330) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731139264581) (lf 1103473179177041956) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457353) (lf 5682272796012252938260) (lf 3457353) (lf 3457353))) (node (node (lf 12953329821) (lf 128656283091016) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745221) (lf 1117015865776078912) (lf 57730333745221) (lf 57730333745221)) (node (lf 59930565173323) (lf 1130525565012131902) (lf 59930565173323) (lf 59930565173323)) (node (lf 3416479) (lf 101165405175834) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 109960223178824) (lf 101166881570864) (lf 2483134469)) (node (lf 846773498580123812) (lf 9150566939844758159404) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974726246480931749908) (lf 1130491476527284232) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528440295513) (lf 7453205256490795139080) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161207443) (lf 8633895967397272535068) (lf 8781560015069509140550) (lf 14161207443)) (node (lf 34638576115739) (lf 954863182198292534) (lf 34638576115739) (lf 34638576115739)) (node (lf 1567303803656110108) (lf 1130500273559961622) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3162407) (lf 8560289124092278980616) (lf 3162407) (lf 3162407))) (node (node (lf 981871590655615114) (lf 136350985551916) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042021381) (lf 1035944469373550650) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474179749) (lf 1130507971215212582) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408215) (lf 792714903646765076) (lf 3408215) (lf 3408215))) (node (node (lf 15235080355) (lf 125358956118106) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 8412697192288196706376) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742765) (lf 1130534361642156102) (lf 7315742765) (lf 7315742765)) (node (lf 85771235803164) (lf 7969849211738563002400) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 1368199) (lf 128657893974122) (lf 1044939579503476798) (lf 1368199)) (node (lf 4362477613) (lf 1035927976698888244) (lf 4362477613) (lf 4362477613)) (node (lf 52232641470487) (lf 1130514566271811592) (lf 52232641470487) (lf 52232641470487)) (node (lf 208914994790492) (lf 7453232278088559411208) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 14295408773) (lf 8412580074508629049372) (lf 14295408773) (lf 14295408773)) (node (lf 106115691372719) (lf 7822320307239519846454) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269373646) (lf 1130494776270176282) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506485) (lf 7969687071156861091852) (lf 3506485) (lf 3506485))) (node (node (lf 103914386186389) (lf 116560447045686) (lf 103914386186389) (lf 103914386186389)) (node (lf 14295801989) (lf 1053967664244621370) (lf 14295801989) (lf 14295801989)) (node (lf 131407277777063) (lf 134701583564842) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457381) (lf 720658409120333846) (lf 3457381) (lf 3457381))) (node (node (lf 125355869642884) (lf 954857684640104492) (lf 125355869642884) (lf 125355869642884)) (node (lf 15772246211) (lf 1117009263874195540) (lf 15772246211) (lf 15772246211)) (node (lf 15973810352) (lf 1130534363252768862) (lf 15973810352) (lf 15973810352)) (node (lf 14630871130) (lf 828759099465662500) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 11611119757) (lf 128653330300956) (lf 118759604551760) (lf 11611119757)) (node (lf 1387172460461703188) (lf 1035933474257109044) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136903762026697) (lf 1130496974353940492) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195139) (lf 101164197216264) (lf 3195139) (lf 3195139))) (node (node (lf 12416458903) (lf 9150539909450900865052) (lf 12416458903) (lf 12416458903)) (node (lf 106115691389089) (lf 1116992771199778870) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 1130496975696117792) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 828759097855049740) (lf 3408193) (lf 3408193))) (node (node (lf 14966595743) (lf 16643981370) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177416278150) (lf 8412670166292385923136) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755017) (lf 134703463465030) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424627) (lf 720660608143589402) (lf 3424627) (lf 3424627))) (node (node (lf 1342104577746755618) (lf 981879282807029804) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 16040714443) (lf 128657893703766) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 828743704423596040) (lf 2023635) (lf 2023635)) (node (lf 981879286095626284) (lf 8781623046772594769956) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 1335431) (lf 105562444922938) (lf 855785095679164458) (lf 1335431)) (node (lf 11068532859376786292772) (lf 954857684774584364) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 981901281160872082) (lf 9150639028225121796196) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147447) (lf 6272586614173472079880) (lf 8121147447) (lf 8121147447))) (node (node (lf 663585) (lf 981870486713958428) (lf 1044939574134571070) (lf 663585)) (node (lf 7010591510958326464662) (lf 123159932780596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 1103486372243030036) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 7969885227341442498568) (lf 3293463) (lf 3293463))) (node (node (lf 972878685320413320) (lf 11543150636) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 15235326147) (lf 954873077803057210) (lf 15235326147) (lf 15235326147)) (node (lf 59930430971973) (lf 1130507971080994852) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260747) (lf 7010456383720266088468) (lf 3260747) (lf 3260747))) (node (node (lf 1008911880453079196) (lf 15034122324) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933703852041) (lf 9150620994035402981440) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076604459) (lf 1103500669115629636) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539325) (lf 8781623041275036631066) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9463472261) (lf 1117002667811340360) (lf 7305793455477668479024) (lf 9463472261)) (node (lf 846773498580074636) (lf 1117015864433901612) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510599237829) (lf 1130494775062216712) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988130267224) (lf 8560009900915381501960) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1220629) (lf 954848888547131420) (lf 8191327255104513048646) (lf 1220629)) (node (lf 1414164371814563866) (lf 1026920777309962294) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853149) (lf 1103490770423824406) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 7010429357724455305228) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 13422362676) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853827) (lf 15033090106) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099005867796758692) (lf 137999850012710) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3359067) (lf 7305793440084505690132) (lf 3359067) (lf 3359067))) (node (node (lf 1351717) (lf 15436873830) (lf 1351717) (lf 1351717)) (node (lf 972888033719779464) (lf 1035951073020133448) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449960551) (lf 1130525565817438282) (lf 7449960551) (lf 7449960551)) (node (lf 11543863340) (lf 891800692518862880) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 13490004101) (lf 94568469331996) (lf 107764488208452) (lf 13490004101)) (node (lf 12953460909) (lf 116553870164020) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 1130522262853320712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007229) (lf 7305676339897124077576) (lf 2007229) (lf 2007229))) (node (node (lf 152835740327954) (lf 7822320292945868685340) (lf 152835740327954) (lf 152835740327954)) (node (lf 105565935550622) (lf 9150485880549023481910) (lf 105565935550622) (lf 105565935550622)) (node (lf 123160269275294) (lf 138001058578458) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424567) (lf 7305631306099873546252) (lf 3424567) (lf 3424567))) (node (node (lf 121506840682637) (lf 126456051843126) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 1117021358502264890) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 1130534359763107882) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457383) (lf 1071957876451164182) (lf 3457383) (lf 3457383))) (node (node (lf 161635054706722) (lf 1116987273641361452) (lf 161635054706722) (lf 161635054706722)) (node (lf 14832722117) (lf 1035951073825439828) (lf 14832722117) (lf 14832722117)) (node (lf 974899) (lf 5682227753418909384712) (lf 974899) (lf 974899)) (node (lf 15301959780) (lf 855785095276511268) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 1695883) (lf 774704901707366428) (lf 999917876880851032) (lf 1695883)) (node (lf 30239992635415) (lf 109956934729780) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 1130514566540247052) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 7231979435594699227144) (lf 3293443) (lf 3293443))) (node (node (lf 14564139159) (lf 1035913683047989276) (lf 14564139159) (lf 14564139159)) (node (lf 106115557105825) (lf 1026943872557416502) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024035) (lf 1130507970812559392) (lf 6913024035) (lf 6913024035)) (node (lf 3457347) (lf 891813890684928012) (lf 3457347) (lf 3457347))) (node (node (lf 12819095703) (lf 119859653066816) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 981890277923536960) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608659657) (lf 134704671424600) (lf 128108608659657) (lf 128108608659657)) (node (lf 3252619) (lf 6493992588950267789338) (lf 3252619) (lf 3252619))) (node (node (lf 96218878664867) (lf 1116987273641410604) (lf 96218878664867) (lf 96218878664867)) (node (lf 1071978770998051014) (lf 1117018059967332438) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056371) (lf 7969660047360073564168) (lf 2056371) (lf 2056371)) (node (lf 1116987274916986924) (lf 882806693175001126) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1597579) (lf 126453166161978) (lf 7969849217236121141290) (lf 1597579)) (node (lf 103915728511147) (lf 8486457131592242069548) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132995624981) (lf 1130480481410842632) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798679) (lf 7453178234893030866952) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 819740897981153308) (lf 7969885260326791331908) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 125359358771252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 137998642053140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277083) (lf 8191264170624869285896) (lf 3277083) (lf 3277083))) (node (node (lf 1270064576834273307) (lf 109962706092076) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 14161633475) (lf 1026930672914726970) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 1103500666968145956) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342673) (lf 6272613642368306118676) (lf 3342673) (lf 3342673))) (node (node (lf 2886000675) (lf 136353669906516) (lf 2886000675) (lf 2886000675)) (node (lf 99135754491495030974873608) (lf 8412670170690432434248) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13355929156955920744490) (lf 1130514570432561222) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3441023) (lf 7969732118148251156512) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10000375941) (lf 119855827861590) (lf 972874282441506864) (lf 10000375941)) (node (lf 16040468655) (lf 100059450884148) (lf 16040468655) (lf 16040468655)) (node (lf 9002984002601856041108) (lf 1130500272620437512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933528) (lf 7305649318299359805448) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46732801187861) (lf 1035913683047759900) (lf 8560262138778398425162) (lf 46732801187861)) (node (lf 12684992669) (lf 7379562420672666271798) (lf 12684992669) (lf 12684992669)) (node (lf 1810645) (lf 137998776270870) (lf 1810645) (lf 1810645)) (node (lf 3326251) (lf 6051225687487578062860) (lf 3326251) (lf 3326251))) (node (node (lf 51129237069845) (lf 1835060) (lf 51129237069845) (lf 51129237069845)) (node (lf 125908377182403) (lf 123159932780602) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 1103512761730449446) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342685) (lf 8560181044298291658772) (lf 3342685) (lf 3342685))) (node (node (lf 10773348923200854310916) (lf 128658162139236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044953874296242312) (lf 8634112164368642523208) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943791) (lf 134705744511056) (lf 16040943791) (lf 16040943791)) (node (lf 1138746) (lf 1044923081460154400) (lf 1138746) (lf 1138746)))) (node (node (node (lf 1400971) (lf 105563585773596) (lf 1071964475802632260) (lf 1400971)) (node (lf 3959857203) (lf 125351036928052) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 1130531058946473992) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986733119) (lf 7231916385199915925512) (lf 7986733119) (lf 7986733119))) (node (node (lf 1252047979033059346) (lf 8412616103305648078876) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1581121) (lf 8412670160794827784246) (lf 1581121) (lf 1581121)) (node (lf 123709890961569) (lf 137999044706330) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440955) (lf 828752500785184780) (lf 3440955) (lf 3440955))) (node (node (lf 8117288054694580748428) (lf 13422362682) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1468229559387750471) (lf 1008916280579260480) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 9076870068535266394278) (lf 134701986218032) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457387) (lf 8560181045397803286550) (lf 3457387) (lf 3457387))) (node (node (lf 127005875364007) (lf 819749695953223724) (lf 127005875364007) (lf 127005875364007)) (node (lf 14765605060) (lf 9150611997831264501844) (lf 14765605060) (lf 14765605060)) (node (lf 13651122103079349665842) (lf 7231754255613330292744) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 16644104312) (lf 7969849213937586257956) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 1433759) (lf 774704903586414620) (lf 1071978769453793374) (lf 1433759)) (node (lf 11437512780695877238806) (lf 1117002666804314164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1103509461450686476) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 7969849198544423469064) (lf 3514795) (lf 3514795))) (node (node (lf 12416360585) (lf 8412697168098940895260) (lf 12416360585) (lf 12416360585)) (node (lf 869299194305052832) (lf 8486529194683838267446) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15369789603) (lf 134700912476192) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 1071957875780075532) (lf 3342661) (lf 3342661))) (node (node (lf 1318945) (lf 128655746220096) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 1116998268757917760) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016101) (lf 138004280049768) (lf 16712016101) (lf 16712016101)) (node (lf 3449251) (lf 828753601236353050) (lf 3449251) (lf 3449251))) (node (node (lf 8633859947400709554314) (lf 8043645201829859950636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107603027) (lf 1053965472737607770) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 5903633718300100444168) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 9328836660) (lf 972878685722574886) (lf 9328836660) (lf 9328836660)))))))
set_option maxRecDepth 524288 in
private def p34495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8e3c78722a4531e3c36e9228a457181c12f826ea453191c90c896ca44f08146a3516785be191c91382cb0c8e0b1c56646db85c6459c36d522785922aea912c25f04d9488602e86472441488e0b982dca443080c100802100fe462290fc56b21d946960b891a4a43b017432480a7029a04c290dc26305960ad290cc2b504be25123ccc79b0f3245da90bc60104be0ad436d879b0ef218ca90accd30b2e3372269c4d31855322664480991ae9484e12685d0a36f0fd426a519b814e46d2644c24d0b9a092c8db86530ca2483c0b9817b1912058408184e3124d322642b808100e632248d09213242a04e48cd8d06a42b466c6715213a33631f28d0c0732341322632886490c8e318c643c0710022010c1ea83de98c732246438c63026e319a643c1410272321a644cc89199a04f46345211823648063039200a41f0b7415182d8a41b09342e6520184be4802905c0d7014602746435209812a3402903c6490c8e35348988d4aa40b1ddc35952038c92191c6279131189948061369153056947fe3cd86daa3fb020416e51fb8c92191c8988da2a3f302540488c2ea3ef181c13691750c6547d62fb85eb02da46dc14e82dca3e734d42a18d9e8d0f1e2434350f38bbe193c879876a8d071a0c33351f19b46478c6de51ef8a4246ae2ef91ab0e9147b60208070a3d7067c8ea81f123d31ac48f3c7890d7147960c98302a3c70fc48e751e180b600dc03851df8ca6194407691dd81d205828edc6530ca200dc01c8164a3b31adc3a18708a3af066410251d5833e075a8e9c30d23a3114c1b051cf8c9213628d2c05d2349472e3bb86929acf016c0a991a099031e1c34746af848e013c14381e08d3f1d9434f41cf839e359c8e091a28ceb1ad433a869501ad073e64081cf0ca609341178243012a34348db8d828d0b1a143574c819902073c1148d672396024463051cd829246f28e5d1cb1a1a04146c151cb9902073c11480951acd320664081cf238e47040448d0ca3931e2434d51c78ca6191c8e2c233046e017c12181a50409470e1f684d88e031e1c38051c182da08f48dfc2f105b1073e0e78d82a37b19248ddc05d025d46e616e823d060534962fb85eb009a013c14e919c839f073c8db8d251ace0bb412c51b782da0bbc16c51b582e646220e7c23d1ace073c16a82ef1a4b025468641cfa352355c0e7823d1ace0824692820b1902091c6a0819f00fe09d41448cc90082071c010918919ce46ce05180d7236307548d7c6950eca1ad2342c7870d091a2e3c4868aa3571e6c3b551a98c8e466602f91a8a22f018488b46798cf21ada0e7c649124a073c0bd91991b9d073e0e785f70bd646ac16a82d9048e08f414e8d67012a0244686810518c146b63ce875b8f1e1d6a8d5cd8305da359c04c8dc2839f073c8d1d1a31a19469632491a4a353090c10041cfa352360a0e4c1c9001e073a8d4c28905de0b528d3c19f03a946960568132a347025c6e151a1807e01c28cfcdaf226236e28cec07900f60b728cdc649124a46662638922a32f068c0f05195898a13928c9c6110cca464686f8630a31f0144188836ca31b004401281c6a3171994341c7990d061e2e3c5864ea31319248c3c05d026546161f884d8a1c7184487142d78ad2172216ac2d700fe0b528c1c647049617148c0c08105b11b663068341097e10ea340c6810db1454e8a986daa2ff06b40d785fea2fb182415486428cff19fc3c1517b857a45e6306865aa2ef1844333514da29a1b6a8bac77b0d931e3c364467d8efa19f437882e2a2e7093417151718c3e0d6422a516f8c120a9c321516d82f6457416c516b8c4e18241528642a29718248a55169a236009a8b3c6830dd9459630e8666a2c70b9413e91618dda1b4e3cd86d2a2bf130432d515d8106135a8adc47b229145662c285c8a2af12dc32d46cb8d960b9433e86f0a2ab1e648a9c79b0d8d4546137911d8c9e447436546358c0218d23b7c4b50cb51cde3b785de8e4b1dfc39246a38e6e1e6c351514f8f361cda8a6c79b0ef1452e2bc863ea29318242c2863ea28f064c274472d8f361cb28a2c77f0d95450e12a8084a283171c31f50f98be6179487c513f857a196a89ec24103fd102e1ff840b22770cc400386f90f0e19b289cc4b507a20f7a89bc60b0a6144d630e82c904f544ce302845f07fa10a2898c06107d60c641ea512fa25e3a841bf8e96a25f44ac75283831d2944b615d865aa2570e541be8e9aa25301441b4512781b2449638391238eca1a52890c07700fa009a88fc64f0e9a44763bf8790a237069c0d485fea23301441f58368a22f0fb41ea511580a218fc3128370a22717242e8823f22230fd4042510f8156105a886c4bb07c9442e25d83e88c8b1824322510980fe065a883c04b00b14416025910387620162269cc4f0916316a267c4d30102133a880c64f05c61e343c786eea1ff130c87ec2bf0cb543ee2fa85e721f30af487bc4c30cb543d6247864f0e6e43ce3cd878aa1e3091410050ef835607f2876c6010c661484875c77b0e971e3c3a550e98bea179c873c4bb0cb5439630086110ac6159c2b485b521c718cc870c66521bf1de486ec79b0f31436e059812ca1b3180430b86348823103c2088026a1af098c16282b2a1ab06ac12081e8a1a7100c24750d196f2118c5af50cf95d2118c56946318c0218c2866c3590739) (ReplayFast.packedGroup 6 0x3bc6b8528b8476173235ad19f0d6a08fc04980911ac11ad618286490c8e1ad403083ef25160f5263bcc77046634a61058d288d6b122c35a528d8ca20f92945c019010947ee1048c88a33f024c6de46b5812636ca182d2930126337c0498305010201fc3248647251a05b40b786b523f6467c6d1928b251e363c6db8dcf05621c22947d28b233e024c35a91fb251a05b4324864725522d0c9568661251d4ab603f8081060a024c35a8da31b854aa6946816d01264a2c1588d88a51701fc040830501261ad46d1928d02de05b49229214a33f024c04086b523f64a340b7816d060a01fc94a8da3233e4a94946848b012605bc6de4da3800a368a35ac6b5251a05bc0b680931b12370c3308dbc9b834a946dc46b5a51a05bc0b5816d01260c1492286b51aa237043248d891b7a0ac42298b349b830c1492280931aa24a340b68d8905624a340b586b5060a4a2c0b783570126021c0298dbd18f637042458453070e36cc58c83d907714a9e65c8d4b1b0a028c1588120a42b48546a352a58cc236da662ccc5091632ea8cfcdcf0916467a001c0030785467e3248647233d4a5632486471b0a363c898848b1b0d481e903848b1aa94a3e2cb8d86990f020403986510c92191c6435215a3a2355a8faccb3242a339a8ebd2ad1b1e05b468343c38b2e0f1a002c6472529000e1588003000a04841e181f4a3a319846aa4d339b1e05e465a4d2985c20ac44f44caf85622cfa384c59716850c16182816b25190c1618286b5812632fa182c5f70bd603540478d2923a20c1416182a10e120244657827905860354949817d1a66028c13c808100fe01cc32386b5056246cc0ec81d50a7206642e28205251d46ce32486b70e861a5c06f84c7253e06345784d3385864a4c0be8d7b1aca0be49528aaa995f475c384d2930126337a35ac6491a662aca182d2930d6a33640478cf71a52035403f92ad255247448d98d6b254e0c146c891f50102191c03f85c50c9217cc2f585c72562158a182d29319b2489c06a807f0c92191c0488caf2566075c35b87430e120c140438d8718e6122c93e8b870b2e351a959c6490c8e150c6c292b1a262361c2458976a54f0be48fac091195d1ad603f80d5011e4a4c8fa8ccd254e1ad2957c25723514a9e67a82ed012233c28e8c08f01aa4a4c03f92a723a233648fa8ccca55b05bc0bd8cf6a3a34a9c16f86b501263622182c08100e61924323913107aa361418291d08edb1e3c3b685dea367489c8d946b59a52023c06a807f23ea0b5413a86b4a5571adc3a1869724d54aa66c791f51a0d4a9e69480d50bee17ac161827905424a8a952c07f0562355493e808718f94a8e1638948a3af09e40b786b5a4d61a543b286b523ad4a86671816f199934ce2638ab09a53023c06a9293010201fc03986490bee17ac3238ccf19da47d40b782a11a5e34f46949291091634d489883d51a66009422982051a4e0ac494dc2c915614a4616492909a53023c676816f1a7a01fc06a91f51a5e17dc2f582a12526333c04080730c92191c94d8d27040a080401283d51a6a122c94f8257012234a294fc649158a0b2c585529b811e33b40b78d3d00fe03548fa8d2f2526333c32482b125362c2c94ec4c716114a6e0478ced012234a417c8d2ca533095c17f529785620b32913c07f00e6191c0cc819f244d4a562ad85c4a52705a4946528b810201fc323854f0b89475e03f80730c8e469c0ea91d719dd342e9458d0aa52319241638ab2a51f19846ab528d811e024c680528b8b8e3432657cd5b04f232ba944c23d2445472e05182b104f20474935869da3961a72943d16716254a163a186bc85130a2491a5283847e1712939c1a524e51bee3bb86faa50307240e6927f834a08ca385c6eb0e1549f602d864704420802374c2cd023a1ba43a186a0a4f701041119279834a071a93bc23f0b91482e324920b01ae017404d8130a48b017c9225275a48e0b9a939c64700be087410152718492172a937c25704651abe0d186aea4db233c16388bca4d7028c06b5269856207ba933c04f232d49960b9823d05b1498e0b49189002a00848d2805d0bee17ac8e082a10476078c92f8084a4c301bc11a52338c0248ca92fc5c10b91497611d8258a4b746240538166a4b3017432986510c9200340228041026204cc0b48166a4af0b1c171525584720812922c6472489494e05b845d021d49463ce86dd8f1e1b72927c6510c92492a1b4c31106d149361148258a49713a426751ed80b608a48f65249832a13a2923c77d0de149160d582410409490e3a18676a48308ec0f0523f8c6648f6327877b0f1e1e3291dc00d006e059c098467f8cfe1ca28cbc23b232d48e60c884e8a46f0b74918c23d246148d617682d4a4671844319523184961732097c05d0c9204cc09786530ca2008400680a7038e08a40b3522f8f3a1ce63c78738a45b472c35d52298b6a172a90cc4c71b1d32ce323921912da32cc4bf82c702fe0b9491486ee99674864659922d19b20bbc66b522da432192432387dd02d2063c0974cb399660354323896d0bee17ac16182cb12b20a8c14d477d8efe1df2659d219196603bc32392190fba19246528169025e191c0c889b8a433191c4b6865324320b0c16382cb12fe256415182fc996732cc8d28cd6a433191c4b68649136226a430d84c70cce1e743c786dd2431)) (q (ReplayFast.packedGroup 6 0x4adc328848d1642485260cc2ad01024adc32985f70bd605ac0bc8ae7195e4854079829905fa4a7c2458dbd24fa023463e4b038b92005c0078af587560162573c30518c21c263308c5a855b0ab42c8d27d2519121e182848598a6023460f42ad860a192468682ad23ea12142c88487188a361c6c885971ad6041438484d906ae4a548ef470987e23702243c649090e36e433091851b6d1a6e3a1869701bd121e15883570bee17ac15086490c8e1a6c3848ae71686121c2cb82791a812b9e1ab869b0c92136457347098bee17ac150835707e237045738709253e198417c8d8295cf122c66282791a791a6e15886490c8e2acc55d848b0b2e4afc6e74591890a0ab48fa83050b2231146c38d910b2e301c2458d8f1ad6042c082924e8b2317ac15685f30ace12148fa85f71a1a0a8415885911a6a32ec6dc91f304f22ae22c8c485055a47d42fb85eb1a1a0a842468591239d166644f82c911651646158858b0b3216442f585f30ace191c32f8d410b2e459c69682f91625197e32382791972332424392a88b330ac42c585910b32197669b809719d9166613c8593994e025c65f459180fa17ac2f985670ca2191c55d8ab90b2e35046d7853f07ca0f7c6e880372205162e1828647186e309c6e18c60891b0ac42fb85eb054232bc6e3848b25e2373a242c2ad23ea17dc2f58d0d054219246a38d4d1a4e32b46ab8279055e46148e8448187be0e9c02c42af9aae306c32485f30bd6191c6a5856725ae2ae457a8b03055e1234242865d0b26162c87942ad8bee17ac68682a1060a08fc34d8cd919ba30ac669804b055a0fcc96542ad999e329413c8cb30b32164460c86492512336c671845315622b9c32f82ad09011a6e68691f11b3e01441f9823f0ca21a6a6cfc5f70bd60a843249289251e367c6c38d851b1e32d4229848b1341367e94492b705624ab46e38cc51b5234d46cf8db704f2114c5584dc7a53e06549684da9998a122c69e8da904f22ac422681071b8d4ab632884e525a236cc24592d4a51f17dc2f582a1060a192461b8c27188a134c96c51f1847e17dc2f582a1060a194461d8d471a9a349c656804b04f247c41f9869b8d3602128f8ccad0c924a246a58d5508a6122c5734d0da51e34348fa51df8ca2192432384e517fd32be1588caf0b2e19849594caf8ca2373c24584e5195d343694792e9258603b4974928f258634340798d709a1b17ac94785f325d24b0c6e091e30ace13143238d0d1a5e36146c885430b2e301c5a9811b23be244a686c2b11a1a4ab48f84d0d856217ac2f985670c8e34342cb8b53012e33b42a18cfa9a1b025c6864dc19b82194427292f325ef341c04b8dbca5e71924323848b195e36442cb8bfe995f19246574dc19b82361a978c59725654b0e18286490be617ac3238c37188a313c63082b10b2e2d0c26991e30ace4aa4626528fa5d20134182823f25e24a3c95b808523c603b461583050c92134c9618c44a51f4bc4182928f01da30aa947c3f525e20c1494792f301da316a979d2f125d203b424583f5060a19443248c4505622cfc07884e0a5e34bc466f809719994b2e9658084a5e34ba497892f3256d4bd61828c5b01e635ea979c65123c613941ab823f009a4bcc94a82b1103a0212979c65123c6139411f804d0c92212404252f1a5d20fd46c48db325de4b56683809725a936ce6d9809719f94bbe158865109ca4bb624592d09b13362404b8cf6a5d70c14617809718a54ba61828c3b01da4b9e6a8809719dd4b962458d7aa5130fd495b5265a4ca4a24176829ca5c30fd495e4487a5c23322240c487090243ca971c5971aa14b862cb8caca5bf09e406b52d79aae150c69352cb8ca24b4a34dc05b07c90c1634d8305011e021c0498d0118f6473466f469b8122024c6b0869b011e4b2a603cd2f1b2219242f985eb0c8e159c6c28543180d4ae68e487028d37024c04380910d3619246b08d8925ae4ae296ec2e116154a7e948929ea5b744c42b352d9856209e455952bd8c8e4af296bc2b112c94b561fa8dbc8e1319243238da91aaa373c89882b10e1236da969c05b00c20f92968c649167d4b3e18683c4a59b180487152cb860a08f416c82ed238233d2964c6510c92191c2728bff0b6e2ff2963c25704011c4e38187890e254b0e158881aa56308e402f808498e731cc93e8d46964349f41f2469b8d364ac235ac6490c8e0f5603083d48d371ad418280930d362c826e1c2791b33165c55d4b21898a47c234dc6b5011e021c0498c7b00b602446b092b905620c1402986490be617ac1ab869b09aa4b1495b92c31b86159c6808d3707b213742a18d99076e2c82962c04f0476021234dc6b507da1a6a961c357256e4ab66d98dc30b2e4ab295ccc7b24fa354295bc5f30bd6191c95c469b8126021c04886b5256e36cc6b08c7b24fa354415885970c8e25b2001c69b0d721c4c00152ad86ae17cc2f58647255a34da95ec249257936661c2837b1b3100161248004a5830b8458952bf89b20fc41fa8daea57b171495dc54f0ba14ae611f85c50b8e158a95bc3f51b854ad6324919f87ea136235ac6b5233d4ace69e8dcf0be617ac3238da9255b159c954c54316a549f611c927c8d6b1ad4954808f0126362495685cca563023c04880931b123584956d1c11a014aa633080931b8536460e78d90a5270a840778298a51f) (q (ReplayFast.packedGroup 6 0xbc9228649032a063c26791e1040e49a435e87430d421c6497292cf254d2b9e02785f70bd6465c3b1c0ed05351c160028305189a4a341868005060a313462985c718be0dfc158823b0c92191c35c8259249a081c619819d24d21aec3bb870506ba14e42e283f509a6259235cc30505f2310a157c02f00060c149228c3b020a3512001c2af000631da157c65300060bfc0179245009e0c1432382af189e357467e8d4d18e20b841588037162631cc9708db90b6e2c4465285ca8cbf068c0e642af8006173401780030ca60bfc32f9245009e194495e83f5183200dc15785d08cbf49141828c3f16064b845734003800600bc32f8305188a013c328928d0b9200dc157cc1b00b1000e6d9865f055e00bc975869b0476013c32886490b92468c2cb80030f121d8c2dc853903c6003c02c83b32495197e6c48db3005e08ec32382af07ea171429c80050b6a4bac32f8259040e1a6c63d8d0119f6342c046830d06fe31a41ae924d0e0633ac3c4819d0d7249a263dc2070476191c2e28539009e025c0448caf1b4631ec01b830d033a016493483730d7e1c2c1ae4c7b9a3a08a463d465fa5d6194c17e82570cbe32d66578d01011a31a2657c097011231ea32fc6530ca2197a34dd24525cd0abe6c4802f248a0abc6a682b11b6e194432484e5167e131c59b42af855e00ba33acd75012e33d2157c65109ca491433a8dbd055e354233ad245012e33bc1578d06800b0fcc002402f8cea00bc66b8305020a30aa1b4c05f21e100be34d8369005d32b61828105188900be34d802f18ed197e32f91e0994f09142e24c7d809600ec02c4c7799ee02546ad49138c8e0ac44894709860a1c2234dc02f0d361732573c3050c8e318461d8c2f0b2e0ac4960469b860a19d434d8ae7180f31f4627469b8ca600bc323869b00be09141008205034a08dc33a8199002e17dc2f5808102d617141508539194e05bc0b58305186e134c62d8c272522075c051827923652aae5c082c7167d1a6e01785f70bd6191c63b807f0102171429c8aab1a6a3534603816b02de0a8465d869b1b6d301e6ae809519f92aae3238c77010201fc2e28079005e17dc2f58aab02d605bc150928d180e329c9474c0782de05ac29c8d271aaa32b424580a304f24a448d981d89557191c63b808100fe171403c802f0ca617dc2f582ff195e05e4150928d180e0ac46538305186e30fc6178c2705c209e45554caf8ca600bc17f8b031832329e01b85d1194b15ec02c4c77805e0c145738c4f18ee31f60828d7098ef35341588d5d0ca6192417f8cfd05c2467c639c64916164a746db4c719a9a35743298c7698df194c08282fa98cf03cc1504c198ca61944119816318320ac46338c6f0916341c6948c7c98df192458589ef05c2082c6344c678c9233c46388d650272122c45c4c198c92350c6378cef1aaa04e4170848b11952c0e1828649187630fc61784d305624b72573c02f03b619d495a8ae71b7a02646b24ae78916041432985f70bd60a6417d929e8ceb00bc240c48124123582240c099012e33c2156d1dd23c1076e1828c53013230fa017c2ad005e33640ed91f519ce49f463380890cc24a820edccdf01024adc1828c2b011a1204633402f805e0ab41828c450ca219240ed816f18e635aa0edc02f03b60ab41b4817c8b1706d40134481806e01e4328848086d30c1462281051ad5076e01782ad02d63622017c2ad03b600bc6dc86611b6e05bc6d9402f855a01fc323807306d2081493e81db0cea00ba1b4c2ad0bee17ac1b482a103b6162c01749138b2e4a1a2c5c58b00f24a3401b8af50b9119d6581848686d30ab40bc816b03b600bc1ab807f00e6191c57380e506d22c0c102436992264bbc97b41db855a020403f80730bee17ac32385c50a720da469a8c19054232ec0518279194a067c33a81da994b191c6a6820104ae321e951894a8d3709e405186490562067c55981db098e1a6c35b4c1982d636ca1b4c2ad005e0da4946816f183131ce085924a983319441ef804325d60e9c8834c0782de01e418286510c9230ec01b84cf00b2123623b84e886d317dc2f5848d054200bc156808100f20c14328817d251a301c94f84d307be0e9c1b44c07830a095c643448d855a191c03f85c7005e01e403986530ca2178c2fb85f30bd605ac0bc848d24e649f410082050a66058c12b800f25d603cc02c829901d20e9c94f8c63091649b46e68d210a36366a246c2ad02f219440b584e5005e0d5c246891305624bb40bc92f4922719442728649240e2bc41658b3e891b039415642af85624bb2017c2ad01024adc1578d871a5e36446c29227061a150c2468cb50146244c2cb8d4718e649cc68b802f000e19bc3c4870323a602248eb49138bd634bc04092b71b2236142a18305188a17cc2b386530ca2191c6038b530916046c6c789131ad605bc32fc0ff02c112366978081256e36446c285430bd617cc2b386530ca2192406a816b1a6633dc2458c070b2e351c639927d0272058c48042af8bd60ab404092b70be6159c03f80730bee191c1578d351b7247cc24682a1197609e455c82b1058e35349638aca891b05e495242af855a020495b85eb0be6159c2fb8c19054212340b7928d24fa468c157865d04f2197c1588cac855f191c15782b11b31162e1828c3b0562162a60dc3b107bd123660c82ad0102) (ReplayFast.packedGroup 6 0x1bd4368473d8e8e1cf2399c7470e651ca63a38728861f1da418747578ed21d7a3a9c7690ead1c3e3b4870e8e9f1da43a7467b8f3619ea375c79b0ea516ce37585b2895f1bac25747458dd61d9a3a1c6eb0e891c7e375871e8dff1bac37f46ad8e861ab239ac7650e6919be3c4866e8d531e24354464f8f2e193a3b9c7950c9d1dc63c6864e8ed71e4c32747618f22193a2efc7750bbd1cfe3b985de8def1dc42ef467b8ed6177a2d9c7610b6512be39f84ae861f1bdc18740078cf6001a33bc677000d19ce33980068ce319c4003466f8cde001a336c66d000d2cde02792409643181c9124b0380be44f2299c60b0a65078602781e08b4f191c2d341e9809e07a20f2c04f03c9078e02781e283cf013c0f3420580be08120fec05f03f907fe02f81fe8403017c1004ae780be43ba101c05f040518fe304863e887b183421e449f8c92127a2d5c6470b55128632484a089471924251449d8c9212721b5c05106d5039e02680e680e3016c03845378c1614da29ac60b0a69110e3068442887f183421f443b8c1a10ea220c60d088116a632385a88b4b191c2d246418c121902321c6090c85244e02e90da825b0174096412b80ba04aa098c05d0261129632484a486db01441b6436f80a20dba002c3c100090b3602f82cc8ec70c14901471d8c4a452a38dc31922311c2602790d48e0b0c1463046e7860a316a362c30518ad1af61828c528d730c1462746b7860a3132359c30518911a6e1828c3e8d2b0c1461d4693860a30da347c305186519d61828c268cbb0c1461145e3860a307a2c9c305185512161828c4486e30c1462f43638a0e009a191c7690d89057e15d822e82bb057c32c815c855b09e4935428980a20dc20e7c16f09b1016694b91a70d661ddc3734005800617dc2f58005234a4992002c00305120b549578289000a0ab40019235047a0b74097803702f646748e0805906c6073c96485f30bd6157c57a8566855b0c8c6598003047a0a241564005864632cc001823d05120b740bd92352382194c32886490c8e058c00284851206318c08084e317fd121600182dd02f64b92002c30509a600121b1c003047a0b740408651256e0e9c1ef432380060a2491a8cd70512194400191c1064648d411e82dd02f60b546a284e504ae192496881ed14510c8e001823d055b0b740bd923525c90a26001823d0bee17ac144829d02ee0b649578485051219441f280030bd617dc14e8d252382194c32882ad000605dc11e805b010a00dc2fb85f30bea08a402c81b501c6009c1b1833506451646375871a890b04bc144c591000608f417682d900f201cc14486510bee17cc2fa82af251a00dc926805901fe06d405a8027066a0f7a157c00323824baa002c305185e32cc32986510c92191c0b18c1f0272240a001c003055e0012240c00724861ada002c005090104ce18291f9187d00be04e80d6800b001411d804f000601741828649005e05a48e681330042003492081e324c63294242402f9b1219d40018005009e00bc9208021231205d48d2811919664bac08580ff0102017432481310ca213942c98cbb1b6a36dc2258ae905962cda2c9d2450cba194c3288167234a08ec2c9869b00de4bdc32884e50bc6025c682844b166e07b451245e39b46327c2f184530a630274893402f805e36ca0f9c51b17d500be00292eb000607cc02780590ca214c4017465d8b9215a432e8cef0b2e342a32ed1a3012e4b8a298d2eb000607cc002804f02160a8c07f805906e609d4324865109d24694267823b24ba32d429880810b2601bc905868f0d2a1e1c3b2871d0e0e0fe42f1c6470b8a14e46d191d31b7914c603791bc859b191c92a400580060014157c169239a4a32097c305188500166c48005025d07ce01c805d0ca61944324923a825f4bac65a804b006e0164328802f98361722002c651164208fc00191a50bee17ac15092eb0096194c3288005005e0bf412c8235243a00dc0888059075e0f7a017d2eb0bc617ac085802f22820aaa017c2df25d617cc2fb81b525ce012c8d2811919661944946803700b2095c1ef83a7066a4adc890809b0b2600bc13c865c805f035c34987770dce0b340f68918800b000c8d285f70bd60a8411f8653000a0bf49268cb4800b4bac01d91070bd6042c00291490555001601d91070bc617cc09780810b8e4adc1d382570a620722001c003060a30ac66f8097199a041466b4003800a35ac0028cad000500161578005000600bc2fb85eb03e61ae408280ed05361c1435e8d828e0b092402785f70bd60a6c95d81e68d73000c0f9800518dd07ce15782b1000a00bc32485cd12ca0c1497084d2800b000c01785f70bd6001415781f301da041414d8d830d721af64898d708d7300bc0028003055e07cc0828d71005e013c0018005248a0abc0f985f70bd6194c57386b9046a00dc0768105053649040cc823b03ce016402d8189258a0d9c58146b98476013c2fb85eb04b21c1417c800f0ec649020f9c2b1060a313c630870902de478c626830d060a31842cb823b0d72096410381f30d7a1d0c38c83c695cf0414573470585f208ec02785f70bd603b414d81892482079c00e8ca524be4b12002c003060a301c01785c7000a000c11d804f0bee17ac1578705251a016c0768105053649040f3819916064a7c92f808502de4b92581c003020a)))) (q (q (ReplayFast.packedGroup 6 0x71c4078f5105623c4c62b8edd1dc13e6688e8b209ea3081c005801d038e017c7a88edd1e3f182c32d4c659e8e3f2c6324f1383da213a761c77b0d922c82665cec5038e3afa632cc6500b6017c02e82f319963c4c7618ec580b6017410682091d893c4e17487a702363c4c78f8eb299970ba417987a7040e002c00e81c71d7e046c6658f131e3f0ac475b4ee19dc2082c7e84f13a3e23d243e74edd8f7606ec3eb4c3b83da30ea768c4ef0a413ace02f8f131d6604e409e8f1e9d673c4c02d805f1d6604dc7684ccb80b6017c76e81391f313196030805d0cb6179c8f184a30f4e1f3c02d805d02363194642814119953f2e03a807300c20b74001484b90961ed27e1c4bd0326058a7a8cfcb1ea209e47e151f583da16727c0c3ff08553d26030805d09663d227a3c4c31e8d3dde2158f7584de3dce368872a9d873b0c1098f809d7f016c02f805d1d7e3dd41058f769e9310342514f47857a016c02e818f02c53c3e7b982791e91334666882791e1e3d1c0a08ebc9ecb01cc00d80e69e2313148b24cd180b601747b28f1102823b0261dc05f00ba0ae46688c3a9ecf1d5c3704f1380b6017c02e8ec31ece050478951f38eae16727b5c2351e47002c00e81cc9e2f016c02f926e9097046c4254eb780b6017475b8f169dab185c8f94eb79d6e3c8c09e8ed49e2f3c5c7b551d78da2475a8f9c27d0c6a1a043c251f18036002c06951ef84be45428f1c01b0016183406951df831e0bf28b1c61704c60b148b14ecd828204dc76651dd8e6e1e7a69bcd370ec147663b98428a3af1e143194f179e2e05047644eb7826e04e475b4edb827a3b6a8e8c2410356078a8e7c23b239906c60d881b30bfd47360d181e28cdb066c33651bd85f209628d9c30d0a860d828d8c6190cc946960b68084a34705bc042519d87e60dba8cbc239043a06940fe47998f321de28b3d0eb0c65452e2778524a283180491e90d8a27b48bc248512f8b22001a08ec0a3023944ae11e82d2a24f08f412c4c33806630ca890c05f0486021288cc24703c11a7608e869d01b14456024852f039944460248026a20b18a42ff51038a760d72878c08303c6003c88350ef82e202b40734daf87d636ba86dd1450de1435616590d921be199a6e8c4c300de059a6e7c23d05b9373686e86629b8f065425c84e89b8713b429047498dd61d226e0c4ed23dd36f625c843a9b73189c2bf86409b6f17e489b4db5881a1b626d9c40d087536be18c836a9b5310ec2fa865a9b471d1c3ae4d9f8c1243f26cdc5f30cb5366631f85ed0a65363e12e86d104d91dce39487729b1305fc2714d878966103421e4d858c021c426c1c40d088135c6323865a9ad7160489b4d6580de0fa26b0c4e11abb05bc8894d5b84ba0b2413e4d578ef634d26aac34d0a693546053812a9a9b1b7c8a2922a9a9711843c1842a9a8f13ec2d24d4583260bf26a1c4b507a212726a0c4ff004d34f62da85c88f071ca43c186348e771cec69bc725085534d630886349a67090c16c4d2f8ef618d2694c3250a3d349e06884409a4b13fc27e80269a43103424e4d1d84a60212673c4a919cd345e92382e49a1b061c0424d0b88da1382683c17f09c93416066843c9a0311846764cfd8206058267dc4fb0a6533de91e863099eb095c2e64cf184be0ae2677c46f229133b691e863499d713bc2cf4ce787fe124a671c2432445337e02d808499bb00340e34cdb896a128a66cc311074644a266bc7530ded334e1ea83132215333e02281cc999b182c0e64cc98a021692662c4bd02cd244e0b880ad0255125e24b8912997f11dc2734cbb807a44120a3c0a702d2051c0954cb9825646ec059849c890312040eb43638a120d8a2a9c5530aae17fa18ec31d063617fa342c4bb07bd01561c3853f00aa1a140eb42ad84f246c415642f785ee196a65ac22b02b24782657c23d05e20962656d11d04e13296179865a993f13ec89b4c81847e096263dc4ed0a4931de11590e698e708ac32d4c7182f6317a355c19d03e21aac0df4c6f8b7a0212634c2bf0469318e05280e698c30fc41444c5f8496444262dc3f106dd315e27d85aa98a70fc48944c4f84be0aca626c4bf0879312601281cc988b09b43648c438dde0b8a339c0d9224619ca61fc22d0cb530ee8ff878a986f182432d468981b232043444c33884a030a617c17b09a130ae1888288984f12fc32d4c2387e6307e188836a8353071c0d485aa98370c441d28354983301041168c0782aa01c257ac24b05b51e6e1a190f9226d1e5e29783548e671ccc39f479586220d523c9c64f0f231bcc172478f8976065a18bc317062a17fa3c6c6d30d8d1aae35586ba8f13130c3c3c1550cb50a7e95591a6852f0a5c2f8829e8eff47641ae47778c2e485a205c40908151dd630491148ee315a48974769a1a22e3a3b3c04b19491d960288af489a70c14269475f808a071a3a6c3972255148e30185228a4b180c29242718c0e09c2137c60704dd09ce3038272885b181421644318c0a10c2217c605085d10ae302842a84db181c13646338c0218ca31bc6010c6d10a630284288a4f180c293451f8c06147a290c6030a411cde3bf87368e631dfc398470d8efe1c3236bc77f0dad1d1e3bf874c8e231e3c3b846c18f1e1b02338c7770ce11aae3bb86aa8cdb1e1c33646f58f0e1c42379c6f50de51b9637a86e48da3) (ReplayFast.packedGroup 6 0xe0483752c3a0ca0e5c83152bfa57e427c1cd90a2a57f0e441c990b8a57b0dec1c383852155364e6d0838d1b2549be1c2926e9083114c420526f87020e1c8614f438fa212ec96192bf070a0e047a187d124de4af483752c7a54a365a95fcf430fa249bc9618051258e0e5c95f9062a58f014495f9064a58749bc3e88f43257e4aea960c79924654afe25d92bd81f613a295dc051009639ac738837d1cdd4ad60958e1ca5670b4c73c52afa3ae3b22952c019001218343058354a4df4a947a1804b24de4ab60818e72a4df3d0c3e892a5009613749378103012e38a28fdd1fb0d294aae03e804f0096006435a92a9800a1ae2937cf43254a012c9374f8189523e02952c7d11e864a9426e808f00a2040c953cfab07023ea2952c051254a040c83352a58702040c83852a39cd20dd473752a18702429294fce97213e0e34858529d8bae09ba94bc77b252b1b247645291a5220e5c1cc90b8a52342c41cd90b49e873d0c028928d809637cc0498f3a9e871f44946838507023d0c7a084dd011e3c9a947c67b0ef14a360258def251a37ac0848df79bee0df46fa528d8096025c6fa52898cfe18c2943c3791d1549f627785ad0a4149ce27c8532a4df040c737526d89da147a2b2c6c904e515862b285ed0ac14996831926386f6415a3cbc01900121e5a7b6c52f0452072a765cecb1eda04f476b4ecb828204dc765525d9e9618da92ac3dd18e5493e3088662a4970f442d2524584560962389c7130789490e1639176a48301e400a9186a47b1dec709c6c904d91fb63f686369bd3384c6f58dd3027237a2709d23d1bb204f4709523d828204dc6eb523b837616c4293522fa41639aa913c051009639ac1bf8e74a44b01440258e3706fe38b290ec2590ba145c61fe9170a42f0aec12b8302a42b014490a8381071a3cda90ac051009637c66f983751be1482e1c0838d20a5482631382a50c813abe1c0837f1d5d481e1fe8428988b097462252038b0a0ef28f8c83308be21028f1cee104d945ee16182a0a1c70af47e84fe3889a1f2a7e8c6490edd3f2e31386409f870b248b28f9985c63e2637987a29f0b0afc03782369ba30afc6e84f839ee648aa7bec4f90ac51cce30f873322e13dee2fc85fd03691c56183837706b51bee1e283310df61c527bcc3f306d53dde8bf81e08243122c09040df8146037a3a2c3210bfd16e60f886bf0e8a16e27a8c76b0eae166a7a6c3c10b353d2e3bd874b0a3d1a8e35181449e8f11bc36c4f219dc209ba78bc5db04e13c561968f1389de147a2eac5d50bae3dda787c4bd09c910862ec84210a493bae1e883e68f5313e43d4434b857e01bc119433986720d2c0134d5785920b92632c46d1b0d30ee3038f98903b3b740d4c1a910262072424c06100be355a0d4c81303511ea62bb913683531ea40d48852901f084c77541a98352210a406c06100ba12dc25043e18c4a19020d4c1a90f6a01dc03a807307c2134416e880d05964132406c4c710911f9600e81e087c31ed47a487ab0c82190c25a806100b61f941d683e08fcb018402d801f001615fc1aa83e68f5701dc039806100ba17bc26b84a48353203c3d488150f6a203475e87ab023606a43f2480d8f6a018402e880d0962128c2f7884d88f2190a3d4c7a9101e204e25d92d28353018402d800b00be01747c18ec703da083440981a91ef11ea67b287b50f523d1c4268f4918763c3c63288489e1f180403a805b00be007402e84ab0236098c7c18ec71e9a084432786e5056a09e40f08f7e987731943d8484f832a0c0a426d2d30f523d1c25d84a704c6185c300806100be1ec441d84b510920ffc08d8c3b109e315c2d5884d09d616c48794c3b84c616bc61d473f8e7e1ca42144ebf898245ea759c4c307c9355e2f685aa8fe316d433247eb8e22355a3f3c5bb0b951f8e388877b0c6d1ea63da87e70fd63acc3d4805b0036002c02e87f10fc6034c05f81950fdf3c8478a81391d691f9e3da807500b6007402e8f490fde078425f87e70fca3d9403a807300ba046c7a68f7f04f20b747c447ed8ef61b2491547e78f520af475f47b585521f843da87e71dba1f9475992d304c6185c3f684bf0fd51fb63d48f0f08c21fb2787c7e3017e3ade13786d10f0a18d2759cebd0fe133467598eb705623342780c46908753bc62908ee18e9e1b323f3c7b50fce3b7615d8f169d93097413747b58f6a1efa762c05b00ba130475fc0cd02c93af615e805b00ba3f0a665c4b10cb5319625c92d28fa7451459047b59eca3d1c63287b50f4e1f4c75f8eb28fa71e9c1778f4b02361f3c25887d29097180416590e28f6b31947b282a90fc23d1c03a801d03c2081c030805b0016017c0f68ccb05da46f43da8c570b52072c2e385bb10960ac475e8ec18fae15ac3ed4ebd9e0208347f1484b840e007400581cb00ea078402d805d0f7a212c1068f0f1ef5212e75e8ec104f23b223dac8130f6a212c6688ebf897e47c2668c05b00ba334475b4ccb98ca196403a807319960b7417f484b896a212a665c20700b6002c00e82ef19960ac477881c71dc1332e103800b003a332a632cf651f96002c00e8c6505f20bbc76e8f4b1d8a3afc6668f129e9701d400e81e100be01747a58f7d1f0a09e43de4edd832a3b72778c20d04123bc2789c2f50cb53b7617a82ef05f201d400e81e1040e018402d800b00be)) (q (ReplayFast.packedGroup 6 0x42402587c90d0e0dcc9528109009638c46f183dd012a31cc73147b98e660bcc00c80c30212012c1ec87b9011a1f260448e308f73006439980c30212012c6f180971bb11ece10f82588f4b071c29a468780f601e4907800285e7019c00c804b05e64a3439980c30212025471542f380321ccc061810900ce38ac3d2804b05e61a1c0448dde8f4b012c00c80c30e66042471587a5012e3a2a3d2c0670096006479b85c70f664aac1ba8c510cb61e942b987d5065a12fc3e447b39d4e0dd474947a580ce00643d285430fb11e96027804b2596392a00cc43700ce030c39987d1097611b41bd8381021202443d28ecf0032023c7da401986e60dec1c087b9070e0c1400c800906aa1ecc0478fbe8f6701ec32d857304b20afc401883d017e1eb41ac87b2907b20e41ac883c90071ff41ac88029d9f023c7d247b9a54a36523d2c3050f921ee405f87a5011e0af467f865a9cbb105c2ff4733886e030c03380b706e601340258733070a0dec1c092c70fa212ec08781911cba024481f4e5d860a01e400a8c731e0e04ac7ca813d0f4938f60a081371d9d1cce0338fe30e65380e378880b8efa48ca399c437016e01340258733021d1e3e25d84e88e67030c0258ea100961ccc62a86c5011a02646f28e650f1e31ca399c04b05f20264732468b8d8a196a061c067086e012c00480171dae39bc1ba92271cd2026472e80c3005a00c46ed8f6d1c79030e0258ed706e610dc0268e03013a4aec737806706ea39a47d18453013239748f886910d161ccc913804f1c8e030c3cb8e3d033619bc1868e6d07b202346ed40c380960134701809d009e391c03c8419018604d4236819705e20a5c733827910153e8e3998ed700963e8c95d51f18e663b5c0258067257610dc0268e03013a33e47d1ce7309ba1f4276bc09100ce0e04817808f010e019c1c0804b025e014400492651ae63be495383dd0cb608ac60346ad8d5a06fa67cc45301b1019e0288cf900ce024c8314cf999f2019c21b80511dae3e8c920903d072e40ea7d1c10919f13b5e1b980511dae3e8a7d9cfb3071a0e4c85a4fb3a13a0e648514fa39f460be4028804b0d6e02dc03e807b00f200643c78fb30cb6171c8de83e5057e087c0cb81090f721e9405f87c918ca10f41ea85f90b4d3ece0288fb29f470be43c78fa29f670424948478f80f2130c3c74fa380a2012c35b837318e63b5e9528d9299f3019c02891f11f5249047d18ed700a233e402586b718e60f747d94ed780a2021c76b4fb39f660e347db52418122019a8f8c08f00cd214625e865a907f12d41f24819858e4b02399c437016e0134025810c8d130ff4399468780f64912033c04b00a210dc73592d525a20144025806702123a5a033c0790d12119441f868700ce12ec0cb82a910a11a1e025804d24a5019e025805118961adc32d804b00a201e400a82f5256a012c028804d1c12027406c86910d0e00240338de100e23a54115881880cf00b409e8067040e0b0241fc3730d1220fc8f8804b00a237840448e2ca3e306448f8483f898601440258c4b0d6e3a54639881981323982344c04b00a2013422e80b700f2005496b86891bc2206470e812d0292043a40cc0b725ae49043d6883f02362062920c04b00a201343448de108ba02dc087804b00a2312c35b87888d13012c028804d1c1202749208e1d0d124b8296bc45d1b0e20e296ac437009601440268e09013a013c7268e6b00f200543e892d51d2e117c25d84e925ae4b6473c92df0d221a2c96e92b5009601440268e09013a013c72692df0d221a2c96e91e700124b846f08c1900e2089471f82071cae066c93452e1805a04f406152dd809601440268e09013a04d40aa80c3005a378296cc2f500f601e416c52d78096014462586b721cd4b5602580511cd60424025805125a33a5404b8e2ca54744dc799c5f9088137de1a68f38886f37dc21b805100963ccc9518e6a9e6710dc6fb8f329c5701440258e2b1c620dd47164f3780a2012c79b8e871d2a0e2c74d4f37a42a3a441ba8ea49e673ccc79b52cb86ea39426efcde306ea377a946ce5f06ea398a943c3751c1948561bf92869e6f012c90a8df48ceb131403e8079009a012c00c80150c9219d435a918908a6134c41f4f2f898611026fbcf37071a3cbc6fb805120c6040c79d4f3780a210dc79790531bee040c79b4f3989f244da797c381086e01449328df7086e0dec1c081031e71197626487430d3110de21b8df702061972713c04f0096394404b8e269bd71bcc171465d9bd6012c32e843706e64a9494680871d760f7463980911e5d31ce03d8ca518e60962946c04b1be93d0e08481669bd73d0c1c084371bee012c08480971bd53d0e028928d086e3cce0818df69e6307b486b4def8cfe18da423c6d104e521066f78f3107023cca21bc04b1bee10dc7998e6f01fa023c7d544379e86211c21b804b1bee13141c08def01fa1394025804d1082380a423cdf700a23cc407e804b00a239ac0478fa8886f3d0c02884bb096a0f5c92092cb086e41844238f8ca597012c25a924107ae12ec7368e19108f122c4234437801237dc21b84c3002a0e040698f32a593185431a4df79e86131495d8df70fa203ec27352c38c663cf68ba826e9bef01446fb92c31e7a0e5c79d52c3870a0e047a04df780a2012c6fb8df2a577014495d92c3070a) (q (ReplayFast.packedGroup 6 0x4dfa9ddc403179d4ee69b091ad27594ede2d88710a76b06ec48e53b38cb20fa288fd11f1e254ec60c781668a1f143c87953af80920d529d6c5b70c32198a9d5c3ff23b134be12e876d1a5d4ea62638beaa74f063c0b053a589522a5a9d1c1eb04694e862c28644940716bc501539f8bc217942ae539da4ee4d229cdc3d507de17229ccc4bb09c14e5e2c2847b0c893dd67ba8430a72b0d642b7846327294bbe22f83fd25dd4e5631a878127271d4c2a253918376487e2768613243d4e3e12e86210cf527562d685af13a94e363098a4ea5ab13cc2db92d49a8314dc29983511a814e2e2b485d0a71316d498885cca70f16d49b853859dc209ca93bd2770ba14a0e94185d0a2e745cc2e54db9854e36e29c1c46108ca2e928ecc60523b14e063139376a6874d0c86c523d8c2206ec12e923d0c694476302911ca6ff05fc173537d88ca43629bdc5711e294de62bc9377854e19028a4c47522914dd62308aeaa6a3184c9a853738b6a17329b8c24d0b9d4dbe2bd85c8a6db0654271536b83764da612e826c8e8b0c7c3a24847908e193a9b3c57f0b91499e2b993530ac2173c6ff9266a6cb06dc9a95363837609ca190c02500220c829afc08326bd4d8627985b70b35363e6c7864ea6bf096496c535da5ba159a190c32106261e929adc0bf25e31754978535988c22a3a9abc5b714dd3b6e1648edaa6ab43ac31b535389f215cc29953518ad618ca86ad0d5085d4d3e3038cec8ee71dcc218534d928625142db91b0a6970ed401e83bca6930fbc2e247918f221e8a9a3c5ad0e2120ce00c8832a68b447c290534384ba48f29a0c10905393d4627785ad1ea14cfe915826f04ba2ada99ec56f13794cee08d88dea6731dc431a53378192009a8bad1750c6d4cd630d84c70d054cce04082daa663088c1f4532f80460f52693c4bf069e349a996c2bb186d2a96300860315494cae2318beea6530b1468b4837803220da993c01910494c961648d16a6470d3c1f4532182e60b6298fc11919e14c762619306a63700848c35319831e0bfa98bc0b704dd4c561a18d64a62705fc1725311849a0b9a93ad2750c694c3e2308bea99d716b4675530d8c3a0b24332530b83060212984c0b702320592983c19109c9030e279861301854c168a98c4ea3df181c8f7526f897649ba981c2c7246645368a68c4ea60348ac97fd17524654be61f7824525f14bf60d981a50a654bee15d825705460bea97cc205004a0f52405c80b0f3d2ea6230846517514bde76492f5a2aa19923d4c3430f514bce1929136a5e318d487ec77b0d921c8c87e52ef9ee610aa976d23d0c6d3b6e3658ec88ebb184476d875ca53b1c443b0877b228a4a7431952e78aea13e49734f398aea3ce2974c773085d38a631e8e28a5cf18942ae47718aca1dea3a6c7710e994b962638beca5c7131c8264d4b87fa352a970c5ad17114b7e00881cca5bb178432d52d987de1732631cc6302294b5e3cc8634a5ab0d642a252d18afe14ca2d0c4f30b6e1682965c2c716a14b1e1969132a57f16142e84d4b817e352a95ec3430a69352e30a8d4aa57701241f452b58da209ba955c4611e794a5e94b90d89e7b097405f8f3d21b14a9e308861b15294a963ab87a10cc9345e68b90d8a5230d44947c1c50a694a362c08343077149be0ca84e4a4cb18043028a8aa4a705a4042524186a20fa2913c711244b1dec9195215858e4802907c111075e04328f8c4311ee609ca416c019105946ce23e8110a32305a40cb514b8b6e2d2287ec42b21ab17741374fe3848a17327dfc2ab1aed3ed630e90d49f4b05e407347978ad61e5a22cc61508b1317e02d8c5e9f470e1c90a4f6da57a4afa78ac5ad1e293bae25a8eea9ec308f48d2469d81461a72780c4b91e0135962618d6495eb16b48a546a98592459233ac17b15e901f632481310046191c8dd808107aa05cc001407980f2012c02886b70c9201f433a84d90dcd152e2a586a89e9f00dc883449782ea125a573c24115cd3d2e1fa8f37848a021210cc1bb04313c3e23484e09db71df43194ed783263c3a767c1a303c13a9e11d81e69d27008400681cc9c7b0be40cb4e3983460792717c5fb0ac538ae2fe829c98c7318c08b4c2f87ea30ba713c04501a5116623083fd08b1389671e8edb1ee1383e25c843c9c1b0e047d94dff8c5213e42ae47719bfe1dc23a6cdff1d4a1d347554dffa4de4a4262fc04b18bd378e8d780dc9bbf103424f4d5182ea35426ecc5ff062e31ce2828026960718448c88662907b06ac58148038a0e0f3c2d247c990ae21ac0dd88588d6312f487e46a98bda17942f985f922fe075611d81e28383066c0ea81c10d521ac23dcc04300e11e5e30984ed1e9618ca0ebc4ed0ad6030e947863280cf150c0eb4019809a019c00c80c30f2e0e141c08f608f2f01340258e0f06fa3832399c4c302cd030e026801900961ccc70680c3009a012c08480971bfd1cce0338019009a030c1c08109011e3d3a343c4bf088110de25483ff08510bce33190df0c690066061873300320424713843700ce030c399801905e61ee434383730212027402587d108da200c71792250f920c343cb83591c4a00c4240c19b0901200e1798733018600643dc80970d0d1f261b9809d00fa01ec0258e2f244a0c343cb8e250062066c003870b0b2246cc1b083c71c7214e42c485c48d0f) (ReplayFast.packedGroup 6 0x1714124824b0006196c0ac8c07050b11f4087811705560a142c594af81c6043a055c0ab295e27ea7f1d0cb00de3f8c10054b7a96e1984a69ce7f012240d2a5bd04501324312061c6010185432e29785290ad201bc021805b0c16191c6a385ab0b7a16fc0fe80170986355432d808502b2301c0f585b51e9e529427284c52195529623e9425296e472e73880912061432e4058a0913ee275c12f94a4a137432c84d86612191406e13380269f23406c8008f551f22472c82654d185920b2c4ae47c580321f12870c24903c541468c18002a00b18448704f939f264074802905123963d5aa67c6630cd218645aa82c7172d0bce30882f2a99b2e342db8b8aa99752dc08b535796064b049ab82cb16254d5e56685b715952c4e58985b7162129c69ab8a70a99348cc9608779058e0b2486e8abb275a2ae28a5d14b1695531e5ab85b716a9531683a86612091530e82080911d515306092818302c152cea598664a97f13042088027019210f2a5ec56f126d52ee0b381650306461aa5cc4c5101552de15594b581ca043aa59d30d058e2ad20bec18302f952c60378eb2a5370b1c94d40ab8c6e02ac8c954af8c6e1dec3918437158a212c58554ad88ca2c62a55c2c705652f465e384c717a109a61348316a95310542514b07960e0b2c56054a7896e049425154a5858e0acc9288668a91f1b5c3cf40aba91e1dec1638723155e10dc55940a9815202ac2ff54a388f618fa577c61115dd3d0e2608f43087952860b682d8a93f130c1f3530596420b1c982549d84be097455a549b8c16526a8aad1552619526e15f90f78c8e43daa4cc4d7093d40ce83880992065525e5af8b8117162de4263835920cd4bfe97f8b20a92b105424f5493858e24caa48ca69098e299a405c80b249d523e1649192a8eb12f491c44238c22180c9de8423244d285ea3a910c941b285c23284611419285e50b846314152ea65d48ba108c62f327adcb5908c62da27acc32d223d10be135842e9c0f3d6c70383811eb152360dd94028fd300643f4459f83d6167aa45c0f9076d167e1e0859ea91313bc2cd5487885252161fe89a0a90718a42af548185920b8aa3fc3ff07fa2ddaa3ec1bb124151ee3cf930ca8f30e646184fefa08a3c341098feea293189c8a4547788ee0efa577c61b0c3a2bbaa3ac3ed19a551ce7c486648f230b243c8930ca8e3189423a946f8afa18faa36c47509d1341e2628d06a8d71ca49035469832212329ddc3ff2775519e5f58463287e2ed2987d30f17a91ba604f86e8a80350042904c738a0631caa32c34107bd2bd62d6860303761d848a2874715e9518e4cb8461134551862638a24a82f0c94a0b545f86761102a2ec5dd092114962d8852499db180c67652d78c224b5a3f5c5ad0c061faa292c60303761d843a3914504e609b405b85db0a4a1102768c5ad1da1516e1e083dea8b3097430e8736947b16c42d68a3c99db06ec67654578ad626da697c6171a5d2bd657a842504e528862d885ad14413b4631890eb1da1515631285790c81514e7b9842ea27b186c20184c7227a199aa28c06b0e65513e2c2941aa89b04640b0544b8552477aa24c4ed0ed94de63129378a88f130c61b4525864a1492a22c6a922ab45549b452a5a54a510a502c5b71409510e277859ca88306ec8f1d1e31da147ce3b584ef23e5436e86d826ea87f0d04a0c474587de1d141ea4f7784923ddaa1ed1370092071a870d0e10c6950ee1e0832507bd506e23d941a86730ce489b54398042009420b4cfd821233f2a1bc711286b1e7433152898c2a4a2489941ef833a19c435d81ee9a03185468051058c1613e48824ced8c9e1b4413685d719d950ae4cd856f1305502631b8def281250aaa19c6170c262b82a18c4ff038d4906261806b248137be6f7842ca85f097430b827aa85b12a4600542b8ef61e1439186f3085212a41728b80a85312a45c050bb9e9e0432609cbbb182a2fc460983590b6e42eaa13c3c907bd5096a1393832849509e5e38bd908c62e72a12cbbb08be2fc23d2c025002213f43d2542382da05823f1c6010fc5508602e805b02c9507e30b861515854546303915083ff08e40ff541d88e6506e1548644a8171304a055419898203342388442a76303349d8531787f6177498b534f8c2a118c9a74f999f321992a0bc3fb08755056263924ea827158c2af941187e644a2a07d30d05923e6298bd3170881503688d81c6a81711cc9fe5409816e05fc0b054078c2e4d3aa02d1e10771500e91990ed0ef6176c70954018bae478a9ffc58507694ff60668442a7f73b846e14d8f8b62363a9fcc90f0b62221a9fbc56925074a0c2e453f58376249a9f9c62708e645ba6c7c1bb1b1d4fc631485050bfd00fe01f8070a7df131c5f853ed980212ac48653eb897e01ac99153e9913212ac54b53e78c0233b29f2c57112e14f8e0dd8924a7c312fc9efc0cd088133de3008cf6a7bb47841f453db872a0e3c1c1909ca7534ea45fd53d9864a4ef29ebd0eb0c611d762b7875d26c14f5630087eaa7a7359c88553d189f215cc89b53cf8e3615829e6c4f327294f2e2318beaa70b4e1457a53c98b5a16bc4424a038b5a280a9e3c3ef0b9d4f163148dd89b1f181c6c753c3859244028d6c5b726c246b48d8467d8cfa18ca9e0c5af277148362da920ca77f0b2462253bd8b5a459c789537f849a))))) (q (q (q (ReplayFast.packedGroup 6 0xf2402c824d0b8e096432d807f047a054460c94991b5e125423e82950dd2409c0fa90c1216e42a4589837516cd07d623e866103ea0ac47cb429588fa0a543c382e2852b11f47a782c703ea3aa40478fc083eb11f47a780630cc227c48628ead215a0e3414a40599b5e0f042b48041038e068c0cc927b096e192423f8f4f2076432c24d847d03ea016416194cd2326260202ccf4f00b2534a374d093211a421c1ba8b5e80b33d3c09a865b02b2472c155827500b240540488e5880b301643748f8701323e52374c2b10dd1016679680591e3907d623e81f50d4217323c3c6f10efa34d460946a1849617120fac5690f0e04d40fa9093013240d20fac2c71ee227c408f86a1250a2c745a692330ef61d6c81081f5169216bc9b04f719f0e0b847b85021a04640841ba9024a19712dc32490caa07736bc1e081b7098a11f426b916d00fe05bc7d785c522962c4c81d8a08a29711f41638c1322960bca822c4b707bd1e96015883328121e9402d860b0a6a17e427f806b208a0f2401385f9096e049c24f85fb09ae05e406280b4a08b12dc3249045094540ae588856f1609409e8158661204d05aea6289f88247048c0b0816b0169502698287a500de00aca044a71971e48cc53892cc990f321c51154a59642452a6adc61d1ab5502626183df26be0f529e0c17b09aa020c16c53578e8a0f7a982c06f0056182c27d8535226e499c26183cb26094c8616382e4a60b01043238f4f00b6071c93d80170b4e16fc2e3865b010a056460c94a4a4cf13ec6a385ab034a53623d2c06f00561e922cdc4f30b5e166a7d7ce7f011e3eba8c1c5af0eb940ee5cc93c1172d40e6308923321be52ca731ce6320720dec81d4e9786f23a5a887cf790b9d412e825907ba0ee198483d50178bd633f407b91b523120a8403f91cc8f1b4da43c68d5a9fbb199c16394c69f4b049424f4b138c6e0bcc538c77b14e21b245908b129bd71e743cf87230efa34d4a5b4d33a98a247a643cb7516662f8c5458aa983da4c12015c06f005615cc9a98043038e487401280830b8644a4933495b8bde504a055c6291fc617fa015c0ab040e00ac2e8894ba4ee096214ac2851a6a2eea142c77b0f0a1b04379821b0b5e2d9492b8b2283830b1c556402b8156081c0218f4f00b6182c294852f0056096426183d9069a0cf403d807f010608e411d92a90cb605440ac8c07038213946f582ab021a13647d2841519b507060218f4f00b60a12015c3d90156081c01585cd0b6a12f429785290ad2010c02d860b1f5a054460384e509d213141fa845d1606070462b85c500f601fc124824b067a37ac1558295051753444ad41c1897a02ac10384e908ba13941fa84c520a216d4192805b0c160a2c1228017004200941a68085099a105c0d8860f0cc61e7439194b680570f641a6802a81675344643402b81660aac16a852f0ad202ac7a7850b284a11f45548fdd1ce2412c0f591d100563ffca6881c112962524981895a93e753249ab4295a02e3f5c104902c8517080ca6c8d4681670d34294804300b6182c059804f067a3f8c261828b052a460c12385ff26420b640f1817b0042128420b428b8006010c055820701660cf4261805b009e3f8c5738c570a5e14a4192860b08fa50945548d33051e0a342ff83fb05162d341638b8e851715a47a790191bde02dc08781551f5a0a2c4f9501992e63f7e16389609a6740d47ef8209203d2aae5ba82c716650a2e8a582c729990a0631b877b0e464b344cb8437155502ce80c805b008602ac294852f040e0cf48c184c308fa45b4a12836d058615a41928f4f0c1634cc62b8aa910660a0414581b50bfe009c1fd8415221e02cca5781551f5a530c5e89409182534ce7a7860b1a6646640b694a51a8e05647d65183a3061732a5bc9b3086e267a80cc043015611f4261833d0a5e14a41038f4f00b64064a5b88331fc606d401380c501c652bc15081490bde02d2a5bd425040e0804041807f048a3d3c26b94b7298540667a7805b0c16351c2de85bf1f5a53640ac8c07002e52940424aa9a0623f7410490188b1729840f68aa8815701bc2c58259047e02ac2e454c5a9b624ba863d0bd1d5e431aa54d4c520e11fa61bf83991cd502ae7a7806f0086162c1ec825904764aa411c8c57010601fc03d833d069a130c126832500b6182c2b485290a5e196c0a88159180e1fa427284e91bd6117426294a9004e3dec25180ab14123f0c4f34deb9fc606d4a5480268fd30f6426184d70942010c1928f4f00b6535401381b504ca0aac08b845d146e02ae40c923301561e143f486611bd5162e2c585d0a9b715bc49554d98b5616fc0fe54d789f616ac93c85328b170f642c550cb893e41160a8865a90332064179501b849206d27f1c26520353eb6828865a8b17162c2e649f3a08a024475648198fd220644f94a0582f204524f9c9f30b6e27d23f4ca05140d162e03787e91fc6432c29785290ad2010c02d860b0b6a130c6aa833d0b16414432d8151180e13941fa85c500fe0924a548027036a09947d654a9a95213627d6c91b1232212c497458b8086130c7a7858b010602041fa82d90006196c0a88159180e1284a6b802108fa509420b94d903ce45fc1478e71011e3eb2a6cc47d036a09941558116a9af1fa40218f4f00b6009ca6ac47d022e52bc155458b8086130c3f48f4f00b6) (ReplayFast.packedGroup 6 0x460c4b842118d36000c589868e82d700b42e884c300560f941e8875f0ad200b4261802b0b9a16d41f483250501053e2618f1e829720b400c8437106101ee03a825880ab01ec12c402d8ebe3e4c261802b00aa4f449a98351038e005c0164055898600ac1f280550ebe252a02ac75f0d820c8435a8f9307aa01841e08c8100aa3f04644824d098600ac305856907d249041928cbb0a5214bc31b87850de60b9c0bf82e30ef61c8c4199481058e052c7f184d71fba11f483d8027036a0a34147810f0bfe02dc1fd842d1fbd052e4f982ab13b22ae45568abb0cc23bfc80e82110eb901563af8f93098600ac993814b005b0f949a993d106a2071c0d18199003a15cc0d38c7d16fe0cf427c86c10c160f5435a93cf0b6a0bcc32d84c512b6127c9e28dd902d6053c155855708fa3ffc77d90651e6a39c4016805482d74f14155847d20f1052e600802b107e1d7c69a877b0eb630047c98c81264e3f0436091271912130c01583c100c20c847d6816b1f5e4b14324860b07d2490432d852f0296135c7ee849f1ef6009a0b5d02b02d625fc4be81ed0b413ebe26b909b021241f48408661209d3eb63af8c010c9232042e48c011f261d7c261802b0c1615a42b985c707ca0fa49208321064a14a42978cbb0c6e1dec3918061264e3f04360912719123eb47f1847d09ae3f7401381b520960a3c14685ff021e0fec05b8faf085a40627eec12729293f0611c82009f5b2c34a66884b158d30063af86c11f26130c0158c0107c93e5e32d925b02c53e5626b84a09f27130c01583e507d20c941e88f71049a34d43bd87850e461bcc17182c712c210dc59f4f91847208fc2d34f8789f64d4c2dd91970b4d3dc63af89789e5b07b41594e5989f6396278ed02d1dea084c7eb4e598a66535c6d4c049226d366e2b987e699bb4e0ca154c8980fe0962609c5c71a8d302696c8c0186420f525bad1a91912082c34a475f857a00ac3058b750986196c3af8257238e4c623afc18f0ebd2e660d282028ebf0af40b1816702e21d7a0d3c5fb034e50f25cbc173230d2dfe0108cdc96eb0af4015860b0986196c2f98535031e01e603c816302ce01740b880a72336011c0018b458626009a3d2c6a1049647f20adc09d01b1054e12b8236805700ac15e860b02b6130432d85f31aaa00ac0ad8f4f0c160af4260865b0f4a054c975415b8056056c2618b4496ab090c102458b8b16275a5a2c2bd1e9e182c32d85f3025e14d41ec800305da04ce17781329627191c8cc91fa82b700ac15e8f4f0c16056c25e819310a204bc3d28a71820613a241bc59703e1056e01582bd1e9e182c41b815b0cb604bc08194250d8920de01584c30f4b010415e860b0cb61e9403781c68f4b0af49d38171804a00843249187236a020402cc6b5000500ae02c80cd02e20164260802b0d9711b4221449b84da2c8412e8abc82e3016401586cb093605c42fe93e0893713043058d9b0a6905c6037927b00821b2c02c84c100564f4430581c70042009427f81a3226e20dc58981710b4e1e920b8c4c11e9e05240a691870882110c0b981710bde126c08647a58c1600ac02c8041038e2c4c9e884c10d96009427f9137036e3d3c5a282c327822d542b493d10c1629c43d293ef0dce196a5aac56924661e1437982c3278213041b68b55019a33f40b09313292d2d165a28041038e2c4c0d1927b098204d42678b55019a33f4517816101e23e425a2c041038e2c4c2608025106e15a40d1927b16892d562608da8968b48cc3c286f3098204d4267836d168a033467e816102fe03c47c98f910cc20b94a4b4b4589824ff2589c4c1081a4f7a41bc5c71f5a196c96c86b48d970164260802b27a2182c3298159057e110422185ef0bf217f4206840f08ba14d489b836d0082071c93d856903461b2c2d385b50b8e20dc1619193137520de267849b20660a6441b8a2fa7de300241bc4cf2072525a365d3570d960f7a3d2ca9d145e2d145548c088d970f542e686c18106096224dc49b05550a162328bac82a31b2c136405980b212f40a8845d2471054602c84bd00564f4430582850a6a14dc2f984fd09fe13ec428815102b2055436087a489131b743b6848905691e96272911707bd0a160378041038e009414247878c0e4992360c5f9097a127c262806b09d217ec2fc8f4f00b61b0441b8027016a03dc07182d505161ba6733808f1f4d1b062b485ed0bf627cc960880b058616d42e6854b0d130a6424dc0f705410a1602c84bd00de00ac9e88f4f0c1601040e3802109fe069c89b856909361b040208c1909ca131432981c7004249ec0db8417050a446c2d3860f0b6a2c0c34446c1897a214409786c5202e0aaa142c041038e06dc03186531832446c272860f098a0a1224dc0410ad2071c0db84bd00c61924428815118321394262849b0bde1b0224dc6490936446a360c4a30c1e0f4414246898cc61e7436086c916662c845454285850a2c4c5b38a7317322c545cb8b7516fe181c12f84f30d110a161428c870d823f7433146c18f3a1e7c36487310d822c844a346c1967a2d548b88b24850b48cc40c92c105e61dec3bc82c70b6a1b0439685cd049a0a1410d85af16762d4c8b88b30893712541ef4295848e078a0fac149029a045a02cd425260a502425b864900de00ac9e8860b0f4a06dc02081c724f613fc89b8569208a)) (q (ReplayFast.packedGroup 6 0x2c46823853f1fe92b2e58882cb15954c6612282048db7435c16286daa15f12fc22150119f12355a806c605095a1c42792c46b0c7d3b4e769900d0a764042769c53f0a7a42ba75cced31d713c6600891069da73c9409c8f189d8f3b4c09b8ec69ed304f47b453139382251c0dd892ea60f00eca0647e58fca0212147c1e703c60a3c8bf40d9814603628bcc4b922f14c1615e81629e8b3d141c08f3e825b11fc096459380fa164a97cc6170c2a2b4297ac3c109394b2625c9264a533098c15a527b82ea04aa932c46d09d109a6012802304d1496e01d91370399090627c85750a6506ae0d5824103c147ee1f58319051147d61e88cdaa3e709240f351dda806174ca0051cb817e46fe25692f08cff19fc9644d2f8c0e34ba8dac3fd0c0e34bc28893429e1f12e4787519b898a3f0a8ccc6130b6e198a8c1d1dd0ccd452e25f83e899af335c2a251278a02157a882d2d90b7a169286dc18905a20c02865c7530f4143262da8cf4a18b12ac388502189de1d3c3ab90210a41430615d9298a15b180c8f9478d8c3a1e320b4c169025542a60b691bea137017c02d82310f6d1c56226871486b70c341ad41b3840207f40d985a4a1030c1c1bb8425066141ee27d85a6a08341043774ddf8966377a825c05100960d041db5045a4361b743779320a0870274203845680cf066c0334d0589823412820c6dd206940ee25a849ea07302fc764503584be0ad2819c37b214d40c61a38d6aa05712b42185029a61a523c89a5027809e01342fd85ed0539409612f867aa0471b2412f867b0e22129c98b50219faa06dc0f5822ea03f095c2e8501d84ae172a80dc05100964a3280bc629005a17ec1504f339e6614d280ac17b05b9404e0d882049fdf156c8704feb80de527a7efc4bb28d93f762d694889fab16b4a214fcd897e5192789c5a325f136ce2d68f1298bf05ec62f4aa5896636ca426c60715491dfe31382a71099075e30181d680cf150c3bf80669f93180c9db47738c0a1dca7d7c25101093eb625d84e49f2702fc9154f9188da383a7b8c46d26d93db686d93208f331e6431b4f5b846e08d412882049e6b169c5738566830f1384274818722253c7602d806107cd3c2e02e806109453a5e7b68e8d1d2e3aaa77fd0c9216e0e1c7544efb858a0b8a779c5c30b9d3bb627e833f226d37ae25493aa96c72d8c2db8b649bb347040014d338bf617b414d45598ab217fa662c2bd03263312643c4c509c530260bd82d8805b18a42b1402b805600b42608818980313fc0e1853297334bf41024b758b76170c1024b4588fa0452428c2bf1e3d1a2e0b49186805b130c01583e9005a00ac5a284c3057e182c345819100f22142345cc7d09860afc23e94250d152d1626182bf0c162c4c3ae8351220e2964010865b0c9201e409780fb29752c4e11a82370a6a094c27f84fb0409296611a823704a608123afc4f323e9168616392f51641015614885fe805b0154016845d28e9126e2df8f910b9910b62df85a6850307b410b41a7898a3624172414b9eb611842328b5a80ab130c0158819284a00b6261875f0056182c016814b0b424f449a9857309f20c9402481b710260d3419e910d0b92174493b935f0b6a01546868cd30d6a13945bf81c7034e131424a84990346504c9e2815d0c1e02dc1798c87286a1b24391849b085a0ff454a414b805a130c3af802b0296442c8868325069a0f049af8cd3260e131424c8281125e29642d789c694b327149dc89c68503184431a82f30ef21e142da90dd0de617242e691770ad2093414082e7058e05fc0ae80b712c237bc2ee83fd1d6e29622f1c69b16ea178a407c25f0aad052e261802b103200b4015910b005a13ec261875f00560c9488683d10296251c4c0896f058e27146f594b723621c842da91ff101d052e88683cb07a2204c30886350ef61c8c0a58b45162617325a2c5b50b7e0bcc6869194962744341e583d1102613ec6448f911a1a136427249f3886e27fa4ecc20905c5256e1a693d0929716ec2d348338412313a416c5b5098a19a2016c02d098600ac40cc34d07d1203e2d3880d83d6313a3aec6471e3d168627d93530ae616ec93385a715ce4f3a2cdd027203d00b601689ba8643404c4078fc8851b4c6c0fe416b80c22d12016c28d02d600b43af84c30056166c1f2935327a20d440e381a3034e0cf427c83210c92256c88282ab08fa40c40458efa8b371d74699875f1a6a1dec364828d02d600b4015847d0b3606dc2d0880d14d62c8481545a19a6a1de486e877b0d921682406c2c7169215bc58e475d8ebe34d43c286f3051a05ac016802b08fa3c2c3ae8a0113e20224990459b8b3614ca3aed0431e16084c1058fed173240a2190c321278e0f522cdc4ff0406166c80a8ef3041a3f52146c02d051a13149b982f2851b130c01583e5098600ac14683e88b434014a52934c8b37166c10482131dd9166e772820b1f990a3614683c90ae60c841e084c31fba20347b8875f02d620cc2b4802d00560d44294852f004e16842cd8fe308fa1d7440c86611fde329c80d85c490333fac784821320811d769b990048b3718dc3bd875b05aa27cc1558f1d05920b1c3308abb0b362ae22d0c5690b9a16d465385c5232609242d08fe30369168616482c713b10a36261802b051a0f922abc2c705690a360b5802d18110a0640c897f12fa) (q (ReplayFast.packedGroup 6 0x18fc3ed860f0a7a4f120aec49102b9134602d80871dd1124605b87bd0f86004c039807700ea1f942b487bb04ba09bc36390dd0da64c3489a85b50a7a15843ed415d8f7a1f0c009807300ee01d43f2805b00ba15a40ae817f0f76097430e94d10f7e0b949e286f10b6a1b5c2b091350a7a1f6a21cc07700e63d2423584d081470f142b48641014601cc03b84d900ea0b6c3e187bd0f7e1f3c3e682c525c50f162b4920910390d862018490800300042b493810fc10006000856906c20f1400587a9220d0f1640e807700ea01cc00982d30fca3df431288150556395c41543618002500403b93f682431b249b4411d9d963ae2000c001023a1f8208fc5f11c5d04760058569220e456c23d8849292e1722051c06100ba17bc3d584b10945000600087db014600043da85690a7e1f8403a8073003a482416c81e30f7e3a7472440a380021ed408e853f023e0484051885483d30aa432040a380ea01cc16e80a28243018402f85a8823f204430e807500e6016c2da82dd103a20a440f82c9278a02246ee411d80ea00740f4807300be01747228e1505ba392440e82b1102e0b2440340df80c2017c2d540a39eca01d400e81e900ee017c2c485c50146037c08e853f10220b2c40f411d9c8a165c72940df9caa165c74240a380ea00740f480611cf6382c7278ed304f22042000c07500e60004051862905b9028e000807500e615a416e93771bc1019621c835480031ed4030805b00be01743f092b31eca3814a3880a31bfa37547008e111c16122c18683c509160ac438c8717250a1a7c090811f00ca000493440a38ad24acc95c8f651c0a14e402d805f00ba028c6f38e231cb60ac406f870323920474044813d1c6a03ec6fc40df80c23a7c186801f001615a41b0835d089a0dcc1bc8eff1d1e11cc1aa40a38c4a14e4030801f0016114c06f80a306c20d7c18383731d120d547928842814701740308e1f01461c1c8918cf881bf14e402d805d23a61c0c8e480df0e26375c15880a30241037e8e987072246114c02f805d1c2e028c06f82cb1c391c4e29c805d0e2602347104e058a72018402e8e7b1c3651c470287131d0151c6030805b0c4a007c0058569293251c4792835507c5526603b807309ad1c4e186848b0e26474a95cc6250ad21902959c62523d315a49bb4e9d858e1f0a72bc2c91ccd387602f805d1c2e380472d91d3257204823dace9d0f6a378640988528f6b15a43128641054e14e43da8075003a0784726800b2932017c72b8de123d247526f0c05f1cae067c02e8e1d00b6378403a8073041a49a49594e9d8ad21f6c3f08e9d0fae15b403a8073003600740f187c71c9a0a9c07387bd1c1209e473c941b05b53a762b4864100ee01d400e88490c4e17140f48e9d0a7a3932a4cc1cd1c7d525e03b80750e3a1712a46d1ed0ba11dc63b892329e6712fc1a68f32a56b36cc9de87510bae4ad245dc8bb095a2caaa44c023082649ee66d927b09394f5e9eb8db2a8e751cc25584a9116d51ce45c84ad165150d61e484cb093950363248b42a803017c0308c56a51f0d4c9474bff89fe070c6aa490b921612ac5ff53c5858e51cc99050eb84c202e4137454ba3a2152c2d35041a0824c82840c60b29111ffe62e87ff1b7d384e87585229b6313146a14d5f8796169247bc0bf10b51ffe1c08daa8f5f1d2c3d6ce130bb6148a38fc65507d102ee05d89a28837024c0488d5e83434b142af41878336068413640bb81761174a4681910f5a061ca009081084a106c23280bf278a503446c87af286a23da06dc61723ae4da205dd48d032a061c22e80b70c121834a4b80bb05562a0454a842508ca526453b40bb84ea525c22e948d03221eb40c380b70c1218345408a950ffe22542128465017629dca4c81050f96036c62380931b29036e1d2871f01b6024c6d040db812632f406d86990e160d6c6d8808707b231e238fcc51184a036c1fcc6990e3e0fe2a4cc1131ada0ec46be5497a91a03bc0768c41292b024c6b9548da91a117432a84e9151d31260248c4906a9523e9fa89b4a91b420405f8655291a500423288d9091a1ff2a46c0b708ba061ca46860b1ba2510c9fa8beaa91b195422e84e90c1618245f58bf123ba16c46e88a24a91308a40e4546d8bb609b2a32c2ff0555510e32a84e8a87b18344cb54358af61f2aa06c4ed0c2618cc0eb877b04d61d2c29151aba356147aa04cb9d017e2372448ca551122046c53c54018c1250029e2c60b278a2a42216c5e50859500e05f88e4a23f16b488f5401952a18243068bcf017e23ea9fec90d017e2f629efc46517a91e56305860d0f294f1e0409112954f02fc55353c5817e23d23e5c6551ac1061e2b4845d0caa42043e5893b0f9a02fc4328187134535866b084e8a78302fc43450818c1a264a5e3c033210120e632a85e700ee3c2c26847fd8c1a23cc54780bf178d1eb630688390f5a02fc3fe53b9817e23226d3c44d0896369a9dbc62905410ae612f81ed057147ce8f98ea70b954eae2569150a2bf183415f915e863f0c7c24a83d4a74f02a40135383816e48ac22e91749aa3336c6a8849c9c8339041c28fe4a6db12fc1a6843aa6bf194c1178210a6af18442d8948ca69b183432484b30cb54c9e02c831300053fd6023843a9ed30b2c13182b2929714044a54ec79fea3da4763531b8b7633227fac1411d8d) (ReplayFast.packedGroup 6 0x3740c5819102d242a415092c509c20fc415683f882d33244641867902d2321233cc19d04ea49ac348869723ce19e4934880881bb5254304825701de042407d82ab04ea1fcc11087dd040e201c6508c91190602b40ce80dd026a0524642926b0d3a1a5c15886791013325c14391a7191d037671e919102da321406e8c970d22479c9344807a92a182412b80ef02120aac13a87f304421f74103809b1aa633040ce809d01ae1a448f3806f1c7a46440b68ce124d2362a3f9c0930fe51ff66b98109011233fa3eec0930fba1fce0438c788fbb08a40498d1a8e17011c06946998a7e343a1aec60b0cae3474958805b1ed5019e1ae869901f6019c049808f19fd1a66a4a806686bb019c1ae8093011e33fc0848d7286bb0d7403383f9812636ea1afc6091f7d0d76033825308ba005400d865501c213a427091a307e2525407782ad01263272156c0bb012636842268cbc813702b405d40678c163a4c006802104a60fe488383730136171c3b2857b076632ec0f180670caa0414246819b81c2048e6dd80971a0503864d180ad8c1250f423089ba80cf344c6b68d811ade34ac1838066813700341fc910704ae182c7498015003617942f086090c1a094c2e480ad0b820214070809b0246158c0cd83a707520aac6898d6d1aee146c4cc89c108c22692091c5c901c2005400d80210caa17842f486570bce156c59b82ad0f960d7414d80ff0fba048c403835f198232846e284530ff90d7e4d1844d0892330a1aec021166e005400d8c71050e268c6588d6f08a635e2156c0e10bc217a42f3810b02020a6c0b980b4813714e41b9809b0fae331c13a80d70d321c2c0cd855b1b560d7c1ae844d060e37241d78d9c833717842f485e7276e0a740b980ff016902b612b825307f2172400a801b004217842f481e3015a1f5c07182a1053a331c63880ff0216372c6518dc9089602ea056c2530042078c2e4860b1d26008c15680ad1a1e14fc3e38d18815b0ab4129802103c6095c1fc85e10bd21fcc3fa80ad01c6042c14e40ad84ae094c01081e3055a0fe43f987f50b92005400d85e10bd21f2c05682a1053a31c407f88070a7e32ac69c8c8f033602ea403ccb71b4a326c6d380ba8feb18241558d6f0a7e34aa3f9c5c900461f1a156c5c900460ab43e3c3f305110ab61fc860b1d260ab43e3810b1a251f1e3058e93055a34641fc801500361f2c68f80ad195211344d342ad87f2005400d82ad0f9626da156c00d220e182c1d7810b01ea04043ee8d6d1af232c46b7851b08a62fca056c0e901e603b40568dd119aa33cc64a813710d1066e2e480150036114c2268dc51a72444c63881750336362c1568ce08a7714ec29e853f1b5914ee69f853b1a610fe61fc8c508aa311845d343f98aa2095c3f280e3184a09d404d83f901ad15463f08257001a1f9407180230c1617842f486090c1a0dcc3e383550b0e311c1ba8389189631542a893408fcb18241558c408fc3025c61647dd802a006c2f485e7222605e40ba80b48faf18241558d7c8f8f1f1c1c58389071a372462e810b1af91f1e1b987c71e9e1f5c3ca8d9d0732311a3cac0430f291f5e3ff837f0732312a3e3c5c906e6195430586570c1a094c3eb87c707ca08d42d1831306aa003c10247d79b3a0e641ca8c471b2e042c6b647c78caa182c306804907ca1efe18983548f7716ec89347b59d4e06ac4a547b38316139a39dc3ff0e76123a383c5b1065a27ca26ac2c705922ad2095c4d500e60212058c0b10255070616481c0803324d49da897a8017191c304800b0cb612ec25a84ce801700642e485bd24ee002c31f8849234617bc32c84e9099e135c0ba91f4801711e40059139099d165e53d922b1639002e2e485bd24ee0064005859702ea02122cbc707096a1c1c1e892770ba2191c2cb8c368f4f0a9c14b443987020dd4748400b8016007ca00843906a91c5e01e91068e270e2c858470788f2133a2cbc4a30bde17e432085ab05521eca248c00f004a0d5200cc019092115767518387216512463e88647092212ec61b44918ba212443e8864708f2196412686090c7e19143138ca510123f0c41244918fa2124423c863e892313142f78d43003220bc2638830800300042ae85970e0e1ed431687db0f864d4c0db87bb0f7e485408d87a7092200aa383cedd0aba165c005801d038e4d4c3ed4597800215742b784910f8d15763dd80010fae017c2ae894b0fba165c3db85710f8e1ed4383856b0e2601846768af50e2d1f3625e94688e3306ec554470780c212a438387179f9a1c5a389c05f0b5a16c43fa894b0fe5165e38c80010fae15c43e38001040e1f5c300800b00be00740e6855d2136165c4a5824d0e261f743df85ad058e44023dac7cf096a204c03947b187fa118421547ab817e4eaa38ccedd0f851c4e0308fcd0e2612b438bc81310751c4e40987b08e0f204c41a4703868e36dc780469f897e0d3478e459780b6017c634455d9d820002268d0110d511246030805b06860f8a000c0011bc101ce03b807300c201747ca4001800201dc00f8289000201dc030805b0e3a33641f143c58c063d42169c5f10bf615720aec4770779028e12f8f6c802715a41c38fb2800300043f080130c4e47a2009c7bf00ea0f1403982d31eca1f0c3de82c5014605743d3801300ee1f942b484d1092233440bf81090e3a)))) (q (q (ReplayFast.packedGroup 6 0x3a2a717d29f1c5e0e441c48e949c5f42741cb8e869c4748bc8314c9b8bda17ec2f98c9a9c4303440648c729c3f3d1c2f78cee8b07160c1a191370bda528a70ec34d1dda44dc2fc84ff1e5e349c99b4e1b8afe482270bc1e3239e13fc29941a5834a4c6270ac2572502054a708c62525ce3df493982491d9d382e2388db49c0b0af49a64ca3857a328a21fc0cf069210fa0dac1dd0369380630d82c724ae3e243334dfd866e10ea6fcc4bd228d379e05b944c9bc718049134de18c4a45f268bc2c5253204dc68b4ddd82fe093493a4dd789723dc26ead2472641374e1e086849b9713b42b68544961f0aec5874db7817e40aa6d6c355008644326d5c797064a4d443bd90230ef10f9e25a83cd067a0f9a6d3c5ad0b62281a6c5c6030c0a2e7a6c0d319046135e627d802b1ad70d0c6b54d6d897e10ea032c04700c9354e5bf8e269a9b097c1384d4585360a7412387ee9a7f046c94c4d378c0a34da69dd16104f534e630b8d318c0248fa687c2cb13ed33fe131876c885f1c8c303842f0ed933ce303876b0c9e1d3c3688cf299f316c40dd874b0d9233cea3685208fe313ac2e987f10b4d33b640f85f923e933867618d3499ab450c3fa4cd186c616aa00bc01719a1013e0129412802f05ec1fa84d7049605ec66a8ce119da0af40b380170b8e13a40818302802f05ec1fa84d900a2013c00b82bd02f6092c1fa849905ba0a8c1819027005a1a8412b94d899db092c6044ce1a60a0b6266ac4b7097a30ba668c17b049631c402e82d9260a3af425b91b6867317ec13382650671331e276861f0bbd330e20683d11aa21102660c5ad1eb132f61a18536996f15ac30991f6856b45dc3ce86dd0e72517415a4cab87da30a2105c06304160c8218ec31d225132a61f484b507aa0f8a651c2a323bd16762ce8f670565327615d934c99370c741b64c97a5362b0a648c4cd01dd323e01281fd040609144014c858a12207a641c021001a072a34ed1310d3a252a637c74b0d923c5c2904c6d8c0e4402634c5bf18dd31661a78686989716ec9b74c47808a00ec0894c35846208dc32c8f1307c930b61f483e518530c4c1ea48db895a236a612c06107da468a5ecc65905f92e9e2f785fd05352e4e15e8d44961f095c17d4691809e1a42565c1190562128c1e091ac957312b405f8f83086127ce1a090ae90ab0d1c21f85f91ad521262da907a908716d480e483b84fa112c8b2483983da3da241ac5b522e520c63d4802a905f15c4293482582f6135a40fc3d10b55205ea168bd8902b17ec2f682989023092c8d24809a27e0962403d1ed098644fc92647f5857a0bfa1e1c30907851fce1f19131096a0fa2348c1a30d211fbe8bf81e28fcb13ec29a47dd88fe13622acd03b07a902be2aa855880ab099c057805483b309e46f181d88cdf3aec33780971d6119be75d866f0126374a34ec5010b46157a34bc4b90881039e0bb80e6878f0c241e34691862e444233cc3f30b910c7e1f6831e874f0e9c38b466f820a3ad21d7cd4d20690d7e1af92a11d190d7e1ba837b1d410d7676387ee86334b2c5c9430796de0b1c59642ad855a2b241658b0e855b0b241638ab685132b2c16482c7157107ce56382cb161903be25b8fa481bb130c1ef402f81ba00bc0f98c2d055a03ec08480ef1842315461280bb089a112c6258c5900a20a22156c0dd03e6310214fc5870b9107ce017860904ae0a7c1558cf303e6041c1af41f384ae182414f82ab005e33cc0768cb103e6325402580bb089a112c6b78d79051305bc144429f805e0ab4082810b053e340a156c02f19e60ab40838d76855b07cc64a802f19e6012c05d80ed005e33cc2f085e919620a6c226844b02da35bc6bc828987e20d720f9c02f01fe03e46794067860e440a017c2570c1200bc13a82ab012e35ca017c0dd0cf20ab4080806705120ab408583190cae07cc0d58b371962344c64a82350332027401780311e9e1a441d483af0cde35bc1838d6c83e7019c14482ad02160c6402786550bc217a414d81f3006e0cd601e83e883e7042c0bf8655220e12341d483af0766172468983351afa182c6588d6f1ada35e422981f2866b31c40bd8838851300ec1444319855a037407a8334855b05fc156829f8caa13a407040f387e603ca144c60b0cbd03ce7f7855b004a0a22033c0dd0bc217a4304825700ce30d414f8d391a560aac07f80f30542323c65580bb011211342258c6d1a6234ec7a78c5f0756172214fc10b1a55019e06e8067053e0c6419ac0f718810c6606e817f18aa510c62080eb0136308214fc06701d203cc64a817f00ce03d4a2180f3013635da033c067012e022463c406782fe037432a85e10bd2095c34b833500ce0a743f28f4f091a254a033c5e90bca08a411081b50bc2182412b82ab0542172406e80510442019c1f9835d02e60c646128c39053e30a218cc05100b6195401b8f4f074e009c18c83de866b1a5c2f485e5045208840da80dd00ce095c34e867900b6012c01b8f4f0216009c19a83b48faf025c6df469d8bc217942b185e9053a1f5c3fa89568d2f171c06e86790d2e00dc3b2469782fe195430585e50bc218242b38587091a19e41d980e1055919e604b8c50855b025c6dd40dd811e03740498cfe82d3023c68140dd84ae1824a4a82ab0fe6088402d87dd00ce19542f085e904a6081c07d810901de) (ReplayFast.packedGroup 6 0x247104d5d8012357270ec0091c3933460048cd08673002419c4c2580123092639c00918e533560048cd498d30024634481180122042055c009015534960048d248257002409553c780124f1a3e5c0090f953ebe0048faea6170024985416b801205aa9f8c009297d3f8e0048fe29a8300246a052b180124ac2890c00922413d860048f609a3b002468e4cdf8012337a686c0091a1931c60048c70a28700248a151138012444a042c0090109009e0048026882300242084cb98e36159a289c4ad11b9143665c84a0809b18541fe82630a26013428685170e7d144e30a83fd19ee18c43bd872319fe144c90353e585c607ac126834aa76b16d47ee53ab857a511a9d3c47924714e56a12845d26a312ec924520387824c6a8f2d31b0b0d451e8a38070980f12ec9cc84e9142e301c8e491478022445a79ac5011e69236e25488daa1a71174274504b88c22b4280dc56b13192c662308b18a01336b489c4d838bfe0d8e0048362996f500c5d149d988ba361c0a5484983d621223efc33b1ad91a2e004806f1f0a094c2618dd102ca494ca5883cb07922964010868a8fb30774a4147d19c96150c74347c586f64022004c0090fa2065474087c48fab097c65b47c1857a479233fc2bd21cd151e26290d2858b065474040518966360a025c2c513b2435a004c009272a1f12004c7d1001219fc15387df00961f6402887d50ad61f049a887850de61e043a984ed0c261f14740817f05ce09342e685b5273215142a384c5274d057615f822e80a3406c3e2404b8f8a0144025857b02ba1f4233fc67f0f893dde12e91468cff0024028804b055611ec901450f88c219fc2568f76809b143c8ec40098fa2012c02687c508ee04540c8800920961f129d3c5430a7e202a9cac4770fa14dde25687b0a5d318943215033a49617e46a14f7788c2481a2f8c991138215b44e2443988723a9481990b485a717ec2f885f70bfa158c7bb82d29c1b15a480f44399c1a10e474d4b7596ea161a951c34d097e4a8a88ed11d04de1774974534d8b6a45529a0c4c108854cf62bf84731b3121562388854a66f13fc0d18532a5ef097c3648b210eda06dc2758532944b28942308a1a9b4736cc6d18fdca5c7130c1f44f279e9e0f8a76cd48f127d04e676c813d02723c9a76cc66f026e3b62970c8fd098e23ca929c05d24a547de8fb8a96a5974b2c77c80991ddd4b2e045808d205d3b7e1048ede8cbf00ec32f91068e270de438952b9a15642e41ba90c2a567231408d8b5c920b241426388faa50b046c89e525b88221102847d08f08a6112c846508fa11e113484c465f8cbe4a140d1925b0346075232fc5810cbd4a962018b6aa54319242ff929f882a104c013525b8076073427c925a9f4b17e47d241d583aa43842e7529d862638ba942c1a300760d0c0e6465f8076197a935c4e902de1382934d48b09d1389e713870b0a69491e02081cca47f0d6408e522f833e07c2284c50903f6169a913c41501693d2e02f8f4aa41305cc05851f7898e2a3a613c60d184d437e86c90df261947a60258039274d479e1fa85cca3c712ec8e451df82ea0fb48c480230d69474e2f885fb0abd47261f287b907bd28f651e8a390b5e305a8dbc6590cae194c61f822707d214bc2e851afa6a615cc11385d09ac3196423b8d60a35b06dc59051a787a233228d2c31d0acd468e15f8870a2ff4db42fc8d54a0830464820517d88e227ca69dcd3b05c945de7b98f80856f07ac15b517394d2223c08d8a52a23f180c88f4c2d8cb230b28b4c17523754586112822d0a6a0f642d551478c2e4b0a893c8dd09562eb2891c6012539444661a85cca20752f44a150db858e034a614c3ef185142c637790a985ca426e04a82e2a04f196427084e9098a409a815c6590dde1e741728c872485409e0bf84d09c07016c1184113a4620b62069ce0305c90056011801101a5002600480150096044a808d3e512f53fbe30892c2856b046c25582b49f7f2e9c1238e2a913f28fc44f80bf155d3ece024852f183516667d985988227034c0894fb3858e0b2c4504c8782fe321a7c1cf831f012906529921b14813e9605a8c729f2b47fc2eb85569ee33dc48024f89858a4a627b8cf6b058e22ea7b6c5fb1a893dae5b684ad119916362c681f09ecf0cb455c4f6596e216dc5b94f5b92d216b44b64dd59baa34d27acd2e117193d464a288c1017e2cc27a3cb2d207222f27a1cca704613cde0db921491ab2ae446a4f25826e4c8278bcf7304e13c4e16392d69dff02fc77f42b3a5320acc06c91af23a93bfe16592f69dd30b2c8b24ed38806131c22a4ecb818e033c013473b89521cea21cc37f08713b1e1e69488850316bc140443f88e210fa64dc5e519353b0e25f945e8bc7471c2f14ec1896250d20afc25702bd3aee15190da9a4312cc6904eb98c8e5032211c5ad08453ad692794ce9a031814680473f8c0a1cfa758c2bb1eb53a8e2d692a49d3f16b48f14e9d8c2a4e520ebc61303ad371e2368dc680f3194c03c4e8f819a3d0a744c5af28813a163039458843316c410c41538576054a740c4bb091939ee25b94c09cb712d4a134e5784ca4fc272ac57126791976188831b0881056e32e815a9ca71c6c1f24e4f8b4a16ac1f98f369c8b01148b44e3583120c02717c499222d019e1bc80669c5717bc715435f9c5e0d7c1c2837d06ee)) (q (ReplayFast.packedGroup 6 0x43045cb8ce31d26057a06cc04d01b22eea15ac64722bd03660268b2516ce2b5c5de860314fe0ad447284c908ba144430684b901b216b45e190271ae1144665b90d31db513260268b6715ae29fc15a82d5164a098c16584c908da3634813917881b312e45b38ad70596187466480d928be2eca264c8e5177a2e8c65b87ab15723e0c2d6832517662f0c1e88684856b01345de8ad7164a0b2c16a82b52472132215ac5ad0b622f0c50a82b50c8e35a435844c9809a29fc5b38b2505aa2b5c1658bbd1b162ecc32482b51ad24124358940d0132311215aca7f16ce2b5c0c8931d0f1e131408194451ba2503206cc793190e1a0a026c51101b2253402682b508ba13242c68b1d176a16e49328d870d8e165a2dcc9870c02046c66485ad0b6232cca2c8a108b1b144406c894d009a0ad440e895f059611746eb84c50f1e4b042b48d5c8993144443042b59a6a1dec3bc86dd056a1324165929924ca046c5078bae89932c7c58e84c9193a509a264c4b91a6a1dec3068b1b1f9227ac15d8d710fd62c8a15ac8b51f6a13146eb88dc809b03649ca894d0c2e03642888d350ef61de436e86d3056a163416582631f6a401413d921b1ed204640268bb5099216e4289c513173916e60cf84c50c2e18049f38fc90b5a16e42768cff07f640ea264cd350ef61b743a0921a809b34d43bd86dd1ed207ac90d811b0232098c3bc86d30c2e0b2c13d81d11f6a131486e860110f6013425884a1093e1c6c1fd85ef0bf233fc87284ed09de1fc45df404d8c2e180446d8b9b27ce3f2402685ad245e13243a186be90f71b245cf903914f9163628880d9129a0ad469a877b0d922c5c81c8a54856b34d43bd88df116a0b2c80285b519ea1b7443d921b1ed207b47e4811903d6238c67688da82770aec6b840d98a2232e406c858d0276236458e845d0c2e23744ec84c5056a199c5d6879d1b0e1b242cbc0b70b2d2766131861713b2486c36f86e50dae1e8c41d8ba493b3046408d8ddf1759236669a8b1d0ef61de436e9265253223743a0c11b175904ee2c6861719722afc22e9101027623149cc84c5056a199c5ae879d13b21b2405b8ec914c504ee131845d0972185c58288d90e8205fc27184c52582199c2b5879d0f3e1b7436b8f69253209ec09d904b1f9216b48f548d988ba23640bf84e3098a02547e148d989a2458c22588d8960b434c82293cf175d2afe69a92d70ef61de426286dd157e499494c949f25652afe25c8b05264a11b46c4458d99722ab455f858d219e163422e8b5b21a64c825adc6ed21ba2d6c921458da5ae3754262817f15a611b425c84e281b3144406c858d284a117465c9101245a15440a5845d21a61d06131861705ca034c2689163208a34ec377856b0896046c36e84c91ed21d0490291d48aa315445cf522d88ba235c46f88c508c2434c131861705ca034c8b18d3b0dde15ac36e82b2a2032c145c9cb9321a705fc3c7504b8c02378c38891010ad21e741269021a4524c325c9c4d116b713149cc458d81b2412c56740d98a2232e45c9861716b618d43bd87790dba1b4c8028b1d04c6486c7b48ed504f6067c86990d90c2e18d43bd86011ed62d649f38fc9009a163491680d896b72e4c65c92d7098a408486990d90c0223145ac84ad009a2d6a869c8df16c206049925021960a52649924b9399722ab455f92d71baa13140bf8fad15a52d7e0c987c11726373c0bd8fac94f317d46134a0f859634d43bd86dd14f2338491e8c4f036e2d7c50745118a22262258cc5ad204114462888193097a25344af90d316312d7e0f5815e9633064ca444511997251b458c948f29462d7c13186170c022ed486c845d019a34146c383fb14f6529428892c0a94b2eb42638ba4a94748e458c549f9f6a520c6ea549982fe3eb2a47cb1924722c7258cc989163251b4a47819102965222a47c4bd0322436422e84e3098a522e7e1809509a15226a348fb4963332e4a368b17163a2c1458c932525ae520e0bf9468a8e301bc2618162a8db2b4c5569239157e2b4c0c88acf15a211847899469898a3eb2a2fcad716ce49943638263279e050c1378a7ea4cb0b2c86e91ff22ca13149329298a79f134482284c524cb04646ef51838966460a900c2cb0236332428c9200a30706549324511a3061444a224cc9823612ac66441ab83564f3aa2ec1930fe9362e16582630c3a2ef45d18d8b07fe12a487987110f1613bc3ce91ff17863da40f587f0a65302fc96151b58596098c30886351daa1dec3bc86dd0da646d4159942ea1b3436499487850de64cee04a925699931e2c8ff921a975f4cec5d748db91b6235c25684ab173532e60e08abf03820b2c5824203997233220d8c1b104054ed61368e9f0d9a15a43ab93b52039516615d8c26a89b0b0432d4dab89da184c3008daa8d471a8c249544783da33aa58dc8b509562c6aa21c25f1d1150b6a168936a8832c94a069200a87b4da476481b726ff02dc9bf5435864a4c5c697542d8376247aa13caad13d648f452a54239fc60a729bfcdd126fe3e12a06d40d14fd498615f9260a34b17e42fe91a4a81b06ec50a540982e6508a91cc4c108da48e2a01c6151a61496e53d8bad28123e02004c00924b53d2e0048f4aa4a7002492952a180124a8294fc009253d3e960048fa49c8b00247224ecb80123b2a6b0c0091ac1393e0048e4e9c43) (q (ReplayFast.packedGroup 6 0x77c883830683bf11c40ef43bd821a044422084710e2d0eee92f80010ad2450c2e8434980020d24016436780020d262b485c90ba217048a143078ad217242e085d1060e0b4480f8001097e0d241f491a11ace4bac75f4349897e18343148047086a0cec9938fe3194a02bc14c431d881a12cc6a84307800215a48a18ef301090a4e8a391e2823f16b449640f3a7c624f206ac2bb1c29019e23189a480af1834324840d0bfd00b618e8001060e00b40bd80d526dd00b6183831d00ce11c4000856926de00b40ee80f305260a1c1a483b502da0cdc7658110805b0c74033830726de170c2e080010ad20d9c02b802d023e31cc07180c714aa02121b3c31d00ce0c1c3148569069205cc6ef869d1f990d9695485e2860f0c740338471000215a416b85c106920394183934b076a405c19b932703ba155406b434985ae17042e180010109015e238805706920eea183c36501e64edc2fe843f1fc5077e30680010ad20ed49a58337015505f6508802681af183420880aa81ab17043f5406781aa07740ef8067098a0c7400082d70b6a17042dd80f3010a035c00085691ac211dc93583b5077a0f7432f85d114b2322206ac067063a00042b4856101aa05ec3f5806701aa05ec2b4831d0ac200042e7823d010903562b4831d0ac2019c26280010b9216d42e1808502f205bc9db8267023e0d947f1805701aa035ea3182f281ab11dc3e694770e16043a033c31d10f6154c06b80670a0216ec925406781ae0c7422b80d503be21ec308827500020d9c0be8b5d049a18d43c286f30ef21cb43bd87230d922eac5ad893512ea115450a93e7157e2c8496b80670a320c1a5d5cb5b1ed52d762b485cf0b6a11567b8845496b7495c50a417d82fa02121b3c3c906cd2afe31a87850de619849f382e31eb105f6072817c8a07170416b40d7863a21ec22b82d70b6a140c06b82f28cbb16ec2e443678b820d9c1fb44578ad2197222ad005142a4f541638f5882fb04940be40d7898e26b2033c7b107fa481c821845508ae035c892806690f715a4a31865da4be197206ac31d0ad2158432e946301aa154e16185691a7a401206ac31d0c5200042b480d500ae154c1fccc670531035618e86290ad2035408f8689077903561fc8649063a15a42b086290f7600041b2938b01aa17a48e98fe30b8612d41a2865b248a32a206ac357063a18442b485610cba518c31a87790e5a18a4150868901aa038c1df887b0b6a140c22c899690f715a4000855f068a31ca1fcc31d0ad2158400082d70b860fe402b808501ca4edc2a9c11f06ca3f8a1fcc31d0ad2158432e946305ae0fe443d811e87f318a42b486890aa60fe462a45538c521a241de86c506ca18a4150855301c6105a43dc5690c521a7418e83650ac20b5c2e18001010a03949db8fe30ba209641a2806d07c51ece5e8924e8cbb00042b484770b921ecc3f5450392ea40141638962863b2afc5ae82d70b6a170418e85fd04ce099428184c5099e135c17984b302ea1174508843b02d6128a281c31d04ca099c12d85fd05ae18442da8b5d157e4044281845d05e640145ad82c71a4212cc43d8eb7016e11041a7816a8a070c742fe82d7157e19746b6831128210c7616b85b516ba2afc306862900020c7426284cf05e6192420684b308ba140c2ff431d85ae17042da8b5d157e1834314831d0cba1174179900516b60b0c324840d015e1a2232ecabf000215a432e802d03ba2e9625f8b9f087a10ec19d8eca973f12fc2078b9f0821197600084bf0a050c763069411063a103c18886510cba10ea5cfcecb069e110a281c5050a052e6e26b817509452d9e26085f91c4210f232ec60d0e3644a418e8d2100221974182910716b64ab2281c5f90a063b2c21e4b5d957e2c7e23689d8957f2c1416b85b5163e2afa5add4a5167f15c44da4b1f85ae16d458282f3098a184480885690ba237747d64b1b845e491c1194b05941e2614230898295af15c44b44abfa022401453ec2c712cd29c62548b3e94bf00bc6444a5582e63e9250ac8bb1eb64f524eac9d5128928467fa843c941f15c44f5c46513312766000856911bf4e646ae878e91b33914220487b94aa15c452f481d81e213923f5c5c3010915862e083670ac11eae2b893ca8e8712b444c4741898e490a39ec4ab25091cde2568d4a8dc712b425488fe8b7311a46da4597824e489a2c6c2d1010914461fe80bf1e2e10aa264d30d241a5202216cf852962359402487be83a306dc9d140d9809a2b5c06c842d177623945928bbd03a213248c18bb289930b2c255811b227a2eaa0e8c8e504c6180c5d184ad14fe32dc0e88a15281a16c465641d189922ecc25882bb0c92196c2f285e10bce29fc13186030596187481c86c70da2437436991ff04f6486c62781d1023207ac24f84a302be2eac26283c1036e0ff4663866b276a2f042da82031785132613186030c3a046c1ff921b0dbe1b8c39b873d09da13bc2648ce6885b01342168bba89932f049018bc2885b03640268bbd085a48e4264442d964a2d7c53f8193097a0af456b82cb085a510408c8a7102c110b63248b2514fe064c56b826321821ac42f38c9105ba092c121901d02be10b42b481b71d3e2f0a264c04d17462c9406c8a7f03262ecc2648f8308ba1e3a264c04d177a2c9406c8a7f032612f415e8ad7059602dc0b081192882) (ReplayFast.packedGroup 6 0xd9e2318992842f0d9c5079353005a15a40db894f133a24844b08611059620e42d781ed0dc21b9419187a3042e4e1c33243679c1a0d9a266c4ad11510d9e23281a3805a283c316802b27a20c949a981b7160a01243058569038e2ebc0d191e30b9217441b384bb0e360f642e08cd3256e13343f54bafa68624fa582c9591232216c2d784ad0ee602fc4984a0f960a283c5d78e0d17762e72026c62d00992ef6016894c97772eb48084baf805a18b42b8804c975b34d41648bab8f0a1bcc84d9324973b00b44aa4a0f805a18b40268a0f16c700b4316804d0ae206b45b18941137e24a416581ed229a34d25b1c02d129a15c44aa4b5d81fa040c17e4b5b8c2a184c5494b45943612a45144ad7867a44da022c041008a059a55fd30b02cd1d0e3a18a84816b0cfc05a48d9869a44da419c4eb25e50ed694f849c86a74d8426292f485e744c41da42e985d2196a05ac4f906a6035a016c02d0ad202d42b0856924ee17441798258877f13ec6b542f38ad200b41df82f28fe712c43e342f3816a00b4000856905e612e477685130fe6300440ec4111d963e4240ac4b907ea342a3f9c0b50ad249dc2e882f31b8e09623f5c2f709c91f1e26684e48a2700341a985130ad23bb43058001226e17e42f985ed11b11e0e1c3837f1be90bce01680b50ad2158417945e3831604322b0c60b0b92174425d85610bc60fbc9418cfb044e35c22f1c257221a414463b45618ba2095c2e4860b27a24d4c2e091af067a439c2b0805885e700b405a862d0056178c2b485c913b2174425d850323c616d422e823f19f616f41e88e1718fa0bcc3e38d530f051f1e07284d910390bce8de946905e51e0e14b8caf0219178e9a9918d27a24d4c02484f90c52182c000856928263f8c0ee85c90ba2478c95085bb0b8247b4669455b9e12021c754452d85460b44072829686731e0c21440b5816a0ce4016441796f211845b643bf9ad617b42f985f90686327c65e87a90c16407c2e49283260e0fcc94643399ad617b42f985f90ad20d0c64f8cbd0f52000419c860b082e0efc1da865f07f24c1c3f982290b9e0fcc35044179ad613f42b48cbd0f520004296841702164a343e385c88a5b35ac27f84fd0f520d0c07180f5004e4a3402091fb07c5105e2fd84168a2700042b485370a660d4c69244178bda178a178c537067a350205acad718fa18b4016802b0ab629541788351102a2b5c29694251a6a1dec391833d064a11f430580010ad21b1405a80e30522009c88d92fd03860fec20b881f0fd6144c2148833174102d6316802d0056156c52a82f106a2205456b8abf0546000419e8fe3284a11f42b4810f2212473405a85ef05420b0c0b690051c7a48a205ac815054618b4016802b0ab629541788351157e11f4087910900020cf47f18569168a3004013919101692d168de85d095af20541518001005a0bc419e83511fc618b452a847d0ab600ac2b485331a8217e40718abf016a4644883810e957f18b4a128d350ef61c8c8c7832508fa15a405b80ff0e9a144c218898290674f542d78a0a902b000401682f1067a0d447f1855b231e18b452a802b102a31f4316847d0ad21d344c2898310c21cdc49b48158c1600042b485331a8217e42f985ed01c635122f1c29d0bc60a6a178c55b005a15a489b8c9b0bda17ec2f985f90a6e06dc64f862d14aa509423e86110056182c00082f11a4a038c6a28815220e35141518e97157d205605b80ff1d2e4ce453d42f18ab600b42b49137193617b42fd85f30bf2327c29b862d14aa509423e802b0c16011401d8e9705e2205469a877b0e462afc0728833099e396c26b48338c5a509441984b51226127a55fcd350f0a1bcc087817f22120a3c15082c305ca2d8c802481580760114623811701ca065a178c5690a6e00ec022913709fe0a8c08b8abf102a0bc42e84abfa1c2473c2e54a55800215a450aceed069a4a8c89b887b89fe3b2a419d25b17391fae2b789b68bc74cdc14a455b8c5218b401693d1069a509423e93530ad213e419e94130cbe1b1430580490002077401380a90ab600aca5785e30d3b02040cb45e3805a4f449a98049067a0004314856909f2504c0ee8fe30c5a0d34a12847d0cbe182c95091291bfe16d43a694a505e5158632886b5022617441f282291911156e9e89353009213e43148569067a504c0ee901f038d115e2e4845723c5155669a87850de61dec36e82c719c220cc92b4553858e4cd2281c5c9273a478a22bc5b51e9911562d885ad147510d622e89d8805b00b40ef8435087f11dc4ec4435805a0eea1dec19509190eeea2b89b487730af49d84349974e1fba149c18505f9077e72a901b1caa262a0d9c1b30b5106b656b895e805b00b42b481ad05a20eea0d6c569005a197480f82a30002328c0d6819505fa19642e484e507ea444c2668293185906b6314802d054615a40ef85d104aa328c31680010692140c042818901ca0bf4699829b052e194c32b81ad077200548f48b448773039431691b2869300b40ef8503054600042b485d12286062416b80e5052e156c314829b04ca099c17e86570ca634cc6518349002a1c2c8f483b8869315a40168503054600042e891430312039417e8659203e328c90793dd02190c1e9e0899683bf00b4151834905a2062407282fd05ae0a5c5d38d330ca619642ad83bd019e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x343267fc1911ba12de630b80b7019a4abc532436786ce33fc3d4c62d00550d9e67f80670c2e0d9c20b86310ef22db45bc83fd0f522e2c2798bd114d533fe1b380670c2e105c318877b0c022db45bc8b8907fa13bc67f8b0c86cf0d9ca1f90d086cf342c0668f33036e0d9a685c0670c2e18c43bd875b0d921d2c5c48f5909de36cc93e8325036e167c6854bbd836e45fa479c8f309562f924feca6713fa2ef45bd4dd79d9229b2381c5810e053756319877b0eb616b427793bd08b243b26e7c1c30a69294e12e8a529ac318cc3bd860109de4ef43b683251ac1012e9b4892d009625b26c6c95512324d5c4984d8b929e403442d4d89a62a00aa6b6c4591b6535861fd8f009aa706dc7994d518d924da46648ec89a97160465e40c981a203246924d459e66355406880c90d3e34926a0cd6502d652c2699c6170c6216b43bc825d280e2e744b94d0d92f6006493e4a5384c6294a685ca6b26d62802669c5ad19a509de1fe861704ed334e76884ef27ae11660db83250b3d09de27980c306b2152413b8458999306dc05b8f3286370db418d843a998f11b46fc47c789621f1a345c607204917c615f868a83bf077c2f84cc38c363b4a3ecc5050fb132de25e93a695af12d476340798ca201e227ec4fd15ad32b62078ec29953476c006807d0ca619443248037007252ea643c607204520ee30d883a98cf15d47084c478476385a622c603198d082e126820a985b12d46614bd7896a35425e8c607271d2f1634f8e1c960301dc9e349e580ce2c049ab89e48b3f49842cf8fea977f0ca4278851e977b09747444bbb8c6e1dec364874b09de50d46d94bafa0ba41a41ba9072974334340b048df9026237a5cec60109de4ef420e867a95b7239c2558bc49147228c25684a9114d228e56d84ab11452e4646784ab17052d8e43b84ab13dd2cfe56f900d11552c7e5b4900d11912c7646084ad16612c169528b6895eb18043b08d310e8e174c30a86170a3e2baa08ac17b1b9d029608a80a501cd2b765eb84ad121106b605f87b0822f4dd456f40a5822e029408a4067835a019c2b4847105e529d60c490c0941711c421e84711bfa3b2a16dc17f1ba906b616d81ad00de00b42b4901f05aa29d431682ab2092023477a44cd96424da455b42db941606b42b484cd0ac200b40d68569203e1a74041808105b618b401682ab14ea3e9c04b904895a300bc8734a0ba7ee019c3d484cd80ce10fc56894630ad229d480285b526e229d4a31802d0c2218d43c286f3099a0b8c7ac8a0a95a338340d642d38bd20b4a45dc437290d13362668f6b1df622ea520c61727191ece9728bfc835b06b43d980670ad232f492094311ad506b63d980670f9a06b41dd47b38ad206b428187b2941f45cc5204835897e0d047e683e923f65012412c56b12f91ece0d680670ad2174494185c907de0eec65e834323da0f8a1b3d34314d506b61b381ad287e019a0d6c0670f5206b221ac60b227d06b61b380670f9a518c03383670f9a06b453a8569200a34d43bd87850dba1bcc41a802d12ba249c5638839171906b60008367035a019c2b4936f0ba243ec2da85c12286061415e84a7086a192407781250cb6209417e8cfd0f57072476c8d1e886b184431a877921ba1ecc8028a71059610d20d6c1ad00ce1f341b341ad80ce1ea49b785b528c606b45079140835b00b40d687ab14ee42b457b44cd899a2b723e3c18d0f8d29de53b89e30b5a279253bc5af0b622c02505d46327a9280e6d38a0317211eae50581ad03da1eaa53ac02d016529569e493f8941f40141658f5a941700b44a445b988e22a92289ca21143a16bc5ee436780ce1ea4033851306ce215c2568921124e11a44ec436780ce0d9c505886b095a12ac4cc89b50b7226ba505c0671416117491e8859095a24e4234893e941715a44ec82f311bb23744cb436780ce00b42b4885b095a0d9c4a9846905e5144e2898a0b023e24a2505c5af0b6226fa289c5130f56185c033856927ce11744ec82f328c51eae01689188a27019c2b493d508ba27641798513127e363c12e915110d602fc4cc4513835a144c1b342f386823f346da82f28a2700b44988af512a910d6016895286cf00b44a741ad805a2562033c06714aa144a033c7ab00ce0d9c0d6942a86cf019c88141ad941610d41b381ad1779282e1b38988903b12b405f8f7486cf0d9c3d5c62d0056144e03381de86cf019c88180672856019c016856f08ca255c30b86350ef61b2481c886c835b3cf443041a3863a361a033c067163e068a033c989034600042b483670f5612e40338c011dda144c40e406786ce38342b88b9d035a404403390d88f5715a43d58b3e8027004c7d18e8707163a523f4c7e91cde0e1c83143678ad20d9c3d5cdf703450d9e5b1845d13b21eaa10bc6110cc9068e5079353036e068c10b833986ce260a10bc02d1415068e507856903464d4c0db802d042e119423085c902962b449a68a76842f283c2b4821726a606dc9e883250c5a00ac2b088dd0c2234d419c877b0bba1b24136893e941724e49a1894e91bb12b4434462f8166199210bc1a30ad217242e1921c8347283c9a981b7005a085c70681a3159e2e84505862f159e4da453a462f8d8e47fc41c8b168347085c507862d005600b42b485c90b6a068c22e862f13b2237453d8ad31dfe2c7210bce0d042d) (ReplayFast.packedGroup 6 0x2e43558acd0e6e22bc4a2806724661e1437982db08ba1e3c9cc817f098a0b9c906880a85b7472c571846d0f1e0b6c55d47378c5a1aac3e186ab097a064402580b9128a279415f806f1f5a442c0b1929d2961045e23291ca8173228408b804b0172193403386110c66362c3bd40b98c22019c02581171142378c2d780b910ea27744e4873713bd02e602581171142019c319877b0e461b243bc80b90d5618b415585610b0215cc5298a67148e22947c98ab094cf160425d860b08c20ff43d89207113e0c948858f4f025e30fc29a84eb0d1624c2529cad915c22b3c27985b71d3922863558b79017115465608a67283e228431880bf0ef61c8c56087b11585045e31686ab08da154405ccad10096293456480b90c9a1aac0338aeb0c2a18cc3bd86c914a6045c59f819115ea278c2aa8ab695eb374405b933e94a72b4452986aa95a3012c0338d8d0c222b4405c804b00ce2bd410384ef094e193431993bd21da1dec3bc8325006a1b243ad894f095a109c1958b9d111648ac130945b03dd2bd63088dd495a3184403386ab08da4ef41928dbd154a103c9cc91170d09299e5608461158502e6033804b0172299c6f185ad149a22ac56f811726b5299e033804b0d5602e40c88a67149a2bac56f811725e2340405b8dd114ed299e2d68d310f9a185430092f919822b6205cc04b00ce1aac23680b90b5a294e236878f02fe012c5648067055a034a05ccd310c2a291c89180b7017242ba469c8a909562bc2464c69f1e66355406380cf1a491aae025895281730c9457a404b81721aac4a2861700ce18cc3bd86c90f0a1bcc36e804b12fd1aae46482070172185c033894504ba294c2858ad111a64b0c7a886170c661dec36e80db04ba4b0c01886ab21ad234e05c89451192294c568825d0c2e019c53388d295a3097430b8067018611749618cc92685294e05c894504ba232430b806712fe4b0c529886f017e2672529c61700ce18cc3bd86dd128a097496180b701b618b4300917d10de2b442368c651f2242bc1fd83250eda03645828a530a2a2fd45a784631a2d2c16255813f1f122d0a568c94504ba185c03386330ef61b74961862d01b24cac68b8b4a94cf4ca45b94a5380ce2bd24f5cf4f046d232605c861700ce2324319877b0f0a1b24379943d1289232631688c903221f0c3e6806f221637443c794b106260192464c0b9171906fe25681be88b313bc9de845924f923169e9878e91672f542548bfa83df07bc675485597f612ac48345518976030c91c834d055615448574829962e118c59347c38f9a00aa381c02b1ad6352c27f92411b12071a2a8c7c307d110b630b86330ef61b2476480b71aa6036a1b9d35915090d9e4f585508173185c05c80670c661e14379877921ba132203cc06f085a359403c8ad084ef033467f41bf8952232a061c69f17fe2e7c9b640b986e606fc1b3861700ce18cc3bd86c90172030c13b85af12e6403442f4277939a21e481c89fa81870d9c03381bf06e602e423688c50bea103460391788173185c319877b0d9218b415580c312e602e442a8a668173185c31980c312e61de439687810ea61dec30083fd08c21c0c05c84ad111e09dc459857325ed1c0e23b858120f1030e30b86330ef61b2423687031192030c231882914cd23263648a6310532ef49b440c394a611b483c8573118a0fec2fc80c3251e20a45ff8410918b11b49b64833897611dc74083df27321a9e1f681ce8cdb47ec1db4417a8fe2c121b9c41706ce019c30b86330ef61d2c364866d06e61a9c6698a648d4f052c699466d94da233c81c8b6e86e70dcc30b86330ef616b49de866d0d4e299c5328461084e4f9a353c617277a18cc3bd874b24fa00d427785ad0ef2180412e81b91a721db458f8b9d0142101489d466d8e464a544478a6726ee299220bc1bf06ce105a2a3c4ef0a3e505c33d441780ce105c30b86330ef61ce425c846d0cda02dc6328e0f08860fec19293bd16f629b45b08b831722118ca038d2f0b1e151c9cc466d8c2e18cc3bd86c90c02375c76485ad277a223c388832509562a94534441780ce45f430b86330ef61b2405b8dd714a635820dfc41706ce019c86888330cda3dac05cc6170c621de439687810ea61dec39180b914ce298c5328d0b226502e628586170c621de439687810ea61dec36486011d924da438881b7006216bc9a98277207202e45ac8b6916e213cc1ac81bf17a109de46288c9118e09dc468466d906624d4033861721a218c46a8877a837f1524202866d030e1a9c0df483380ce185c86886310ef637dc535806721a212fc5dd8b888f8746846b391e118c5105e1b3861700ce18046ee85810f86105c318877b1ed632f40db812114ce2994529883290ab40e446447c390aa40c406780c70f8634926eec3670c2e019c6ee84170c621dec6fbcf6b171218049a34ddd80ce11c436c82f307f615ec52980c3171534362d68d3093fb12640ba91c286cf0d9c5bc89fc90671c8c1fe920710661db2685c32504ee4f445374b798f9a1ea24fecb7900ce0d9c0c889fd0f9a185c20c814b0c621dec3a58dd11a1927f605b89fc99a73c5453149fd8c2e019c30086330ef61b246698ec913fa29b41fe84ef14a61db2669c6170d921d6c7648a6d14ce11846694b7980ce0d9c3e68b792472052a5bcc61716f233fc318877b0e96)) (q (ReplayFast.packedGroup 6 0x1efc9fa91dc8f7f48cc3bd874b27d21d0c2068e5d1a4a30b20fed2330ef61b7428585b103fa246406d8e4b0f9107f62d889d3026304c40fe85bb19e907f6098850b102612ec3168257031b17446eb84770b0d04c625d864724661dec3a5850b1ca221d462585010b76252c98d849b1006492c2e683cb009a07f4958800f00420634935807102620fa43df832500ca18344178ca506ba1f2243ad2330ef6180c728871110ea12ac730893d27c64772730c3d123c521d6728850b10ea1f249ab921f1135397e2068e5da496350c72ac5b52971294e52988929ca3142c2d88875123248cc3bd86dd1c96036c48b4e4b9c96246a726c3ed2285392e7b4921b03d6046408d8ced01e521d643a88730f92036a722c32d1aa5390e0c68c6893bf11a44ef44d1898e44f409b84d09c7b1dec3c286c90dba1bcc05c4e37878207ba714d22b164202dc28a868b07f63e42711c0bf04e6147486a4e1d8a0202aa70bc1eb2955090e03f82431a2d334e05f912294a74d5c26a45059026294a0dac50503691f7e3068cd2881f103c3ef42b384c60aca70ac60323553846163902a974312f45d04abfa8422afa351c4ab0d45383e27d91608a2312b42884807a102201a51dc4650ba91f564fa87d51475252612e825f1291324675e8ec11921383686492cc963333d42da8b189c1316d44254bbb8e362eea6c7cee1247531be2b589431b1e255a5d7c9290ad624aa4efcaa513bd287e76c85271b862a84919877b26ae31bc2128a1e8feb063c3fa40138026042c5d744a180ba01842504bb988ca4a22414c82908c252b255dc2bf157502d630586491e9210345528e5701692c9e8fb9242876b05ac1da487b8c1617fc43d843c95034cac5dc48e796d21e14379877b0dba1b2454088e701722c9a703c4030d1537fe0419180819317e40648f2e9bfb17e42f98f6c81a3130400680d129750ee626083b8815302a471341b584ca06d20d8c629107a08041b481b1010646926fdd1e709ad213e151884e9bef133c83b906520de39c41c094a49beb0eb42744df1875a13822eac0bf0baa43f43184de5817e514c81c4ddd89721c5c883846d019e110a6ebc5cd24d631a26ead175207136f65848cb906b20a22547c659046d29ee547846314f536360c58c689b170eb423e4d89984a44326c1d2bd0055359e4a889b1124a20e44b24d6187fa21926a9c465086d35462b48cfb00cd28d63238d82946328d42d68a309a8f041427442038a02080a186c30d225e4b3a699c1eb0782315a59fc2530b9915de2bb8b3e9a6313bc27989bc9a530ffca42499588065122433c867095612b44ca4c178ad2327c0334bff8b9a47b48cb83e900920d8a21cce6317fe10e218bc3170a6928e651c8c16862f0c5c72e4d2589d634a268bcc690b4d2f5668b80de943313ac5ea44d589aa12b42558a189a2f17e4785466d8cda0f7a558caaf08c22ac2685cf891a02435a26ac87d095222020f9c4d503e534060f5811919d927ee7a28dfa8e0f1c1c4fd4cff8682452a675c4c50b6a40ca648cc91010916662cc8b071612143c1454c239b5e308c2d24cd3897e35c21cac3951bc91efe88587bf2391318e8ce85c891df117c47748f1895212b44784a05940a318a665c1cf09d128e65a881ed147133260419332991f19248ab47739a722bda210c76b0ee647643a78420963f141c6478b1e992f2b3c65c4b09992e0b2c94d8b08976b2ed49ef8c0e8abb15741cc8eaf1d311c4e38993db1992429c1be90a28e274ae438990a506fe427a664c38906ee42d25d1d1931745231e7419097070242420dfc1bf118d2c1e58382c705922aba660c649199532f68498e7f07024232603c60326890dae1b58f791b5e020c0d94bd5a9b216925bcc54f0b4d2c7e1e785aa8737194499383e8872b2de4783438f97aa2c7c1cd838f072a3a2a5c8cc0717220dec1c6908a980f421473b838121052ffe1c68381206d2fe66f88df497ab2c7c5ea839107123a925eace91072e429a5e4c02306a92ef6732903f070240f258fcb1f177a0e2c1c68eaa977b3a841c990c2835716ec98d81ab12952eee2dd8f34975313fc29a4b919cf20dd473e4b79872e0e047824b6f8e3646746a34ad19c0e2b449438e0896c31c6c5674b4f80220db25a5c94b20f6161a59fc71b0a9a351a1b1c5a70b5201841b14b1fa15642941cc8e8c960b2cdc88c82fe95eb390c7f483811fcd011e023835495c752948268f5504f2400256ccba917f22f8c22f8bc28f8b1f1456c40a5814a0bf256cce511c960dd472647c58f8a0e341c090068f8b1f1480744399cbe0dd47304013802610e2568c38d06f63d7235ec6bd0d660dd435b47e98fd22b42567ce23159e498c737445388a641aa568ce7520e60e0483446eb8dd61c821f0c57507c12b3e90583751cd12b3604191fc958738dc7148e329577192425b8f1e95073ccc34f834d097e0fa4020800917fe01c2533c4bb27321a1493591c294a74e643c7857b1ab9279627985b7275a11242a249df8972110c787926924d64612449c9df112e12a444949df895a12ac541486790ce12a443148c7918e12ac5b549dd8e961d6c6d9943b1fb927263718bd3095623aa457cbc9095a23d2450c90909562ff239bc869095626b237dcad71fc51aae67583090df5049e093802685b718549e640b9901e3c94915404b8096) (q (ReplayFast.packedGroup 6 0x142c3089167143d090e0659450830b04c428580170392130c15e8d71030a3b646894185830a04c487c80df04860b740b982bd0986005c6b8850b19fa0dcc3d54185826243e406f87f5030a04c400b850b0392130c15e8d711db233a404b8d1a830b06146348d5f22850dce512935706e50a36681808f18a9005e09881930f1e3eb422e84c5002e0a3431b877b0b9f33e42e745e7964227d22e7c91b1f6a246200bc06f2182005c67a428d8262064c3c7845d0c2218c43bd874b1f5a3af426182bd051a25145af89dd1b6633f42da832502ea17347268684851b064c3c790fb21f23eb4261849b1d7a0af45af8c9119fa05d41468d168b33009496f4507a6ae27b221fc2bb0bcd0b5e8c98ceb0f3107f625f8471173e282a098c1fd0ae2142c02681310096312c09881fd0ae2142c026804b0b9e0b5c283856b104a166421f8b490ad6180c9008bfc8b3315ac30183d11f9a166456e8b491a161b7c37291450c9e1464590459982523982283c1fd0ae2142c02681310ad6141c2cc45cf85ae07f428385710a160134098804b10d215ac4ec8c4b10ea117445f91b511d9141e098856b0ae2142c02685070096173c1e8870711a62ad40f98af1250a2ba2383c9d9189621d422e91cb15c1173e2b5804b2636255a283c04b189622b216bc13103fa15c42b5850b009a1664283804b0ae2142c02687070ad615a416b8a6b154216ec2e791f7049a3f0a16bc5710a1601342b5804b13b20b5c625845d0b6a437c53747078ad60f4425a931b1f9a0f7c54483250a1e2a4a2ccc04b1896293a283c04b1896226a0fec13103fa141c2cc92330f0a1bcc09881f321522c3456388cd1702046c3bb45998c2218cc3bd86dd152e07cc52588991a7e29722a8c0bf25c1141e09881fd00960f442838d21098a07cc9604507826218b40fe804b0e0e12d403985070f7e44e41928599105e4b042fc8db089934c3467586a883fb07f443a87070262012c30881290c661544098804b14021844319877921ba04a4316850b09920a7c2da87de906713b474e47dfa82a2c24966474386b2118c66144c98c2218cc3c286f30ef243743bd86dd0d9204c43a184c9170a2c2c7148daa8e87222c56245518f0a1bcc3bc90dd0ef61b743a18a0f099228fc3a08a4683fb1844098804b0e0e2804094863313a61dec3bc87850d921b7486e86f303fa220c2a884c90c661de486e81311146378c3ef88e70e822aba3efc77b0fbe11845588e3d11491f7e3918f81086e227c28e8ce08aa318cc3bc877b0262180c0df84170e2227e42a880db0a3a145421741fd8f0a1bcc3bc90dd0ef61b74098804b140204a43ef81fd141e20cc28784c9148d20ce19288329403191c2dd894b0b9a00bc10f90e693a704c40258707025218cc41a87850de61de486e877b0e46142c02689d31c8a2c1c473840313f20b8c12685cd0b6a50524fccb71158227862768bd093a718cc3c286f30ef243743bd86dd0d92220e09888830992222a453c5870ba1222e55980b9114d220e5b58ac52072232a41ac7850de61de486e877b0e461d0c3ef8e451486132453147df8f0a1bcc3bc90dd14ca132452247438f0a1bcc3bc90dd149213245344129902612ec1e885e722720f94021822b044a17346768cd1025231a2383c7430262184438386330ef6012c3ef81310c661e1437989e11402520404a8d568fbf1d2c2d893571f92222c9f447438c221c1c319877b0d921d0c4f0888313a640e450d45078262012c28584b507a244e41f280430a0e0d523a1c5b126ae1d0a383c7070262012c16087de8e0f1c1c91987850de61dec098804b1cc2294c7e484770f1e4e640bf84c5101616d42e6824d05ce2472383c131009620d438389db8b7614042e688db8936096241ac1310096142c319877b0ef21e1486e86f3106a236c7e489db099227e241ac3d1227236b4283c50708263972383c131009639843198a530ef6378c41a87231f9217242e885b5049a202c26293991f5a11740bf92750e0d20d6285862d0b0d04c60988569203e04c403385710ad2142c50c804d189620d250cc131143204c403383d1096a472250cc0670ad2142c32e8baf10ce31ba4cac5b513b91d0e3a18d391495179e25a83d11fa2179c2f2849d19b6492c0ba8c68912f3b7467a8e430b7e430480a8fac911712fc20683d1185a49ec19280211432147a0fec603111a222c44b889b112a098c4ca4131a46604c40fe82bb13be1e024f8c2bb13bf095c58c413193be04c44a281fd24661dec36e8afb01b606dc0af81eb1ed225b24efc1fd19ea16d496682c3110f065486048758682277a0fec13110ea221c28589f11a4a07f45188de2910f21d4098888724661dec364877913e23494510900d13c2499450d4a218a16275453b903924ca2882692d2330ef61b749ab89451072292a4f8c9f126ae2972443c13124661dec3a5888690eb04c4919877b0e9621d42da87c7110e48cc3bd86dd0c06142c6928d67218a046c90d8a769a4b48cc3bd86dd1ace12ac7e48de30b5a27d2443c50b0f9249f44a29357110d21d640584c524dd1f1e3e38813097617348e483c9228520be40f8e5d03f64a7a3dfc06d068a3baa0feca290956220a098c1fd0576191c613813124661dec36e86c9127e254c06d81b702be07ac7b48961207221720fec13124661dec30181fd0e22) (ReplayFast.packedGroup 6 0x40b2143cd0f13cd096e1638aab11aa29ca108c981058e25ba0e5c9c5132221c491f89aa8257160463e8cbb0a6902be5e085b7178502ae124828f015e153c14182d280d32b14034812b0c5202aa0d8c61127b104ae00b804a815701a430681b10c9210347028f491a4e012c09581cb015504ae0d88f4900d23814025840d1a4e17ec6398e21025506c60d885f909d608445b38e2108ba1a1c192825b0be206dc709863684b71174034825b0b62497212dc45d26aa36cc496421190263b1415f87b683970cec9f041b18362349c03484c10a164b4c03584110abe096c3dd87d90af6000ca589107039604bc10882872551096e26092d30362349c285806900d610442af845d0c1a17fc055825b04ce0cec6568d4107d202dc0ac90e70c6e1dec3a586c904de251476c927c8fb313049698d270a1610442af87bb0ca64f841ec8cbb1d1e04ba3ddc371021635fa208c60d004a395c0ee841107aa44c42e085668823000ca5891a90f7506c603484c10c1a142c2fa85fd27d64b4c035841103ba1d147e681b08e8b1d1496d41b1a7d6130496984110bea1834a5881b10f7707240da47b790024d5c3db406980d201aa101c629105d01a628080df0b764c6c4a5924b079e1eec0348ae70fb215ec10147d98c1a349c41240698a02191c28480688f774c6c1e785010b76492c06f86470f761f64034c2bf00d2035a101c5ef04052b16016806a958339b4739848b1c312ad673380871de92ace0338de2956331c42e64aaf8ad2484a553cc4b154315cc0d547f18bb6385c3f84a97868600aa549c71b231e0f7a4cac4bb0ba217342b48994951306ec63d48478c0e211a234c46913e52a1623d90ba94df39e41be8e7c94cb0e641bf8e7894c700345e44139897635c208ecde902720e0408e4a5d9c323e3c1c08f8c94a73bdc6ed83811df1293e1b6906494971b446224a49a3ae09ca523c02d25990c6618c928516a10d1e2f68dfc81930d1c0649136827304e47b781391d9a3c6a522ccdf046d0bc68a98d4c838b300401381c505e1290e00781c506a201b43f28eb090ff13fc6e744b19f5a140c038801106a21a142589116835b12b40d6473187fa12b43ce879f0e461cc42159171154d14b62e3852c8a972204263887e89631f1c25885c70d420c0206ed1fb231e0372296c2550a9606cc2969142947f16dc2d79436942312d41e8927a90f7186c9d690cb25a915762ae90c6867f10345528a11067e3f8c43d4a359936463c89b4a3187d6393a512c50115ce2de201dc03b01ea508a510c4c31f2d078e0f194390fdd287e19e83511fc501e615f9239032201e250dcc690b91245648a80bf17c528668f0866c941f02fc4cf4a0b944602fc44447bb8c52252c57387ba93f3265c25489ac93a712d428648e78c32186c4d346e7899e1b9a210c6030841165e326893f132e268c4db896704be165a469c945037624b21a4c6270c120d2414b48cd9e5202446f648a582362a72168c4cb07921432149c2bd05a20a4a258c4b109961392451c45f1131165e1fe859684870af40c7824291330ff430f873e902b20542e6481f82362c922dfcd432496207c8fa81751e95165e30f888a8257038c2cb4125a49647d46a185bd0b7e0494095488b8c0637020d9c3cb0365220e2419242906b50a45b64339867211842328984905f2eec98d48258c8e387219acf4f066a441a3facf4f07d103460db80b70be101a603480d08fbf31a467a47d7864a368a3eac07f010217123dfc4bb1e163b04042418580be380a035c017030a04c402586470a161efc03782bf1f0a01ac94047bf805e43fa2e7c5690356077a0c2c0170096142c0c285690ad61efc4ec865d128611745d7923d12ad0616285862d002e012c3ea81310f7e0aac02681850c2248e40c8931d0f1e131422e86310ef6173c41a47d58f7e1f3409847bf8a16005c16a862d0556072476c81f31fad061658f83d1107e4c6c7a7858703091eae1aa804728a101ae261806b25751e660fc834a8eef2d8406e476787a240222b8c109020637421ddd3a51509005e00b85710a160eec162804c8777005c03385710a16013462583ba8abf103c9f84373857a1ccc98280c5172d0dae9979186851b46e417e418586d61fa200bc185002e04c415e8c2721f6000c06683b907b21a1a0d4c4111469061609882bd0986005c0669409246d03be0488e6e802f04c40c78131002e01bc261930504ae4304671834a802f04c407790f9002d03be0c78130802f005c16180ef0b6a4b32077c131035243ec00b817b01de0af42618081030a0dcc121850b26de0a343b39118851b0af426187070486157a00bc131057a130c3838017030a06a404083730486142c3fa828d0eee171c3cc8563166e009402c865b0fae34223ccc1c9098644c4001865b1db2348a3bbc13109861c1c285936f0abe2cdc3b3c02507aa0d541ef455f8abe1e642b347078bd64b72146c131057a0bf48718e7b28c603fc5ae828c835304c40c2801706e6142c0d49237057a090c87d84c30c5a0bf43fa8cd50b8217249b78767009a1c1c3cc8777166e0084012918706aa33f41af47778eee4d723ccd131183603723bbc5eb00060fac2b34707879220fc66d90ef08fa05340874373802e0614383850b06e616c451847078c2218c43bd874b0e0e49f44a293570fa91c1e2858ed886e7)))) (q (q (ReplayFast.packedGroup 6 0x165c4da414f94d601ce4fc88dd057a0594103807305e2323c0e481250546344a092c165040e3b62039c125002e01cc46e89f902ca18b432482bd029e2d1c57b82fb0b6a469c0338c0d107247fc9b78779176a18da039c9f911ba129c03990f921f60a4c1e8924b294e31a2149c8dd13f2049425382930c9210d44b389b706d216dc0b2864d0c2618cc3bd875b0ebe0da60b2864d181a4e444a242fb93f205945a382cb024a085c1b2879d181a1b7441c4293a1f60a4c03342f191ba27e432484a70869049609282f11545049625388dd13f2192421a8125181e0bc646e89f90c924eaa092c4a711ba0af44fc8649186e05945a681bb21f243ec0928569288616fc60a4293a1f216fa092c4a713f2237487d90f9024a129c46e82bd13f2192461b8c8f02ca081c5a68c1503da0bc42e58fc105250bc60b28207169a30540f6836905270724688424585021f4c361416593f2091446e816506d6249c2538073054601bc15e829304a23ebc1e494b084a3471417d424586d6249c253825082cb249c1b584a7048a0594128c073087d09161b588dd124e09141cd8817002e22ca0b2c92707360dac34d801715fa187460a8b4d059609442b481650232486c37287a310861992128c64d11ba249c128839b06d6005c57e8f6903d61b2a128c4ef0dbe1b843a387571ada49f20b2c39b15fa129c46e892700de0dac15e947102ca02dc381879704a20d2c7c281eb036e2d3455182f11ed11e5e61294b08d370dac46e8927048a0e6c6078af700ce1a6a381c36b11ba129c87d849e8d370e6c1b588dd124e0914607818f1ba202dc7bb8a9e87371a6c1b5860911ba0af41cd469b86d62374253932d00de1a6c0018257161e4afc96c82a5000a1ad234dc257238d13260b281eb263d0dae1b589270e060dac493869b11ba01bc264864d0f4a20d430892330ef61d2c3ad8459171a0f44775931b064a1e5c5c547a592ce0dac3d289268f6f02dc6f747a591ba132415bc2bf2466436c163877b0f0a05fc36e86f328e20adc171469b91ba029c2648b89181e2d1c34d8a9e856f093408c82b706951a6e46e80a7261e097c31b87ed25da1a6c3c244c989921c0e5c788dd057e129c55185911699132646e84a700ce132441a806f07a20f92264c02d11ba1324053806b11651326033802d11ba029c0358af709922d1c3ce86dd1a15192e01692c08b3b097c16384a70c9a192c30c85b709e646c42ce879d0dba1db440783fb1595121e30d8611144d0eee277864d1d46175c2ce41a59f0a06941a5436b8c122374253836b0736367c32483bb14e22caa1ddc8dd094e367c32483bb11ba129c6cf8649106a0f9e1638694873723746478b4486d7237415f892686cb187416586650f3a1b747b48d0124350d4e0db8d508687129c326835323310abe66d8f7b253d076e5e78b3d15722a520e1c3cb07c9060e73380932091049e062860b18ee4432062c5f32522029c06284fd0a6644dc1a1948d220e1924323939b00060d94357812e818b194406281270a5e4cc2093c0c50be614d465d84870442076a062c5f30ca6031411a8535045e0f6465d82ae818b194429783e9014e47b42f981db1ad63d3a053c60b057e01bc0628dd128e2029c87f8abb14422e5c040839a818b526c03784c3057e060c9208eb325a603140b285f10386049c1f793670e0503166b2833d09864b4c06287630389049e1b583e7024d091612287638afe1c0a382c06f02a5091612286cb84ae0d2a122d49b1732091480e46bd857e35c235ccf930d8e453c8ff8ce71a6633c2359c4b90d951a6e0db86f326fd0576303864f0dca30ec0db8c6d189e09340f5815c8d2b1a5405b922b0d8e1b248ff86ef27ca313a34ac4c300de0afc6e8816502fe4102349c40d14211646163806f0b221bbc36486dd24564c2481a4591a642495c0bf824d28e23e1408c8f3688a7181488e4079897a21443e680788867192425a8f1e819300ac2c080c88787181c3b043718c0e1c42166d07f08a63d5a090ccbd024229ba158c8b1017e2b920f0c43306a9067e0cf81e11c620df471941e187020e147de419f9f6e38b41cb8fb882430e5c1c2908a81b311fc267404d9416275a022c1c92626348a00fc045038d0016008801f004a191c8838005009a1a4c06c80030d724aa45668b550d361a549af819f0b324634090881123f1048610386950e0a172c41b852f0d7e1acc2c883c281b31924323801100460094898816b0d79013659b81e104921732002c011220e04bc4af8011220e0094026856901b21a4c32485f30bd6191c0909235059a4aa400284850d2a44c43b18cb90562158c29f8257196607b45094121a716013206ccb3724e20782026c04d0022441c09080d906e215e44a68011220e26344af8647131e16dc1658d910f4a1212090c64902422ecc01588e5103e1eda090c5eb0afe18fc1b8810b0c81013632486470c5a0134033802b0f6e2244026862d0056191c03387bb155a22d40908f77036e02fc4648b168f7718b4026802b0f76046c43047bb8c92261a3dbc07d0be6164c0958ce4824348cc97f877b02422ab2343c17b224115ae27c85750c4a504c7678083049244a4973455f8e461b24806854f895a388a208c2c70ad6436c04a867c867700b49ab42d395ea39041cb837d1c7d02e637986d10dca02e2147ce670122) (ReplayFast.packedGroup 6 0x3eb440984bb023a02bc03a83e52216285c1f6852f0fe61744093813da2860b0203ac0af097608b403a40af80c23eb425d811d0c16330432d8a17018a01d68f6840b0ba101863058075015e01842c0852f0976442c60c865b00560314205406180c2172493b85d109be137403a860b024e09640c987eb23da04f41f44127844e01ee0628f1e80c301d4305939909b635742e880611bb20bdc32d822700f502be2bf80af226e04749b385d1027a049ca4b8d5d273104f68e0800307de4c9a093c57f09be13742e8936700ea182c61b87eb044e3202057c57f00ea17cc2f6863f0c82137c2e89277186e089c8de407580ea15fc23c8d9880eb01d4057939881fb18647cc40af832a060c03a818b032205fc22e810709be0424078846d01fa04bc78f85c90b0215a42e6824d26a6047430588130582094c68e822b0226049c1f582d107d246ec1928179052e078c30780af0c6e49d43bd81bf082e1c8c2148b7316b22da45b88f6505b502be8d181db027a02ba0bcc04b02f1060e03a8195031606440bf84c92732041c08480f108da060c09782c11e3d060e9a9939908ba04743058561022615a4127804b0c6e0d1c14b8ba70ef614d412487bf0e460c940c1886711764062127c5b5049e271203ad353032a0b3408e80751aba15a472a89c50b6a05fc127c619049d0f86305919f05823302166c1950b9a062c0c8860b059a330426582c10316204c68e42cd89b21b041f68126815f02bc166413d94a6297409e884082f30a2c55a407580ea01dc2e2411da80204740bc81c39b1a17320bcc1c3023a12ec323860b05ee13ec46d411d823a13ec24d860b097635c432381790456201c404853506a201c20bcc11d09f6126c30584bb2802191c0e18259194a12640bc81e70a5a311a0e1c60b097635c427d8561043e171c2d341799f5a12ec0e1940109f6126c042817902f6442c1a68d6b0e2e191c305800b052e35e4553862b0152178a08ec5cd07c2175425d83e507a230d427d85350ba215fc17885b51ad63eb43c78d9b18b615a488284c50c1635c4a0084d9197631c40ba811d08ba167208ec5b50ad211741608e35020604742cb45d58c1612ec6b884fb07c2383c2e8857f05e214d41ec91c88b3b2c0c4c84597960621c21f0c5d10afe0bc430584bb1ae214bc885822d07c114c64728b2514fe48445d944f982361ae2264c4df09b64e62147c2d5192e0a3a24ccf871b35119e1a683410b0d112e040807f02de494c2ac443f93ee0b1c50444358c3228fa205c52f07d20f860208070878f24c448c81bb12a90e9e23c878e874b4c4c689417d881e05f21cdc4ad0ba9026e610809b18a90dae4638a6521160e1c73e435b80ce4ef2199ca83069a12fc23680cf018601c41f4433183da0eea184c4f9226e336463342fba6e2495a149c8fb06b22392127c981278a25ba11fc6c119124ac2088c367058a4c3a073c4c3057e01bc2649260807319142c29107001a00e40738110834313f42b5419d8236486a0b2c2c7148d056e2b9901e82af019ca014155874a463a0a4c94904dd04d6588904e806f08fc0d0403382ae04d41d381491ffe3ff409a80371ff6093c7958ff700660c241c4842506621be437e86f50e6a0f1c2c481550756400c033846682ab00dc793414982ca041c7d0413582ae05947d080ed1ff205947d08f5302ae04d422681071ffd04d60ab8f53006e3fec7fc813506b605947d081071ffa0df47ff4135849e14c479541259736133a01bcffd05263ff40aa81071ffa05541b58ee707b23fdc7fe8fff049e3cac01b8ff9178e1be43808715012e3d4c0768fa0806f0dac773803700da01bc1278f2b1ffe0f647fb842500663ff41c490af026a3dfc04f81251f8a052461988d70d1a0eac37f90030a360cca0a4c765049e3cac7e28fff1fee109485790030a6e191428d8bdf165a019c08d913917a504961b58ee7006e0f6c17d403786d63b9c7fe803700e205940924037806e055209acffd06d63b9c09a9001093205248b441359ffa0dac7738135029305241494135826a0dac7738fff098a093c79583d91fee42bc212939911d104d67fe8fff06d63b9c09a83c102ae0f647fb8389049e3cac01991e10232025c04c8fa11fe603b411091ed1ea63fc47e2844b033a056c20586a286d702347fe436998fa14ca17dcd2b1a5a30fa149c0971f41093e0b28fa101f2055a0b2c0971ff9055e72380931ff9002e2bf936700160fd41f0928282ab024c723414f945e01ac9d441259f4205540ab8d2b1a5a196a039c24f12ce053c0b282931e6207b436d80730dca1e8c092824d0afe4082131c5b52619053e131814e80e7093c13a807305f60d9602589ba824b259c1278165052607b436d824d1e621b843ab86df0e8e098c3268a9f09de3f542da85cb0ad20494290429384c60bec4a2426385f60da41b2824f12ce098c03982fb02ca0a4c5c481ed03764dac74486cd0ad20c8c3ab8281270e3f521b4c9b906ca259c12781651e621b7c8a2812516410d96039897902ca259c17d89f9137216745549365136d0bee4fc824f12ce0f4416583650b6a40cc2d484c503d645949288f68849f093c4a9429380e62e32127c24f05264e02127c24f005a26ea149c2930ad2093a178c5810055093e0b280731376259c4bc92330f0a1bcc1279256852715a42bc857f024a)) (q (ReplayFast.packedGroup 6 0x2f320d8c00b019b0334039845d00ce06c4479861508c624fc89389f3016e4b0c12f8966836301cc253845d00ce19247a48d87154a02dc19281b1150224fc7bb90cf256a0d1c8bf833f036e183c52441b19b6a01ca066c07308ba06c40668d86868f4f2c4c541b1836250fc0394317a456259a0d8c1b100e6129c22e8a81019a110c308832506b601cc1a69466836306c422e88f308c6449c033880b121601cc2db8316836301cc22e80670362242c479861108c618cca5287810ef21d4c86e8283062f0bcc2bd88a083630c5c03984a700ce029c037835328ce0fa40d88bee862f019c9128317068e259c03986dd06a62f945f78483057224fa1a9c463287e52921a3c073094e11744798463294a0d0419cc2f319fe15ec50c4317a8c228a218acb2112cd04de81a813724550c464a2806724f9006e010801b174a298a184c62528dd0c0630b91450efa4da41a98632854b0a9409742f78c0e31b461d864f049a06dc372880d045d0bc62d68ab285d30f440928d4285b7189431d8a350fd10b4627d88d8859b265c313916f136a11ec22e8073026a4b1c196937927021c9c4db85690e1e0d64866809307410ace65287e8856345dc76441f5898605843998f4f03ea43bc54241e1862a0782157c5b1151109ce2f68272839b4b446c1412781be345a03ec69f1429007e03e86530ca205c400f9259024e0732147c60b062d0a162d6854683b3076415942838c322792009c0130e250a061258b3e84e717946fe426389420ed2124c4ad1bc9070623c84e8826b26240e08cb7026907064c4824912e2218409a877f129a24dc0e0898304b702fc0c08eda838324dc1248971026a1dfc0e0894d08f212e412d8edb1d9205fc36384e321ba3c4212dc1350efe25341248971038211e443080b71b0e261c4c284ab09a1092609a824908f22622124c937026a45ac4a6825d0c3a0aa46f08645130a26342b4857f131626240ca8249242e50b444583fd1b8e260a124c00b131616c42d6891f112e263a0d0c2c70fe104d609a898913220684016806b0357002c4c541a1926e264491989710342218471e895e834326244b88991032248e47d68339098a3c4c4af417b8b5a116209ac991126e04d42b4802d00ce253400b81ab1316002c60b8d51069a06dc66e9342826b04d44c5800b131104d64c8893724661dec9ab891f04ae262428585d1132a17342c385bb131d04764c5800b15a5030e2c181a1026a056c49f80db023a0aac631817b01862be45f68b8b049211cc99e81b705aa423c3c6424995f2036c5f6862302b62e2c4b3893f0c0e265c1fe92f70dde1e7413182fa8187036c0ad893f023a0aac631817b026a030c03989970492187c3108ae88493259c4c48c63293a254c16a825b0c0e13ac2ec92d1226e4bdc0db83250daa2c8412486cf08ba51ac4d1425b93460ff4451868b064a1b1c8d68536818724fc0ad80db023a0aac23980c2849f16dc2d0424984fa423c4d1417b9312056c06d893f023a05ec09a836b02161c5c389417b8cea05ec89585ca826b056c0f9411d9802079408e89bb0c8a19042f6913704920b540f98135136d09261d18a34823b012c27d8cfb036e259c59086c723fe04742d581f3101904760258cfb036e327c4b38b210da21e14367872909f652741928d6b069a0f4461189970c220b540f98249014e04745888632849313e4142881c81b7056c49f85690afe15cc12489bb00961f940db80db15f2184c319877b0d92527413642498b0215fc2b485290a5e09240538868849326ec4c48d550431056e80f857f02b626ea112c52f07ba054a0adc15b203e08943b18868848311944cb4225a03e24fc11285810ad2184c15d80c5184e265c10c80bf255e2b4a112d01f044a24242c087a8844b16045db8569127e2be4216821980e628ec4cb41e3805a0a8c58782c31c19076e08d8966834315e40d09352839715e432e41c585e21e6c015414d881a01447758c2d029a47d20dfc1bb03da2c8436683230432022c140418b89fa07120c1c0bf132d05e60169232829715d438e93d118ce0e8c188856b24e504f644f8272823b23846a98900815f02fc22940ab9b5214ca03ac5af156501c68cf85cc80c3052c1638828801701843c78fad102612ec08e860b00e215fc7ef93670016174427e927707ea18ec89485c51efa090479c83090d5e0a0c0938b7f264e1a42038c7c300c23eb425d811d0c1601d40388cc10cb617cc062853519564722038c11d00c23eb403a9353097604f48e4831f015e0fb4038801107aa1fcc3df8d4b007e3ccc3c783510a0615a48f0865318b61174262860b058212c412a87c705460ba407b80ab0b6a2c0c4c8843917221f14568809104f22fe41588a50827b047403a9353015e194c6a580610f1e3eb462d845d098a204c25d860b225a08ac03682251e9e15842e685690b6a0fd42e287d518e21364124813d064a0d341ec8529055e125c05885ff0c1e2c0c4e291a303b6060c12d81790cd629fc3988a8a83072d5c43d8b2482f3096c55c8ba310f62f8a09ec5350bf617b434482ab051d02be03a935300c23eb440984bb023a0f9450b83ed0fe602bc68e8f430b9902be03a8d4b221601843c78fad023a285c9a984bb07ca0fb494185690fe60c4c7178c5b098a204c09e85cd0b6a31c41f083010206202c0e5407580c2) (q (ReplayFast.packedGroup 6 0x46ec2798135042240640898bb91c4a2192089c211203234a46f7410f80aa01ec1a985cc80f716042bf807b07ca0f443ae91110b8e087c5a5407b8cb20f5c609823680ab16042b980550a6a326c02a85811e9e15fc005843306be04d202ac58109ce137c7a7805b014e03142bf85730ad208940058325143e14a41a683dd07b201ec11585cd0866463ca1287d51bf6044c0cb850d09e6043c6fb860b05220154147410fa84a04d45de819f05c2043c4b984170f6e2e3a279d0990242529203dc3dd00f5139e062860b0fca0f74707865a89bf15fc1b2c22500160d92219c8c908f90d4e2e38d80844b0d4c76e8225059e4bea112c2570b9a16d41a9901f0b021d8c70d84330576182c2de83f3018a290c32d9107044a21fc98c815f036e0a8c5878acf0586291c29844dd9e9e054a219c2bb0865136e16484d98de642a2268c25d132e1444484442d837610b2265c4790e3913268a885dd1a6d12c648b891b10ae2ae449044a198fa1c5c29b449982f236143bd44978a0e295a234c9690632246a054c60b01510fae1f58d7688b3415c2978fda88a7252c67d81de8893002c2c3431d95623eb20e3c31d00a102aea2a86090afe190480f90e30bde17b496880ab16fe071c93c8c85096a49ec1e49282887311cc01c442d8b6233ca214c5b103763bc49b44205a02650e41024423a07202fc977442183761082205c0bf1fdd0fbe2d183e284170c84105820d1f9d0fae05d8c9486fb0df409a437786ee04d21f0cf4f07c10dd61ba813487c33bf40469072876b283c4a343a7a0fa14fc83343a3a4f617e42d5438f9aca52c461485c886b716d414f40e7816e039a0d2c4c304ae33d46b881a486a7002c0ad4343801624fa19fc0c900e50c66562831886670c940a641b3810606ca18cd357127d0b3e167858c862f0c5c49f431587a22f5a179c8a514c10a0e93f82368503441c0974271862a24fa0e0c1c118a500e6154803883830fc4630857d0ee906d625f8a79087906c66c7936a82fb0d54021823682231d348c7838e814b32a48834039822219142bf8039136a00e4322817d014a45ac0d8856912a609749fa892704e216c49fd41b1961e485c0b6828105b906ae15e944a82fb00e497489b6822324fc01cd16b032a044450281c122d600e2088c19509cd029632180b70bde31340528110807300e45ec40a5814a055e0ca83a6814b24fc05f916b10d20af40c7944b00720292088d351132d033652680bf115502d65fb8319180901862c385bb169500d603080351b8e006e00d80671bc600d405a804b08ba03345be81790ef24e6486e84c524862cea066c03500c248e400580b5009616b45bd88f502f22a4471e8b38816b006c0ab84630c2a018401a80670c6602d42d68875035502d60308035016a21d45b240b5928a00d403088752472238c71e8b2280c300d422e80670c5a02d42308615019a012c030811115b22dcc31987850de614143c78be102fe13b49c483a28223018405a801b0b5a055a030c0cd009600d405a846100c21174033836717ba14145ed84f30b6e0e8a066c061022202d430a801b00ce343401a862d02f902d601a862d016a03340bec2c515b1033603080b5019a006c55940cd8b5a044205ac62d0096018401a801b00ce02d45fa8ad9179a25140bc877b0f9a157c47c40b588ba378c0bc85ad0ef20d9c9cc90dd0a0a13148cc8bf280c3002c01ad463016a00d422e8060816b00d405b801b08ba019c5408a7b224616b41a3917f036e1dc2030c6d90bea36d41a0840f097e3f3461382f319fe0f542bd866d196a4b6201ac45d0036019c01a917d15020d1c88f8325215d00d601a801b08ba019c4f990af15062a04192911f068d00d622e834d2681006e066845d28ea006c43380b50036033422e80610c2a118c01a817d06b60c94533417d80ce238c23480b7128a4c04460403588c6019c2558035176211a405b894526022d0a01ac4ab00ce1854319877b0eb61d2c231841906b649f401a86ab03d604c422e861506b60c9403386330ef61d2c93e81b7094e1de427790dd0f021d4c78e8ba5036a05f41418a9a82fb1934643896480c302d400d864d00ce01842778865095618441ad8633064a1dec3bc8a8d190e2cd205ac01b019a02d40be81b1066623d20d8c17d09560ccc5f3417d91e22b6a05ac01b019a118c05a833310ea262a05ac00b1391018647c84ab17d1006e22e862d0362006c56c8aa500c202d4231834d17e902d61a6898a80c304c422e862d0362006c56c8aa5064a361c05b864d00ce18440bc877b0e96147c2ed92c31289006e0d880cd094e117400d81310c220d6c1928aa508ba4e64262924900c2192a00dc45d03620cfc552840d1e92183432484a706a6012c0bc877b0ef21d6c86e8343076a02d472b801b02f90ed61a6898b08c62fca1a9c45d019a129c924433f819a002c1b341b188ba36d40d8833f08c20d4c066845d076a002c2828bda876b033403385b709e60e8c162804a874718540bc880b0f0211249c94353819a002c5ee433f83621184098899d02f21de486e87810ea61dec066861508c2129c22e806706b60a0c1928813273214144ca926b1cb627742628b2f049a450c7008f6483630334326845d00ce36d40d888af026218440bc877b0eb60cfc211835b064a1a1428283c126c22f2a19fc8f9095a) (ReplayFast.packedGroup 6 0x182c6dd838b132e0cb40fb416981da011432a810b09c503b600d8d59013235ca066c3890269026e00d85cc808b026c0228c508137006c20d404f8a9a161a022c01b0836026461e4037819a2b7a017c4610175006e02280370036182c304860d005e072404d8c5118624c4c506804e8137006c19a404f98aa310408487e0808b006c022871b0caa013c72940458c1601146d0802f0392023404d4045803604d43058381070a36ec01781c90ffa026a01bc60b040e072400d8335040e00dc04d80450036182c30485c70b0e17942f08c1d18a231040768567047646f43f0409b808a006c09a8655013631e41c08e5318e9026e00d860b0c12171c2c3865502d235cc04d801b026a182c2f285e10cae18346d0856706f608ec6ca8259237a1ee41768ca30f5600945824169803604d430585e50bc2195c304860d07020e5c0768d930ace36943dc8043047611f40c8835504b200946b782ed19462c12076c01b0caa026e38d804f8f2a0f7a022c01b026a01146df8c7f1e9e1ffc62e879506a5011600d81350c161824022845300ce4c4c6358d1b1e9e51e201bc04f040e00dc031801b0c1618242e385870caa17942f08e530ace289441e404f840e00dc02282391afa46f40448d08808b006c30585e50bc218242b481df0cba07fc41e804e806f195400d8063008a394c01b81350e2e026c1c08d4f041a346a04dcc39041a30c2022c0630e3d00de68c820d1a91006e00d865525a5006e01b801b0caa182c1de802f03920e5468d80931861006e01b8655077a011400d83b3033500de04d823b006d026e0178259008a19542f085e9047a00bc1ae82990d120fe4150848d01d6026c0708168808b011401b823d04760dac2f085e92525011617c801b01da011462040ed81da0eac1d980f9196235bc6bb844d07d5011617c9494806f00bc12c401b803600dc30585e50bc218241438201008a00bc0e49313074e34640c487b50ac60bf2022c01b00890806143801b04010bf630489c523e61a62143c01b006e182452f8045005e1b0464092c5273e14ec4e24045805e011200dc2fd005a0a1c6be83a50036042c0848c5d011e34221d2ca5f14350bf617e84770f950bf6305806b1369062632b82a3074a3ebc167818905f90a1e1518d7c806f00dc1d386550cba47ec61583de806f00dc01a80671b920ea462e80931b7d00de01b82018c1618240179313039219541de82550402344451c858b074a0bb41518d15182a0a1c0df8b4c806f19e452f85e50bc2021401b9282874f020450d401b8036019c6e443a58c1618240e483a4866b195419a43958c163b621b5c02f06bb297c30482ab0c1607246898019078e44ac1648d68808b182c304804486a70e346ce4351858e1e4a19ec101020e3d3c1ae432185921bbc84d42e18c060b6e1648793012a4f0a148c0b90f450a3e12f8b9c850711242e4424f9b1a4b2211bca012592363414f42358986032e15f806f0d7a08d401785e51f0a0a0c8828abf0196333211ac2530f3108c63088410815f12b4057421d8576095c427420b857e1642102d31b092a2804267411d93f61e0c08e41f7927e086448341f39e8e227a062c06b0189067e26a889326ae27220ccc4f709ea1ab433b41978642082c76f8eee82fb185c3099433148222b456a8465073505be76c827082974ebc0be412b87c21fa206dc06713aa29dc52a8dd50a25031603987728187192430582c10edd02ae09582a90186002c05584ce818704ac01c80db01e2386c2bf90ef283a030ca0d82a90c8217b49688b7f226e17ac27e93ab0e16031412a8807036e02ac0a5836d23e61174005803306ba4b841d389a71136134445640db825615fca0e80c328360aa432085ed25a22dfc89b85eb27561c2c0558e1b029647cc06284a10072002c285810d195e036a095c57f27020314061857f0296160c63184a1191244ac095836b026904ae00581f2823b3cec6f983991e7d036e16d8ae3023903162bf85d08187002c6dc80c280ab0154005860b1fa2133a02ac01d236e4d4c58092828077042c01d401d81b6015400e852f018a0874111811387de1732062c055018a0074295860b0b4e315c2e3865b07b608ca06dc01d0a5e196411683e880ab036c005801d036e01540bc877b0d9209c2087d24d07c5036e005893f0016259c2bf822500162e3c2bf801d036e15cc4e2800b182a01ee30c824e80ab002c06d401d821e2ea465d8581021e00942b9836d0afe0154464800b08662ea403d812b044a171c19284ff0332008400e80a70ad2142c08982350cb20f94713816f0792065a0b7c207284a07dc12680731a3a532c0bf91c102de067c4e2861124ea2e2a0fbcf0d010e3ab20cfc19f1e820234337419f8b3616dc0f88945122a1afc2d987e28227160408780250ae60db42bf80551192002c2198ba900f604ac11285c704a60c9427f8021003a029c06285690c16087c78f876f07ae0814267860f0c560fdc68e8e27296a133ca12824d02fe470427984cf284a01cc09a855b0422406408991f724ea2ee49dc412b846e08c432c81f70b9a4d241f2410f80aa043c9d98b12821f15fc02a88c90b02002ca1284330ae608940538569064a14a419e8351231e01ec52c86590256043c96983e5032e0f2494f8d1d089604d41ca8089033d065ea12807307aa445c040869d1bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x3e440f941ad800203cc09c81690576330403884bb225a005c0338ab70236164c97f81b709b905a603380171156243c12e92330ef61de486e80010dba184415d8601198222f4038884b1dd20b2c7b48595091104e600082bb027103ce00b894081db00040d640d1826a002c068856f137503462b48cfb036e271401689572686250a038c0d101e603b40388cb717010406567813481e705a406880ab007201c415e81c5031e0aa490b81c9135e03cc0fa93ab02021a3a0e2c07101a205a40e293ab014b029415241c581da03443bf8b8082d30344a27897701db24f40e2816901da03cc0a88095277d07160688169059209d416f8071098607120f6c60705b5071615f8d9f0e0e0b548ad80a5090905a606889510efe05a20a8c25d05920542076c0d1015626ba068c1c5136601c4068804b01da35e44d740ed936601ac068c9b301a203b419d8a5b13660344076831903ee05e43bd874b005a36cc192875b0283374ca2340ed83ee03444d9807100ea03b40058763178a01ca076c0d103ee03b40f689b3005a07145c19303153103b60fb80d10b5e26cc038849901da206c19f8b4081a301c40a0820d01a2029c5a040d180e205044d981790ef61b24068820d028201c40538a98841b01c40a081f7136605e43bd875b0e9600b4308817a828326cc0fb85891452002c0a08a2a83ef26cc0bc87850de600b40e2820d042627fc0fb89ee842726cc0bc8071136235e4109877921ba00b40e283190676296c53490db2906490a11cd2390631084e0e28b8304022d02106c00100e2083475c86b112cd08361068071136605e43bd86c901a32c84068922a841b26cc01681c500e20adc5344205a4661e1437981f7a676436a0e2c00100e20af487b81f71366071400b81790ef61d6c3a5802d0c2201c40bd89b083ef00044d981c5002e01c415e90f7028305e43bd874b005a142c079927d02820c420e7c1b7039907164d781c500e106b615e90f6834f48cc3bd86dd2602379c15c419b85921b1c36490dd0dde069c3544071935a002c03889ae82cf191c05dc00102cd01c64d681ad033601c405d89b30f9e1dfc23c89510e3a0b2417088671c3e2e943c79399026a316c0e7800f220e37fc090419b833606b605d8976833701c44d980ab000226b423c877f135e25442d689b10c8e059e81390e6816b0cb409a407180e2059c0cd81ad02f207dc71e80b5168205e43bd855f165107de05a8167035a066c4d6861111fe0cec44081f71402240420888b883ef01c405a88ff1206219c17841ad82f21dec391819b00e202ec4658973035a2dda0b3c9ad0016059a0cdc9ad033602ec53489ad026205e43bc878521ba1bcc25d8a5b26420626683924280e307dc0c48131017605e43c286f3135a12e4585846d25924e64935817f262201c20fbc9ad03ee062409881790ef61b2491580b704be00b467c874b0ef212e4308860108da3e4414283fb0d1613b44d680bb040227fc5c28b87040a4e62100c78503ff1bcc99d932083ef0624098802d135a02ec534846d0f1e05fc86d8a5a831326b40cd89ad031226b4005816702f21e1405d8b8301722d020f1c78f1b1a026a0cdc00b1531062600588fe82d34fcc05582cd134101f600e807c82cf02ec026813115e5048e6a8917f27063cca05dc0bb135903b60058b40817724f409180ed136602ec0058925067626ba0a0ca2d0676300a091c0bb01da078c4d940ed81da24fc0768439289e04d401c845d11fa265c4b380ab1ece2fea076c77f017702ec09180b501da04c457988ff17a61b8c12e80bf25e2102c22e89d917f5048e05a80bb0262371c5fd40bb817626ca076c0bb153a04c41a18a9881c3327c1eb8e58817700e423c843900e6513c09a893f11fa2bc44cb842317c902d600589ac80eb162403a40ad8a863bda026c275026201140268b8881371424160404d897609d40228131119e2dec53692ab12e6012c413804d1d9202dc7c8846d259231942fc939924d631a435385a4809b09d40228131119e2dec95589730c2e1b443c288750c6a118c09a404585920134126804526e64b32026c2c90c2e19f4022c5690b9216d42b482c90c2e484c7cc402f816a244200dcc0b063228ca000c09b0002011400d802f07661742017c02f015a013405d40ad81da01140828122809b000407680450caa041424680ac805f03b4017804502160622017c45d01da011432a8d4701c10006022801b0cae00bc4f58000805f31f40224001808a3d3c02280ed01fe042c01781350002195432b86090c1a059c0268169033633a46358d1f028223bc05d419b8002182c304931282d3006c6458c93042619ba026c1350c121834511804d1942117c513402f81da0414022400181da0114082802f0b6a1314405802f01da006c32b8609000200b46389464805f03b40228169005e042c0cd418981fe3282017c189008a195432b80b702ce3d3c0768045021602dc0b4801b03ee00ba0c4c0ed008a042c07681ff031205a400d802f033607de0fb8d63013236ea0fbc60d084a265a0cdc1ff0c1a518c650402f8c1a07dc4cb819b005e32620ffc0ff0089066e022801b033507de022801b1b2e066e1d885d0831305a430680ed008a195430581350482066c6e281891b2e265c49f803d14c60d5438580251942098c2a8419b821601120c4c60d0482) (ReplayFast.packedGroup 6 0xb406941a182820624035802d0b622c7c3e681350e46142c3b380711c8a25cc069c2c701a506260358b1f0f9a00b4285891b0b62378c91c84970ece12a403841418ef605e403541318b6201ac0bc877921ba00b425e89cb139a062486d40df8a1604c40bc878501be0b0425d81410342033c4ea41a18b5a16c428580cf1406295405c89f482830b0409881790ef243743bd81a1028206ec09c86010e221b740388b63218a097c43c88830aad050625d82c1026205e43bd874b005a05046d980cf12890506160813102f21dec3ad8601064a07cc4a2813900e24314446814110e507ce0bc877b0c0244e403881f3218a223a0f9c1790ef243743bd860100e243140eec88d0e8222520d0c13102f21de486e877b0dba1b243a5802d0c0249f429085270bb60c941368945227201c4862888d0342223a06fc50b0262037c0bc419f805a067c24c41718a9e12b466940d381a6378c960817f094e46520b6c16d1ec2291200fc01f0e09058e328864714b205c40b1401f8ca20af40c7801f031e194432482bd03ba0bfa00fc229003e058a0eec06f06e5076e22f8134838b0af4067405789d6015a0d6d4690ccd06a605f83ae834b12ec068419da0b641542458f8a830f0d7c1db813482fb01c432480fe81cf2c8491581b701cd000600081a4829f000492a413b80021fba09cc0011981046e000826881ff000487f40f380021e22074c0011cad03860008ca481a30004896404d8002439a01fc0010cb500be70f943f005e11c467f80f323c2312c068402f807e382c43a84bf06823c740fe887f029e2134238843b0bea0feca1f8cff07be0f0407080e9005e01ac026402f80020b54267807127da0a2c01790f52112147461f8fe081d3000409d40e1868212fc1ef8cff1c1611c421d840f07aa17d4613822b25b101360268af681bf1dec364816e819f00046b840c78002513201fc001068212fc238941922fa031c21d80cf0bde17e42fe80e101be06a467f80e903f600fa074c0e122fa0d0425f83df07960f04238843b0bf2037c2f785fd07f602dc2dc9419129619b407f80e901f20a6c7df82cf181232fc6778737062e01c436386d1229e1e142478179145d038607080f38682506423884bf067103862388341097e10ec207917d0b7203841ef866d07aa03fc07480f9010602045d3921705b10386000834108e216e425f8f1d174a10ec2fe85f90bea17bc0ee87451f9903461a084bf0cd9030e2bb8b6e80cf12d4038402b826a03cc005811b0186019c316802b127e086443440c3826a03cc005811b048218b427d80c3044a007489b8aa105560b540688c23209e36f483440c381e6030c2b980e10fca18b408d802b036e04d400582410ad205f4318877b0d9224fc9b4821911510386079811b026a002c120862d0056030c2b4857302fa18c4192813901e6030c2b984fb184614bc19285690c5a046c015800b00e604d412083d1249620fc6c585c71e9e0b4c5de84b1042a1f8a061c0f3154200040798c9f09f6191c316811b005604d400582411846030c2e8836901c20aca061c611193e0c9400580c30c6a04e6038877b0e4610dc4cb411b81e6046c316802b097e2a0c01f8818823703cc3168365003a0b4208bd257041252aa079c06b006f00dc08b8b89006e045c0798ac8822f045c08d83471759046e08b803701e7013491c80f2822f045c09a89e3149a2adc0ed8554822f00dc09a8117009a22ac5268ab71c7a076c69a411781e600dc15a804a81e700dc09a80f3009a22ac526811715bd03ce02580f312e62b24536846504ba34d494b877b0ef202f406086c90e461b4c156942f25ae401476a8187098a16d408d8437098e0c9c339411ba06601c2079c0f3149a2a1c164846517564df2079c00101e6012c08d845d08ca090456f8a1d165a12f40c881391c2235c209cc4bd0d921b7426690d70412466c271411b855a34d426c878481e7012c32382bf055a03cc69a877b0f0a1b2436e86f3099a0b8c0db824d045e07ac62784db156d03ce00086b10481036e00090e2818b000433f4037806e371c08d80370c22031409c80db0c6a1de4932846881b7005c4aa40c5823600dc20681ad08ba361c18a8034806f005c1b38017035a03cc31680370c2e031406d86d10f0a067431840dba67e3ed40f940c5898a03cc01b86170236005c09c81ad038a18c4062877b01b61b2494b90331c1207ca0e2c62d033b173c03340c5802e185c318877b0d924cfc0f9884b0b6a1f1c0624037802e06b407988ab15be00dc8df411b835a03cc09a81c5023609040ce411b832a06b400b81c5139201c409c80f30c220d9c0fa80372686501c31a877b0ef21b2436e90dd03e6486c7b48ee90236083c2a541f5897601c400b8fad098a47241e0873b252e2b7a0e2cdc70389076e2318aea838b005c0d6861115ee4ea41a3885500e218d43bd8739038a0d840ed886a838b3ed459c41ad835a331c1dc80171e9e0af47028c2727521b9a0d6c0010986090c15e813901e6005c09a81c91ae2196c6478067220e1a3c038812f13320f1c1ff84a908ca48cc69787e30d8a1dec67e87390232124c2c78cb2833b005c57b89071e7a265a09cc139002e26d209cc13902d3064c75e8257063a430209cc0010272019c15d80f3002e05a48748cc100e206b49198f770ef61b2436e819d016e)) (q (ReplayFast.packedGroup 6 0x142c6f182f100ae00a405b922b1eb5015e59880b901a225ca014c06b00ba05e400c800905e21e1400b802901723274004897e805331944b3401980b604d402e806b02f21dec364877900e20064590802900c2015c28a934e80c300a400482f1135100a602e806b02f21dec36480190dba005c07380090c9a00a4433806b02f21dec3a5802d0a3e0c9402e87790c22321a014c071095613bc43740198032005c035802d02f21dec004802900c225b402fc5ad00bd018603884ab10b9017e24c806a805301bc25f874b07d20c946d9896c803301ac0bc877b0e46016c09a80711c8a00243ad874b005a005c59885ad0c2205eca398ab280130174004806b005a05e43bd81b70f5e0c943648b21002e0064116910b12cd0066035805d001205e43bd81b70d922c84323804d12cd004e1b6871b2635002609c805b0a1618b40148013001201842e840098c5a005c02d80290272004c28581fb01b6061425f83d1079e4444765806d07b20022009c62d0a16005c02d815300d6050425f864725a6004c4a5931b0a0208840fd83cf0032035a009c01700d6016c09a805d02f21dec016850b0c5a161c549801302560c9438b805f0f5e044403884cf0206157408e87b304d6075c20189a282a7204c11b40298272016c03581790ef2437400b850b0c5a00a411a81531026280414f85b51b1a3eb42628eb482c70afc01f415380b604d403581790ef61c8c00b816300bf191c25a83d102de2f5498d805f001a0e8c10f803e805304e402d813500ba01ac0bc8779005a005c285862d0c023e140c28153048201cc0b887e7031a11fc56b83d102de017c887861108fa00340148cf71fda42e485f8a110372145418683fb04c219ea0c6c05b026a01ac0bc877b0e46058a0b8c05b026a01ac0bc877b0e46142c316858726360f440b1c0711c8a265a0a9ca01114d04e6323805b002e142c31682bb04ae054c01f83db01b747942e8405b81b6191c00b817102c600bc02e806b02f2016c1158257009a067c0c6405b81b605c402d81a10976070c24640db82c600bc02e806b02f21dec3a5877d005a005c30081a30b5a36cc3b0832500e6219c06d8138834726742af886e82e3005c035817105763b7412b85cd05463aec6348250834300bc4cb819f80d605e43bd816300ba157c434417182c600bc02e806b02f205c40c6c86312e638f44b041718ef6157c42f820110b9058e02e806b02f21dec3a5802d002e058c2f881b71aca0c943d64163802e00bc02e806b02f21dec03782bf0f0a1bcc39180b70aca06dc7c2824d02e2058c07f417182fe06440c782e700e625d43d8897282cb04bc026414da45625b2098c1790f0a1bcc92b920d02c9017602e893e80bf12d432386fb253e47d46a185bf05d2244c8b685ed010604ec150405d8262017c323806b002e142c31684bb14020174026814d045606320a6c62d0a16005c02f814d00d604c425d817114022d6c094805d02f2442c1f283cb033e0a7c2e685c9075a49ac68e419f8f0a1bcc2da8c35049a067c2628fad02fe0b9ca48419f9b9a1de20b8c4bb0c8e01340948a011d2608b41138bff221617442de8587075a332c6f8416f83f632120a6c017046a017a0a0c2b5002d04c602f8647002e069449f405f80d605e43c0802d002e251409889df127e04c403581790ef61d2c18881b70eb625142d6801709de00b46d983250b3e04e402f413180d600b40bc877b0e9625146d98325002e24fc06dd10b0456265202fc07102f21de486e877b0c0243140ee888e80bb05e43bc90dd00ba017c40987f90ff633b45934019897e4c8a00bc0db0032005c0bc877b005a142c09885b1063233e44a280ed1b8e39840cf413181b6006400b81790ef61b24098894511a6179a098c50b0032005c0bc877b0d9204c448d80ed0f9205047c9947d1b8e05ba0a0c019002e05044e7802f0406006400b80ed0282273c0a68071005e04d40bc87790e5a24ac3a1893a829b00b431683d1029a1a4c72f81a3081a4c6c233802104ce17b422e91f503aa0b5c489917a82830064285801701da04c43e481790ef6403428e850f13a104c648b80190c8e142c00b81790ef61c8c364802d164205bc062887702e2371c4f640db81b601c400c8017005a05e43bd874b24fa16b4364850b0c0243143e4816f0032005c01681790ef61d2c6d9832509863c7415e803f132a3b5c3428df904aa0fb48ef82cf16ba2e8206dc019002e05e43bd84ef0b5a1d6c364850b01b605bc4ca84570b8e1f1a06fc49d00e1034e40792430232131424180699bbe01c202bc6151c0d006e2068f4900a232b462c83251fc6015c28f401981be0504035802d02f21de400c801b00d204c406985ad040227d2069c0690036006403581790ef200b40a0875b0e961804388807301a627d44e589ed0c2236cc93e8b9d064a0cac1978261031338dc34240d380360504034860100321c44039806b005a05e43bc80d3026318046d389e9139a281c4b987110c220a3a034c319028201ac0168cf900321d6c3a589451b660c9434283c1288e24ca00dc239247201a400c893f0a1604c44b38dab003504c628585ad08aa280c11889f4803304c44b38131127e142c035817902821b2400c413180d605e40a086c90a1606240d0813100332c841008018826301ac09880d31399068691c81a081a7) (q (ReplayFast.packedGroup 6 0x4d406a80f90f1d05162558138826711b45d2406381a2075408884a70c9a186409981f7028a00bc0ea815f098a052c01781350ada198c3ce874b13ba018c936415f881a00bc09a856d09ca34846ef8d430782051c01a86970b6e1f5a0a2c11101a200bc09a81d5026607dc30c80710956075c0ee8145029716d414141459b96432c331413380160442090c035026a0754005829f03ee4a0c2da85c71b9626543aa411381da06944b940d585aa067c09040d1827212b401b4063866600d2004c8bf113623440048c4280b33ea431e8fb8809f097c12e80d0809324fc1d78966804b073c603401b837616b49c29363064a1b34885874f0646018c93e8aaf0435002636e86c916420744627400184ae3b7400081a50b9a0024638831d27320bbc083812e8013221c000c0010092095c1128009009e006a004c00900020aec12b82250296009458d85cd16ea1742027c009000211f2024cc7d09b9006e2e685d1009e061a004cc9d0012006c26781a70576309c1518d7a80370874004c2bb001245e4000888704ae471c7a78133025d002664e807100020aec12b8225001217342e8824b185e161c2e084bf007e488c00291c70d6a3d3c2694009961e430415d80fb021206d2000c001006a012453a81110036000401a800903f201240408edd057605b43438cbe80933b743ef401b84ae000401a80090446006c024811280370024111822501a9002600080350576033c76e8257044a08cc117804107b63a4c668400184ae0aec2e680010012020496c83f513a601647d6801a80b30aec00080090102095c96c85cd07ea274c0ca801b8012095c2e683f325b2006c161822503ee17442b489f10b6a07f40ea87a10c32069c335401b857608948608b0f000600fc0848105076e0f741a280d48013095c2e681fd0b12329c11281f703fa0aec00082570b9a17442b485890d422c3c860817f13e21b34352802f02be08cc0db859900c6016401f8009096a0a8c09c801b03e605120fec57b203d005e00b8967127e13041054017802e04f2003c00727f907de00389c083eb001c1da41f3800e0bca0f7c007087d0776003829283af001c48241d5800e27120e7c0072625071e00382108387001c5a641a7800e28ba0d1c0071479068600391a2833f001c145418d800e2aaa0c4c0072775061600393ee8307001c402417b800e214a0bcc007108905de003882a82e3001c5e7416f800e2cf20adc00717e105360038a948283001c58a413d800e2e3a09cc00710e104c6003890c8257001c4444123800e29ca08ec00714c1044600389ba81db001c51140e7800e28da06dc0071411035e00387f681a7001c4fb40d1800e2af204fc007166501d6003882280db001c4f3406b800e230a030c00712dd017e0038a2680bb001c4d5405b800e275a02bc007125d0146003889c8097001c4a34045800e260201dc00711f500de003899e806b001c4e3402d8ada04d2015c17705b900a632f803a803f1034038401ba6d22c8409e4007803605e43bd86c9003e001c015800b005100ae003801b02f21dec364802b016e002c18b402b800e006c0bc877b0d923ccc0db800b04e100a649f886903060c5a003c01f0036001c4a089b510d600a44b481790ef61b240038f931b8e2662014c01f000e21ac4a0801b02f21e144bd80b912d1007e00d80070052007c4bd8007026225a200fc0070052250400f84bd003600b415e819302d224a407689bf034e25a2014c00b003f006c0bc801f12f208044b3401f800e26d4112801f1372001c4da801b127e05e43bd86c9124e259c5908075036e048c039401f800e26d400d893f02f21dec36484fb12ce073c590401b800e006c014801f127e26d4493895312ce252416583010dbe1e7c7968f69042e21244dc401f8016001c00f40298036001c014801b000e056c4da40298016007e16280368037006c02584fb1ad600aa00dc00712f601144aa401980a201c200bc01f22bd002625380d0800f016c09a805d00d605e43bd875b0d921d2c0168017040e0064014864d177e47740db81bd001213bc6d983250b3e001c00d8051038e02dc1e0826f04c207ba00dc007001201ac0bc877b0eb600a432684ef002e017401691dd036e1d2c6d983250b3e016c09a937b037a2efc364820700e622dc8758188800f002403581790ef600a4326801700ba00b48ee874b1b660c9402d813526f606e40de8bbf0032192423f86dd0d9248ac05b805100e606944b980072456027c4074007800e38f4257400980ba01ac0bc877b00121b743648017006a068c03581790ef61b2402e8057245602dc00b802d0e961b7400480290c9a0064324877921ba36ac00d862901a630440d28b9480af006400b806b005a05e43bd874b0d921b7402e80090052193401a8ad700b604d4285862d10422c7459d805716a60d6c4194057881a192431480e91d96006a01ac0e712d900a6004805d00d605e43bd86dd0d92005c014805f006a039c59d4035806a017c004886e806b017402f802900320024035802d002e00d459d839b179a327410289748053016c09a805d005216b49a740298012017403581790ef61b240a6806b02f21dec004805d0d9200a4590896c805302dc0148009002e06dc2f8886e805301ac0bc877b0e46016c09a92c7003212d4324800900ba1b243c2802d002e) (ReplayFast.packedGroup 6 0x11405c864f0b5a00d4500811080f70154000802f03aa075c4ba80b90f460d6c8d8407180da01c4094805d0e7a04e2038cc270001011602a804480db01540e3406182de07dc3018061266a16b401a8a0112cd0186000816f0c3601540a081f70c06017c030801d006a16b40c0879280c305bc30d81f70c0613144fe86830b5a05b202fc001003e12fc3018069036a13140d286830b5a00d202ac0011b8e0442027d2390001013625f801f034a049400ec1a5001b007c111400780fe4572000c00d003a0af4030805f009a003402a801d0546013c03987870002001c3b0914504da06dc0e781cd09d60622030c129029600fa006c00d00be013400381c280bf24fc026c00b003a000402a81c9039e000c02682bd097a064c01f878f02063232026c01d058a002c00e800100aa07240e780030976017c646804d01c20bd43c7810b1199017e0058015008e040c46240558096007400080070222002c00181cf018a000402b84bd0f8207141268061048a00d201bc60507fa186c33d401d806e24fc022803700aa0074039800718761e1c3c591ff06e21bbc12f811701cd015601b8966803b00dc4b38007008a00dc039801d058e057200ec055003a011202ac997006f00dc025804500aa1b1c36490dd0dde0184163932124ae05fc1268fad105a173202ac04500c21e1c003805500c607fc3274055858e002c0fb825f24562c840dd81ff0c9e12a409480790f46064402a85d303590156327841f090e177a00ec00700c6032c8f780cb00c6001c05f82c703420bda003c11100e2007400381f70b6201ec076805503b6017a02ac1f70b5a00d42d8864d03ee02d402f92070e4247fc02a882f129618a40f58f6900d901560fb80b5240e1c9c38781d503be015203dc00703ee16b401a8647009a204c038801d0b62000450081a103aa0a7c07c86190b6a097c049807b02260634148866480f702d403d409388ba36343c7407b903a03e2038c01d000e07dc2d680350c9a259c0388a0103aa077c14f809f02de13b430c81d70b6a02d40ed92070dd61512038c00703ee16c4069405583ae0864049821a803b001c0fb85ad006a16c400e805f00aa1f34162812b0976034c0f7873d034a472202ac01d000e07dc2d880e6803b018402a815b00aa265c02a800703ee16b401a801d046a04c200ec0550002001c0fb80f90b5a00d400e855f03aa1bbc2bd85bb05f604f202ac001000e07dc2d680350c8e280402681d5034203e425d805502e225d405f80a302fe123202ac00703ee00dc00ec25f07fa292c7c94007800e00d42d7822901f200740538a970ec620c406d80d30a6e07540db807a803b002c4cb800b0452001c01a85af01f2039c0ad8055003a05ec098813d12ce062c163873d0352019c0af80708453001c01a85af0002002c073416983ae056a003c00b132e05a40058d7901f20efca1284fb000e05bc01d84f91572069419292670a69001e07c864d07fa001c0fdc42b1ee60c5a0b4d40101f2029c0308139006e05a427c806682d313ec9488f9309f21b1c0d291ff0b5607ac0fd8cf1023205a40da815f004d06760ce820d1581089e5618e3106fa38b2112c161158208448338f8d0916418210ec21d0412085c737421d843a39d20c4caef031243ca0fac25d0c3a34ea0e1c06323de070a0cfc1dd1cd505d682b8e6f0426418a0b6d31b006905a60b6819f03690586112906c80ef020403b8a30818b018c42340039b8e000c0ab800d83ea04e2001c0b7032612f415e816102d2331476b800328ba01340ba800b231248848ef8c8326be317c2e64003832612f415e816102ea3af48a183f507da03148c480030b92003417686851bea0a02112d07109163e3a111c14501bd088600f81450879087e4ab802d12a90876108907280e304640384135873e04d210dc3a1026908661ce8134842f0dfc09a421386f604d2108c3810269083e1c28134841b0e3409a420b873204d2104c387026908161c8813484070e0c09a4201865204d20fec38b026907e61bc813483e70e4c09a41dd872e04d20ebc3590269074623f918680e3127c03841b5894601c20d3c4a500e106961e88070833f0f4c0384195879a01c20b6c41300e1057e20a8070829712dc0384145896601c2094c64900e1032605580c881ab1ddc09a40cb927e053408e8343109a000407c80cb0c8e01e40318123058e4cd4094807081970004091811d058e0d0c42680f901961c443ce893f029a186c1a894830ccd032e0008123023a0b1c06585b5094e018c06a864900e224fc03785cd029a285c27291c12431032e0008123068621340fb80f9028a01c449f811d058e052c03c84bd0196364401a815f077607ac1a585c7071d057e16387110f16462c1e2879d23fe175c334848b0aad052e08e82c701f2018c028878b231607cc7ca41458c9200040918343109a03e408e82c701aa4a9c8c540d5840e018c03c80d500e503e60a5814502be24fc09480f8828b00d42d6814482bf01440b6815f006905b62d785ad00b6029c0fb415f8c8e01440af81f70b6203fc02d415f9af2014207cc07101f200040a5c05b0b6205161a181f681f3193408e8123058e4a140a640e98016070a06ac05b00f2005a068c2c90dde0c84172406382220344236814500e231943248f490266018c20680e91b8e00bc2078ec12252)))) (q (q (ReplayFast.packedGroup 6 0xe601c88ec809f3fa41078fe4809b04b4027804c825b3a2c85382092139046e6298186808f046c0234035802a00d40234103820602d40854059815603a2000c059000104ae113800080134e0400040038006002204dc003013504960018dfe8247072c0004121800608fa08ecfcb0001045e1a48000822b000c34e4113800618ba088c0032941043e8a480008167000c059410b80060ab2083c0030511040e0018b0681f31e9c00040ef80061b02076d3ff000103a68ad800081cf502c00040e1a2b2000206dc00322d9035e322800081a70a9c00040cf88f60002065c4750001032623c8000818f18fc00040c58c720002061c627000102ae3128000815311bc00040a7800625ea052c00312e5028e001885e813f000c16a4093800624d2047c00312fd021600182588107000c4bc4081800625f203ec63d000101ee001891c80f311ac000407580062572038cfc71d4e3f4a01dc519007501be01c88ea80db00e4431406b800625d2031c001015625042d6893b07fa01e448b893323b20b1c69e833080c3000420c8073095a32dc42d402380024e5c011806b20c5008e001800100c21c6c036802308e6018c0418c7d1cde4e047d98091021e40ba036c00300c601ac83183f107e63324a54406b8002008c63e8e6f036e01842398357043a084c0ba84591891018e00080ab0002008c03084731892166489481011e9e041c0358ef88047000405580011fb6018423c80231db100f6971803d14c612440b58eb28047008c81792cb1e9e03ba011c0631df23d3c000806f0456018423c8d7528aa30dc0a7806707b6040406c836f06da058404080230259018e0308063020e01ae0448faa80c7021c737406180021c74837806300d60184737406b80c63c641b64063a0c641bc1019073041e39bc1bb8cbb20ad0186102918f20ad007e1088fe6801b00040a2801f08760cdc18481c123f6003202fd3a100010176239800080b712fc8c7831a807300e44cb40518996000201cc939000a000c0008973007211e402d81ed094e066c764805112c1016e00189730b5a059c4ce40398072253a028c143027e411201cc0010efe265a002c00101562662001c00105520004028815700e600e422e80050006265c1fe81fa800b0004028944f000a016c01c845d10ca264c4b18ab9016a015e00589a48007000c002805b00a20c1a01ac5290151001600082bd00ae130c9d580a50356063c1218005060500ae0e48ed91fb10016000823d05520014883802b006a043202bc0012756161402b405b8002055c49f4057800217ac0f44055a8aa000201ac00105d630dc5668115006a04a435a84d280a310e4000404f83e607e474a404b8096082c0fe82171d0d012e0258e9106ea3a6a026d0b504263a92025c20d0422428a022d05f20ea0dd4835403b8a2e47c201ac173028e0a32012c025006a39e4102908c806b0ddc1098e7e804b421c73b820f2105006e2bc8000802f1c7400040138b0a0002005c0ab0003002c009807d0001002e0098055002e000401784bf0246181c06d897502ee002c4ad80c9004a1da40ea8a9300c6131c06c81d7086a419c85b80350216006a00bc017004b004c000869f028a04a402a80c9018d005e0098001002e0d3401784bf00ae16bc01a800b12b603640c281d50fea05a400dc01300020d3401782d10186428474c820d2165005e009801b01d2004c00082c7002e05e40a6860700da032401d4017858e1cf42a98607002e014200dc0630026000400d80750191006e03180130002005c03d81b71a89005e009800103060322009c01b0026005c53e401b802e0112009c0170036004c0ad873d12cd004e00980170261006e00b893f002e259c02a801700360b1c09e401b8026005c03181f70036186c0ad401b8c06000402f8119206a1b943d1864f0cce16b4262801d0069005e00b8001005e11b49649399003600946ee804b02c9009600084bf08da49ac017801702a6204c01288150b9a02142e181d50c320482025c2530456362200dc001005e11b4207939918a612fc93592c9002e054c01280fb020a3e4435982210d6e0c7c3ee83e5029e205200bc81303ee005c2d880130036053403580608037005c000846d002612fc0fb804b006a006c9cc91c9016e0c7c7c8404b800204cc00984bf00aa012c04d80ce8097093c0004017800211b400984bf00aa016c06b8133002e068c0f180ce802f015406d80130256018c0fb86030c9e02e406940138096017400b804f0002004c02685bd0365004e000802f002e017458f8013009e009406c818520ce01c468285ef105e077c2c390bc80e3042c0848e99011e3eea02ec017056a000200bc04f00ba000401a801703ee259c38c80e680bb013c022c0550279009602e8025008a005c000405d8002009413b8045804a000491c8967009607dc03881bb16421b1c86e800100ba011203dc00116421b1c86e805d858e485408c805d0c36199c26284c700d101c601280012472039a036c64f0dca1d848a281370f25018603181f70c06000499a8145003e1494025402580c201b40d1803503ee13bc03186030ed61d5c08884570ad20092036c001005e01b40ea81d700b901b602a89da80d7015409182c702390186000802f00c601b4038816f00d6075c03081d480e301b4065806303ee180c03881a100f6) (ReplayFast.packedGroup 6 0x34f40158c7d12b2002c0e485391c72008c2da8509199e445404f80250fa242bc0814019805634f401480010b6e03a4011801900663d3c02680451f3e0224772404d9f36022477140458a72150c1be8071012a3e7200cc539003238fc38481e503ce075c0d7807f024e2bb201ac36f193601da00ec5431c91006671d85431c7d000600c80010125006600085b7128a191c69e8023017624fa000c6190c0e097402684ed003a097430c8607009a13b400c876d0daa00040098e850dbe278436386f700aa09d42db85b5011e02cc03a827b04fa3da4590922b03a6150c04e81eb03e206f42d486bb078219c4100830e803300040118055009a09742db83fb00ae029425f806b087a10ec2028407016e0c9479080b70ad213b430c8523002606f40dc81d71d921b3436386710ea647fc35d8549245e3da403a4001809a011429e854300ce000432684a70032017c1fd853900d600d4192926d0ea21b4476480b700ba10f201ac40307f64c5c220843b0d8e00d405490dd02623d7c13c844f22c90066253864d09da0974303861913c21db470a86c70e5e0c9476480b7084e029400c844300d61174661400180ce01142a1853d009a13b412e86070c3214e4046866104f200043b6872f08b601aa000c05f07f601ac0068403028a04c47af803500020882046c06704ba186404686d50f3a09f40358091089e199a048c067009a02343ce861904ba1b5403584ed0c0e278474286c71d9209b405b80910a3a1d82048d1651076131c39f80850149023602680670c32097430384ed0eda1b2476480b700be01ac201808580ba0882033c04d09da09743038619003b0b240258d5b291642a4377876d089e0072022c045009a097430c806500ce0294035807d816a00b427681db07fa22643268e1480cf0134032802d09da097430386190a7201ac0eb85490eaa1d643b6868107f6100c13f8145088e04c402e90b880cb16d4070400d80d6100c1fe80a501520884006803500ca42e42238f5e80cb11442228f6280bf029402bc3fd00d50156026825d0c0e4dac2d881bb0d9a1b1c8a2874f0da627841578dc307f60c9429e802d226a1d84253841d014a02a421d404d809a002c053404d80ae0b2412e86070c32012c89a8d5b0a82522c227876d01a1007612e806b0592186400e853d009609ea00ec06b0c320b24276825d0c0e16dc02281d30096356c02693bf1f860b8c0de84c50dde1b243b6826f014219cc4d48401081200744c9404d80d6186416480450096356c04a809104ba0b9437786c904de181c276876d0142054404c86f10e1a06f42a181d30b6a19cc18580e10269012e36b86f12151011612e82c90c3207d413d86d70de2426a00ac01513e5000607b8000807b15c4000403581d60002019c105000100ae069800080530314000402380fa000200ac0fb000100460008109002d003ea4584ed059242a412e861d0c0e1bbc378876d0dae356c22788648013000406484e909c2041408d40078192066a001c001030e01f4025804c8003017c0648055007a017c06780030012001c000815501b9000602f8007007a03940678003025e0404007800101b20fb40338dfb07ca053c077400180be001c067803d0006040407880e301ca0002007c03d000e039426b805f019e000c08080f101c60006005800107b2010c0f0800e800300f402f80cf0012008c0008011042202246ed401181123bda007c0d71226074426180de800f017c067800300ba001c08080d506de0db400a81150219001e01e805f019e000c004812f00ba030c003810d006a130c01f8159007a017c06780030012030c02e812f000e043401a8eb30626002c0324007807a001c00780f324620a5a007c2650bfa030c09d90e12515001e01e80c3053a0a6c1238110800700f402f80f504e6033c7a780c3000603e414d8ba721e247442fb8265022e438403f80070e2e441c00885a707c64b8c0588558800700a402f80cf01b604941b7805f019e3d3c01e80f504e61c5c883800f0016030c14a829d1c5600cc00882c300ba0f8c97193b3023a482419e855907d2126c00185c70b462a3c0cb802b110a02d443e400380461734022824d010a000c04680ac81bb008c62d871b152603740338913033903ce01e80f300bd00a6005802881e703c4099402980be0174067803d018631242cc8f2306da00a4080403d807a017c07880f5013e02cc37440d7844a069a066c5b10841022e05a8db6807b015402f80cf019a130c01e812f007e058c04f8023011603bc09c80b301ad022e04f812f019a02cc816808b1dea03cc0ac810c807b017c02e80cd019e002c7a7803c819b017c02e800b019a04dc09e807300be117403689b5016a10c439586d1029224fa09ec0cd027a01b209fc8f7126104f69e0893e826f033c02f40d7a08e084473340cd8192017e02f801701ae008c09b871706fa03348838b4f20a5035e00b813d01ad04de06b805f004604dc38b910720b200441ba8a4e827b04dc01141399b5e307c1ef4137827204dc0aa819f20c904e609c80cd03ba39a209cd059041a39c209bc37d042239c2099c111052d04c638d8c5b01bd04b6098812d03ba0df473c41319cfa422c1079092825b39fc108908c825704ac846909306ea421a095c12b21160ddc842412b819a0df484140018ad204ac0ee82110001)) (q (ReplayFast.packedGroup 5 0x1864001800b014e24a401589550216503c8aa8791042a05fc8c5807301921e3a002c001000a003600080030c320034052801500da25841f3947d0b41003e03580370d8d003600a80030c32003428585390056003c10f80b5004a10b488f891912b2191c07f885b0abe1e74089402580560182007c02b0026033c46f8952801b000c01380cf09da005407485eb001a003c01283fd00d645540108519083e07b2012c2490046028c3e68082801f146c8aa89d901050036276800f064a0094214800c804b000c310825d0c0e335c1ab80ec801f13b40d8800d0492008c012807a801b004c1ff83fd001a003c491402789da005401680b50362009c035892300460ffc007c02102fa02fc00740278c42005412e807c8047000c742947a802b005400d8943012600540118619000624cc9e2817f0f1e24fa00ac001001600bc49c8941016a24ec0ed861b0052009c903872121ba17242da80150cc900a60008939127e24ec1fe861b005e076c049800b128202d448b85b11bd647640148129095a250c091885900c62512017c013127e032c46f402989da00b400181d70a3e1d242a24027800224e425484ad025203fc42c402581fe028a010c2c91d921b248584015a926024a000c02b0166027c00a802f004200444d38001002201e4012400180d6259c574861d000203f404a93c48043005496489a2802b008404f805d00220054012c05b006604b2010d2c9013e008402e8025098e3ec404b9094804b4b240348221023202dc024402181b2131430d86670f3a1b2418b80b70109007600e801b1a79007600189bd003a187400185b50042250c040825d059200944e18d310096356c89a90a9291625ac37786ed0d161b7422781d8804b250c323850912d6020416487db01c21a5443680b90e5600944cd808b08ba02ec4db402580ba2e92010c003003a001e4a18081125616c49b581ed094e001c4db401f95fe014457b401d8006255c00cc05112a5000e69e8013001616dc000802b12b234f4000802b00320c142da8003097e00fc01187bd174a008404d80e700462e941a7850906c604842e64003800234f40158019003a0c140298029004616d44a787bd12aa02d440180250006011c1aa8043003e08d4043813f0cdd009629c85b51892072474980250a12009c2a1808700823c0a012c0531c72027c0128103200e083c805401f878e013c0ee801e803b14e403285b7000200ac00e40199a7a004c29c85b7000200ac00c801d806a256200cc00b0b6e000469e802b00320194022809f0a7216d44ac83c70166142473c81e5003901160118cbb013e02cc09540199a7a006400985b70002) (q (ReplayFast.packedGroup 4 0x12a40918011078616b44dc401180a2001a006c001016a001c00b845d002a003400880cc801b001c00b8011000e048c002800d002a181c08f82da8023032400c4001800e005c0648000800f000c0088003137a00ac00e8009000a02d401580150006255c12e80210c3a4c348aa9029000e030405e879d02fa120425483ff09e210ba000c001132d00660008072802300044cd400f8006007a004c00f10d600ac000800f00de005405f84ad00060014008800915ee40e4367872908560ff45f540098002000c002800f00de0044004805115fd002625d8015017e0974158881d064a1a140ca80088023117400b8c0b00562e4c57f400f800a003c0158001000600e400a886d04b6255a007c01701920004036800100e6005c22e8123002a02d4007801110de02fc01d80ae8023000405a8073002e117400a85ad015e35848ec400f800201cc88f801510de207412e802b12b100360158018800b029c001800501020054000801b024602ac063845d014a023c05185ad095a02fc2644005814e005400280110246023c03a84ef04be003405b81bf1ba201ea006c001014a003c13740058102000e012800d002a0014005800300562552001c00b014e000c103930d22aa1e7436490391d9221ac01880bd02fa06641ff8022804b000400680150c0e) (ReplayFast.packedGroup 2 0x1400080590006002c00089b711ce004c087801d0ba209340838f98800b002c00240018016001c09180010012004400c802b137e005400780050c0e0b6c2d789288013001c00b803d0011000600a8001016a001c00b845d001200340be84370e4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34495 : (runProg 6 (evenMask 217) (s34495,get4 s34495 0) p34495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h20 h28 h30 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34495 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4288 u48 48) u90 90),(R Z7594 u28 28),(R u1 Z15 1)⟩,⟨(R Z1073 u93 93),(R Z5240 u48 48),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 Z2091 57),(R Z5821 u48 48),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6752,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4929,(R Z7768 u28 28),(R u71 Z331 71)⟩,⟨Z1368,(R (R Z5373 u90 90) u107 107),Z1368,Z1368⟩,⟨Z2297,Z6100,Z2297,Z2297⟩,⟨Z3339,Z6853,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z587 76),Z5031,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1657 u128 128),Z5495,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2544 121),(R Z6332 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,Z7007,Z3642,Z3642⟩⟩,⟨⟨(R u8 Z772 8),(R (R Z5125 u20 20) u84 84),(R u8 Z772 8),(R u8 Z772 8)⟩,⟨Z1825,(R Z5625 u48 48),Z1825,Z1825⟩,⟨(R u120 Z2704 120),(R Z6566 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3862,Z7332,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4408 u93 93),Z7663,(R u65 Z31 65)⟩,⟨Z1105,Z5273,Z1105,Z1105⟩,⟨Z2145,Z5958,Z2145,Z2145⟩,⟨(R u57 Z3033 57),(R Z6774 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4953,Z7800,(R u1 Z396 1)⟩,⟨Z1393,(R (R Z5398 u48 48) u90 90),Z1393,Z1393⟩,⟨Z2345,Z6154,Z2345,Z2345⟩,⟨Z3447,(R Z6874 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5063 u20 20) u84 84),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u65 Z1704 65),(R Z5527 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,Z6392,Z2582,Z2582⟩,⟨Z3707,(R Z7072 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1842,Z5668,Z1842,Z1842⟩,⟨(R Z2745 u61 61),(R Z6634 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3884,(R Z7413 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4594 u48 48) u107 107),Z7727,(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),(R Z5314 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,(R Z5990 u28 28),Z2187,Z2187⟩,⟨(R Z3119 u128 128),(R Z6801 u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z460,(R Z4975 u93 93),(R Z7843 u104 104),Z460⟩,⟨(R (R Z1547 u90 90) u93 93),Z5433,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u126 Z2393 126),Z6218,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3528,Z6919,Z3528,Z3528⟩⟩,⟨⟨Z663,(R (R (R Z5082 u20 20) u84 84) u90 90),Z663,Z663⟩,⟨(R u102 Z1749 102),(R Z5560 u93 93),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2626,Z6448,Z2626,Z2626⟩,⟨Z3753,(R Z7163 u104 104),Z3753,Z3753⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5181 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨(R u120 Z2857 120),(R Z6684 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R (R Z4138 u20 20) u84 84),Z7483,(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4909 u20 20) u84 84),(R Z7748 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1245 57),(R (R Z5338 u90 90) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2245,Z6028,Z2245,Z2245⟩,⟨(R u63 Z3231 63),Z6832,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z520 76),Z4997,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1614,Z5468,Z1614,Z1614⟩,⟨(R (R Z2501 u104 104) u128 128),Z6278,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3594,Z6950,Z3594,Z3594⟩⟩,⟨⟨Z701,(R (R (R Z5105 u20 20) u84 84) u93 93),Z701,Z701⟩,⟨(R (R Z1791 u3 3) u39 39),Z5592,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2662,(R Z6516 u104 104),Z2662,Z2662⟩,⟨Z3817,(R Z7283 u104 104),Z3817,Z3817⟩⟩,⟨⟨(R Z964 u84 84),(R Z5215 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5779,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u121 Z2949 121),Z6724,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4184 u20 20) u84 84),Z7536,(R (R Z4184 u20 20) u84 84),(R (R Z4184 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4322,(R Z7607 u104 104),(R u65 Z19 65)⟩,⟨Z1077,Z5245,Z1077,Z1077⟩,⟨(R u57 Z2100 57),Z5833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6757,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u8 (R u7 Z336 7) 8),Z4935,Z7773,(R u8 (R u7 Z336 7) 8)⟩,⟨Z1373,(R Z5377 u90 90),Z1373,Z1373⟩,⟨Z2308,Z6112,Z2308,Z2308⟩,⟨Z3412,Z6857,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z591 76),(R Z5037 u48 48),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1666 1),(R (R Z5512 u93 93) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6342,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3649,Z7031,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5131 u20 20) u48 48) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1829,(R Z5632 u48 48),Z1829,Z1829⟩,⟨Z2719,(R Z6584 u104 104),Z2719,Z2719⟩,⟨Z3868,(R Z7353 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z35,Z4452,Z7683,Z35⟩,⟨Z1114,(R Z5285 u48 48),Z1114,Z1114⟩,⟨Z2157,Z5966,Z2157,Z2157⟩,⟨(R u121 Z3059 121),(R Z6783 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4959 u48 48),Z7812,(R u65 Z421 65)⟩,⟨(R u76 Z1439 76),(R Z5413 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2354 62),Z6178,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3489,Z6878,Z3489,Z3489⟩⟩,⟨⟨Z638,(R (R Z5067 u20 20) u84 84),Z638,Z638⟩,⟨Z1715,(R Z5543 u93 93),Z1715,Z1715⟩,⟨Z2589,Z6408,Z2589,Z2589⟩,⟨Z3713,Z7084,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1853,(R Z5676 u107 107),Z1853,Z1853⟩,⟨(R Z2769 u118 118),Z6644,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z4056,(R Z7446 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4624 u48 48),(R (R Z7736 u28 28) u104 104),(R u65 Z71 65)⟩,⟨(R u71 Z1174 71),(R Z5319 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z6000,Z2194,Z2194⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6809,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z473,(R Z4982 u107 107),Z7849,Z473⟩,⟨(R u63 Z1560 63),Z5437,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u48 48),Z6232,(R (R (R Z2423 u15 15) u39 39) u48 48),(R (R (R Z2423 u15 15) u39 39) u48 48)⟩,⟨Z3564,Z6923,Z3564,Z3564⟩⟩,⟨⟨Z680,(R (R (R Z5088 u20 20) u84 84) u93 93),Z680,Z680⟩,⟨Z1753,(R (R Z5567 u48 48) u93 93),Z1753,Z1753⟩,⟨Z2637,Z6466,Z2637,Z2637⟩,⟨Z3775,Z7174,Z3775,Z3775⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5193 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),(R Z5755 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6694,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R Z4150 u20 20) u84 84),(R Z7502 u28 28),(R (R Z4150 u20 20) u84 84),(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z290,(R (R (R Z4914 u20 20) u48 48) u84 84),(R Z7752 u28 28),Z290⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5344 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2279,Z6044,Z2279,Z2279⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6840 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z5014 u48 48),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1633,(R (R Z5474 u48 48) u107 107),Z1633,Z1633⟩,⟨(R (R Z2506 u104 104) u128 128),Z6294,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3611,Z6962,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1813 u107 107),(R Z5608 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2666,(R Z6534 u28 28),Z2666,Z2666⟩,⟨Z3830,(R Z7297 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z969,(R Z5222 u93 93),Z969,Z969⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z5792 u107 107),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2953 121),Z6732,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4206,(R Z7557 u104 104),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4352,Z7622,(R u65 Z23 65)⟩,⟨Z1086,(R Z5251 u48 48),Z1086,Z1086⟩,⟨(R u121 Z2119 121),(R Z5843 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6761,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R Z4940 u90 90),Z7780,(R u8 (R u7 Z340 7) 8)⟩,⟨Z1377,(R (R Z5384 u90 90) u107 107),Z1377,Z1377⟩,⟨(R Z2318 u61 61),Z6122,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3424,Z6861,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z595 76),Z5045,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1689 65),(R Z5516 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2564,Z6354,Z2564,Z2564⟩,⟨Z3661,Z7055,Z3661,Z3661⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5136 u20 20) u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1833,Z5639,Z1833,Z1833⟩,⟨Z2729,Z6600,Z2729,Z2729⟩,⟨Z3876,(R Z7359 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4482,(R Z7693 u28 28),(R u1 Z43 1)⟩,⟨(R Z1125 u118 118),(R Z5292 u48 48),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2162,Z5974,Z2162,Z2162⟩,⟨(R Z3092 u64 64),(R Z6788 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4964,(R Z7823 u104 104),(R u65 Z430 65)⟩,⟨Z1461,(R (R Z5422 u93 93) u107 107),Z1461,Z1461⟩,⟨(R u126 Z2377 126),(R Z6194 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,Z6886,Z3500,Z3500⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1734 u38 38),(R Z5547 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2607 u118 118),Z6422,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3719,(R Z7130 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5168 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1860,Z5683,Z1860,Z1860⟩,⟨(R u62 Z2790 62),(R Z6654 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z4096 u48 48),Z7458,(R Z4096 u48 48),(R Z4096 u48 48)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4666 u48 48),(R Z7740 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1210,(R Z5325 u90 90),Z1210,Z1210⟩,⟨Z2204,(R Z6010 u104 104),Z2204,Z2204⟩,⟨(R u126 Z3198 126),(R Z6813 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z484,Z4986,Z484,Z484⟩,⟨Z1585,(R Z5445 u107 107),Z1585,Z1585⟩,⟨(R Z2449 u107 107),Z6245,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3570,Z6934,Z3570,Z3570⟩⟩,⟨⟨Z686,(R (R Z5094 u20 20) u84 84),Z686,Z686⟩,⟨(R u102 Z1757 102),(R Z5575 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2649,(R Z6476 u104 104),Z2649,Z2649⟩,⟨Z3783,Z7203,Z3783,Z3783⟩⟩,⟨⟨Z917,(R (R Z5199 u90 90) u107 107),Z917,Z917⟩,⟨(R u102 Z1905 102),(R Z5761 u48 48),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6712,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R (R Z4162 u20 20) u48 48) u84 84),Z7513,(R (R (R Z4162 u20 20) u48 48) u84 84),(R (R (R Z4162 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z4919 u20 20) u84 84),(R (R Z7760 u28 28) u104 104),(R Z294 u72 72)⟩,⟨(R Z1312 u28 28),(R Z5348 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u76 Z2283 76),Z6060,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3321,(R Z6844 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z579 76),(R Z5021 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1640,(R Z5481 u48 48),Z1640,Z1640⟩,⟨(R u57 Z2515 57),Z6308,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3616,Z6983,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5115 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),Z5612,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2680,(R Z6548 u28 28),Z2680,Z2680⟩,⟨Z3839,Z7303,Z3839,Z3839⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5228 u48 48) u93 93),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u71 Z2021 71),(R (R Z5800 u48 48) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z6740,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4228 u48 48),(R Z7568 u28 28),(R Z4228 u48 48),(R Z4228 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4386 u93 93) u107 107),(R Z7648 u28 28),(R u65 Z27 65)⟩,⟨(R Z1101 u30 30),Z5269,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2136,Z5890,Z2136,Z2136⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6769 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R (R Z4945 u48 48) u90 90),Z7791,(R u8 (R u7 Z344 7) 8)⟩,⟨Z1389,(R Z5391 u90 90),Z1389,Z1389⟩,⟨Z2336,Z6138,Z2336,Z2336⟩,⟨Z3430,Z6866,Z3430,Z3430⟩⟩,⟨⟨Z599,(R (R Z5058 u20 20) u84 84),Z599,Z599⟩,⟨(R u65 Z1698 65),(R (R Z5523 u93 93) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2573,Z6374,Z2573,Z2573⟩,⟨Z3668,Z7061,Z3668,Z3668⟩⟩,⟨⟨Z811,(R (R Z5151 u20 20) u84 84),Z811,Z811⟩,⟨Z1837,Z5648,Z1837,Z1837⟩,⟨Z2738,Z6616,Z2738,Z2738⟩,⟨Z3880,Z7399,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4554 u107 107),(R Z7707 u104 104),(R u65 Z63 65)⟩,⟨(R u71 Z1158 71),Z5301,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,Z5982,Z2177,Z2177⟩,⟨Z3106,Z6792,Z3106,Z3106⟩⟩,⟨⟨Z446,(R Z4971 u93 93),Z7828,Z446⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5426 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6208,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,Z6894,Z3519,Z3519⟩⟩,⟨⟨Z654,(R (R (R Z5078 u20 20) u84 84) u90 90),Z654,Z654⟩,⟨Z1741,(R (R Z5553 u93 93) u107 107),Z1741,Z1741⟩,⟨Z2613,Z6434,Z2613,Z2613⟩,⟨Z3735,(R Z7147 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z873,(R (R (R Z5174 u20 20) u48 48) u84 84),Z873,Z873⟩,⟨(R Z1867 u104 104),(R Z5689 u48 48),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),Z6672,(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),Z7470,(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z7744 u28 28),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z5331 u90 90) u93 93) u107 107),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2213,Z6018,Z2213,Z2213⟩,⟨(R u126 Z3209 126),Z6825,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z4993 u107 107),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5464 u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6260,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3579,(R Z6941 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z695,(R (R Z5098 u20 20) u84 84),Z695,Z695⟩,⟨Z1773,Z5588,Z1773,Z1773⟩,⟨Z2657,(R Z6494 u28 28),Z2657,Z2657⟩,⟨Z3792,Z7265,Z3792,Z3792⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5208 u93 93),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u102 Z1957 102),(R Z5772 u48 48),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2945 57),Z6716,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4170 u20 20) u84 84),(R Z7523 u28 28),(R (R Z4170 u20 20) u84 84),(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4924,(R Z7764 u28 28),(R u71 Z327 71)⟩,⟨Z1358,(R Z5355 u90 90),Z1358,Z1358⟩,⟨(R u76 Z2287 76),(R Z6082 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3326,Z6849,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z583 76),(R Z5025 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1649,(R Z5489 u48 48),Z1649,Z1649⟩,⟨(R u121 Z2535 121),Z6322,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,(R (R Z6996 u28 28) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5120 u20 20) u48 48) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R (R Z5618 u48 48) u107 107),Z1821,Z1821⟩,⟨(R u120 Z2697 120),(R Z6558 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3858,(R Z7310 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z1053,Z5235,Z1053,Z1053⟩,⟨(R (R (R (R Z2051 u38 38) u39 39) u48 48) u56 56),(R Z5812 u107 107),(R (R (R (R Z2051 u38 38) u39 39) u48 48) u56 56),(R (R (R (R Z2051 u38 38) u39 39) u48 48) u56 56)⟩,⟨(R u121 Z2961 121),Z6745,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7590 u28 28),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4294 u90 90),(R Z7595 u28 28),(R u1 Z16 1)⟩,⟨(R Z1074 u93 93),Z5241,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2095 57),Z5824,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6754 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4930 u48 48),Z7769,(R u71 Z332 71)⟩,⟨Z1369,(R Z5374 u90 90),Z1369,Z1369⟩,⟨Z2299,Z6102,Z2299,Z2299⟩,⟨Z3341,Z6854,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z588 76),Z5032,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1658 u128 128),Z5499,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2547 121),Z6334,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z7009,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5128 u20 20) u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1826,Z5626,Z1826,Z1826⟩,⟨Z2706,(R Z6568 u28 28),Z2706,Z2706⟩,⟨Z3863,(R Z7333 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4416 u93 93),Z7669,(R u65 Z32 65)⟩,⟨Z1108,Z5275,Z1108,Z1108⟩,⟨Z2147,Z5960,Z2147,Z2147⟩,⟨(R u57 Z3034 57),Z6776,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4956,Z7801,(R u1 Z398 1)⟩,⟨(R u76 Z1426 76),(R (R Z5401 u48 48) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2346,Z6162,Z2346,Z2346⟩,⟨Z3451,(R Z6875 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z626,(R (R (R Z5064 u20 20) u84 84) u107 107),Z626,Z626⟩,⟨Z1706,(R Z5528 u93 93),Z1706,Z1706⟩,⟨Z2584,Z6394,Z2584,Z2584⟩,⟨Z3708,Z7073,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,Z5670,Z1846,Z1846⟩,⟨Z2761,(R Z6636 u104 104),Z2761,Z2761⟩,⟨Z3886,Z7437,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4596 u48 48) u107 107),Z7728,(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),(R Z5315 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2188,(R Z5992 u28 28),Z2188,Z2188⟩,⟨(R Z3120 u128 128),Z6802,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4977 u93 93),(R Z7844 u104 104),(R Z462 u12 12)⟩,⟨Z1553,(R Z5434 u107 107),Z1553,Z1553⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6222,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3530,Z6920,Z3530,Z3530⟩⟩,⟨⟨Z665,(R (R (R Z5083 u20 20) u84 84) u90 90),Z665,Z665⟩,⟨(R u102 Z1750 102),(R Z5562 u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2632,Z6452,Z2632,Z2632⟩,⟨Z3756,(R Z7164 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z897,(R (R Z5183 u20 20) u84 84),Z897,Z897⟩,⟨Z1888,Z5703,Z1888,Z1888⟩,⟨(R u120 Z2858 120),(R Z6688 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R (R Z4140 u20 20) u84 84),Z7489,(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4911 u20 20) u84 84),(R (R Z7749 u28 28) u104 104),Z247⟩,⟨(R u57 Z1248 57),(R Z5340 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,Z6032,Z2250,Z2250⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6834 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4998,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5469,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u128 128),Z6284,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3595,Z6952,Z3595,Z3595⟩⟩,⟨⟨Z702,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),Z702,Z702⟩,⟨Z1792,Z5593,Z1792,Z1792⟩,⟨Z2663,Z6518,Z2663,Z2663⟩,⟨Z3820,Z7288,Z3820,Z3820⟩⟩,⟨⟨(R Z966 u84 84),Z5216,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5784,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2950 121),(R Z6726 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4192 u90 90),Z7537,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4334 u107 107),Z7608,(R u65 Z20 65)⟩,⟨Z1079,Z5248,Z1079,Z1079⟩,⟨(R u57 Z2102 57),(R Z5838 u48 48),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6758,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u8 (R u7 Z337 7) 8),(R Z4937 u90 90),(R Z7777 u104 104),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1374,(R Z5380 u90 90),Z1374,Z1374⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,⟨Z3413,(R Z6858 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z592 76),(R Z5038 u48 48),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1668 1),(R Z5513 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,Z6344,Z2560,Z2560⟩,⟨Z3651,Z7032,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5132 u20 20) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1830,(R Z5633 u48 48),Z1830,Z1830⟩,⟨Z2722,Z6586,Z2722,Z2722⟩,⟨Z3873,(R Z7354 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4464,Z7684,(R u1 Z38 1)⟩,⟨Z1116,Z5286,Z1116,Z1116⟩,⟨Z2159,Z5968,Z2159,Z2159⟩,⟨(R (R Z3069 u107 107) u127 127),Z6785,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4960,Z7813,(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5418 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2358 62),Z6182,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3491,Z6879,Z3491,Z3491⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5068 u20 20) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1720,(R (R Z5544 u48 48) u93 93),Z1720,Z1720⟩,⟨Z2590,(R Z6410 u28 28),Z2590,Z2590⟩,⟨Z3715,(R Z7097 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1854,(R Z5678 u107 107),Z1854,Z1854⟩,⟨(R Z2770 u118 118),Z6646,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z4064,(R (R Z7448 u28 28) u104 104),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4636,(R Z7737 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5320 u48 48) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,Z6002,Z2196,Z2196⟩,⟨(R u62 Z3189 62),Z6810,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u76 Z477 76),Z4983,Z7851,(R u76 Z477 76)⟩,⟨(R u63 Z1566 63),Z5438,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2429,Z6234,Z2429,Z2429⟩,⟨Z3566,Z6925,Z3566,Z3566⟩⟩,⟨⟨Z681,(R (R Z5089 u20 20) u84 84),Z681,Z681⟩,⟨Z1754,(R (R Z5568 u48 48) u93 93),Z1754,Z1754⟩,⟨Z2643,Z6468,Z2643,Z2643⟩,⟨Z3776,Z7176,Z3776,Z3776⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5194 u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1900 102),(R Z5756 u107 107),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6702,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨(R (R (R Z4154 u20 20) u84 84) u107 107),Z7503,(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z4915 u20 20) u84 84),(R Z7753 u28 28),(R u102 Z291 102)⟩,⟨Z1296,(R (R Z5345 u48 48) u90 90),Z1296,Z1296⟩,⟨Z2280,Z6046,Z2280,Z2280⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6841 u28 28),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u76 Z575 76),Z5015,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1634,(R Z5475 u107 107),Z1634,Z1634⟩,⟨Z2507,Z6296,Z2507,Z2507⟩,⟨Z3613,(R Z6972 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1814,Z5609,Z1814,Z1814⟩,⟨Z2668,(R Z6536 u28 28),Z2668,Z2668⟩,⟨Z3833,Z7298,Z3833,Z3833⟩⟩,⟨⟨Z1023,(R Z5223 u93 93),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R (R Z5796 u48 48) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2954 121),Z6733,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4216,Z7561,Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4356,(R Z7633 u28 28),(R u65 Z24 65)⟩,⟨Z1088,Z5253,Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R Z5845 u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z6764,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R Z4942 u90 90),(R Z7787 u104 104),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1384,(R (R Z5385 u90 90) u107 107),Z1384,Z1384⟩,⟨(R Z2320 u61 61),Z6126,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3425,Z6862,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z596 76),Z5047,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1692 65),(R Z5517 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2566,(R Z6362 u28 28),Z2566,Z2566⟩,⟨Z3663,Z7056,Z3663,Z3663⟩⟩,⟨⟨Z800,(R (R (R Z5148 u20 20) u84 84) u107 107),Z800,Z800⟩,⟨Z1834,Z5641,Z1834,Z1834⟩,⟨Z2731,Z6602,Z2731,Z2731⟩,⟨Z3877,(R Z7361 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4486 u48 48),(R Z7694 u28 28),(R u1 Z44 1)⟩,⟨(R Z1126 u118 118),(R Z5293 u48 48),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2164,Z5976,Z2164,Z2164⟩,⟨(R (R Z3093 u28 28) u64 64),Z6789,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4966 u93 93),(R Z7824 u104 104),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5423 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z6196 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,Z6889,Z3501,Z3501⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1738 u38 38),(R Z5549 u93 93),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2608 u118 118),Z6424,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3722,(R (R Z7132 u28 28) u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5170 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1864,Z5685,Z1864,Z1864⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6656 u104 104),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z4102,Z7461,Z4102,Z4102⟩⟩⟩,⟨⟨⟨Z141,(R Z4668 u48 48),(R Z7741 u28 28),Z141⟩,⟨(R u120 Z1212 120),(R (R Z5327 u90 90) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2207,(R Z6012 u104 104),Z2207,Z2207⟩,⟨(R u126 Z3199 126),Z6817,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4987,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1600 u93 93),(R Z5447 u48 48),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6248,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3572,(R Z6936 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z689,(R (R (R Z5095 u20 20) u48 48) u84 84),Z689,Z689⟩,⟨Z1758,(R Z5577 u93 93),Z1758,Z1758⟩,⟨Z2651,Z6478,Z2651,Z2651⟩,⟨Z3784,(R Z7217 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z932,(R (R Z5201 u48 48) u90 90),Z932,Z932⟩,⟨Z1914,Z5762,Z1914,Z1914⟩,⟨(R u57 Z2939 57),Z6713,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4164 u20 20) u48 48) u84 84),(R Z7517 u104 104),(R (R (R Z4164 u20 20) u48 48) u84 84),(R (R (R Z4164 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4921 u90 90),(R (R Z7761 u28 28) u104 104),(R u71 Z324 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5350 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2284 76),Z6068,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3323,(R Z6845 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5022 u48 48) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1643,Z5482,Z1643,Z1643⟩,⟨(R u57 Z2518 57),(R Z6310 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,Z6988,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5117 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,Z5613,Z1818,Z1818⟩,⟨(R u120 Z2693 120),(R (R Z6550 u28 28) u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3840,Z7307,Z3840,Z3840⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5230 u93 93),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u71 Z2022 71),(R Z5802 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2958 121),Z6741,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4236,(R Z7578 u28 28),Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4392 u93 93),(R Z7649 u28 28),(R u65 Z28 65)⟩,⟨(R Z1102 u30 30),(R Z5270 u48 48),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2140,Z5906,Z2140,Z2140⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6770,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z387,(R Z4947 u90 90),Z7792,Z387⟩,⟨Z1390,(R Z5392 u90 90),Z1390,Z1390⟩,⟨Z2339,Z6142,Z2339,Z2339⟩,⟨Z3443,Z6867,Z3443,Z3443⟩⟩,⟨⟨Z609,(R (R (R Z5059 u20 20) u84 84) u93 93),Z609,Z609⟩,⟨(R u65 Z1700 65),(R Z5524 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R Z6382 u104 104),Z2576,Z2576⟩,⟨Z3670,(R Z7063 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5152 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1838,Z5664,Z1838,Z1838⟩,⟨(R Z2740 u61 61),Z6620,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3881,Z7404,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4564 u48 48),(R Z7713 u104 104),(R u65 Z64 65)⟩,⟨(R u71 Z1161 71),Z5303,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2183,Z5984,Z2183,Z2183⟩,⟨Z3107,Z6793,Z3107,Z3107⟩⟩,⟨⟨Z447,(R (R Z4972 u48 48) u93 93),Z7829,Z447⟩,⟨(R u126 Z1541 126),(R Z5427 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6212,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3521,(R Z6896 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z656,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z656,Z656⟩,⟨(R u102 Z1743 102),(R (R Z5555 u93 93) u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2619,Z6438,Z2619,Z2619⟩,⟨Z3737,(R Z7153 u104 104),Z3737,Z3737⟩⟩,⟨⟨Z882,(R (R (R Z5176 u20 20) u48 48) u84 84),Z882,Z882⟩,⟨Z1868,(R Z5691 u48 48),Z1868,Z1868⟩,⟨(R u120 Z2852 120),(R Z6674 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),Z7471,(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4906 u20 20) u84 84),(R Z7745 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R (R Z5332 u90 90) u93 93),Z1235,Z1235⟩,⟨Z2215,Z6020,Z2215,Z2215⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6826,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4994,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R Z1604 u127 127),Z5465,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2484,Z6268,Z2484,Z2484⟩,⟨Z3589,Z6942,Z3589,Z3589⟩⟩,⟨⟨Z696,(R (R Z5100 u20 20) u84 84),Z696,Z696⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5589 u107 107),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2658,Z6500,Z2658,Z2658⟩,⟨Z3803,(R Z7267 u104 104),Z3803,Z3803⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5210,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u102 Z1959 102),Z5774,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z2946 57),(R Z6721 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4172 u20 20) u84 84),(R (R Z7526 u28 28) u104 104),(R (R Z4172 u20 20) u84 84),(R (R Z4172 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4925,(R Z7765 u28 28),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R (R Z5356 u48 48) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2288 76),(R Z6084 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3327,Z6850,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z584 76),(R Z5027 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1654 u128 128),(R Z5490 u48 48),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2538 121),Z6324,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3635,(R Z6997 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5121 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R Z5619 u107 107),Z1822,Z1822⟩,⟨(R u120 Z2698 120),(R Z6560 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3859,Z7311,Z3859,Z3859⟩⟩,⟨⟨Z1056,Z5237,Z1056,Z1056⟩,⟨Z2083,(R Z5817 u48 48),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z6746,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4264 u90 90),(R Z7591 u28 28),(R Z4264 u90 90),(R Z4264 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4308 u90 90),(R Z7596 u28 28),(R u1 Z17 1)⟩,⟨(R Z1075 u93 93),Z5242,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2097 57),Z5826,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6755,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4931,(R Z7771 u104 104),(R (R u71 Z333 71) u72 72)⟩,⟨Z1370,(R (R Z5375 u48 48) u90 90),Z1370,Z1370⟩,⟨Z2304,Z6106,Z2304,Z2304⟩,⟨Z3351,Z6855,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z589 76),Z5034,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1659,(R Z5509 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6336,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7018,Z3645,Z3645⟩⟩,⟨⟨Z787,(R (R (R Z5129 u20 20) u84 84) u107 107),Z787,Z787⟩,⟨Z1827,Z5627,Z1827,Z1827⟩,⟨(R u120 Z2709 120),Z6576,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3864,Z7334,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4422,(R Z7678 u104 104),(R u65 Z33 65)⟩,⟨Z1110,(R (R Z5278 u48 48) u107 107),Z1110,Z1110⟩,⟨Z2151,Z5962,Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z6779,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4957 u107 107),(R Z7808 u104 104),(R u65 Z415 65)⟩,⟨Z1427,(R Z5406 u90 90),Z1427,Z1427⟩,⟨Z2347,Z6172,Z2347,Z2347⟩,⟨Z3455,(R Z6876 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z629,(R (R Z5065 u20 20) u84 84),Z629,Z629⟩,⟨Z1712,(R Z5530 u93 93),Z1712,Z1712⟩,⟨Z2585,Z6400,Z2585,Z2585⟩,⟨Z3710,Z7075,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1847,(R (R Z5673 u48 48) u107 107),Z1847,Z1847⟩,⟨(R Z2766 u118 118),Z6638,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨(R (R Z4050 u20 20) u84 84),(R Z7439 u104 104),(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4616 u107 107),Z7729,(R u65 Z69 65)⟩,⟨(R u71 Z1171 71),(R Z5317 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2191,Z5996,Z2191,Z2191⟩,⟨(R Z3123 u128 128),Z6806,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z467 76),Z4979,(R Z7845 u104 104),(R u76 Z467 76)⟩,⟨Z1554,Z5435,Z1554,Z1554⟩,⟨Z2401,Z6224,Z2401,Z2401⟩,⟨Z3531,Z6921,Z3531,Z3531⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5084 u20 20) u84 84) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u102 Z1751 102),(R Z5564 u93 93),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2634,(R Z6456 u28 28),Z2634,Z2634⟩,⟨Z3757,(R Z7165 u104 104),Z3757,Z3757⟩⟩,⟨⟨Z909,(R (R Z5185 u20 20) u84 84),Z909,Z909⟩,⟨(R (R (R Z1893 u5 5) u38 38) u39 39),(R Z5753 u107 107),(R (R (R Z1893 u5 5) u38 38) u39 39),(R (R (R Z1893 u5 5) u38 38) u39 39)⟩,⟨(R Z2877 u127 127),Z6690,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R (R Z4142 u20 20) u84 84),(R Z7491 u28 28),(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z7750 u28 28),(R u8 Z261 8)⟩,⟨(R u121 Z1276 121),(R Z5342 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,Z6038,Z2256,Z2256⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6835,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z5000,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5471,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6288,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3596,Z6955,Z3596,Z3596⟩⟩,⟨⟨Z703,(R (R (R Z5107 u20 20) u84 84) u93 93),Z703,Z703⟩,⟨Z1794,Z5594,Z1794,Z1794⟩,⟨Z2664,Z6524,Z2664,Z2664⟩,⟨Z3823,Z7294,Z3823,Z3823⟩⟩,⟨⟨(R Z967 u84 84),Z5218,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R Z5789 u48 48) u107 107),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2951 121),Z6727,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4196,(R Z7547 u104 104),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4340,Z7612,(R u65 Z21 65)⟩,⟨Z1082,(R Z5249 u107 107),Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z5839 u48 48),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6759 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u8 (R u7 Z338 7) 8),(R (R Z4938 u90 90) u93 93),Z7778,(R u8 (R u7 Z338 7) 8)⟩,⟨Z1375,(R (R Z5382 u90 90) u107 107),Z1375,Z1375⟩,⟨Z2313,Z6116,Z2313,Z2313⟩,⟨Z3420,Z6859,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z593 76),(R Z5040 u48 48),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1672 1),(R (R Z5514 u48 48) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2561,Z6348,Z2561,Z2561⟩,⟨Z3654,Z7033,Z3654,Z3654⟩⟩,⟨⟨Z794,(R (R Z5133 u20 20) u84 84),Z794,Z794⟩,⟨Z1831,(R Z5634 u48 48),Z1831,Z1831⟩,⟨Z2723,Z6588,Z2723,Z2723⟩,⟨Z3874,(R Z7355 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4474,(R Z7688 u28 28),(R u1 Z40 1)⟩,⟨Z1119,Z5288,Z1119,Z1119⟩,⟨Z2160,Z5970,Z2160,Z2160⟩,⟨Z3071,Z6786,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),Z4961,Z7814,(R u65 Z424 65)⟩,⟨Z1458,(R Z5419 u93 93),Z1458,Z1458⟩,⟨(R u62 Z2367 62),Z6188,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3495,Z6880,Z3495,Z3495⟩⟩,⟨⟨Z647,(R (R Z5069 u20 20) u84 84),Z647,Z647⟩,⟨Z1726,(R Z5545 u93 93),Z1726,Z1726⟩,⟨Z2596,(R Z6412 u28 28),Z2596,Z2596⟩,⟨Z3716,Z7103,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5165 u20 20) u48 48) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1858,(R Z5680 u48 48),Z1858,Z1858⟩,⟨(R u62 Z2777 62),Z6650,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z4086 u107 107),(R Z7449 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4652 u48 48),(R Z7738 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,(R Z5321 u90 90),Z1182,Z1182⟩,⟨Z2198,Z6004,Z2198,Z2198⟩,⟨(R u62 Z3191 62),Z6811,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4984 u48 48),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5439,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2431,Z6236,Z2431,Z2431⟩,⟨Z3568,(R Z6927 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z683,(R (R Z5090 u20 20) u84 84),Z683,Z683⟩,⟨(R u102 Z1755 102),(R (R Z5570 u48 48) u93 93),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2645,Z6472,Z2645,Z2645⟩,⟨Z3778,(R Z7178 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5195 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1902 102),(R Z5757 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6704,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R (R Z4156 u20 20) u84 84) u107 107),Z7508,(R (R (R Z4156 u20 20) u84 84) u107 107),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z4916 u20 20) u84 84),(R (R Z7754 u28 28) u104 104),(R u102 Z292 102)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5346 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2281 76),Z6050,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3317,(R Z6842 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z577 76),Z5016,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1637,(R Z5477 u107 107),Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z6300,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,Z6978,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1815 u107 107),(R Z5610 u48 48),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2669,(R Z6538 u28 28),Z2669,Z2669⟩,⟨Z3835,Z7300,Z3835,Z3835⟩⟩,⟨⟨Z1032,(R Z5225 u93 93),Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R (R Z5797 u48 48) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z6734,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4220 u107 107),Z7562,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4364,Z7639,(R u65 Z25 65)⟩,⟨Z1089,Z5256,Z1089,Z1089⟩,⟨(R u121 Z2128 121),(R Z5848 u48 48),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),Z6766,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R (R Z4943 u90 90) u107 107),(R Z7788 u104 104),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1385,(R (R Z5388 u90 90) u107 107),Z1385,Z1385⟩,⟨Z2332,(R Z6130 u28 28),Z2332,Z2332⟩,⟨Z3427,(R Z6864 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z597 76),Z5052,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1694 65),(R Z5519 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2567,Z6366,Z2567,Z2567⟩,⟨Z3665,(R Z7058 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5149 u20 20) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1835,Z5643,Z1835,Z1835⟩,⟨Z2732,(R Z6610 u104 104),Z2732,Z2732⟩,⟨Z3878,(R Z7388 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4488 u48 48),Z7701,(R u1 Z45 1)⟩,⟨(R Z1127 u118 118),(R Z5294 u48 48),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2171,Z5978,Z2171,Z2171⟩,⟨(R (R Z3094 u28 28) u64 64),Z6790,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z436,(R Z4967 u93 93),(R Z7825 u104 104),Z436⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5424 u48 48) u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6200,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3503,(R Z6891 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z652,(R (R (R Z5075 u20 20) u84 84) u90 90),Z652,Z652⟩,⟨(R u102 Z1739 102),(R (R Z5551 u93 93) u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2611 u118 118),Z6428,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3729,(R Z7133 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z859,(R (R (R Z5172 u20 20) u48 48) u84 84),Z859,Z859⟩,⟨(R Z1865 u104 104),(R Z5687 u48 48),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2825,Z6660,Z2825,Z2825⟩,⟨Z4108,(R Z7463 u104 104),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z4696,(R Z7742 u28 28),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u120 Z1217 120),(R (R Z5328 u90 90) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2210,Z6014,Z2210,Z2210⟩,⟨(R u126 Z3205 126),Z6820,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,Z4989,Z493,Z493⟩,⟨(R (R Z1601 u93 93) u127 127),Z5449,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R Z6254 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3574,Z6937,Z3574,Z3574⟩⟩,⟨⟨Z692,(R (R Z5096 u20 20) u84 84),Z692,Z692⟩,⟨Z1762,(R Z5579 u93 93),Z1762,Z1762⟩,⟨Z2652,Z6484,Z2652,Z2652⟩,⟨Z3786,(R Z7254 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5202 u90 90),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1923,(R Z5768 u48 48),Z1923,Z1923⟩,⟨(R u57 Z2940 57),Z6714,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4166 u20 20) u84 84),Z7518,(R (R Z4166 u20 20) u84 84),(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4922,(R (R Z7762 u28 28) u104 104),(R u71 Z325 71)⟩,⟨Z1341,(R Z5353 u90 90),Z1341,Z1341⟩,⟨Z2285,Z6074,Z2285,Z2285⟩,⟨Z3324,(R Z6846 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z581 76),(R Z5023 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1644,Z5483,Z1644,Z1644⟩,⟨(R u57 Z2521 57),(R Z6312 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3620,(R Z6992 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,Z5615,Z1819,Z1819⟩,⟨Z2694,(R (R Z6552 u28 28) u104 104),Z2694,Z2694⟩,⟨Z3841,Z7308,Z3841,Z3841⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5231 u93 93),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u71 Z2023 71),(R Z5803 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z6743 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4240,(R Z7588 u28 28),Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4396 u48 48) u93 93),(R Z7651 u28 28),(R u65 Z29 65)⟩,⟨Z1103,Z5271,Z1103,Z1103⟩,⟨Z2141,Z5954,Z2141,Z2141⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6772,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4950 u90 90),(R Z7798 u104 104),(R u1 Z389 1)⟩,⟨Z1391,(R Z5395 u90 90),Z1391,Z1391⟩,⟨Z2342,(R Z6150 u104 104),Z2342,Z2342⟩,⟨Z3445,Z6868,Z3445,Z3445⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5060 u20 20) u84 84),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u65 Z1701 65),(R (R Z5525 u48 48) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2579,(R Z6384 u104 104),Z2579,Z2579⟩,⟨Z3689,Z7064,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5153 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1839,(R Z5665 u48 48),Z1839,Z1839⟩,⟨(R Z2741 u61 61),Z6622,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3882,(R Z7406 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4570,Z7714,(R u65 Z65 65)⟩,⟨(R u71 Z1163 71),Z5308,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2185,Z5986,Z2185,Z2185⟩,⟨Z3117,(R Z6796 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z450,(R Z4973 u93 93),Z7830,Z450⟩,⟨(R u126 Z1542 126),(R Z5429 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2390 126),(R Z6214 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,Z6901,Z3524,Z3524⟩⟩,⟨⟨Z657,(R (R (R Z5080 u20 20) u84 84) u90 90),Z657,Z657⟩,⟨(R u102 Z1744 102),(R (R Z5557 u93 93) u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2620,Z6440,Z2620,Z2620⟩,⟨Z3739,Z7154,Z3739,Z3739⟩⟩,⟨⟨Z884,(R (R Z5178 u20 20) u84 84),Z884,Z884⟩,⟨(R Z1869 u104 104),Z5696,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 Z2854 120),(R Z6680 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R (R Z4132 u20 20) u84 84),(R Z7479 u104 104),(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4907 u20 20) u84 84) u93 93),(R Z7746 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6022,Z2242,Z2242⟩,⟨(R u63 Z3229 63),(R Z6829 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z4995 u48 48),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5466 u48 48),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2487,Z6272,Z2487,Z2487⟩,⟨Z3591,Z6947,Z3591,Z3591⟩⟩,⟨⟨Z699,(R (R (R Z5102 u20 20) u84 84) u93 93),Z699,Z699⟩,⟨(R (R Z1788 u3 3) u39 39),Z5590,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2660,Z6512,Z2660,Z2660⟩,⟨Z3805,(R Z7273 u104 104),Z3805,Z3805⟩⟩,⟨⟨Z958,Z5212,Z958,Z958⟩,⟨(R u102 Z1968 102),Z5775,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2947 57),Z6722,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4176 u20 20) u84 84),(R Z7527 u28 28),(R (R Z4176 u20 20) u84 84),(R (R Z4176 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4927,(R Z7766 u28 28),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R Z5357 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2289 u107 107),Z6092,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3333,(R Z6851 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z585 76),(R Z5029 u48 48),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1655 u128 128),(R Z5492 u48 48),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2541 121),Z6328,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3637,(R Z6999 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z754,(R (R Z5122 u20 20) u84 84),Z754,Z754⟩,⟨Z1823,(R Z5621 u107 107),Z1823,Z1823⟩,⟨Z2700,(R Z6562 u28 28),Z2700,Z2700⟩,⟨Z3860,Z7320,Z3860,Z3860⟩⟩,⟨⟨(R Z1070 u93 93),(R Z5238 u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2086 57),(R Z5818 u48 48),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z6748,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4278 u90 90) u107 107),(R (R Z7592 u28 28) u104 104),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4316 u93 93),Z7605,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1076,Z5243,Z1076,Z1076⟩,⟨(R u57 Z2099 57),Z5828,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6756,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u8 (R u7 Z335 7) 8),Z4933,Z7772,(R u8 (R u7 Z335 7) 8)⟩,⟨Z1372,(R Z5376 u90 90),Z1372,Z1372⟩,⟨Z2306,Z6108,Z2306,Z2306⟩,⟨Z3373,Z6856,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z590 76),(R Z5036 u48 48),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1663 1),(R Z5511 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6340,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3647,(R Z7027 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z788,(R (R Z5130 u20 20) u84 84),Z788,Z788⟩,⟨Z1828,Z5628,Z1828,Z1828⟩,⟨(R Z2716 u84 84),Z6580,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3866,Z7349,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4448,Z7682,(R u65 Z34 65)⟩,⟨Z1113,(R Z5283 u107 107),Z1113,Z1113⟩,⟨Z2154,Z5964,Z2154,Z2154⟩,⟨(R u121 Z3048 121),Z6780,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4958,(R Z7810 u104 104),(R u65 Z418 65)⟩,⟨(R u76 Z1430 76),(R Z5410 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2348,Z6176,Z2348,Z2348⟩,⟨Z3488,(R Z6877 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z632,(R (R (R Z5066 u20 20) u48 48) u84 84),Z632,Z632⟩,⟨Z1714,(R (R Z5542 u93 93) u107 107),Z1714,Z1714⟩,⟨Z2586,Z6404,Z2586,Z2586⟩,⟨Z3712,(R Z7077 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,(R Z5674 u107 107),Z1848,Z1848⟩,⟨(R Z2767 u118 118),Z6642,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨(R (R Z4052 u20 20) u84 84),(R Z7444 u28 28),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4622 u48 48),(R Z7734 u28 28),(R u65 Z70 65)⟩,⟨(R u71 Z1172 71),(R (R Z5318 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2193,Z5998,Z2193,Z2193⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4981,(R Z7846 u104 104),(R u76 Z470 76)⟩,⟨(R u63 Z1557 63),(R Z5436 u48 48),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2413 63),Z6226,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3563,(R Z6922 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z679,(R (R (R Z5086 u20 20) u84 84) u90 90),Z679,Z679⟩,⟨Z1752,(R (R Z5566 u48 48) u93 93),Z1752,Z1752⟩,⟨Z2635,Z6460,Z2635,Z2635⟩,⟨Z3763,Z7173,Z3763,Z3763⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5188 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R Z5754 u48 48) u107 107),(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R (R Z1894 u5 5) u38 38) u39 39)⟩,⟨(R u120 Z2911 120),Z6692,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨(R (R Z4144 u20 20) u84 84),(R Z7496 u104 104),(R (R Z4144 u20 20) u84 84),(R (R Z4144 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4913 u20 20) u84 84),(R Z7751 u28 28),(R (R Z272 u5 5) u38 38)⟩,⟨(R u121 Z1277 121),(R (R Z5343 u90 90) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2268 u12 12) u48 48),Z6040,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6839 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z5012 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5473 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6292,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3609,(R Z6961 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z704,(R (R (R (R Z5108 u20 20) u48 48) u84 84) u93 93),Z704,Z704⟩,⟨Z1797,Z5596,Z1797,Z1797⟩,⟨Z2665,Z6532,Z2665,Z2665⟩,⟨Z3825,Z7295,Z3825,Z3825⟩⟩,⟨⟨(R Z968 u84 84),Z5220,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5790 u107 107),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2952 121),Z6728,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4200 u93 93),Z7548,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4344 u48 48),(R Z7613 u104 104),(R u65 Z22 65)⟩,⟨Z1083,Z5250,Z1083,Z1083⟩,⟨(R u121 Z2117 121),(R Z5841 u48 48),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z6760,Z3018,Z3018⟩⟩,⟨⟨(R u8 (R u7 Z339 7) 8),(R Z4939 u90 90),Z7779,(R u8 (R u7 Z339 7) 8)⟩,⟨Z1376,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1376,Z1376⟩,⟨(R Z2316 u61 61),Z6118,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3422,Z6860,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z594 76),Z5043,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1680,(R Z5515 u93 93),Z1680,Z1680⟩,⟨Z2563,Z6350,Z2563,Z2563⟩,⟨Z3656,Z7037,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5134 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1832,(R Z5636 u48 48),Z1832,Z1832⟩,⟨Z2725,Z6592,Z2725,Z2725⟩,⟨Z3875,(R (R Z7357 u28 28) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4478 u107 107),(R (R Z7692 u28 28) u104 104),(R u1 Z41 1)⟩,⟨(R Z1124 u118 118),Z5290,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2161,Z5972,Z2161,Z2161⟩,⟨Z3079,Z6787,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z428 65),Z4962,Z7822,(R u65 Z428 65)⟩,⟨Z1459,(R Z5421 u93 93),Z1459,Z1459⟩,⟨(R (R Z2370 u38 38) u48 48),Z6192,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3498,Z6881,Z3498,Z3498⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5071 u20 20) u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1732,(R Z5546 u93 93),Z1732,Z1732⟩,⟨Z2602,Z6416,Z2602,Z2602⟩,⟨Z3718,(R Z7123 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5166 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,Z5681,Z1859,Z1859⟩,⟨(R u62 Z2781 62),Z6652,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z4088 u107 107),Z7457,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4660 u48 48),(R Z7739 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u8 Z1196 8),(R Z5322 u90 90),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨Z2202,Z6008,Z2202,Z2202⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6812,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4985,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1584,Z5444,Z1584,Z1584⟩,⟨(R (R Z2448 u107 107) u127 127),Z6244,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3569,Z6928,Z3569,Z3569⟩⟩,⟨⟨Z684,(R (R Z5092 u20 20) u84 84),Z684,Z684⟩,⟨(R u102 Z1756 102),(R Z5573 u93 93),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2646,(R Z6474 u104 104),Z2646,Z2646⟩,⟨Z3780,(R Z7197 u104 104),Z3780,Z3780⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5198 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1903 102),(R Z5759 u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6708,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨(R (R Z4160 u20 20) u84 84),(R Z7512 u28 28),(R (R Z4160 u20 20) u84 84),(R (R Z4160 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z4917 u20 20) u84 84),(R (R Z7759 u28 28) u104 104),(R u102 Z293 102)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5347 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2282,Z6056,Z2282,Z2282⟩,⟨Z3319,(R (R Z6843 u28 28) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z578 76),Z5019,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1638,(R Z5479 u107 107),Z1638,Z1638⟩,⟨(R u57 Z2512 57),Z6304,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R Z6982 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1816 u107 107),Z5611,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2674,(R Z6542 u28 28),Z2674,Z2674⟩,⟨Z3837,(R Z7302 u104 104),Z3837,Z3837⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5227 u93 93),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u71 Z2019 71),(R (R Z5798 u48 48) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z6738 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4224,Z7563,Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4372 u93 93),(R Z7643 u28 28),(R u65 Z26 65)⟩,⟨(R Z1098 u30 30),(R Z5268 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2131 u107 107),Z5858,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3022 57),Z6767,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R Z4944 u90 90),(R Z7789 u104 104),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1388,(R (R Z5390 u48 48) u90 90),Z1388,Z1388⟩,⟨Z2334,Z6134,Z2334,Z2334⟩,⟨Z3428,Z6865,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1695 65),(R Z5522 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2572,Z6368,Z2572,Z2572⟩,⟨Z3666,Z7059,Z3666,Z3666⟩⟩,⟨⟨(R Z808 u72 72),(R (R (R Z5150 u20 20) u48 48) u84 84),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1836,Z5645,Z1836,Z1836⟩,⟨Z2735,Z6614,Z2735,Z2735⟩,⟨Z3879,Z7394,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4506,Z7705,(R u65 Z62 65)⟩,⟨(R Z1128 u118 118),(R Z5296 u48 48),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2173,Z5980,Z2173,Z2173⟩,⟨(R (R Z3097 u28 28) u64 64),Z6791,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z440,(R Z4969 u93 93),Z7827,Z440⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5425 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6206,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩,⟨⟨Z653,(R (R (R Z5076 u20 20) u84 84) u90 90),Z653,Z653⟩,⟨Z1740,(R (R (R Z5552 u48 48) u93 93) u107 107),Z1740,Z1740⟩,⟨(R Z2612 u118 118),(R Z6432 u104 104),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3733,Z7145,Z3733,Z3733⟩⟩,⟨⟨Z864,(R (R (R Z5173 u20 20) u48 48) u84 84),Z864,Z864⟩,⟨(R Z1866 u104 104),(R Z5688 u48 48),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z2836 63),Z6664,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z4124 u20 20) u84 84),(R Z7469 u104 104),(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4904 u20 20) u84 84),(R (R Z7743 u28 28) u104 104),(R u76 Z182 76)⟩,⟨(R u120 Z1223 120),(R (R Z5330 u90 90) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2212,Z6016,Z2212,Z2212⟩,⟨(R u126 Z3206 126),Z6822,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z4992,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5452,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6256 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3575,Z6939,Z3575,Z3575⟩⟩,⟨⟨Z693,(R (R Z5097 u20 20) u84 84),Z693,Z693⟩,⟨Z1765,(R Z5582 u93 93),Z1765,Z1765⟩,⟨Z2656,Z6492,Z2656,Z2656⟩,⟨Z3789,(R Z7256 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5206 u90 90),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u102 Z1955 102),(R Z5769 u48 48),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z2941 57),Z6715,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4168 u20 20) u84 84),(R Z7522 u28 28),(R (R Z4168 u20 20) u84 84),(R (R Z4168 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4923 u93 93),(R Z7763 u28 28),(R u71 Z326 71)⟩,⟨Z1355,(R (R Z5354 u90 90) u107 107),Z1355,Z1355⟩,⟨(R u76 Z2286 76),Z6080,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3325,Z6848,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z582 76),(R Z5024 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1646,(R Z5488 u48 48),Z1646,Z1646⟩,⟨(R u57 Z2522 57),Z6316,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3627,(R Z6994 u28 28),Z3627,Z3627⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5119 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R Z5617 u107 107),Z1820,Z1820⟩,⟨Z2695,(R Z6554 u28 28),Z2695,Z2695⟩,⟨Z3854,Z7309,Z3854,Z3854⟩⟩,⟨⟨Z1050,(R Z5233 u93 93),Z1050,Z1050⟩,⟨(R Z2024 u104 104),(R Z5805 u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2960 121),Z6744,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4248,(R Z7589 u28 28),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4404 u93 93),Z7656,(R u65 Z30 65)⟩,⟨Z1104,Z5272,Z1104,Z1104⟩,⟨Z2143,Z5956,Z2143,Z2143⟩,⟨(R u57 Z3032 57),Z6773,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4952 u93 93),Z7799,(R u1 Z392 1)⟩,⟨Z1392,(R (R Z5397 u48 48) u90 90),Z1392,Z1392⟩,⟨Z2344,(R Z6152 u104 104),Z2344,Z2344⟩,⟨Z3446,Z6871,Z3446,Z3446⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R (R Z5061 u20 20) u84 84),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u65 Z1703 65),(R Z5526 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6386,Z2581,Z2581⟩,⟨Z3696,Z7070,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5155 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1841,Z5666,Z1841,Z1841⟩,⟨(R Z2744 u61 61),Z6632,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3883,Z7407,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4590 u107 107),(R Z7723 u104 104),(R u65 Z66 65)⟩,⟨(R u71 Z1165 71),(R (R Z5313 u90 90) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2186,Z5988,Z2186,Z2186⟩,⟨(R Z3118 u128 128),Z6799,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z459,(R Z4974 u93 93),Z7838,Z459⟩,⟨(R u126 Z1546 126),Z5431,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6216 u104 104),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3525,Z6918,Z3525,Z3525⟩⟩,⟨⟨Z659,(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),Z659,Z659⟩,⟨Z1746,(R (R Z5559 u48 48) u93 93),Z1746,Z1746⟩,⟨Z2623,Z6446,Z2623,Z2623⟩,⟨Z3749,Z7156,Z3749,Z3749⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5179 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1870 u104 104),Z5698,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2855 120),(R Z6682 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7481 u104 104),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4908 u20 20) u84 84),(R Z7747 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5334 u90 90) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,Z6024,Z2244,Z2244⟩,⟨(R u63 Z3230 63),Z6831,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4996,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1606,Z5467,Z1606,Z1606⟩,⟨Z2493,(R Z6276 u104 104),Z2493,Z2493⟩,⟨Z3593,(R Z6949 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z700,(R (R (R Z5103 u20 20) u84 84) u93 93),Z700,Z700⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5591 u48 48),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2661,(R Z6514 u104 104),Z2661,Z2661⟩,⟨Z3806,Z7276,Z3806,Z3806⟩⟩,⟨⟨Z961,(R Z5213 u107 107),Z961,Z961⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5777,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6723,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R (R Z4182 u20 20) u84 84),Z7535,(R (R Z4182 u20 20) u84 84),(R (R Z4182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4928 u107 107),(R Z7767 u28 28),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R Z5361 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,Z6094,Z2295,Z2295⟩,⟨Z3337,Z6852,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z586 76),Z5030,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1656 u128 128),Z5494,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2542 121),(R Z6330 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,(R Z7000 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z758,(R (R Z5123 u20 20) u84 84),Z758,Z758⟩,⟨Z1824,(R Z5623 u107 107),Z1824,Z1824⟩,⟨(R u120 Z2703 120),(R Z6564 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3861,(R Z7322 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z1072,Z5239,Z1072,Z1072⟩,⟨(R u57 Z2089 57),(R Z5819 u48 48),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),Z6749,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4280 u90 90) u107 107),(R Z7593 u28 28),(R (R Z4280 u90 90) u107 107),(R (R Z4280 u90 90) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34495 ok34495)
