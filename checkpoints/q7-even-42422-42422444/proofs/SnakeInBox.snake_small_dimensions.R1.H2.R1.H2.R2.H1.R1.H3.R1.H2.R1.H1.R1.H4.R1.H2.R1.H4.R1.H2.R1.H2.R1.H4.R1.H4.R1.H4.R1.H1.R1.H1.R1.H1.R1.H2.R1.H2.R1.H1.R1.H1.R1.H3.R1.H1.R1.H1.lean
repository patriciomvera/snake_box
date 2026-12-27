import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s26787 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109962706092076) (lf 286725) (lf 286725)) (node (lf 417811) (lf 1103509463195516966) (lf 417811) (lf 417811)) (lf 1745107) (lf 2007277)) (node (node (lf 5435957257) (lf 9150503904843137646664) (lf 5435957257) (lf 5435957257)) (node (lf 12684992669) (lf 1130517868833275972) (lf 12684992669) (lf 12684992669)) (lf 9224371956382669815962) (lf 3178801)) (node (node (lf 1564831) (lf 1103503963624030216) (lf 1564831) (lf 1564831)) (node (lf 112713432342661) (lf 101164465160204) (lf 112713432342661) (lf 112713432342661)) (lf 128108608643239) (lf 3506533)) (node (node (lf 129205167038635) (lf 1103478675795738646) (lf 129205167038635) (lf 129205167038635)) (node (lf 981897982156300482) (lf 118759604551750) (lf 981897982156300482) (lf 981897982156300482)) (lf 974947) (lf 116559775957036))) (node (node (node (lf 2483101701) (lf 7527109351664846848054) (lf 2483101701) (lf 2483101701)) (node (lf 11437512784544503578662) (lf 134702523875376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 9003002018649834406084) (lf 3252619)) (node (node (lf 5704491029) (lf 9150621000632472748108) (lf 5704491029) (lf 5704491029)) (node (lf 864796144299327662) (lf 138004682096710) (lf 864796144299327662) (lf 864796144299327662)) (lf 15101321435) (lf 3277119)) (node (node (lf 1335331) (lf 1130500272888872972) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 101166075904020) (lf 48933166964805) (lf 48933166964805)) (lf 8121032777) (lf 3375481)) (node (node (lf 1351106279510409228) (lf 1130507970409906202) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886871693) (lf 8560226109981379395658) (lf 130305886871693) (lf 130305886871693)) (lf 2023651) (lf 1523770))) (node (node (node (lf 1122436) (lf 128655075131446) (lf 1122436) (lf 1122436)) (node (lf 9076626847213796245654) (lf 1103512762401538096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510288981) (lf 3260687)) (node (node (lf 50031738707987) (lf 136354475212896) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953575601) (lf 1103509466550960216) (lf 12953575601) (lf 12953575601)) (lf 15101305049) (lf 3162443)) (node (node (lf 368677) (lf 134700240912404) (lf 368677) (lf 368677)) (node (lf 99135754527527676485861384) (lf 828753601907441700) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 131407411962027) (lf 94568469331996)) (node (node (lf 1433647) (lf 138001058660388) (lf 1433647) (lf 1433647)) (lf 6375989323) (lf 2040055) (lf 136353133035596))) (node (node (node (lf 112160656171140) (lf 8634112156672061128762) (lf 112160656171140) (lf 112160656171140)) (node (lf 11585104749883086422042) (lf 127555697860712) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 136904298930377) (lf 3490077)) (node (node (lf 156132597514260) (lf 1103478674856214536) (lf 156132597514260) (lf 156132597514260)) (node (lf 14161584323) (lf 1044936277747367944) (lf 14161584323) (lf 14161584323)) (lf 1053968771877191842) (lf 3359067)) (node (node (lf 127005875364007) (lf 16844898324) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1044936279760633894) (lf 1663051) (lf 1663051)) (lf 131407411994831) (lf 9150422815860589019164)) (node (node (lf 12819226795) (lf 1103478676869480486) (lf 12819226795) (lf 12819226795)) (lf 6510223433) (lf 2056315) (lf 136354877866086)))) (node (node (node (node (lf 548899) (lf 8265096202707324796972) (lf 548899) (lf 548899)) (node (lf 12282388627) (lf 138001058709546) (lf 12282388627) (lf 12282388627)) (lf 1794259) (lf 1941693)) (node (node (lf 1812111379) (lf 8486484168583169130568) (lf 1812111379) (lf 1812111379)) (node (lf 96111964126363120197550110) (lf 1103509465208782916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14832853149) (lf 3375413)) (node (node (lf 14966579355) (lf 1103512759717183496) (lf 14966579355) (lf 14966579355)) (node (lf 918844288368394372) (lf 909804095509004300) (lf 918844288368394372) (lf 918844288368394372)) (lf 1108016365787996386) (lf 3441003)) (node (node (lf 837765199746654370) (lf 137998776188950) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1053962173398212802) (lf 1044949475108126800) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1007699) (lf 136350985551916))) (node (node (node (lf 4630618117) (lf 8043681236124437119030) (lf 4630618117) (lf 4630618117)) (node (lf 105015777091735) (lf 1103489672657010736) (lf 105015777091735) (lf 105015777091735)) (lf 1098999269854716100) (lf 3178761)) (node (node (lf 12282159251) (lf 119860995244116) (lf 12282159251) (lf 12282159251)) (node (lf 860289795624386718) (lf 1130522267282505802) (lf 860289795624386718) (lf 860289795624386718)) (lf 14967070927) (lf 3440961)) (node (node (lf 6644097059) (lf 882782501033508876) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874311) (lf 101166210138132) (lf 57729796874311) (lf 57729796874311)) (lf 15638249672) (lf 3473785)) (node (node (lf 95119232770189) (lf 1130517866014703642) (lf 95119232770189) (lf 95119232770189)) (lf 130305886822541) (lf 2056403) (lf 136352327729216))) (node (node (node (lf 1638537) (lf 9150485882748046737466) (lf 1638537) (lf 1638537)) (node (lf 12886417590) (lf 16443179078) (lf 12886417590) (lf 12886417590)) (lf 66526963769417) (lf 3227927)) (node (node (lf 102815008792731) (lf 134705744666728) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559225) (lf 1130534363252768862) (lf 12953559225) (lf 12953559225)) (lf 17248821457) (lf 3457357)) (node (node (lf 94569074278532) (lf 137999849668628) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906181) (lf 972878685588357156) (lf 128107668906181) (lf 128107668906181)) (lf 9224444023324234498218) (lf 116558702215196)) (node (node (lf 7449485359) (lf 137999715713060) (lf 7449485359) (lf 7449485359)) (lf 7449862223) (lf 2023607) (lf 126458065109076))) (node (node (node (lf 385055) (lf 136351925076026) (lf 385055) (lf 385055)) (node (lf 105015911211163) (lf 134702925660222) (lf 105015911211163) (lf 105015911211163)) (lf 52232909840411) (lf 3227943)) (node (node (lf 14832345243) (lf 138001058430984) (lf 14832345243) (lf 14832345243)) (node (lf 1017928978064244931) (lf 8560172030501967134728) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 1603338648525766692) (lf 3211615)) (node (node (lf 126456052433063) (lf 138002668584980) (lf 126456052433063) (lf 126456052433063)) (node (lf 58829979607107) (lf 972878685991010346) (lf 58829979607107) (lf 58829979607107)) (lf 1076488969238724782) (lf 9150503880653881835548)) (node (node (lf 16040583343) (lf 1130507971215212582) (lf 16040583343) (lf 16040583343)) (lf 123709085573325) (lf 2056427) (lf 2031736)))) (node (node (node (node (lf 1597573) (lf 119858310889516) (lf 1597573) (lf 1597573)) (node (lf 20669939748) (lf 138000118366250) (lf 20669939748) (lf 20669939748)) (lf 14698569875) (lf 17249018049)) (node (node (lf 14161207443) (lf 123158724870216) (lf 14161207443) (lf 14161207443)) (node (lf 11732412989545260630046) (lf 138002265882694) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14832804045) (lf 3506485)) (node (node (lf 12953313437) (lf 1130485979237498892) (lf 12953313437) (lf 12953313437)) (node (lf 56630151028807) (lf 1044912086343385100) (lf 56630151028807) (lf 56630151028807)) (lf 1108016365720846502) (lf 3285391)) (node (node (lf 1053944579064422562) (lf 1130525562327777302) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 42336231399437) (lf 1071984267011932264) (lf 42336231399437) (lf 42336231399437)) (lf 679987) (lf 116560447045686))) (node (node (node (lf 11074084997) (lf 8265096208204882935862) (lf 11074084997) (lf 11074084997)) (node (lf 105015642841239) (lf 1103492971191943216) (lf 105015642841239) (lf 105015642841239)) (lf 122060287918230) (lf 3326217)) (node (node (lf 5972877321) (lf 136353669906516) (lf 5972877321) (lf 5972877321)) (node (lf 175926223028272) (lf 1130534361910591562) (lf 175926223028272) (lf 175926223028272)) (lf 1585320401457315920) (lf 3195205)) (node (node (lf 15235063971) (lf 1130514566540247052) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 972885277557686292) (lf 57729259986953) (lf 57729259986953)) (lf 1925227) (lf 3375485)) (node (node (lf 103915460010125) (lf 1103473179177041956) (lf 103915460010125) (lf 103915460010125)) (lf 8707854107422429315212) (lf 1728691) (lf 126457259802696))) (node (node (node (lf 9887797112474236461060) (lf 112162668904506) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 136352328261814) (lf 134704134553680) (lf 136352328261814) (lf 136352328261814)) (lf 15101272277) (lf 3408153)) (node (node (lf 120409073901723) (lf 137997836255240) (lf 120409073901723) (lf 120409073901723)) (node (lf 17248559289) (lf 738665108095533064) (lf 17248559289) (lf 17248559289)) (lf 876643) (lf 3244369)) (node (node (lf 1324087980348203042) (lf 138000520839188) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 119311039013001) (lf 828759099599880230) (lf 119311039013001) (lf 119311039013001)) (lf 15906726093) (lf 136349911810076)) (node (node (lf 4228243495) (lf 1130517866685792292) (lf 4228243495) (lf 4228243495)) (lf 14966972619) (lf 206716307161176) (lf 123159932829786))) (node (node (node (lf 1433759) (lf 112163071557696) (lf 1433759) (lf 1433759)) (node (lf 9224227824150619963546) (lf 1130517868430622782) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 121510733439131) (lf 3162411)) (node (node (lf 2080595991) (lf 134699301781512) (lf 2080595991) (lf 2080595991)) (node (lf 5167980613) (lf 7969930263337716285448) (lf 5167980613) (lf 5167980613)) (lf 61029942616135) (lf 3342687)) (node (node (lf 10994520702001000833058) (lf 134705744510996) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 120410416455883) (lf 104465953243198) (lf 120410416455883) (lf 120410416455883)) (lf 7449944145) (lf 8634085118581622439964)) (node (node (lf 106114751783085) (lf 137999849930790) (lf 106114751783085) (lf 106114751783085)) (lf 114912791199944) (lf 2105595) (lf 7527109346167288709164)))) (node (node (node (node (lf 106663500726404) (lf 9150620983040286703660) (lf 106663500726404) (lf 106663500726404)) (node (lf 1499191) (lf 1130522265135022122) (lf 1499191) (lf 1499191)) (lf 1531272257522515988) (lf 3187075)) (node (node (lf 1946329107) (lf 136352864600136) (lf 1946329107) (lf 1946329107)) (node (lf 106115691372719) (lf 134705073340486) (lf 106115691372719) (lf 106115691372719)) (lf 12913153249393756454942) (lf 3391803)) (node (node (lf 12886196380) (lf 1130494775330652172) (lf 12886196380) (lf 12886196380)) (node (lf 1468229558850879559) (lf 8560054939110678544396) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 7047274569) (lf 3482023)) (node (node (lf 24741897609229) (lf 1130494776270176282) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920055308) (lf 7969930296323065118788) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2007267) (lf 128655075131446))) (node (node (node (lf 13221798021) (lf 119858981978166) (lf 13221798021) (lf 13221798021)) (node (lf 135801968320663) (lf 1103500667773452336) (lf 135801968320663) (lf 135801968320663)) (lf 135254830104726) (lf 3326221)) (node (node (lf 50029725442067) (lf 9150639022727563657306) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575613) (lf 1103509466014089296) (lf 12953575613) (lf 12953575613)) (lf 123710025179345) (lf 3260743)) (node (node (lf 12013887651) (lf 1130522263121756172) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 828753600967917590) (lf 48933166948361) (lf 48933166948361)) (lf 13355992209000575549514) (lf 3473789)) (node (node (lf 8707655931444491223180) (lf 1103478676735262756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 5436465223) (lf 8121147495) (lf 116561923440716))) (node (node (node (lf 112710479093893) (lf 8634058113476532584506) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638576050203) (lf 118759604838488) (lf 34638576050203) (lf 34638576050203)) (lf 16711950553) (lf 3277083)) (node (node (lf 981886983818403986) (lf 1130493675550572552) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4765294659) (lf 882806691161735176) (lf 4765294659) (lf 4765294659)) (lf 15504007363) (lf 3424597)) (node (node (lf 10847144912193109418018) (lf 134703328296980) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 972891882211803272) (lf 909828290939273254) (lf 972891882211803272) (lf 972891882211803272)) (lf 1957999) (lf 9150359765465805717532)) (node (node (lf 11879702695) (lf 1103512761596231716) (lf 11879702695) (lf 11879702695)) (lf 1712209) (lf 9445854497302812360920) (lf 1785946))) (node (node (node (lf 1140957193) (lf 119859653066816) (lf 1140957193) (lf 1140957193)) (node (lf 12685107373) (lf 1130534361105285182) (lf 12685107373) (lf 12685107373)) (lf 9224371956933029675210) (lf 3309867)) (node (node (lf 6375596055) (lf 1103496267042521096) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 738667307118788620) (lf 112713432342723) (lf 112713432342723)) (lf 61029808365607) (lf 3514795)) (node (node (lf 102816082665643) (lf 1130488178931875862) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439491) (lf 936856486981271620) (lf 120410416439491) (lf 120410416439491)) (lf 202317522337872) (lf 136349911810076)) (node (node (lf 12886352044) (lf 1130517866820010022) (lf 12886352044) (lf 12886352044)) (lf 1728595) (lf 2105589) (lf 102266124582956))))) (node (node (node (node (node (lf 548869) (lf 8043699245025388494892) (lf 548869) (lf 548869)) (node (lf 3959873587) (lf 1130534359494672422) (lf 3959873587) (lf 3959873587)) (lf 14698586323) (lf 2007261)) (node (node (lf 5436219409) (lf 112163608428616) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 1103500669115629636) (lf 1564735) (lf 1564735)) (lf 15101305051) (lf 3211569)) (node (node (lf 1826975) (lf 1130525561388253192) (lf 1826975) (lf 1826975)) (node (lf 117111478853765) (lf 855760899175251980) (lf 117111478853765) (lf 117111478853765)) (lf 131407277777063) (lf 3539301)) (node (node (lf 102816082649251) (lf 1130500273559961622) (lf 102816082649251) (lf 102816082649251)) (node (lf 1053955576194228418) (lf 127555697705030) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 974931) (lf 119858310889516))) (node (node (node (lf 4630585349) (lf 8043618185729653817398) (lf 4630585349) (lf 4630585349)) (node (lf 11437512780695877238806) (lf 138001058758704) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1098999269854716114) (lf 3318163)) (node (node (lf 1237015) (lf 9150639015030982262860) (lf 1237015) (lf 1237015)) (node (lf 864796144299327646) (lf 1103496271471706186) (lf 864796144299327646) (lf 864796144299327646)) (lf 123710025195727) (lf 3309887)) (node (node (lf 2617548835) (lf 134702523580428) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 882795691481792532) (lf 57729259987013) (lf 57729259987013)) (lf 136904835915977) (lf 3408249)) (node (node (lf 97318390292645) (lf 1130511268944838682) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 8781695128555888640080) (lf 130306155323589) (lf 130306155323589)) (lf 2023635) (lf 112163071557696))) (node (node (node (lf 13422895236) (lf 136351656640566) (lf 13422895236) (lf 13422895236)) (node (lf 9076653869361651826838) (lf 1130534360165761072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66526426865737) (lf 3293455)) (node (node (lf 10404224882845128286226) (lf 136354877866086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 141300197744817) (lf 1103512765085892696) (lf 141300197744817) (lf 141300197744817)) (lf 15101305041) (lf 3195211)) (node (node (lf 303109) (lf 137998775795732) (lf 303109) (lf 303109)) (node (lf 119311039013061) (lf 8560054952304818077732) (lf 119311039013061) (lf 119311039013061)) (lf 131407411765419) (lf 100066027552796)) (node (node (lf 3288719403) (lf 1130507971080994852) (lf 3288719403) (lf 3288719403)) (lf 7449731147) (lf 16712130743) (lf 1671244))) (node (node (node (lf 112161729912964) (lf 126456320278586) (lf 112161729912964) (lf 112161729912964)) (node (lf 105016045559979) (lf 134706147819630) (lf 105016045559979) (lf 105016045559979)) (lf 1117015867454554312) (lf 3522845)) (node (node (lf 156132597465100) (lf 1130500272620437512) (lf 156132597465100) (lf 156132597465100)) (node (lf 15235326147) (lf 882780298453483528) (lf 15235326147) (lf 15235326147)) (lf 7046996005) (lf 3391835)) (node (node (lf 100067236438178) (lf 138002265882644) (lf 100067236438178) (lf 100067236438178)) (node (lf 50032947060803) (lf 1071957877524906022) (lf 50032947060803) (lf 50032947060803)) (lf 131407411994799) (lf 7822320292945868685340)) (node (node (lf 16040452267) (lf 1130500274633703462) (lf 16040452267) (lf 16040452267)) (lf 53331750363153) (lf 1007723) (lf 1884262)))) (node (node (node (node (lf 1161964990027153412) (lf 9150539918246993887276) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12550824099) (lf 1130507971483648042) (lf 12550824099) (lf 12550824099)) (lf 1728707) (lf 1810621)) (node (node (lf 1812127763) (lf 9150566955237920948296) (lf 1812127763) (lf 1812127763)) (node (lf 11732417495893935570990) (lf 1103512763743715396) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 15101305045) (lf 3391797)) (node (node (lf 12819095703) (lf 1130534357481406472) (lf 12819095703) (lf 12819095703)) (node (lf 954873085387358340) (lf 936825693675880460) (lf 954873085387358340) (lf 954873085387358340)) (lf 1071984270166999206) (lf 3457387)) (node (node (lf 1053937981860438178) (lf 1130514567211335702) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1679437) (lf 1071971072872398928) (lf 1679437) (lf 1679437)) (lf 1007667) (lf 1409068))) (node (node (node (lf 4630683653) (lf 8633977046484216512566) (lf 4630683653) (lf 4630683653)) (node (lf 101717107859607) (lf 1130511270421233712) (lf 101717107859607) (lf 101717107859607)) (lf 14564352151) (lf 3211529)) (node (node (lf 12282224791) (lf 123159530176596) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 1130525565817438282) (lf 1581121) (lf 1581121)) (lf 14967070879) (lf 3522881)) (node (node (lf 11208532131) (lf 134699570216972) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 972868784883023892) (lf 44535120453641) (lf 44535120453641)) (lf 136355080093896) (lf 3539321)) (node (node (lf 130303739125901) (lf 1130522264061280282) (lf 130303739125901) (lf 130303739125901)) (lf 8707854109071898132676) (lf 2056371) (lf 1572928))) (node (node (node (lf 1155085) (lf 109963645616186) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 12349038662) (lf 136352328261814) (lf 136352328261814)) (lf 6510288969) (lf 3277079)) (node (node (lf 120407194837147) (lf 1103458883646619656) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559217) (lf 1103512766159634536) (lf 12953559217) (lf 12953559217)) (lf 9445746397716005191888) (lf 3490125)) (node (node (lf 11074289796) (lf 134701583253524) (lf 11074289796) (lf 11074289796)) (node (lf 119310502109321) (lf 1044936279626416164) (lf 119310502109321) (lf 119310502109321)) (lf 9224444023324234301610) (lf 119857237147676)) (node (node (lf 3154468903) (lf 1103492970386636836) (lf 3154468903) (lf 3154468903)) (lf 14027448523) (lf 2039929) (lf 128657088397396))) (node (node (node (lf 647199) (lf 9150485886046581620800) (lf 647199) (lf 647199)) (node (lf 102816351084699) (lf 138001460543550) (lf 102816351084699) (lf 102816351084699)) (lf 50033349713947) (lf 3260711)) (node (node (lf 12684861581) (lf 1103486371437723656) (lf 12684861581) (lf 12684861581)) (node (lf 1613893) (lf 936823494653034504) (lf 1613893) (lf 1613893)) (lf 195719646969892) (lf 3277151)) (node (node (lf 1035927981531652258) (lf 134704670638100) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175256455500821782594) (lf 972878686393663536) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 131407344681134) (lf 9150539909450900865052)) (node (node (lf 1450033) (lf 1103489671985922086) (lf 1450033) (lf 1450033)) (lf 123709085573321) (lf 2056411) (lf 8043600165833586163756)))) (node (node (node (node (lf 1335443) (lf 8634085127377715462188) (lf 1335443) (lf 1335443)) (node (lf 20669939732) (lf 1130514568553513002) (lf 20669939732) (lf 20669939732)) (lf 1744981) (lf 17248821441)) (node (node (lf 12013756563) (lf 126457259802696) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405495) (lf 134704133701702) (lf 106115691405495) (lf 106115691405495)) (lf 14832803997) (lf 3522869)) (node (node (lf 15100797085) (lf 1130488178260787212) (lf 15100797085) (lf 15100797085)) (node (lf 1468216364308684866) (lf 1071933684510261260) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1908841) (lf 3408241)) (node (node (lf 1417261) (lf 1103509462121775126) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 936856480001867844) (lf 44535388872717) (lf 44535388872717)) (lf 13651140118577370775602) (lf 119858981978166))) (node (node (node (lf 13221568645) (lf 8634031089679745056822) (lf 13221568645) (lf 13221568645)) (node (lf 100617327796375) (lf 1130514568956166192) (lf 100617327796375) (lf 100617327796375)) (lf 1108007568621060246) (lf 3178765)) (node (node (lf 5972860937) (lf 8634085152666482901082) (lf 5972860937) (lf 5972860937)) (node (lf 21475369008) (lf 1103500669920936016) (lf 21475369008) (lf 21475369008)) (lf 193520556818520) (lf 3162439)) (node (node (lf 11476983971) (lf 1103496267310956556) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 118753161953300) (lf 48933703852101) (lf 48933703852101)) (lf 61030076801099) (lf 3391869)) (node (node (lf 130303739076749) (lf 1130494776941264932) (lf 130303739076749) (lf 130303739076749)) (lf 8707854109071898083468) (lf 9224480056518695862450) (lf 128656283091016))) (node (node (node (lf 9887797121270329483268) (lf 8043735281518988918842) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16644571321) (lf 114361558327376) (lf 16644571321) (lf 16644571321)) (lf 14564368585) (lf 3162395)) (node (node (lf 837756402579759250) (lf 1130485978969063432) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17248559281) (lf 828753600028393480) (lf 17248559281) (lf 17248559281)) (lf 811075) (lf 3342673)) (node (node (lf 1324114368627269666) (lf 16443179028) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 128107132035209) (lf 855785095410728998) (lf 128107132035209) (lf 128107132035209)) (lf 15906726061) (lf 1277980)) (node (node (lf 7449468967) (lf 1103500666968145956) (lf 7449468967) (lf 7449468967)) (lf 16040714443) (lf 206716307046488) (lf 126458467762266))) (node (node (node (lf 1695903) (lf 116561118134336) (lf 1695903) (lf 1695903)) (node (lf 9224218816401005428890) (lf 1130522266477199422) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 121510733373595) (lf 3195179)) (node (node (lf 4228112411) (lf 137997836664840) (lf 4228112411) (lf 4228112411)) (node (lf 5704851525) (lf 8560226073697495678984) (lf 5704851525) (lf 5704851525)) (lf 61029942616103) (lf 3408225)) (node (node (lf 10994736874783114616866) (lf 127551604064276) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 129206509478091) (lf 936853188446388286) (lf 129206509478091) (lf 129206509478091)) (lf 7449944113) (lf 8634112140179386712092)) (node (node (lf 105564995961004) (lf 1103492970520854566) (lf 105564995961004) (lf 105564995961004)) (lf 123159329751244) (lf 2056429) (lf 8043618180232095678508)))) (node (node (node (node (lf 1089541) (lf 9150638997438796218412) (lf 1089541) (lf 1089541)) (node (lf 34638307680295) (lf 1130525563669954602) (lf 34638307680295) (lf 34638307680295)) (lf 1531270608053633044) (lf 3195139)) (node (node (lf 237589) (lf 9150539935839179931724) (lf 237589) (lf 237589)) (node (lf 105015911309487) (lf 138003608223814) (lf 105015911309487) (lf 105015911309487)) (lf 12913153249393756454942) (lf 3440955)) (node (node (lf 15033680028) (lf 1103475376589717516) (lf 15033680028) (lf 15033680028)) (node (lf 1468229558850871362) (lf 8560081960708442816524) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 8121032807) (lf 3359091)) (node (node (lf 26941055082509) (lf 1130496975293464602) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 8560226106682844512324) (lf 114912724082885) (lf 114912724082885)) (lf 2007251) (lf 1490998))) (node (node (node (lf 882795696314450053) (lf 8634085132875273601078) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7010591510958326464662) (lf 1130522265537675312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1777753) (lf 3162383)) (node (node (lf 50031738724379) (lf 128657491050586) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 1044949471014486096) (lf 106115691389105) (lf 106115691389105)) (lf 15101321433) (lf 3293511)) (node (node (lf 15235113123) (lf 1130525561656688652) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 8560226081394077073430) (lf 57729259970569) (lf 57729259970569)) (lf 13355992209000575549482) (lf 3506557)) (node (node (lf 8707709976289488486540) (lf 792723702625468452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6376005711) (lf 8121147447) (lf 119860458373196))) (node (node (node (lf 112711552835717) (lf 9150566947541339553850) (lf 112711552835717) (lf 112711552835717)) (node (lf 32439015923739) (lf 134705074077790) (lf 32439015923739) (lf 32439015923739)) (lf 16711885001) (lf 3293467)) (node (node (lf 981886983952621714) (lf 1103473177297993736) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5033730115) (lf 101164197134344) (lf 5033730115) (lf 5033730115)) (lf 15504007331) (lf 3473749)) (node (node (lf 100617059360931) (lf 107760394469396) (lf 100617059360931) (lf 100617059360931)) (node (lf 1044949476249731208) (lf 936849888703545382) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7449960551) (lf 94568469331996)) (node (node (lf 12819243183) (lf 1130534359360454692) (lf 12819243183) (lf 12819243183)) (lf 53331750395977) (lf 9445854497302812360888) (lf 126458870415456))) (node (node (node (lf 3288473613) (lf 9150639008433912496192) (lf 3288473613) (lf 3288473613)) (node (lf 12685107357) (lf 134703328313412) (lf 12685107357) (lf 12685107357)) (lf 9224371956933029675162) (lf 3440941)) (node (node (lf 6375858207) (lf 1130517864806744072) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 747674506507747340) (lf 117111478853827) (lf 117111478853827)) (lf 65428391780423) (lf 3391845)) (node (node (lf 129204361732267) (lf 1130493676490096662) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 999906881764573252) (lf 129207314800843) (lf 129207314800843)) (lf 202317522337840) (lf 100067101294636)) (node (node (lf 1466419) (lf 1103500667102363686) (lf 1466419) (lf 1466419)) (lf 6107603027) (lf 2105581) (lf 105564659515436))))) (node (node (node (node (node (lf 286739) (lf 9150503889449974857772) (lf 286739) (lf 286739)) (node (lf 12550856883) (lf 1103478677137915946) (lf 12550856883) (lf 12550856883)) (lf 14295916739) (lf 2007229)) (node (node (lf 1204243) (lf 9150539933640156676168) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 1130522266879852612) (lf 35738356244535) (lf 35738356244535)) (lf 14832853205) (lf 3244337)) (node (node (lf 10671579287) (lf 1103509461182251016) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 882782497342128140) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526567) (lf 3359083)) (node (node (lf 129205167055019) (lf 138001058545686) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053962173398221003) (lf 130854232637510) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 974899) (lf 126455380754476))) (node (node (node (lf 1409392645) (lf 8486340043499488362550) (lf 1409392645) (lf 1409392645)) (node (lf 101717107957911) (lf 1103486374122078256) (lf 101717107957911) (lf 101717107957911)) (lf 1098997070630109380) (lf 3350935)) (node (node (lf 1252030385236402194) (lf 128656551526476) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 864796144299262110) (lf 1130517869235929162) (lf 864796144299262110) (lf 864796144299262110)) (lf 15101321423) (lf 3350935)) (node (node (lf 2885984291) (lf 138001058463756) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 936838887815544852) (lf 40136939708425) (lf 40136939708425)) (lf 136355080093896) (lf 3424633)) (node (node (lf 97318390292621) (lf 137999044624410) (lf 97318390292621) (lf 97318390292621)) (lf 114912724033677) (lf 2023603) (lf 116561118134336))) (node (node (node (lf 13422895236) (lf 8633941019886220738618) (lf 13422895236) (lf 13422895236)) (node (lf 9076653868811560468630) (lf 134702926594110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 5973385289) (lf 3326223)) (node (node (lf 10404368998033204142098) (lf 136355146301546) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 17248559295) (lf 1130534362850115672) (lf 17248559295) (lf 17248559295)) (lf 15101272273) (lf 3244363)) (node (node (lf 94569074278532) (lf 134701180551188) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035269) (lf 828759099465662500) (lf 128107132035269) (lf 128107132035269)) (lf 129207851638955) (lf 102265050841116)) (node (node (lf 3288719399) (lf 1103489671851704356) (lf 3288719399) (lf 3288719399)) (lf 6375989319) (lf 2023655) (lf 119860995244116))) (node (node (node (lf 112161730035853) (lf 9150639005135377612858) (lf 112161730035853) (lf 112161730035853)) (node (lf 105016045559963) (lf 138004682702958) (lf 105016045559963) (lf 105016045559963)) (lf 1794139) (lf 3162407)) (node (node (lf 10537361549) (lf 134702523547656) (lf 10537361549) (lf 10537361549)) (node (lf 14161633475) (lf 7674728314962298044424) (lf 14161633475) (lf 14161633475)) (lf 195720049868868) (lf 3440987)) (node (node (lf 126455515504802) (lf 134704133701652) (lf 126455515504802) (lf 126455515504802)) (node (lf 58829979623499) (lf 8560226090190170095654) (lf 58829979623499) (lf 58829979623499)) (lf 131407344877774) (lf 9150485866255372320796)) (node (node (lf 12819226791) (lf 134702523793446) (lf 12819226791) (lf 12819226791)) (lf 101553310987325458780586000) (lf 1007707) (lf 136355146301546)))) (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (node (lf 12550824083) (lf 1130511270018580522) (lf 12550824083) (lf 12550824083)) (lf 1728659) (lf 9445858999802391134396)) (node (node (lf 10403111059) (lf 119860189937736) (lf 10403111059) (lf 10403111059)) (node (lf 11732417495893935505438) (lf 1130534361507938372) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15101305037) (lf 3424565)) (node (node (lf 14966579351) (lf 134699569807372) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 972854491231715340) (lf 954875284410613892) (lf 954875284410613892)) (lf 1108013067185963174) (lf 3506539)) (node (node (lf 1053944579064430763) (lf 1103496267982045206) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 44535388921925) (lf 1044953873154637912) (lf 44535388921925) (lf 44535388921925)) (lf 811091) (lf 102266795671606))) (node (node (node (lf 4630814725) (lf 109963377180726) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669463) (lf 134701986136112) (lf 135802102669463) (lf 135802102669463)) (lf 14967054487) (lf 3227913)) (node (node (lf 100066162565266) (lf 9150621005030519259220) (lf 100066162565266) (lf 100066162565266)) (node (lf 175926223028272) (lf 1103509465611436106) (lf 175926223028272) (lf 175926223028272)) (lf 1008928926708908190) (lf 3547567)) (node (node (lf 11476967587) (lf 137998105100300) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 114361557975060) (lf 57730333745223) (lf 57730333745223)) (lf 136355080093896) (lf 3187075)) (node (node (lf 130304007577765) (lf 1130525562596212762) (lf 130304007577765) (lf 130304007577765)) (lf 8117504253868195217548) (lf 1859795) (lf 112163608428616))) (node (node (node (lf 42334217805837) (lf 8043699252721969889338) (lf 42334217805837) (lf 42334217805837)) (node (lf 136352328261814) (lf 16845832262) (lf 136352328261814) (lf 136352328261814)) (lf 8120967257) (lf 3293463)) (node (node (lf 102814874558611) (lf 1130480481410842632) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526449) (lf 1130534363923857512) (lf 12953526449) (lf 12953526449)) (lf 1859683) (lf 3178833)) (node (node (lf 11544076420) (lf 138000118136852) (lf 11544076420) (lf 11544076420)) (node (lf 128106595131529) (lf 8560226089090658467876) (lf 128106595131529) (lf 128106595131529)) (lf 9224435015574619766954) (lf 123155772080156)) (node (node (lf 4228243499) (lf 1130514568150859812) (lf 4228243499) (lf 4228243499)) (lf 14966989007) (lf 1693419988264484952) (lf 136353669906516))) (node (node (node (lf 647215) (lf 109964048269376) (lf 647215) (lf 647215)) (node (lf 9224227824150620029098) (lf 1130514569895690302) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 12765696388194831515674) (lf 3309863)) (node (node (lf 14832345229) (lf 1130507969201946632) (lf 14832345229) (lf 14832345229)) (node (lf 5167947843) (lf 972852292208869384) (lf 5167947843) (lf 5167947843)) (lf 195720049623076) (lf 3293535)) (node (node (lf 1400875) (lf 118755510910996) (lf 1400875) (lf 1400875)) (node (lf 12175328513094859710530) (lf 1044936280431722544) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 131407076245678) (lf 116558702215196)) (node (node (lf 4362477613) (lf 1130511269750145062) (lf 4362477613) (lf 4362477613)) (lf 123709085556937) (lf 2056379) (lf 8633895976193365557292)))) (node (node (node (node (lf 1597587) (lf 9150593961442522431532) (lf 1597587) (lf 1597587)) (node (lf 169328146415636) (lf 1130517867088445482) (lf 169328146415636) (lf 169328146415636)) (lf 48933972254741) (lf 141303889002688)) (node (node (lf 14161240211) (lf 9150639012831959007304) (lf 14161240211) (lf 14161240211)) (node (lf 106115691405487) (lf 138002668585030) (lf 106115691405487) (lf 106115691405487)) (lf 14832738461) (lf 3359031)) (node (node (lf 15101075615) (lf 1103472078054785036) (lf 15101075615) (lf 15101075615)) (node (lf 12027736546106405347394) (lf 8560027917512914272268) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 860263) (lf 3441009)) (node (node (lf 26941055131685) (lf 1130534358420930582) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104516) (lf 972885277557702724) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2023669) (lf 123157516910646))) (node (node (node (lf 11074117765) (lf 9150539923744552026166) (lf 11074117765) (lf 11074117765)) (node (lf 105015642742935) (lf 1103496269726875696) (lf 105015642742935) (lf 105015642742935)) (lf 135254427451542) (lf 3195149)) (node (node (lf 153937533632520) (lf 8634112174264247173210) (lf 153937533632520) (lf 153937533632520)) (node (lf 106115691421881) (lf 972891876976427088) (lf 106115691421881) (lf 106115691421881)) (lf 193520556818512) (lf 3211591)) (node (node (lf 12013854883) (lf 1130517865075179532) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 972891874627551252) (lf 57729796874309) (lf 57729796874309)) (lf 61030076801067) (lf 3416479)) (node (node (lf 6936768500368374268044) (lf 1103475378200330276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1695823) (lf 2040053) (lf 136352864600136))) (node (node (node (lf 9887797121271134814221) (lf 8634031091878768312378) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1531963) (lf 138002669437008) (lf 1531963) (lf 1531963)) (lf 16711885013) (lf 3195163)) (node (node (lf 981871590655615122) (lf 1130488177992351752) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9445602264933595545776) (lf 7674593206973476683784) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7181492323) (lf 3375445)) (node (node (lf 1324114369164140578) (lf 16845832212) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 128107668906121) (lf 882806693175001126) (lf 128107668906121) (lf 128107668906121)) (lf 15906480301) (lf 6862963500321660567580)) (node (node (lf 7449600047) (lf 1130525563267301412) (lf 7449600047) (lf 7449600047)) (lf 16040845519) (lf 136905775456473) (lf 128657491050586))) (node (node (node (lf 1695919) (lf 8634058116775067467840) (lf 1695919) (lf 1695919)) (node (lf 9224227823600260169882) (lf 1130525565012131902) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 122610245066907) (lf 3244331)) (node (node (lf 6375596059) (lf 1103492968507588616) (lf 6375596059) (lf 6375596059)) (node (lf 5704884293) (lf 675616911396077580) (lf 5704884293) (lf 5704884293)) (lf 57731273252903) (lf 3440993)) (node (node (lf 10994736881380318609451) (lf 138004279394324) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 129206375243971) (lf 107764488126532) (lf 129206375243971) (lf 129206375243971)) (lf 7449747505) (lf 126454307012636)) (node (node (lf 11879694508) (lf 1130514568285077542) (lf 11879694508) (lf 11879694508)) (lf 123159329751240) (lf 2056413) (lf 8633913990591875072044)))) (node (node (node (node (lf 872488965) (lf 128654404042796) (lf 872488965) (lf 872488965)) (node (lf 34638307581975) (lf 1103509463463952426) (lf 34638307581975) (lf 34638307581975)) (lf 1531272257522401300) (lf 3219847)) (node (node (lf 5704491029) (lf 116561923440716) (lf 5704491029) (lf 5704491029)) (node (lf 105015911309471) (lf 134705744511046) (lf 105015911309471) (lf 105015911309471)) (lf 1576312652513787934) (lf 3211583)) (node (node (lf 15033958558) (lf 1130496974353940492) (lf 15033958558) (lf 15033958558)) (node (lf 1646665) (lf 8560226075896518934540) (lf 1646665) (lf 1646665)) (lf 991337) (lf 3506547)) (node (node (lf 1351106279510458404) (lf 1130500273828397082) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082829) (lf 972891874627551302) (lf 114912724082829) (lf 114912724082829)) (lf 2007219) (lf 116560715481146))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 1130525564072607792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332287332425) (lf 3211535)) (node (node (lf 50029859659795) (lf 136354072559706) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953575609) (lf 1103512764549021776) (lf 12953575609) (lf 12953575609)) (lf 15101321425) (lf 3342663)) (node (node (lf 8338730055520019054755) (lf 1103509461450686476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 828753601236353050) (lf 48933703852041) (lf 48933703852041)) (lf 13355992207350703931434) (lf 3539325)) (node (node (lf 8707709974640019669132) (lf 1130500274499485732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7449747535) (lf 7986798647) (lf 123158993305676))) (node (node (node (lf 112711552966797) (lf 119859250413626) (lf 112711552966797) (lf 112711552966797)) (node (lf 11585104751532957909034) (lf 138003608961118) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 123709622493385) (lf 3326235)) (node (node (lf 1286173) (lf 1130494775062216712) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 936849886690279432) (lf 5033746499) (lf 5033746499)) (lf 15772442819) (lf 3490133)) (node (node (lf 127005338427555) (lf 138001863180308) (lf 127005338427555) (lf 127005338427555)) (node (lf 1044953874296242312) (lf 972878685722574886) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7449960527) (lf 100066027552796)) (node (node (lf 16040468655) (lf 1103475378334548006) (lf 16040468655) (lf 16040468655)) (lf 5436448841) (lf 9445854497302812229816) (lf 136354475212896))) (node (node (node (lf 5435957261) (lf 128655746220096) (lf 5435957261) (lf 5435957261)) (node (lf 12953559213) (lf 1103496271069052996) (lf 12953559213) (lf 12953559213)) (lf 9224371956933029609626) (lf 3457325)) (node (node (lf 1302683) (lf 1103500665089097736) (lf 1302683) (lf 1302683)) (node (lf 117111747289283) (lf 765688905285664780) (lf 117111747289283) (lf 117111747289283)) (lf 65428391780391) (lf 3424613)) (node (node (lf 102815948431523) (lf 1130494776001740822) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314768067) (lf 1044942878038360132) (lf 129207314768067) (lf 129207314768067)) (lf 202317119488048) (lf 102266124582956)) (node (node (lf 450611) (lf 1130522264866586662) (lf 450611) (lf 450611)) (lf 6107586627) (lf 2105565) (lf 7822320301741961707564))))) (node (node (node (node (node (lf 548883) (lf 112161729380396) (lf 548883) (lf 548883)) (node (lf 12282388643) (lf 1130500274902138922) (lf 12282388643) (lf 12282388643)) (lf 14295916691) (lf 1941725)) (node (node (lf 1543675923) (lf 116561655005256) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244511) (lf 1130525565414785092) (lf 35738356244511) (lf 35738356244511)) (lf 14832853197) (lf 3309873)) (node (node (lf 12819095707) (lf 1130531058946473992) (lf 12819095707) (lf 12819095707)) (node (lf 954875284611965122) (lf 76970511728652) (lf 954875284611965122) (lf 954875284611965122)) (lf 135805726941351) (lf 3391851)) (node (node (lf 129205167022243) (lf 1130507970141470742) (lf 129205167022243) (lf 129205167022243)) (node (lf 1053962173263995074) (lf 972891881070067792) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1007715) (lf 128654404042796))) (node (node (node (lf 2483134469) (lf 8633913996089433210934) (lf 2483134469) (lf 2483134469)) (node (lf 105015777091751) (lf 1130507971886301232) (lf 105015777091751) (lf 105015777091751)) (lf 1098999269653364932) (lf 3482023)) (node (node (lf 10671546515) (lf 136353133035596) (lf 10671546515) (lf 10671546515)) (node (lf 864796144030826654) (lf 1103500669518282826) (lf 864796144030826654) (lf 864796144030826654)) (lf 15101321375) (lf 3408193)) (node (node (lf 2886000675) (lf 1130507969470382092) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 972867685371379732) (lf 48933703852103) (lf 48933703852103)) (lf 16644907238) (lf 3449251)) (node (node (lf 130304007577771) (lf 1130514567479771162) (lf 130304007577771) (lf 130304007577771)) (lf 130306155323533) (lf 2056419) (lf 119859653066816))) (node (node (node (lf 13422895236) (lf 8486403096093294919738) (lf 13422895236) (lf 13422895236)) (node (lf 136902151184567) (lf 134703329247300) (lf 136902151184567) (lf 136902151184567)) (lf 8120901717) (lf 3211543)) (node (node (lf 10404369013426501148690) (lf 16443179131) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115557171377) (lf 1103509466953613406) (lf 106115557171377) (lf 106115557171377)) (lf 17248821465) (lf 3342667)) (node (node (lf 11544076450) (lf 134701314785300) (lf 11544076450) (lf 11544076450)) (node (lf 114912455598217) (lf 8560081973902582349860) (lf 114912455598217) (lf 114912455598217)) (lf 9224444023324234498250) (lf 112160655638556)) (node (node (lf 4228259887) (lf 134701180829732) (lf 4228259887) (lf 4228259887)) (lf 7449731143) (lf 16577781943) (lf 123159530176596))) (node (node (node (lf 253969) (lf 128655343566906) (lf 253969) (lf 253969)) (node (lf 105015911276699) (lf 1130511271360757822) (lf 105015911276699) (lf 105015911276699)) (lf 52232909905947) (lf 3211559)) (node (node (lf 12684861595) (lf 101164197568520) (lf 12684861595) (lf 12684861595)) (node (lf 15235375299) (lf 7969876220142187741192) (lf 15235375299) (lf 15235375299)) (lf 195720049868836) (lf 3473755)) (node (node (lf 126456052375714) (lf 114357464334356) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979639883) (lf 8560081977201117233194) (lf 58829979639883) (lf 58829979639883)) (lf 131407344877742) (lf 109961632350236)) (node (node (lf 16040452263) (lf 138001058676774) (lf 16040452263) (lf 16040452263)) (lf 114912858317001) (lf 1007675) (lf 1917034)))) (node (node (node (node (lf 1335429) (lf 8634058105779951190060) (lf 1335429) (lf 1335429)) (node (lf 837769598262853778) (lf 134701583482922) (lf 837769598262853778) (lf 837769598262853778)) (lf 14698569923) (lf 17249018081)) (node (node (lf 12013723795) (lf 9150593976835685220424) (lf 12013723795) (lf 12013723795)) (node (lf 11732417495893667069982) (lf 134703730999366) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15101304989) (lf 3473717)) (node (node (lf 14966841503) (lf 137998104690700) (lf 14966841503) (lf 14966841503)) (node (lf 954875284611965060) (lf 999876089398591500) (lf 954875284611965060) (lf 954875284611965060)) (lf 1108016365787996326) (lf 3539307)) (node (node (lf 1053944578930204834) (lf 1130517865746268182) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535388921869) (lf 1071975470918910040) (lf 44535388921869) (lf 44535388921869)) (lf 811059) (lf 112162400469046))) (node (node (node (lf 9463472261) (lf 112162400469046) (lf 9463472261) (lf 9463472261)) (node (lf 105015642841255) (lf 138000521019440) (lf 105015642841255) (lf 105015642841255)) (lf 135254830153938) (lf 3293449)) (node (node (lf 1543675913) (lf 128657088397396) (lf 1543675913) (lf 1543675913)) (node (lf 21475369022) (lf 1103512764146368586) (lf 21475369022) (lf 21475369022)) (lf 1843297) (lf 3178821)) (node (node (lf 12013838499) (lf 1103492968776024076) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 118759604551700) (lf 48933166964745) (lf 48933166964745)) (lf 16644907208) (lf 3219847)) (node (node (lf 130304007577741) (lf 1130534358689366042) (lf 130304007577741) (lf 130304007577741)) (lf 8707854109071898132620) (lf 1859763) (lf 116561655005256))) (node (node (node (lf 9887652997286160605188) (lf 9150503897146556252218) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16644513974) (lf 138002266783818) (lf 16644513974) (lf 16644513974)) (lf 8120901705) (lf 3326231)) (node (node (lf 120409073885339) (lf 134699301371912) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197695665) (lf 630578715964833800) (lf 141300197695665) (lf 141300197695665)) (lf 843875) (lf 3211601)) (node (node (lf 56628540137507) (lf 134701985955860) (lf 56628540137507) (lf 56628540137507)) (node (lf 128107668971721) (lf 828755801064947750) (lf 128107668971721) (lf 128107668971721)) (lf 9224444022773874507946) (lf 126454307012636)) (node (node (lf 7449468971) (lf 1103496268921569316) (lf 7449468971) (lf 7449468971)) (lf 16040730831) (lf 206716307161192) (lf 1736788))) (node (node (node (lf 1216014783430770704) (lf 9150503900445091135552) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 9224227824150620029082) (lf 1103496270666399806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 122610379350171) (lf 3326247)) (node (node (lf 990895282651873420) (lf 1103489669972656136) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 46734412161093) (lf 1044909887320539144) (lf 46734412161093) (lf 46734412161093)) (lf 1892455) (lf 3318163)) (node (node (lf 58827831877675) (lf 138003608223764) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328519692063694914) (lf 8560226095687728234544) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1076488969238724782) (lf 9150566931048665137180)) (node (node (lf 11215908654132681342992) (lf 134701315047462) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1008921229322191048) (lf 3113082) (lf 100067101294636)))) (node (node (node (node (lf 1597603) (lf 123156845821996) (lf 1597603) (lf 1597603)) (node (lf 20669825044) (lf 1103500667370799146) (lf 20669825044) (lf 20669825044)) (lf 1531272257522516036) (lf 3162371)) (node (node (lf 945853788618670227) (lf 128656283091016) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 106115691405471) (lf 134704670638150) (lf 106115691405471) (lf 106115691405471)) (lf 1826911) (lf 3359035)) (node (node (lf 15101075613) (lf 1130493675819008012) (lf 15101075613) (lf 15101075613)) (node (lf 1468229558448218178) (lf 828753600296828940) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 8121032807) (lf 3457393)) (node (node (lf 26941055131661) (lf 1130493676758532122) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495237412451287052) (lf 1044942872669372484) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2056437) (lf 126456051843126))) (node (node (node (lf 13221601413) (lf 116560447045686) (lf 13221601413) (lf 13221601413)) (node (lf 135802505322647) (lf 1130517867491098672) (lf 135802505322647) (lf 135802505322647)) (lf 135254830153878) (lf 3244301)) (node (node (lf 1269787) (lf 126458467762266) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 1130525566220091472) (lf 106115691421873) (lf 106115691421873)) (lf 193520556769360) (lf 3227975)) (node (node (lf 15235080355) (lf 1103500665357533196) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 1044949469739221012) (lf 44535120437257) (lf 44535120437257)) (lf 61030076604459) (lf 3441021)) (node (node (lf 8707709976289488486564) (lf 1130496975964553252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436465227) (lf 2007253) (lf 1638472))) (node (node (node (lf 95118293049477) (lf 116560715481146) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638576115739) (lf 134704671424600) (lf 34638576115739) (lf 34638576115739)) (lf 15101272265) (lf 3244315)) (node (node (lf 981886983952629915) (lf 1103472077786349576) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1597507) (lf 855785093397463048) (lf 1597507) (lf 1597507)) (lf 15772475619) (lf 3391829)) (node (node (lf 1324114369164197927) (lf 138001460477972) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1044953874766045380) (lf 101166210400294) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 130307833036972) (lf 7527046286976412385308)) (node (node (lf 11879702699) (lf 1103509463061299236) (lf 11879702699) (lf 11879702699)) (lf 1071978771065200842) (lf 136904835801273) (lf 136354072559706))) (node (node (node (lf 13825851550) (lf 9150566950839874437184) (lf 13825851550) (lf 13825851550)) (node (lf 12953559227) (lf 1103509464806129726) (lf 12953559227) (lf 12953559227)) (lf 122610245001371) (lf 3260715)) (node (node (lf 4228112407) (lf 1130514566271811592) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 693631310173995020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 61029808365639) (lf 3490145)) (node (node (lf 10994736881380318601250) (lf 138004682096660) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 129207314784459) (lf 909834889216999492) (lf 129207314784459) (lf 129207314784459)) (lf 7047094321) (lf 128653330300956)) (node (node (lf 12886352046) (lf 1103496269055787046) (lf 12886352046) (lf 12886352046)) (lf 123159329734856) (lf 2056381) (lf 9150422824656682041388)))) (node (node (node (node (lf 1409359877) (lf 136350985551916) (lf 1409359877) (lf 1409359877)) (node (lf 65425170161703) (lf 1130534359763107882) (lf 65425170161703) (lf 65425170161703)) (lf 121510599237829) (lf 3227907)) (node (node (lf 696341) (lf 9150593979034708475980) (lf 696341) (lf 696341)) (node (lf 7084410014100092207262) (lf 134706147213382) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1576312102422429726) (lf 3244351)) (node (node (lf 15033958556) (lf 1103478675124649996) (lf 15033958556) (lf 15033958556)) (node (lf 44535120453701) (lf 738672804676943892) (lf 44535120453701) (lf 44535120453701)) (lf 860233) (lf 3252619)) (node (node (lf 1351104630041640972) (lf 138001058578458) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 1044949469739221062) (lf 112713566560397) (lf 112713566560397)) (lf 2056439) (lf 119859250413626))) (node (node (node (lf 1188989885118226436) (lf 126456051843126) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 9076653869361651925142) (lf 1103509463866605616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66526963769429) (lf 3244303)) (node (node (lf 50031738740763) (lf 128657893703776) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197744825) (lf 1130534362313244752) (lf 141300197744825) (lf 141300197744825)) (lf 17248821471) (lf 3408201)) (node (node (lf 1351717) (lf 1130534357749841932) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 882806692369694746) (lf 57729796874249) (lf 57729796874249)) (lf 130307900137643) (lf 3383707)) (node (node (lf 8707709976289488437388) (lf 134702523777060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5302214727) (lf 16712130791) (lf 126457528238156))) (node (node (node (lf 94568470126724) (lf 123157785346106) (lf 94568470126724) (lf 94568470126724)) (node (lf 11585104751532957909018) (lf 134705745166440) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 136904298930389) (lf 3440925)) (node (node (lf 15944730714125) (lf 1130496974085505032) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 972878683709308936) (lf 13624713411) (lf 13624713411)) (lf 15772442787) (lf 3539285)) (node (node (lf 127005875298467) (lf 16442245140) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044953874766045320) (lf 999900283486847014) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 7449927727) (lf 7822257242551085383708)) (node (node (lf 11745452199) (lf 1130496976098770982) (lf 11745452199) (lf 11745452199)) (lf 6510223437) (lf 9445854496202495295672) (lf 1835104))) (node (node (node (lf 3288473609) (lf 136352327729216) (lf 3288473609) (lf 3288473609)) (node (lf 12953559197) (lf 936856482887630916) (lf 12953559197) (lf 12953559197)) (lf 9224362949183415074970) (lf 3522861)) (node (node (lf 1302679) (lf 1130522262853320712) (lf 1302679) (lf 1302679)) (node (lf 117111747322053) (lf 792710503452540940) (lf 117111747322053) (lf 117111747322053)) (lf 61029808136231) (lf 3457381)) (node (node (lf 129204227498147) (lf 1130496975025029142) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478226456770) (lf 114361557975110) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1007735) (lf 109962706092076)) (node (node (lf 483379) (lf 1130525563401519142) (lf 483379) (lf 483379)) (lf 6107586579) (lf 2105533) (lf 8633977040986658373676))))))
set_option maxRecDepth 524288 in
private def p26787 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da66fc3d50959270650d89c119bb03e40524cdb85ba002a66cc5ed021608a41544cd783d233562f4856a9873042c61c4cd380e615aa65ec00d008119c63968670936f26dc65e891c99a315d45524ccf897210d2634c5e9024e31a463887e6999b07842f685e9031a06440c9812118d133262f585e9070a32fc1c5801d00a1331e0378c831859330638f8668986701fc03d88cc936f066c0cb89b68c5b1c7c31642a198662494663866b0bd625f415080f913fe2f2c2ba89f8854324944be8cc10cd633240e485ed057a0a8410c8c80999714dc4fa4cc9878e27c2663c07f00f6237461e8918998302140458cc0998b020c03746978e7e1a5a661c4c5023933066188998997f17ac2f48385125a0e7454a4cbd832a245a65dc5e9108132e62f685ab0b3e04046228241055132de4fa84ff152132d63978634996727e46208918996308646164caf933213fc4d24bbb8b2617bc5dd871a995b049c64481730cce32ae39786729907320c3344ca980de0144653c63b0e5a18ca652c02f00bd328e2f688629943010c64fc5f70bea327601780ee8c330074311803f02a618a400486190d660c52620c3cb188131d61e183c71521189635e806f0c4a1912311c6650cda186431186290d7631d2310c621193718fc0374c998aea285264bc06f0c7618fc30c86210c521adc63acc75007d325603783150c7e324e38f86b6992319b437786ba991f07242ba89f9152a32241e38c8d8cda188c35d8318991730cc52e4c89824e054a642c4ff18d931062f585e9188131b616e831a944707840c8492598da317461a8c85124a28224e0c085011630c44cd4925944619ac6368c8518ba07942f68101054a0aa410c8235124a26140cb81cf138203c4045807b039e01dc1da8c8093830aac4cf82a3188e003400980dd028a270403d8027009e07bc31a86838e5e1a0a511cc851445321e1e58076990b07946224c838e3e18fa636cc6518d93206037863f0c4219240524c7f8aea23ea343c6230d0d31f62ba898e98f715d44d44c7998ee26b407c897898ef03c407a899098eb000c18a4c6f810601fc47d46598e221962636c5f70be6079463681b718de089c3c58c7318e22822639c5e90fcd31c62f6816f0f4131be0f285ed02020aa2636c5ed0bd204cc0c84c6b8bda0aec11382a0987708641558bfc8cd719ac6258a428cd730ec33585f70be607ac0db81e1188a2992634c1c50bda01bc614863f05561884150866904320542621cc430cc931860f28240987730ec630890b12ee299405782291329319e0728c46987717b461d82a098c3318401a804098cb00d4095814a97fb07bc5fe815098c71cb43324c618cd6312c62e4c5f8e5e195262ec5f70be617b42f481bb037e07840968190979f0e2c2f5839f073a2a845468abf07720b6418f8c5915920f4425684af179d316e39686b298b30ee407a8c5780de18fc62ac62118a71adc1894c518caa313e397863c8c3b031432a861d189b18f40374c4b820217b40ed8c4985820a92335c66b14c9311e2f685eb01ad19ae3358c458bda040415e82a49863041c151466b8bda30c461a8a1f0f16076c521819513b6065c49f8229132a00d4622464b8c961c443354c4592ee0104057890a98871cb43144c358bda17a461a4c41873a0e1261fc6230cd930f601780408e0f1cd43834c3b857a299261cc229015930de336806f0c46190a615c5ed0bd630aa61ac1e1031905365e58ac8828f051c007814c986717b41148c31857a0a82617c069185b049c0a84c2b811a036a614c1ef00de1a04396863a984f020c0f786810c3218ec03783b9154130961e28aa08e2f04ac0b146278c4e1c5a611c033068d1cc639885ee854717b42f580da85430a8c03882a085ff16dc17f84910841305660a8696984316dc22a85dc983f04d409b85b2983b02ec0704c1b8e461a2e39a868a982f07ac15644b58bde12d460b87329833170c2da8611048e177234ac73f0d29305e39a86f2982b1cfc344468d842604c62f781310d19304e32f86d98e4e1b6236ac6d50dc31cfc3704c118cbe303e393868c981b004c00a84e0981704ec0f1818a977f169c2cc8bbe9813077c0c54c0787f60ffc17b800b0d5e1cb430b4c058aa2121c1bb83aa98071c9439386f4980309bc5fd812d17ff07840c548a18a2a147445045df8c1e177a5fec6650e5a1a02139c5ed04f209ca5fdc5ed04e52fe613e860c97ef01cc08d4bf58d722fce388864a97e313b45f7c5ef0dfa04c63938736825f04bc09885b297db0f441c44beb8b8217625f4c35100852f9e07f811897cb0f5403b4be3891a0eba5f0c0ff02352f7e1a5804297bb12341d94bdb86a601125ecc4bd17af0f341fa4bd58bd217b44334bd3869a01125e8c2cd03ed2f3e18983e50d661cb4366443783ba15b2218c4370b4610c2261c4c9098618325e6c8f708d2240a5e4c2df17912f2e08184bd079a12b21a3c34700852f261cd8bc787960e025e2c5ef055a1ccc39a86a6978715542d4859b17831254140860c977f09fc5dec4950c192eee39f8730977304cc0c44bb78b9e139c5dac7230df71cd437d4bb38bde19f438c8738976317941b2846c975f0fac03b4bad812a03525d5c5ad0b46143428481e702c5101e202840700312ea62f38203050a09725d3c13303be05aa5d2c1ed0339227e1ee83e1113d) (q (ReplayFast.packedGroup 6 0x360c2f682a904322adc04085e91a4606444ff8121025a2754010803f0c521cb430b800b017a331a540c00715360cac16e83b7010217a40798a8114360734037863f0e3e1adc6d3c31519b713bc2b34a818bd217b4691819113fe04b40e88da713a9001e2f585e901ea11a40038075038207740f381e903c62a0466d8a0b14d629b4513838507360e2403f82d719ee370a66dca8107b2001c0f181e703ba070403a846901ea03042f585e91b660e14620839b07120b5c6db8dc70bd215942778dc313e2336c5174dc3878a18846e14dc780fe01e44904dc38d6e19a418a8325191227b26dbc0f51b3628445068079003a0f146db4db383c6079c0ee81c100ea284c51989f519b7049c2f4856509de054c334871f0cea1a7c0b881ed05192a0600381e9038201d423485eb0bd22a045358a6d14e20e2416b8c589503001c0f381dd038201d423480f50bd617a466d8db307120b5c16f8cf7150136de1928da59b4a01ba540c0f51b6e28dc54a8a8100fe0f146e0c325192d36de07a8081077631646ba89f09b6717a455289f501020eec0938ceb99ee30da66dc00703c603d466d40078bd215ac00384690b3e16a41e98db7087131166258a32800f17a467580c10bd231140e68dbb000d36ae1dd8d7386560c62003c469154a020407a83bb00de18fc38f86b70c7a1cbc339865515220cac6d581711ae6030c00383129b5704840048127062a356c4fa4d7381ba17d42f981931ae6017c0328037075535ce2fa85f30bda0ebc498804d10a1311623480f5188a36d466dcdab1421311655283bb1b522a42060c0bf018235cc62281e919b629d2622ccdb14ea311452e4d73817602fc6d98dc107b2370c0e081dd03d2078c6bd8a0b1ae6289c03c801d032e329c0274dc5879e33526e0cdb30bea17ac2f985e91b820f4c1c2838905ae0b7c1d9804b1b8607040f48d7b18b229aa6e1c5e91b7637066d9846914da07a46228a4e9b7f336452e4cc7956e0edc6df8a1b0396331a6dfcab7076e33346decc4b1479336e2f485ed04b2286c69181e31b6a06444ff8aab024204b40e889d50042336c6758ab699b702041db806f0c7a1cbc30d8cdb153536ee1e9856a9b6f29b40f48db69b7307a42b54db799b2293a6d9c46904b236cc5088a911b6b17b42f481e30322005c2f583d3071136ce12c8469017602fc6c185eb0bd20f146d583d9079e36c45098d9b070a01e400e8077071601440e08ca69b570f142348d830bd617a46d483d307120b5c6d58c5900ee078c50a4da98bd217b45098aa51a46078c0408da89b630f3c6d7c5e91b5b078c2b54c5981020cac62c4dab838201da6d4c191065627d409681d1139a369e03780211b4b18fc6d1c62d007d368626283f49b3f24ec6208ab69b3b24fc6208abe9af729d4538892708d235ea6cdca1b123a28542348c41142536664c48a1114d6022c12c80c69b2f31ac50446458c8a01ba6cac2590bd217b429b88669b272644234898a9b230e2c1c24d8f80e207d26c6c99112de24ec04580df0185362e6398ce9135d362629b836e9abf07346af4d878c7e1c7c35b82d7002e0c946ad83149b0b31ac52e4369839a09640038009018e0da40bb4d838b3e16a407f8103087136061988c969aff0c4c1928a8c9a2b0b5c16f8d15062531d663a8aa1077e2ac26bec63b00dd35ee6208a6c9af335840e38a0a9aef266c6bac127186d35ce1e28a6a9ae335c40e981d513d135c650181d114f135be2f58a1308d222da6aec4ff1ab914d62f585e10bd217b412c885d0522219c23484670a6a27d410f821b177530de61b81529adb01c42b54d6b8bae09326aac5eb0bda3554142885c9ad317ac43c428984b20a226b3c62d0d093596277856e9ac7167c2d484389ac307340e18a269abf075450f4d5d864a0c526adc4ef02c935661478d57855607da612c3c91849320e64181569aab17ac41c4d538e221a826a8c07103ed353e2f681db19e5353665d8844989f002c0378c4f0c35190e32181710cf31bbc33c4d4b9a9626ba69cc12d1a71352e12c8a1e9a8303cc6a04d498296351e09681ba8d7b1a9435e4d458bd217b40d2818c9a8707742b54d418512030c35186ef0cb5329e653806e9a7f00d40d48d3d825a0512628c25900de31440614d3b940e09645134d398bd217b40d1818e9a6f02bc4aa4d358c5a18da699c25902e134c62f681071a5f076c1524d2d985616ac2cf8c4b1a3a0912695c0fd01b534a62fb85f30bd217b4693c1bf037a34960eb81909a4717a42f68d168d331cd434c4d21859a08fa68fc2cd047934760ec81f69a37312c4ce40478066011a68ccc9f0081345e09981df0321345619289a29a2707640b14d118b9e343e2f787230e6a1cca686c0ff0159342e0ec87169a13300c2594c318202312c6188c670026003462e81449a0f004c006814a85430a844f146e38e6a1b8a392c7270e493416321806e930f26846158986930b2614681cc2b133d1b5e39a86d69a0307fc1094cbb855632ec5ea4cff979631ea67ec2bb133d32ee2f48cbb050a21f267dc1770cea1c7c3348cf9991233de277856499eb07fc1084cf18bd217b46784cf3820e0aa2678c18f031a004c03882a299df03f46334ced8a2e2eda615c105185533ae1e7856a99d3266c29b89a699cf00c40204bcd979a2352672c5e919c70f542b54ce1879e) (ReplayFast.packedGroup 6 0x2f4003849d0eea0a8403f8079010235ec0ed8d588543001c05e8055093a1dd41eb85eb0bd201d41c482df05ae070461280f500de18fc38f86b710c6076c66c8dc309fe0a82431c00707ae29ac4f48d5d14cd1dd62f585e900ea0e2416f82d70382167c2d38511184a03d42f682590eea01bc03c8081197e367443184ff19651dd62cf85a70a2217a42f68d930c7e1c7c35b8c251afe2a8224ec0bd093a1dd403f8079010235ec6258d588eeb0154003849d07ae073c05e8c2501ea360c037863f0e3e19a453c8cd91b0e321c3ba4d87984a03d41eb81cf00de18fc38f86b71b0e13fc6d54d8793d20a8615089e699b329ac4f88c69145d29e60038c2501ea015424e83d7039e01bc31f871f0cd202f46c18c8719b203d40e7806f14f23162526ca6b054a0aec5264cd98eea2a5253cca790c9131666c185ed0c4327a431082a494f318fc38f86b709fe35ca4e0c21905511dd60e78d830bda27e4538812709fe0aa410c81588c93312c535449d80aa030612c85ed0f4101566c1859f0bda16a402a80c11a46282c0f282a9046a10e2060c00700aa0f5c05e8c2501ea17ac2f480c1093a01d40e081e103ae0e2453589e9144e0b7c27f807f1b82299a24ec0c1000e01541eb80bd1b0617b45e7849d1ae207240e982a513c6188615d89e6893b17ac2f485ed0322005c1c3838b07120f2c0c681930b3e169c2888c2501ea01bc31d872d0c66311424e839f0ee90f5e3358a788183015405e8007184a03d450f89df1416074c1eb8bcf0c4203021ebc007143e277c0e98a11017a17ac2f4807507120b5c16f8c591b6d03063248d830bda0aa410c89c112fe33645044055817a001c61280f50bee17ac2f985e9018201d40e0838507120e2c00b801105ae0b7c02a8d2303b228445068a0718b2008c03f8d9b00de012c31d81bb0e5a18cc0298149829226da02ac0bd0bd617a406080750712005c0e085ed07ae075c0c7805500fe02046accdc7188228da02ac193000e167c2f485eb017a169c288838905be00541c28467184a03d46c185a900de18ec320872d0e2218a43508d570eea0f64620805505220864664c0ad08710156037863b0e5a18cc2f485eb070a0e2c2f080bb04ae0154664891909fe04a23bac5f50be617a42f683b300ba36cc2f487749aaf2a845468023064a00fa1ebc0bd0bd617a4060807507120b5c0e080071422287c62c83d700f2366a060c0bd000e309407a85eb0bd22f3c0608d231422357c0378d5917920f2c5068d8707110a366918d5f1aae0a326accd23142a309407a8d5f00de190438886a10c7e1c7c35b8a1f1ae613bc6ac8575140d35660b482191ab12f3e6c1807f00f202046cd8077079628dc6a289348183001c1418d710b3e17a42f580bd0b4e144461280f50bda01bc31d872d0c6603041eb818d0322005c1c4838707962f3c6d9c0bb1b27219c2ad8862988b00740294bcf8716064c037863b0e5a18cc2cf85a70a2217a402a849d00ba1dd63bb855b0ee9127649a8919125a0cac27f8c9687af001c61280f5050635c4037863f0e3e1adc31d872d0c66167c2f485eb017a169c28885ed1422277c27f8863017635cc50a8d9b079600746c880508183360c2f585e90bda287c0c681910326005c096838713b60e2c5e7802100a624fa05ec469000e309407a80bd188a284c1eb8a6d03ca076c0608dbe87af11a46228a13017a07040038c2501ea360c12c83d703b228cc03f806f0c821c4435086eb051a0aac08e84af09390f5e0038469188a284c12c83d6988b02f40e0800708d2309407a8d8303c2348c0eb8a6d13ea28cc03f806f0c7a190439787110caa1a846228291051a086410e82ab1b26046405680dd010a030a622c007184a03d405e81c108d2075c519807f1a4627d455881e114da119c2f08257196e04a6037863f0e3e19a461b81570252087c5dd40c180fe311205ec00708d22ac40608a13039e309407a80bd00de01fc51981f71b4f0b3452740bd800e11a455880c11426073c05e8d830bda18fc38f86691b4e29b41548219185a331c4fa4da78c821c443508ab1039e03d42cf85a904b20a34155811d098a10ba1ebcab10b4e167c2f68db28183001c2348ab1184a03d41eb807f00f228cc6a28930817b001c2348c2501ea2a9404080c1038201bc32087110d42369c50980bd14da07940ed8dbf93ea31a451940bd88d22a9455880bd03b232c205ec469017a2ac26d9c511196e218a6d3caa51562075c65840c19b06030403b4cc798962492658c575146514d665882a887af17a42f68d23032227d409081d3196e30da060c00707ad02f607a81cf0a69001e2f585e90182001c05e83d31b6a0e2454d8a1b05be2a1c0118325198e2adc620893b00f233ec0e081dd03ce28f44ff8197024e05c46c0c03f0c5a19d267dc3d319a9331e04083b919aa07040f48a7501e6369205ec007018217a455580bd079e331c0e081dd03ce07a40f18a3d13fe29d450d807f024e03cc6c0836719f536061e785e919d5331e6e280bc950301fc1df8d80817b001c55585e9156e02041db80bd00ea07040f381e903c627fc53a8a1b024e03cc67549d5876e0b7430bc32b062902f60038aab156e2a6c16e832b150229d405e8a1b0c2e36fc63b46178656001c55582dd076e17a46d38aab076e020435b871f0c7e01bc0e18dbc817b))) (q (ReplayFast.packedGroup 6 0x7d439781930ce605d24e0c00707a203044e08c4b14d927061da80c1000e0f541eb80b9039e02fc48cc06f0c4318fc38f86b70656096e16e831284af030400380b907a201d46c185ed04ae096c53682a50576293a12dc00707aa167c2d3851101820f5c03a8d830bd217b429b886109fe188212bc0c1000e0f541eb80b9039e0f441da80751b0617b405f806f0c7e1c7c35b866918b2049c27f89d502b2270453640b9800e0f5406080b904ae348c4928a0a84af001c1ea83cd017203041eb83d1076a169c2cf851104ae096c05f8775994613fc2ba89e284b70d8c12d8cb086c707240e989e284af326450340b9818202e46918d97141502e6060800707aa0f5c1e883cd0b4e167c28880b904ae0d8c3ba82911896282a3bac0c11896249a1b1c5f50be6012c1c783af0bda214205cc0c1076a01d46c185ed017e02ec3ba836301720a4450582a50576282205cc0c1000e0f541eb83d1076a247405c89188eeb030400383d507ae0f441da8a1313ea02e60e980b886c7007416e838f00a218dc38f86b70ee9030600385eb018202041b1886293fb087429b8826908f0f3454a4363800e030403c8081151a01fc5438a8504b2360c01e85eb0b4e167c2f485ed13fa12b44d9821b06c636742888c41070a27e41cf84bb09fe27b41ac884693fb001c1e889fc951b17ac5e5893486c717ac10d8bcb154a2afc29b8362950f17ac5e58a36950b17ac5e58935052228524fec0c1010201e403f8007079a0a345528a37126a0a446ca8a1486c7169c2cf85e90bda0d8c4fc49ed865e0c9454249c9866e0f924d9c1d900ed13ee2f484fa922f13bc61b412981e604a227ec32f06562aa425c8aa484af32dc65140c18182095a146c3cd07aa2afa12bc0f3000e17ac2f485ed04ae0f441c283890716005c16f828d09fa36d40c8818f03ae064c4d98917154126ce1e383b9151a36746ab80231a6a014a27ec5eb14220ee45e58a14851b17ac1e885e907120b7c16b8017050617b41468d231b6a06446b881d700de18ec31f872d0e3e18a435b8d57122e0c4c18d832509fe27b2146c5eb07a217a41c482d714220a3435b871f0c7e01bc0e08cfb1abd095e00385eb04ae13f41de83c317962a9227ec25703aa03cc003806f0c7e1c7c35b84fd1a46284c5088d2305ba26cc146cd830bd612b4189832f06560a324d9c3cd142a1dd6195831289fb095c0ea80f3000e13f405c8775000e245e51785eb0aea218e5e58a948eeb0754079806f0c7e1c7c33486b704b627d465b81530c93002418d425b80de18fc38f86b71b0617ac16e80bd04b601d42568313065e0cac299c9fd097227e212dc63d0e5e186c2f485ed0322048409689b30042002c0448948817b0b74037863f0e3e1adc12d40b980de17a42f681d71a720a440c681910326048405c8a910c7a1cbc30d863b0e5a18cc4e4892d004202f205cc06f0c7a1cbc30d863b0e5a18cc2998021093a27d448c82dd017114ce31e872f0c3618ec3968633139a245c16e801d017302e402744fd83aa03cc037863f0e3e1adc50989df190a284212bc00704ae17ac55884fd076e2f2c55f44fd943e348c1418d7101e601bc31f871f0d6e2a846c185eb05ba0c4c197832b158a2afc1e684b90959095e2f483d504ae13ee0f3856a84af087c27b825709f313e45488a11076e36c454a44f9877e0ee45098db1154913de0e381d113c5095e1ea80f30bd201bc31f871f0d6e19a412b8a1109ee078c6b244f78bd217b44f88a1103c60644090815284af17ac6c183d5095a17a412b82dd06360c4c277832f065615bc0f1828d942a12e450c4257942636c46d4421f87aa086e2f48d428253022c02ac21d1901001e003805502522a6c10f828d043629d412b8c8b18ed095e5648257039e0f1c093849d89fe30da10dc28d01e6096410d428d80f202046cf421b9592073c2f485eb15360f1c037863b0e5a18cc10d8a3d0aea2adc62083cb093a24ea10dc21b15922a6c1e381cf00de18fc38f86b709ee190438886a103b20a3227bcac915360f1c4ff846b89fe0c6210fc00700aa2b240948a9b078e286c69189ff03a613fc27b821f14ea03cc23544f780aa286c094807f179e075c51e446b8436325c54d421b8bd62a6c192832b150e2f2455b4129800e01545648aab025201fc03c8a3d1276312c53a829104350d8e28882a189fe2182148c1d71a8904a6003805515922aac0948a75043e286c29b8c7284af27fc6c28924843f360c2f485ed1a46078461a89ff03220aa4152819303a6048410c82ab02a21994396868103de36f2094c00700aa2b240948d230437365450d412980aa27fc0038ac9078603cc0ea806f0c821c44350846b0bc204a41488bd5043e086c2998bba825303cc0ea8257025213f427c8bba84b713fc18d40bd988a013c1b180b98172002a02ac00700aa0a8406080bd00f202046638d7a817b015400380bd054203041eb81cf184a03d42f585e900de18ec396863304b62494513857514e2218c6bd449d832e1dd212dc007184a03d402a80bd054203041eb81cf00de18fc38f86b71b060764643825b09ee17a42f688670c92119e2ad8d7284b7360c0ec8c8701ea073c233825b093a13de5388c6b14a91276324849d09f613dc2f08bba94f3312c5384863832e0f2c3bacd9118891276037863f0e3e1adc6d542a180aa) (q (ReplayFast.packedGroup 6 0x284c548cc2b18e614dc63b4a4d97aa35c423380071b0617ac2f485ed149a0e2400b801505ae0a8c4d78999195e0f1c18d86bb0dde19b469280071912266a526c4670bd6360c52684ad17aa35c42cf85a9152230ac54ac4bb08692a4663a8007135e26644d3849d09fe0b7469c831b132e1aec09186ef0cda054a526cbd51ae2119c0038d830bd617a44d68a4d0712005416b82df0546268c4d78caf064a0f1c18a86b70e3e18fc0378079191e31044894a4d8b3e2f5423385a917fa360c310849d800e362a233c467093a01d45ea8d23149a30ac2f585ed1b06036c00985ab0b3e344c11f807517a129360038c731b0626a44d78c8719d112760038467154a01d46398d830bd617a42f6849d149a269406d80130322284429b8a91190e2a52552c075000e31cc6c185eb0bd217b41e6828d07a226a455280db0a6e004c0c88a14893b167c2338075000e360c2d4849d190e326224ec007135a2f546b880751b0617ac2f485ed093a30ac06d80131917064467b449d876a01d40038c730bd217b44d7899919d20a440c88913024201e424e446788ce322a67dc537152133de6398c7719b214dc6a14619800e2692233c07517aa31cc6c185eb0bd217b42338c2b01b6004c0c88d5f0c3205942778cfb07a233dc04083b5179e350e4c580af12c533ee5ea8cc708cd18662f680750bd217ac6c180db002606446158c730b56167c1228cc707a2186467bc0f7132a262c4fcc53712fd18666af8c730c3232fc4fc84ff19b32654665c0af12ed18662cf85a70a2202041da8bcf13ea18644c54cc79856358a65fca1f09fe277a30cc21d107d119e04083b5000e31cc4d781d50c32348c67483d1135a01bc31f871f0d6e119a30cc007135e07541958081076a31cc4cc84ff0c3233a41e88cb28c33001c1488619122532ce00389af133213fc0ea8081076a26b4658c06f0c7e1c7c35b8d7297ab2f540038987930e02bc4ab4bd58bd207742b58c55000e167c2d483d519162f5464ccbfd1351322e0038961934a30ac4c480af12c12f5600383d507a6167c2d48bd5134e2ff6615843897ab2f54691800707aa26b41da8c55191e07746c185eb0bda2ff461580db002605942778bcf039a31da5fecbd51a46001c1ea89ad076a315464781dd133607345fe4bd5800e0f544d683d3076a31546478d830bd617b45ea89f5134e07446454bd5800e0f544d683b503ba360c2f585e90bda2f5406d8013032232640e68ca383a2277a64cc2dd065631546478c5697ab001c1ea89ad076a315464781dd0bd226640e88bd4991f001c6c18079010224d463389a892d302bc4b44c8b9856036c4c5808500a9320e6158c7792fe31ae057894c98b3316c3144c55879e086a4d6c0f701f6264461589ac97fb17a45eaccdb179f18944ea4bbb83d2338245ac9e907ae17ac2d3859f0bd2144453584ff11692b1662f86b49553065c3f94a9b9aaa35a20a6c5eb02992a361da8dae93f3332c501468180de18ec39686810bd217b44fc8c37043204846aa818f032607ba27ec4fd007d2a1e03a85e90bda06440c6812103262ff2542c03f14f318a4359c72d0d660c4a52ac5eb0bda0d8a526caa1079e2a52517c2dd1b11282607980f514e927e6641806e9383072c61648b789fe22da431c6b50eeb1cbc361462183ae01da1b1c25910b905d6037863b0e5a18a401f8001186d03061668118800f001c05cc5eb0fb1001e00380c1017201fc040837f18962a1a05cc0b902ea17ac431800684af335c1eb40b982ea030405c83d704ae312c4e0425782ea030453540b9818202e40ba8cd714d505d600380b9018205d412b836309f624941bf44fd80060c4a1b1c25702ea02e406080070bd618841eb83c709fa0d8c35b871f0c7e01bc05f8bcb0b3e169c28889f909fe328a1bfc5eb06fd188612b80b90182001c2f58cd503d20dfe5e58a7084af05d405c80c106fe13ec12b83d686ff0cac1dc81750bd6001c6c180b9095a12bc0608a0907ae0d8c3ba80bf00de18841bf47758b3e169c288877494130cac1dc8cd5038207a40f18a0b13d2049c4f1831305ae0b744238a6c93c717a435d86ef0cda33dc0a94533846a0aa20bac0b91b0626cc060800702ea17ac5e58a7889fb0f1c2f58d83095a14cc16b82dd108e32dc27e8318908f17ac2f483888a670f1c2f58d83095a0c4c18d832f09fe14ca0bac0c10172086c1eb817509fe312c4f441758172001c2f58d83095a12bc060821b07ae0cac423837f078e167c2d3851102ea328a1bfc3c70bd617a431d863f0e5a1c7c36686b707ca0c4c18c838b05ae0dfc65b48478656030405c821b07ae0f1c2f580071b0612b425782dd06261acc35b872d0e3e1b3431f83e506ca2f540bac0bf00de07040e98c588173030400383d507ae02e44238175138315d451741759b0601d42f680c1149a02e6060800707aa0f5c1e685a70b3e02e45388175124a27e428884ff0fc505d66c180750bda030400383cd017229c415282bb14a902e6060800707aa0f5c0ba80b904af24942ba8a268173001c1ea83cd02ea03041eb80b9039e0cac1e883b50bd217b412b85370c4201bc05f886684af28cc65b8c8e82eb030400383d104ae05d45368c6b149d05d64e082570182001c1ea83d70172073c19583b500ea0b7429b817502ca04840bb8c550ce905d627789d50d6a) (ReplayFast.packedGroup 6 0x2f821f1c469076a315400388fb11e60b741f1849888cf11a41da8c550d860d8c2338a7114d60b741b5838f187a249a233c46914a90d8e23480070bd617b41b188ec87c70f8c18942578292001c2f588df1426095c50f83c3093a01bc233899b09f713ec50d449d9426287c1e1863f0e3e1adc24e44679796119c50a44fb8b4e167c5088511197e35ba24eca1105ba32fc18d42578436284c62a8a15076e001c46f814907aa095c037846780fa30f448e42579426284416e899b143611a41db800711be18f439786c306d60e34506814d806601020a4c149039a072c4f441499946282a05eca4f08d22972035c1dd03ed001e05e8c4b00d6001c29a80bc80d702f40038d831a4601ac30c8c6718ba05243c58c31136d052600380bd0c3224946c181e50bda0aa403b83d5046a05344c180f9147901ae05e80071b0617b40f282a9046a348c0a68c7902ea1272003c0bd1b0617ac2f485ed0292001c61580db002a0e2403a8cb8800f0524233814d00ce01a405e80071b0617ac2f485ed13322674035899b03c20a9415481910556086400b8a87071101ae2338007133205244d2814d00d6019c03480bd18e6169c2cf82570cd614446578c710f0a322462e862318820cac4d44257817a17a40f48dba829302f46c185eb0bd217b412b80db0026288c2f585ed04ae360c06d800d0026119c05e8c7309f624646338c5d02921e2a27dc0bd185607a465c425788ce05340338069017a001c6c185e90bda26644ce8257186a07840c88193054a0aa40908c3a84af001c4d3814d017a360c2f485ed093a266c0f482a9043230bc336856b0ace1bbc1e784ef0d7626a44ea89a4829b02f412b84fb029a186429ac917124913ee29a80bc829b095c6c185eb0bd217b40a680db002a0e2403a84fa829b095c23380bd000e26644d2899d038a053433583c709fe33346bb45358a6a312c4be425784ae02f46c185ed03ca0aa41138d37017a360c2f681e50552089c00389848c33312c05e4257817a16ac2cf82570a6a30ac4be8d311a9e0aec120453580fe02f40038d1a84af02f412b81c10a6a30ac65c45358bda02f46c181c1054a001c4cc81c519fa267212bc257017a31cc29a855d0cd514d612b83b519ae02f212bcc7308ce02f412b84fb03c207a448c866b190614dc63489f489f730ac65c80bc84af119c05e8283000e26744d3899909f60ed41e1825689f7001c05e8d830bda01bc666863f093a266c38f81e90cd214d2233c0bd000e360c2d5859f0bda076c15282a90576340c12040bd800e02f44c3417587aa13ea05ec467000e360c2f580bd02ea348c4c789170c3226b41e884ad17aa30ac4ce89af097a31ea30cc5e90bd6001c6c1859f0bda16a430c8665134918662f485eb1b06167c2f685a912c21864003894892c3001c6158949933a26bc03f83c700de18fc38f86b7129234544234949800e26bc4ce83cb18f5245e1e984fa82eb02f4003817500ce01ac4d683d1108e2f5416b82df185610b44d189a513da24460118a8482eb001c4b08467017a17a42f58d830b3e17b42d481750ccb30ac30cc0db002a0e241e8843882eb13dc0a68007135e26744cc8caf078e01fc30c884705be268c19281748c33001c1e583d1196626a20a6c5e9000e360c1e98db5108e005416f82a3134626744d289991336008c192807f007e18a4396866519f102f648b80bd1a4612746158d43122e02f4691849d185631cc6918968817b02f448b8467000e17ac30c8c2b029a03dc4d68983132a2f2c63e414d817a18646158d43122e35c423380bd0c3230ac2d5859f048a25bc48883c107860edc0a68abe922333c44be8c2b19b226444a4806f0c7e1c7c334863b0e5a18cc0c98c731852156c6aa8c3702ae0d940008123043a014c4bd81a9122126464c180af12a125be5488aa0817b245c05e8d23093a30ac67b4969928631ac29b8cca928727e44ca49199466281c29b8a42817b119c48b8d71017a17ac2f68d8301b6004c2cf8c2b0b52246454a891708ce35c466380bc923317a42f68075191502f663a80070bd626bc4ce89a7133202f467f89ac817b001c4ce807f0179245e48c84fb1286246430c8c2b17aa250c30c8c2b129224642f48565123217ac6c1896f08ce250c30c8c2b12fa17b406d8cd503c6021427b84ef18ee3224093866d122e1bbc32689691316087405249698bd60edc5e5896892df250c4f884671232250c30c8c2b12fa33540f184f718ee26444b78d42932317a42b2496f824e245c1e08991015e25ba4a1c91909f624644d58c2b17aa119c4be8cd503c6250c6a14bd5800e360c2f5859f0b5226b454aca95095925f66c18c671b8d250e16e83bf09ee30ac037863d0c7e1cbc38f861b0cd2320c4a1894992fa02bc4a449438bd617b46c180db010a30ac093800b003e250c552c21d185926ae48c8007134e13ec16e83bf08ce001c4ce81c71b0617ac4cc8cd503c6266c0938aa5095a2f5425d89aa97ab0cbc4f1c9e306252a96003899919aa078c4cd8127077e071c03f85e9135a33aa4c7cd611af2281a4b4c969131d246623383d5198e001c1ea89ad079e323c1da899d134e26a44d281c71231293616e8c5688cf001c4c38d8308ce26cc23380071b0617ac2f485ed149a2a941c489a5002a036a552ca4d17aa119c6398d830c3201dc0eb8aa119f6)))) (q (q (ReplayFast.packedGroup 6 0x30e27b80f31486280c55f83b7010601bc31e872f0caa19cc06180070542242a061c007121603cc50f8d4b024e05c40c98197127e329406e80c312ed086e2f58bcb09ee03cc10d8367031f0d1c1468c3d19ce17dc2f985e90bda063a1b3c0f309ee086c34085eb17960a3467383c3055603cc61e8575126a0d9c4e8428d800e31fa10dc2ab0bd62f2c08180071216290c55f8ce7076e020c4ed849d185224fc0c98195194a287c08b828d095902e605f8007017223dc15080070c8502e605c8291017e001c24c821b0936240c150c5e90bda339c150804089370f0c07985ab0b3e11a454d824501fe18640038119023a037425788d10936022437880c50d4a197227cc00711be2f3452a449989ee03cc00385ab0b3e242c5018ac9184a11a454d8ce7043209144ed80ff024604740a884af0cda1bbc376849881730a4405f84f701e6001c15580b911ee28cc5558ce7184a27341b38c3d126102e605f8291043613e427d8c3d000e2f3405c44fb87860d1c27b80f30bee17cc2f485ed09f6339c0c7c1bf07c6063a27dc007179a240c619806f0c821c44375849e89f30d1c15584f701e6001c4858ac919ce309424e8c3d127d12764ed836780f6066c6144347800e17a42f688e319ce19a4150c00f005e34a40c7421b817e0a441a386e907860a8414880bf09f6086c1b384f8854302fc1a3829109ee03cc150891d00f6127403746e9800e17dc2f585f30bda242c50f8d4b1592339c23481b713b606543f94347800e238c503834709f10a362f485ed00ea0a340c68193184d1b0e12c86731b2a05c40cb893e8d0317a42f689191a76219a148c6810bd20a440f18cd28d0302fc2f4829103c617b40c8800f09ee03cc5468077079e0f54334804103c617a400388dd179a31bc66d86808cd3001c02088e2852317a4148866580e635b2148c0bf000e0a44321c8f71426096461e8363942628cc2fb85f30bda06ec49881970ff10a4605f85eb05222f2c3328347054230f41b14367805e2fa42f58bcb0b3e16a421743638bd62f2c003836312050a8612c80bf09ee03cc2fb85eb0be617a42f681bb0cd20a840cb807b0fe61fd4234836713fe01bc09386428cd3001c2f585ed179a2aa4466434784b217ac5e580070bee17cc2f685a911c628f42348ce7036e26f43f98199124200bc0318043068e2fa417f8951145628ec20a88528ccb17ac5e584f701e6001c46f8a0714360f042348c3d000e237c2f58bcb1436247403d806f0c821c443758d19023612bc24c463b8c8201ba148c0bf052213e461e863a8c7f0edc662463b87aa17ac25684bb095e13dc2fb85f50be617a42f681bb075e19a412c863b146e24d40cb87f50fe60d943f8463b81e60edc31d89211272020c037863f0e3e1994496463b876e096407985ed00fa0e3c03787f10c76065c0cc872d137a1b3401883e50cd70c74021466989ee03cc503891d142a286403d83b700de18fc508871f0ccb0b741938c5289f330f427c40c38112030a27cc5f70bea17ac2f985ed03760ebc27c82590542199451b8ab7032e11a43f942a18bee17cc0dd85eb0bda248449d846905421fca332c5eb0bda0e3c3f8884d032e11a451e44f98bee17cc0dd85eb140e247450d8a1508d20e3c40182a199ce26da148c4f701e6001c46e88fb11be238c04183b704b2049c037863d0e5e195433981710326065c0ca88cd11b200d4468805f01120374061421f8a6e353205fc0bf0206358c07f80bf843e001c05f88d4843f087c00388ed017f02fc2f685e903ae0f8c0c8421f81e6087c63a85ed017e17a40eb8191031a064c1488d3909f20a8429ac3cd00ed13e610f85ed017e17a40eb819107c6167c2d38511000e17ac46e890b11e62f3445b421f817e17b42f481d70322001c10f83e311d9087e10f8c550bd202fc0eb85ed031a064c0c882911a7205b427c82a187c6001c15088f687c7003c02042a1800e237447d88d9119a0744013838f00fa05266538052817f169c2cf85e90bda052410f8d8b01e629b44f48a0b07ae14dc2888a6b116a13fc05f8860843f0a844d0821f13590a8610f8a0884af346408c41498a6a095c6c5859f000e169c2f485ed0a2205244768a6d13d229ac1eb84ff0a6e0f8c45a41498b3e095c2d385110a6a362c2d58149048a17b412c82a113ea262c5588cb7043a2092150c53504ae362c12c85ab0b3e05241228d630cca19a41e682a08cd317ac2cf85a9095a10d422b80488543096433285eb0bda0a8433488228543167c2d385110bd217b41508a030a6e32ec4f382cd10890a862f485ed043a26244ca8943054119a62cf85a70a2217d42f985e90bda209c412853706ca280c550882109ea0ebc1d58acd005e2f4a332c0070bd217b446e88d313fa242a29ac2570b56167c0a482451416277c4bf821d0b4e167c5088511197e20fa12bc1490b3e16a410f84388293095c0a48d8b043614d430ccd1917cd14d62d5859f0a690f8e43080bb1a321dca10dc0070b4e167c2f485ed11ba23b447b890b04b214dc28882a111e5052610d80070b56167c2d483d50292235421783e30a6b0b3411e8467997a02b20a4c3d5000e167c2d484670292240c21783e3059a2972233c0070b3e16a447b842f1b4e0f8e08e8be708ae32820a4c3b504ae052423484670e5e18f435a86e900de0f8c24c84af1a32) (q (ReplayFast.packedGroup 6 0x8401f48cd89be126a45bc1dd00ed22d627085b290c3124c306485381fe330a426c6bd062521160e68c50904f0b4c165860c904b0f341a883f482ab32340aa4823821601da163c2c70c19030607f80c0821b043405648218aa21532401c1dd03e91fe60ed82c103ed1fd6248860c8fe7076c0fb47f1852e01da3cfc1db021e14d239dc10f0e751e162b6856b09ae15323b9c45305ff100417f475785b20c4a3aac10b17751cfe37f830a8e7b0f5439642378432055a118c237046216ca39dc1e917c909760ff825c8e730e4c02847378922108a39ac12f029506ce2eb852e836306cc0d8860c857f0afc3064733802e0c2227ec6c10c8a18a435e84fc8e5f054c33786bd062d1cb60f4856c8e4f049c631867102a205dc10c871f84aa0a7a38ec03f1886270238dc2d9062906e615e8248836b06e430481b48e331544306471197de13aa385c55303751c162f786ab055d1bfe17182e10b651bf601a81b30752018a37cc1e9054d1bde35286728487172411e423b8476169412146f182ae1bbe64883148ddb022c05243fd87fa301a375c3bf179d1ba604089c8893f0f2424f412983a204a236ec3c118d91b4e2f68c008c2f0ee430b46cb839632b2364c007179914f62f1853c8a77178c29d45398bc614e2363c3df072909762f3825c88db179423642618bce098212fc5e704bd0da62da83688d871c9c37e466d8e6a19b2005c71f00151b063968d7c8d5b1cb436046ab8d5a1aaa349c6ad0d2519fe356867e8cc71ab433146b78df21bda358c6f90db91a9637c86ca8cc31be433046a38e321c2a350c7190d911a7638c86fe8c3f1cfc30f46838e7e1c12340c6a50da519f638886ea8c371cbc30d46778e5e1ac22f7c73d0bdd19ce39d85ee8cdb1ccc2f746698e7217ba32ac7370bdd164e38e85928c3f1c6c2c9400b8c3e002a30dc61b0015194e2e08c208bbf16d42ef45498bd21522137c5ed04dd17662da85d8884716dc211447b8bd611ea2a6c5e90a9911f62f5847c88ff17ac23f44798bd611e2214c5b7085110962db8424884316dc21044278b6e109a2a5c5e90a95153e2f4854e8a8f17a42a345db8b6a176a2eec5b50bb909d62f6827484e317b4138426d8bda09b2240c5eb0901190e1b082888c8300cc5ef463f800e242a31ec00711fd18d600388fa8c33001c47b456f800e238a27dc00711bd13e600388d089ef001c466449d800e241a0a2c1930289126e26e80188933185430644678e3219f21ebc3a709850dfe2aa81b686d3116c5f5436781fe119a1b1c6830ce50a8608184bb02350a46256840908fd0a362fe860b05a90a26625806e84af1a9436340bd8c661cb432940b980f6066c013804e80df02f405c80070bd617b407e80db001a010447b88ed01fa311c06e8c671856001c2f588e311a630cc46688d1038e03dc0128257009e18d4397863d0c7e01bc47d83c11796240a12bc0070326065c67888de817b02f405c8c2b0bd616ac2cf85ed01fa036c0098d13047e0b34696421f802a0c3205ec0b90bd617b407e80db002602f42f485ed1a4902f62f585ed017203f406d800d185616ac2cf8245000e02f402088ec817b17ac2f680fd01b600346338c73185602f40bac041017f001c47440bd859a010454d80070bea17cc46e88f711a6237c10e83650a6e20bc4858c55075d02e605c80bd134e26941df828d133a26844cf800711aa348c4cd81cd19ce01044cb800d003600bc0198195068e244c4d1897900f60e4407b8148817b02f405c80bf144e001c4768d23141629b42fb85f50be6339c02089c3036e00bc64f8033032a255c493829114cd02fe00388ed1a4617dc2f980be817b0a8405c85ab0b3e05d412b82890c3208fc05e821f14c902f60f385ab0b3e08fc54d8ce501790a262fa85970b3e17c40248041193e047c08c825308c2040c2ec83530995095e0ba82a104b202e4691828d131e03cc2fb85f10be617b415582d519ce012402081b7001e00bc64f825706c60864144869d0e5e0d9c5198963126226dc06f875486cf365452189db024a1b0a1b1c5a70b3e093c0b385230a110d1e07f822b0159095e0ba80b90be20a342fb82d5008200bc0078049063a348c15582a104b2263c07981e702ca058c277821904563394144869f0d461a8438f86ef0e221adc32d86771b1a0d8c0798369078211a418a8d9882eb0a8412c828d0172348c2f585ed04ae1e7c00381751799095e00388e30bd6242c12b84f8854302e4691828d000e237c5098a070bee17d42f98ce7008206dc0178c9f0066253448e89b7141a0a461d880df07221d5a146c0b91a4617dc2f9828d017f339c05f8290843f087c527429183b207d2146c1d9031e07da10dc0ff00ed063e00382cd11d102fe61e81bc817302e405f899d000e23542fb85f319ce0a844cb899b036e06543c540b9817e02e45368a2704360f5c0c7857506fd086e4f48a27000e23b42f5818f02060f541bf84ad097629cc10d8ce71385086e1ea83b7038a048c53582dd064e278a0c7ca7508d2001c4768ce70542289c4e185f70bd617cc50581b7032a1e0a061c1e30add01160188044817302fc2f5829101722f2c0618a3319a22ac2061c0bf052217ac05c8bcb0186063c10d425797960a3210dc0bf052202e410d82570d01087e2f485ed04b2087a12bc5eb1796040c06182570519) (ReplayFast.packedGroup 6 0x15046054bb983be2ee26b7c3850706100c6b6c2df084d35a627f862288db16342364d65819e11f26b1c0cf08f616c45fd4d6187aa357e0f180769abb179c3344d598282067a698c0cf1a61355e102823c9aab07640b44d4f8256059a6a6c5af0a1927e64fc85489a9701fc3114d4585b20c5a6a1c3d303c6150c2b44623990a188a618c127186134ee17a89fe8f6b0cac5cb47b19126156c44b451b8f6a146c3d84d3997f6068c36947ad85ea0bcc3d64d37834634f2698c40308f534b62d986ff1a53136c00c436b85b60e341b54c0982663022692c08d1871348e2a884dd06ea151a68dc1410e81159e2e285088acb159403a85669a3306040db4d158b4216642d385ad183e313e0ec81648cef0ccc1c9802900fa0ee416c8c670d6a324c33b86d105ee11041f2408b811603c46274d0382362fe408c4c5589fe315267fc3fb082d33f636b8cfb8de612da35bc6b7096d33e623b80d499ef166c2ca843899e7124c66c4cf183da0aca5cbcb97066e0cec5cf4b9797260cfc5cb4ceb867629ea674c1270c3533962498978817b00ac05e4cdb89223366200842699af17142864cb7865232da394c5c50871014e0cd8052859f1ca42e942c7859e0b1a66ac12302a1334e2d685a10871334613d80d4999b1a4c10b4ccb93160fd2663c5b10b4a10e260dc5cf1836084a662c32b170d32fe19e8b7e9977050410b8c89953613b24d0c1cb1911190e20089a08c33190c30c4cb98b0a084a65bc32315c932ce2d685a1086932be26784e48a1f1a2c10b450b8a1e16842854cad892225e2651c32516f132861bb8546993f155402e83b299330af408e4c8f8d160842646c14109d9322e5ba8ada990b0024000891696eb0cac19b8b7499072ce463fc0af1651247648e8050979b170c1238bcc98fb17042ed4c7b934a31e654d82108bbb18442ee4c778b822f3263aca5d1a0131c61aa804898df010400781628a8b150c2a285088c47188c0a94c6b8322062c634c205018b09e413740bd80fa03d406f84690e7202f40624c6785b20c841894c5583a6054a629c31500da054a628c3e51b461b42625c02f0085311e039811c8a67079429940c58112037c0624c41983e058a5dec27b177930ee23480c68ddb03c43764c3388160b9c2d94c3183960562617c0f7014930b622b8baf099530ae33486a30a71309e35186e6934f09dc4d34c258bda09dc3064c218802301e2e485b297f3184c5fc430f8b860c3a600c58f04292ff626884e497d7160c2c28a6697cf14745f3869d09ce16042c785cf183608525f3c68f0e5208542c285ce93bf04044ef4be186ee0ec25efc5c9085d264660786c31322084a37bc5fd0bf60dcc1d746c78dee1b1a5eac2810aaa01740dd421f801a087a5e9cb4f16b214dc5b147158d861c525e7c5bf179b18442ed4bbb8caa2b3660782109593116c2ee4abf8d6e12ca55bc4590bb92ac635884168b271ac42c94aab892a0eba554c2130d261cac2e84aa189ce2a6e34e868e952b07f404d8212952307f41094a8d8b8a10d24c5c48b131504c60988cf4950f13442734a858bca17ba53ac3650a7129ce04f821314ba29c62208a6d87f61062535c3650a79299e20c8a658426297634986de94ab19a43138578949f19a4521c69d09c924661df891894571a4c5154a3d83fe1a3251dc40908fd17762e085dc92c7258c32a4a37932e105a519c6fb0cda161c2734a2b8e56173a513c1df0266059250fc1d91429286e01b80628f5f1ee417887ae827304e409d85b2943316cc09d8bfa942b04ac0b24863877e0b7418d886306dd07ce16681f294270f0c6424a11890e255a506c10100ed282e16681f89413040c03b4a078a3a13b4501cbb50b9d27fe26884ea93fb2c340588af493f3153c2a8838093eb183c2e0845913e309242ee49ed87720cac489c913063127a6319804e93c734d402746b78d6e19ca4efc1e100ed276e2a8854893a307940b14087810e022c57b49cd83b60a9a4e4c61b0c55270e01c814a937b00e400c49b789b2171c2d94363838607bc1b18170935f070c092819502e526b61e384f1062926ae083826903c20a7a4d4c1af00c5269e149820504d910de1ea8436934b133c27349a38c2218324d0c48b0841267e0f082a6933b100c210430f8a521762183c30700220c3a4cdc6690c4e15f24ccc1fd0d2608424cbc6b10ce526562428403084526462c784e4931f1b5c37d84e50b1a105a4c5c40108a2108a4c4c403084d261e243805d019e03ba4c2c5c90871260e2e4823e92ff1004212497d8cd21a8c29e497b891625e6200842291bf0ddc46f469b8d36303c6804977830209ca4b7c48706ee11e24b4c489019e11ea4b1c6d9083125860678957881211ea4a8c2790c192536089807692931a8c33449438302152249fc5ef0afe174249dc18104d909860ff8260927304b40c549359a1e1742498c4d10a7924b61fd846c924f07841348cf2924b121c23f4921806e018248eccb50d69246616e8331122f0c54489cc59007d242e0818534920f1b745fa80a49207008c03f833b007d23fe26b854691f700bc03048f7811a3432479c4a9081211e2476c105011a034a474c555076111d623a8bac91c700cc5e948df8812120c250847891bb01f4014839300a5236606980d7012a11e245bc103116d235607f82c10239234e1a8804891a3))) (q (q (ReplayFast.packedGroup 6 0x2b362e68bb5150d297652e841a872f0e5c3ef48798d8635da210c493100d0e860fe8dce872f0e8472183971c16108440e87fb9c622102210c6110842195460786d90ff621e40fe8acd10fb05043c5487994e220da3fdc8111152050473943a1872e18442da827b019e12244b08409184a12a423f87fb074203ba0cfc141033d201e22a897886d3148c1b447fb8706004473444218b82124c22a84210bb20bac2898e1a872f393c74983971c861fec403881d06ca1b1c17582f51c8e20323fdc7e71c8619a434e814113fe0bac3e18d3b1c8e1f3a1cbce931c9e3a6472188710ff621e443e83650d8e0e5c1758e4710e53a7e1ef86b69d3b110404f8db78caa1a3436c8db69c9f1eac7498e431d323a7432a86d91c9e20043b98a7110193a7674987ab1d37390c6784e999c862044678c66d0d4e33c274bc4d10a753a5633f8a869d272584255811c943317b450c8bfe9c37178c70d467f8cfe1c0a748c5e50bc6203a747c1fd1d1b0504745cc79150d393e1f08e4e9d130bcc28f83fb1c393a1e40784ed0d8619ea1f3c3e700ed3a1620d8dc317f93a0e0a08bba9c0f203c0a08e069c1b0d941ca47ff905638c43ff46d586ca0bd467f86d50db602dc3518e0d17f53a061248ac894e707f45394c0b8bda302a73fc11d00e60fca3d2c1ed0f4939f60f687a69cf7102c2d94e7987960e1273bc03701dd267e5fd899f04dd39d604f868c9ce7027c10b4e718bc62312258c4b11b061bca737c3d1070529c604f8a709cdb07f43464675824a002c33a81709cd7178c7204e6980c603ba726c2931c9922ce2f285e31165390e2f18e428b0b24fc34982110b16161449a4e67915611244434e65889a22aa731c3d50a2120fe105826c827b04f40c180768b7316ec2dc883e9cc30f7c2bc4e5f84f60474080826e9cbb082c1374e5b84f6082c00c80cd17fd082e105820d003139660f6881a9caf17942f188b8927f1cac49f4ddd9bba0ec2605c26d181616ca72ac7310dc22ec2729c2df070539463b983f49c9f112c35b4e4d8b92355a725c43b0851392605b8bb09c8f124c210c40108411aa635482b28cf707b413d867b0d522e940b68def04d9391605080e09c87179445d419f8cd2119c0cf804b01dd39062dd89349c7f179470a4e3d8cbe038a71dc19b042d371e2008dc69c7316ec4204d8b9b1615fc2c58aa8991f2edc391858f191d38de0a0851d140e323471ac58518f1197e32f8663181e17bc719c58b0425371e22a8dc6884311542104c01981e3002718c141133138be2e384db0b6538b60a0878897ff2fec5ff826e9c5705043c14d098b5e09b22e8cd090ba138a671384ea9b1724d432a85851b15389e17584269c4b081414d826c9c4712142018e218072109a70fcde5101938765fe8ab195621c0270dcbef17f9386604f8418882f10f41798416977b17b45de4e1780720c2a70ac3fb146d384e17a898e9c23027c6df4de582823792707c5950b321422706c16d12612996532841c9be337c43804e0b840a269c14985c3048e302411e43978bc60e5a704c5c3048e08f2676c4cf0b7233b230fc1fd0b7a187a60bc283182d2a6e54d82169bfb17b413d80cf1bf9381e63c84ea9c0b0504701c1fd0421380620a89fe872f0bd433986551afa1a943618397033234ea6b1c48904f6358a666cccd0bdd37fe0a082169bfb11ec2cd860c933326642f74dfb84ee0814149826e97672ecc0cf4d999b3214426fcc03500c137de54d82149beb07ac0db4df38796132a6dfcbeb1b7d37c6358841c9bdf0a0c1564ded827e08426f5c04b037d37a634886930d6217bc2c4841a9bcf0d5c019835e9bcb178c2688de397de139a615c5e309a230aa6f0c5c50b6525462f6895082eb0b340ba4ddf87960fd26eec38907960eca6b6cd6d0031376e03982a6980712cc60185cc860b124418284269bb309f44d14dd7802600540c88075071137560f081070549374e05b82609ba310fc6da4dcf813e084a6e6c5b50c1e18326e5c5c5085d37262e285109b8f17042174dc58bce28f26e1c6b10e01370611f8105820a023406a4dbf8ba236f63918d838d161b5c6c14db78b221062533c43b14cd36d628e8d7a9b671c8c2e94cb98cda19543918c0f1972173a6d8cc33071136be2678515149d265e4cb841a9b571c1c38985789b53303c10b4da7881a16ca36ac3fb125a1b5420b4da3811a10e26cfc0a91b3b103404b4d9b8022052a6ccc5950c19268e2da89a29b2f01c408e4d959806174a60ac261182a33d26c9c3ed08c2132a6c8c0390765363618083b29b17303c109497d8bc625f26c4c1d703ed361e39185cc9b0b0d3c2854d7d8bc635f26c1c4191aff16441094d7d89a225f26bdcd0f0ba535e61258a5698f7145463d4c5181023142422c0f3108927b604089ec920f03e448346eb81021baa3dac3d90f6934662a98d1880a7009c0294c6f83b231ba65bc331196d30ee07a8c3a97c3121c5f04c218b6e3082235c3c708d51ce603e8738941b076c506498784f6261a699c1cd1a6528be1df8a2e893f03ec24f4d6589123592698c4851a6134de01c8d3686d70edc1b54cf9821233e264fc495193d14ce0ee8bd08217042c2994d778a2a26924b0c48912c1311603c8c449ae317ac2f680d9002a17a406b80730712041c0374d158a02345255bc60f156d11d608484749817) (ReplayFast.packedGroup 6 0x592409c253017d203e081811c9013124c3ffc40708451fc63f884471ccd1ff602e8aaa8fe32264458843d1181083e10786fe8fdb02ac4c242a582020a923d3c49511d11c06244847885d3102c17444618b66023c21a43d78bae2de21b8c2950fe104f62a985e9091e2fe209dc19f022e11841eb878702760f5c09e88af028238dc20a8be6827b067c09d813d06e2390c2e483d7115e33c421d887b0282183c2ec85130caa2fc46078bb487af04ec1eb8abf0dc10f5e3c5813b027a17240cf83d710fe0dc474d43d78876183c2ec85131bc90dc61028370827b11841eb813b027a1b86223880c827b0f5c09d813d088e22ba09ec4470a3a04f228bc447089e1ff21ebc3d7103e39c428b46d599120842354c435021a10ba33dc35f1bce01022c2c0cf08fd11864c5819e8277067c4c5813a861f134429c413b861e04ec7218db4861f0c3c0cf43ad85ea161209dc13b075a067c1878e57040a118445e83fb0ce61ac470c45178bde1a4c70244619cae202c7188834875b067c10285a5061e0eb408b8e4308c2145c45743ad833e081422c830f022e183c2d285d90a2607ec230867b075a0fec4048e1d05e620021d6c3ad102119ee2898e8b0aaf05043c0451791760fec3ff44618c1e11844f843ad8282204c0a085e3133220a209ece8f106d04ee0cf813b027a0c3c1d68e570a2e228c45c82f51c29145e09d813d075a067c187827b0da90eb609d813d11610c3e2508960827b067c247827b0bda155c6e6413b827604f40c1c117033d04f6738819f0fda22c409e887b117219b43988e3f0d4e1b8417582f3112a0fb40c18e590a2d060e24780b7125a0d8407283ac827b1e243f688b11ce2067c09e88b1028219ec04f8da8827b21dc09e83fb08ae0fb46f28a370a260bac1ab413d90ee3a24435413b833e045c3f68e43061e0f5c09e8183033e2adc0a3860f0b8211642ec85130bda09ec24785b50996044c252813b1b6203941d682eb1c2a203a09ec19f156e051c30785c108b2176428985b5027a060e0cf84bd030504f60cf848f04f617b42658113094a36c409d80e5075a0bac5fe87010d861ac467f87a7102239f4354413b84de2ffc5fd8227027604f23ffca3705e61ffa407c80f10e90f5e4fa819e861f1f2c0cf860f0b8211642ec85131c3d060e0cf8113028e1164307827b091e17b46e685b51b26132c187804907d20f5c1d1829b04da060c01d8e011cb5204e17989fe8dab22f436a88a686e3067c13d80cf04de2fec0f0811306e1203e40781411d0d1fee2df860f08c21b4e29185d886e3067c03b8371094635922c2c2f31101145e13d8def04dd0fa61f48076872f124c2114297984e2ec20cfc397117e0a5c2d8819f0926204c63c419f8a2e0e5c14b82050b0a145c0cf83970fd516162f189351c6220c228bcc0b033d0e5e14b85b10ff6124c40982970b0a1fec1cb8517040a07ec49f86930422050474886d28a2f124c2d8827b019e25a423f83d10a2d0e5e3fd84930b0a0a5c2d88397103639c470547fb8b0a067c3fd843f115d1fee14b82050b0a34a440e8e430ff534a614b8585033e16c44b48497040a38e42e84585852e16c42c28d290f1516162c28297040a31e421f880d0bc638c441b4c798b0a302e14b820503f6302c73587ee9817178c74148b381123502409c43b084520262f181fb1d0516160cf82970b620e5c694881e8a2f124c21380ef073e35ba14bc517102e202428b858508020a5c4598c78901316142498517101234ec4598c0b102535f62f18e549a77145c40b8585080234a62f18c798926382a612ce3509cd302e2008e0a959b17142d98a1989b234a22c2c517117e067c28b8584926b178c0a08655181e1b0c61245858bc622ac40b8655181e1b0c2c248098b6e09ec20180cf1432172449a47ed98f224d23f5c44710111f4e17e84268a2f374422685168da739043f645178a2e17946da8dd08a2f1b4c2498d3b0fd60a5c45d86d30b6e1fac20082971ba209ec26887d30526269c2e48e2b1816302416785130a16145a167c2cf09cd1f4e3f582971ba2204441c85bb1599145e28b87d2959b050428e8acc8fd709ec36984010fd617242db8a19019e390c2498e0b102131e613d80cf12c209bc25584a9053601da49ac27b019e35f44b047eb9ba21b4c6e78c791d221fac2dd844d126931e66e784010926382c21385870b16178c1758e0693ff31e44ff4dcf84f6373a6e8c397033e37442f28401092638a2705c1411c161952714c6551c5a382e3618c0f0422163c7144dd1872e374414b87d69ba30e5c72f80cf1179373e69880cf1afb12ac4cf4d3b887625e25d2c45312f11b4e0cf87cf0da6390c5d28e0b11752e963c58abf8a3a3792369c6d3052f09ec14b46d3833e1b4c7218dd10f9d1b4e0cf86d3087e2afc69d881c957f067c369843f04f6033c5fd816d0bc635f41b08d65092e2afa369c27b019e2fec0b68873101a22bc0a08ba4833f0e5c4608397033e207a14bc0cf17f61b4c5ff8c0904f6033c5fd813b04de0a5c4b084a90279067e0cf839703f639c4741419f9b9e0e5c0cf8e71117a382e32a86d914e1067e738827b019e12245fd816d033d381670288429c03102c4db4dcf872e22c22c2c1411bfe38042c24ba58a3a3a545d245678b5e159a69dc1410b090b3e34e82ce984b27fc5dac415042d)) (q (ReplayFast.packedGroup 6 0x87416687f316053c2e02483531e1315d45854eff9dfe2c2c783c35300913bfe58988e301fe2bc457f8c7119ce2c3457c8eff1e0b01d4781c1f71e030b345804eff9366395a77ccef91dfb15dc57f4efb810200fa77ccb010a6615c458943578a260f6421d814d06ae012277bc32b064e0c7c5678b0d0c822c1277ac22b16013bce1e383189de338c4777c22716013bb62b98b109dd713fc1e38c9319820c54774c00918a93b9e04181d3065635a271bc39b1c6d3b961cd8b049dc703ec0798b0f08ee2bda692cd2516013b860dc8b009733324c18c4af18aea2c4a0dcc8f715ee03cc0dc8b028d3713fc16c83c70635097e092819502e21a6c12f4ae795e22b9c1958b9895e30c7c1928af090b3178c42c4ecd939e27141c989149c2b09e476647eb8fd6385276fc8291305032e24480ca90b317942f38858875712541d54edd91de3a6c47a4ed99db2295a74dc0370b6e0b7c74d4d798b6a35e276dc5b504a6254a76cce8f12a53b5e747895e9dab23f474788ce9da7289c50f81bc9da3094c4c14ecf8b6a092c52f4ecd84e6041c1364ecb8126034a764c5e710952ba6195831f15d13b1e007801706153b162008de09d870f7c25b4ec181421a3275fc09b1b152f062aa8bc0972f144c1988b969a9b16946a64ebd95f2138c5824ac584ee09c236ec6dd158a30ea0d2c279034a076c5fd810700ed3aee0c082791d7301840de4eb785ea2ff233fc9051d662ae20d0c1a10cfe13aa759c32b15393abe040807f1469380e2da852f14bd28ae2dd8a2b1c053ab662c83188b1f163c1084eab8b6a149a754c5b50a5d3a3e21d8e8f1d5e111c22680b30c0a18047598c3d19ce01247558ead1d523a5c616811900ea3adc60381be9d6f026c68d4ea9809230f42da81171d52094c52f892306a6294433b8a489d5b16dc3e34eab80923aac7564eb39d5e111c22680b30b6a16dc47282531d66045c4554eb5819e37ea759ceaf088e16dc758c09b0ed93abe2da85b7013e1f32756c04119ce00cc4e24eab987a339c48a89d706a6273c33b89c69d5316d408b825314be291c47188e49d4f316412d44b5892e12d2752c181134d30b630185f9185a01da751c1231d4307140a94e9b873e0c32490c35d06be0e94490491d80fa096c1c7891c9d33133c5274e978b2a166c08180ff086530b62528c2c8ed7027c3b54e958a2a22b2749c0a10e993a3e04f8e8e9d2316d43f04e8f8b6a16dc28e87cc85ef00ac17b4e8b8b8e0912744c55309ae1522156c0fd02350a161428ba9055a05b46fa4c7983d631e2430c5b7050221826c3c14118490f5e1eb8b98931f263c6c34e8782fa09ca399c00f0e653a0e2f28654976b2ed400c48b787aa22da73ec3771ac939ee00b800f04f620fa739c5b70bd612143064847908e0b7c0374cf98aa60604138826d0b5e024c67c854c9b730f546dc44d38cce32d402984d305da293a735c493084d39a60f18ce08de313d40e886f09ad30f1c6b44e6780f200fa72fc1e30321396e17884e49cb3183c22f85d89caf2c1457d8b07078e048c16c83210ddd395619082d9024e0f1c37747e18a3a14543f04e53803a013a727c5e50d19391e09c818891b3041c13488d89c8304cc28181649acf359c0f74e3b85ba0efc18a4e378796394a71ac00d002a0c22107c017002a083a614c1c3032a30a2718c13303be058a6f9c0ff023930de0048c36924b0ddc4924c8f894637cc23c4c25991e16046124c8f991e173a714c4d90a19387e2d6847b08fe0b9c7374e1d87a20e0270cc5b10b4a10ca70ac80b088220523f5c44d0fd5381e2f4855113453816206843498f3134434e86a318f2139a6d5cdab0a712fb65f6842e9c030e741f94d4b838a352a6f7c90b085d379e07e8c869ba3046c08c848d104d373e07e80d2989304046244db1983e059a6d4c3b918cd369e0ef807684b70efc12d4415811a33e215cc2c50572183217bc2d90642105417b4d9380fe00fa6a0c4d7128534ee06785b104dd34a660880e09a3309ec1374c91878e048c3774c8981422a4212fc1ff04bd2aa62268aa893930c945cd45d1887e1742110c9c9007d080e1018285044131e674b813f02da06da49dc279127530d64a181811a11250e2a98942984f078c09c8c6a8f4f01743d3458589121612609c2791a31014e03d805297c315445f044fb890613ea4cec48513391c9e0e58726981713fc5098c9102ad1bbe27f86ef18a91a9e33686550d4e303c71d82b2980f07c403b4bff983a30446804aa981362aa220cc3fb013a10646098c1c97e302a421a4be7815209025dac82910d52da62d889828b47168c2d280968e03122438045078a0e16ca5a4c3fb08351c06380847f11e6042403b4abf8b8e1432555c20901b5210e421887e93eb00640668e5c93e3172473d419d82de067227dc4a112ad13de2b784fb09ed26662f385e310cd21762f285e710b925a62e28da692c3094c11e493f8812301a49ac1d703ba152239cc1d7031113ee61a878b032e13ea014c0290e7124b616f801882e714dc0b94847908e01ba459c1cd116522ee0f2816491670964459484390d20a1442140cb819611ea45cc4ff0fc1228e01089ec912b171c41485b290f72dac5a4819516d121de112843490eb0ca419f8ada90d717246d34829840e20a241ac42b0b6520c61e783ee9053082400c481d83ce) (ReplayFast.packedGroup 6 0x341464d86450cb230fc649825703962c4c1b583cb160e2c2c27f8ee906dd022e04581f686df0ed418a861706dd0dae0468af700160ed40738afb0c761964322825703962c4c64d8c93010a00340098b0906d6064412a8c3b161e0f345838b0b09fe0b744ea831506df19ac567436b96122c4c1da800b0c8a095c64d8c930a620dac2348b0f079a2c1c58584ff05ba0c541ee836c86d70ed41b782dd160d072e1da808500260f541e98b07161e2c242348c3b05ba072a11cc08d15ee023c005808500260a0c079836b093e197432c8239076a0f541e98645160e2c3c584825708d230ec16e82590a0a0dba11cc65d0cb20dac24f808d15ee0a0c0738afb0122023c009890f121a19f42778b070a8208e457e454181e6002c0428015024e09646ba89a1018e0efc3338465161232ac1c4853102ed08e611c85411bc119f62b6836a8cbb0dac0468af701e6002c24f863b0012141e1da8076893f00240948077079e2c2a1b5c08d15ee039c57d800916260dac094807716160f341e58b07161e2c24234849e8a0b14c411c8afc893f284c33e849e86d72c4c0468af701e6039c57d800b1b420aa664d8c93160e13fc131cc37063508e60c880c50315039e77a80e683970dbc12a8f168217243448781cb16260f1c27785c50b66140458883311dc2325a036c01302c9002e005810b026a0824036890f121a07540e68b1315fa1504435410b80160704073c01302c501b600581c10026058c005806d1626075409a406d80160704042801304c60f3c1ea83d316162c1c5878b0900da05ac10c8ef701ce2bd466e8bf504b5039e009800b038201b40b5890f121a02340488239046a2c0c61380e680db098c58383d316120b741ea8b0f079e2c2c005806d010a0054006890f121a13bc2818b1106520c5435a8c5f021609541058c3b0396025457b410b84c613bc1e98b0907aa2c3c583800b03820214009800903222bf40e68b030552042c10c890715e9098e0e0800900ed072e282850680172bec0e88b03038a2bfc5068afb038a2bfc0e88b03038231240e98b1307a62c2458382dd07aa2c3c5e88b0b03962bf40e28aff03a22c0c0368085002a003412a820b04d2098c57b84691876195c32e8c9304ae0dbc1b58531160a34e457c81230016008456788e31b5226aa5e8c1d3162600241e78f10941703e407a80fb15ea2bdc6928b028efb149c3f08b1081cf073457e40c1960603ec5878b0301ee2bd40798af7011a00240dc82cd0182089408e80e704da128406d41a383ae068a378c1dd19c110de2ac8afb09de2c045e88a0b03ae064c7448afd0d96395429b8b051c6e2c221dbc3b701f62c0c04587f2868f0d1c58043b7865604a41e381cf0d8218a41db843709fe2bec50f88d115f110de0e783c7025232c21dbc1290c8a1af41db4173839e05ca196c4ef065a2bec0ec8d5503ee149c1238b00865b13bc27f84371625055661f8c30825302040f9400980122c1a043c023160900260048e5680e70c7c3ab400980122c2c1dc808715f60cb407e8101159e2bdc5818081025100260f98009162201cc6b98e408013021c57d877d01fe2bd40808b03160e087427a83310de200240aa4ebd82720642638c39b07e11df60818b0f078a2c1a299c07f03e7020c567408781fe020c04341359dde2c0a043c087162631c4567408795ea01c409a81630432020c5678b0101fa040c0808af7010e2c3c58181f319b904d6095813315fa04d407e810115ee09d45818b0104b214cc327cafd15f22bfc0da81950ef907ce323864f19561af475e8121025604cc57c8afd1a66064c0ca81f315fd3af60b284ef0a062c1c58883c506620c6272bc0ff15e919f633e86b89c8303fc4fe4c7181fe31c457a4da1878e2c1a638cb01014627f46388b1100e601c45e88aff0aea2c2c6b9c34f1b4131c6038857317a22bfa0d1c1a303e9319e10c816291a702046d2472f8e5e2c0c4698ef115f91cbe0e381d50e5d234e0e181cf0e5f2bfc58983cf13650ede2778d7286af0edc16d836c8107020c58888d3161a0d5c5858c2319ce3af2196c32d1626339c0208af90066234c72b8b0c865b2bec0ac8aff160e020c58888d3161a0d5c5858c23160a0b6419684f5038a339c57c81230e5d234e0418b1111a63be4585415983ba3c0a041cb071dfe2c4c0ac8c71161a020c1e283b9161e2c2c1a98bd88107238c5828f0b15f6390463380830d762bd461f83670432339c66a8af882b32c042998afe800b03dc10e8c9b1902330400281589e3f07040ec81db15f62c0c093821d02b2192c376477f836a06543bf4f1d95ea08d45814c43988600fa78dc0ad15e93c6607c80f515ea23dc57b4f178a62064278ac32b065e2c2c25c8b0c9e27073464d41579886055a788c1c503962bfc3108afc937b1bfc4de4f0f81ee2c041158af49e1b10b45864e418382070c0e281c915fa2bec7208b129b530c7c58280330cd526ae18a84f51621097e2ba8afe81170aec58040839e162bec0e28c7111c62c3458282d91602339c020804915f2006c1a9812316160ee40418da901161ad435d8af7195630fc0a88219043a2c0c12f82bd13562bf2785ceff1626079c28183e302c93bfe2ac8eff15ea3c347858afe9e1b238c58283c718e22c3463386bb187e339c57c8f0d03b23c0a786cafb03a613fc09181591602))))) (q (q (q (ReplayFast.packedGroup 6 0x2e00280c7161e015457f808715ea01b457d80e700162c1c27f808a80ab2c1c0368afb018e2c3c002808312162b3c7738b0a800b01b457d8b07010e2bd40058093012a015458984ff000a2c0c0ed81e115fe2bf42ba89a1161619bc35e8a130d362c245e48b04812b01d40368afb018e2c3c583808715ea021403381290a662c2c57f81cb03ba075c0528b1315fa193427f815480ab01b457d808715ea002c0428054812701b457d808715ea002c0428093012a2c4c02ac1e9160603dc02a40958126024457b80c7161e11dc584846500da2bec583808715ea002c27f800510c62c0c29b81e115f9024e03a80c7161e021c57a808500ce04a42998b0b15fe072c0ee81d7014a2c4c57e86470eea04d2036c083159e042c277808715ea01b40ec8aff0a66002c0f28b0301ee326c649809115ee02540498b07121e243418c85c5066205da09ac09115ee2c1c2328477145e2c22085c06d03b22bfc299808715ea079458180f7028901b60858b07010e2bd4042801301062b3c195806d09de0c6435c8bf302c60864617813482ef16cc2808b108217031c587890b1615039e004812900ee0f3458540c7818e2bec009810b02ee14cc57f81d91ab6039a0bbc085010e2bd408580f902ed042e0638afb0432021c24b809115ee0254009872902cd031e0438af5018e08741148b02818f031c57f8b0703e62c4c27f81b9010e2bd407c800b010a042a114c0c715fe2c1c0f98b1309fe06e4004821905522c020dcc08715ea02140eb81db15fa2c0c10e81b919b9022e002808b160507ce0638aff010e2bd407c809115ee002c042800903ba127c6408219043a2c0c160829f019a0462063c0c703e5054e2a18e5e81e313fc04b40c78a66021c57a80f9160e002c04b84f51622021c57a800b01f22c040428c8113fa086410e8b03057a35aa04bc62504c502460638aff012200242998096818f054c589800903ba127c04bc07702a62c4c0438af501e22c1c00583b507a60f3c3228b0916161af416e8ef70625024629981531626025c57d8087016e168c57a80f1160e002c042800903d2078c5818afd043a09640488311018e0f141dc8465161e2c2c66f840d199d054e04b8afb010e2bd40788b07001613fc1e3815304522bfc299836b043a08e4581422982a62c1c04b8afb09fe021c57a81d71e3e2bf20a9cb07012e2bec27f808715ea02140048153045204a429980e700ee2c2c57f821d079a0f2c5818b01161e2c2415d871f0db908a658383c7012e2bec27f808715ea03c40058d050c8a30fc35e822886d70dac5834153960e0f1c04b8afb09fe021c57a80f10016021410c810b9902039e583808715ea0214004812900ee2c2c1e683cb161e241c58440978026025c0738533189e2bfa073c0b7012e039c009810b0621039e583808700260f1c58981e701ce05aa04bc013012e07947778162812f021c05b85a30026025c2998aff1a2607640fb82091a41025e2778b03012e2c44280850302a62c1c589836b878e0c460438af501e202140bbc00b1901054e5838b13078e021c57a80f10016021400a8013043205dc57f853302c638c4626864500ea2bf462f86bd04b2031c23289f9071231b45844097816e021c0048513012e079c2838087016e144c04b81e7093e2bd4078800b0c762fcc0a986ec812f168c2b385090b5a025a154c2bb054d08e60ed81e115fe2bf42998d748397021c57a80090f3e2c0c4d9821d15f5000601f800102a106e63258c3082ef07640a9c01318cd0516005808500263204085c21902cd039e1048d9c8123195c6608aa4810f2c1c07380911626079c57d81e315fa049c00681dd011a2bdc0f48b0304b2023c13a81cb010a004c3278087018e196c33c8144810f003407380911626079c57d81dd15fe078c57e810b024e002c0a98041159e14cc0e5846502ee18ac62683bf07720c445848b0b1b262f24043417781ce024458981dd03d2023c04681e304ea2bdc5818afd04b200340f38afb0c9e049c0098cab028b0514699410b81ce024458981e715f6023457b81e91606078c57e8259024e077457f8533039601d40058085002a199c6608cab18be326c0bb80c7077e14c408540918372199c073809115fe076457d81d715fa049c62a8b068373023457b80e701222bfc0ed8b0303ae2bf412c81d915f6049c0e580750016021400a8cab18be05dc06385310a6e042e23283891611024658381b915f614cc65e8acf1602023c048800b002608ac0858166837314cc0dc8b0f0792072c00582a88453192462a41b99b4214cc00681b9159e15cc2ba8b1117b62c2a0dcc1cb0016326c58381b91dd5072e073808d15ee002c03380f501e62c3c581873b010607945898acf15f62c1c6b481b9865e3c32073c00900ee2c1c1148b0b01ce2bec0e581b915fa0ed40468af7001608e458983d507a62c3c58480f51dee293211cc127076a023457b800b001a315427f866f1aea1af407a836f161e0b741e88b088453072c0dc8afd076a08e458180e715f6023457b800b0eaa0f345838b13161e13fc07a8d74839708e458180e715f6023457b8091001204a424f8b0b16260f341e58b07161e120458484ff08d2020c567807f15fe0b046618b0d065e10dc44483eb11a906e611c8b0303962c0411481b883970ed40738afb011a2bdc005800d0c76) (q (ReplayFast.packedGroup 6 0x101c17e8e6a812b15543fe40938b5e168411e4083877603ec360406d80da2d9c0cc8b4680db066c0cb8b4280ab00dc49640098aca15b41e9854c800b0dcc2a888fe80030004583400380460cdc77d400180060014004809304323c6c04b8093012a2c0c0418acf00aa01b457d81c500022c2c07885330c46002407c8b0f16023c5464c409380022c2c0418acf00aa14cc0368afb038a03c409a80931626188c1928b051622302c58483cb02e503c627f810a812f025c001c3bf078a2c240018b0e812f0004585805500da2bec0e28533012e03c4085c4f501262c4a001c00116160f340418acf0012321c001831d064a3c5477283ee80070004585805500da2bec0e28083159e14cc6b48b130126078c27a8afd134219bc63186bd0c520c5c0018d92800301540368afb01062b3c0048ee700022c4c0858d5f15f9042e0368afb01062b3c02a81c5077214cc195862309de3b9c589800102162c0c0f481250252208c57a412981f21cf4587412580da2bec1dc8083159e0cac02a81c50a6613f2085c06d15f6049c1dc8083159e0cac02a81c50a6613f41dc8083159e0cac02a806d15f6071404a81510cde318c3148d930006213204ac0f702b101b602a806d03ce2c4c784806d00aa025418e81e7162614cc0418acf0ae62c441a28b07160a0f1c16c8910818300840ca8125007e18a431786710d0e26bc0b881ef050e1574360409580da079c58980551dda2c1c03681df15fa079458181e71626070402a8533078e030404a8b091c6e0b7c1cd8bc90a620c2477180391a0a2be433c89ae812b01b40ef8afd03ce2c4c29b80c100ea01540418acf01ce2be40b1809481cf04ac4e140c181062b3c5828325018201b40ef8afd00aa07ac0738d4f0efe2be2073c083159e2c14192802300da079c58983c703ca2c0c0e080550a66020c5678f0f1b49030603681e716260f1c0ef807500aa14cc0418acf09de14040ae80c1161205cc582802305b20c9448b40c196262bf40f58083159e0d8429b854f0f660c9458289c315f206d40ca878680db00240368b0b190e2c24583806d161600240608535161d03060368b0b00aa020c56780050012030418e8331065e024c5868b1301ce072416e83bf0a66326c649831b039214cc3228257098a156c1fb838b06d903061df806d161601542998083159e03040498b130392042c64b8da509de008450a8af881cf039c07c8f1a818301540418acf001201dc1e78b1309e207245058a8080db01540f5806d1dfa2c42036c05500da140c578406d960e01540f5800904be0594099807680ab2bfc780812900aa2c440608f05160e020c567806d161205cc5828325160e01545888f05018201b45848173160a0b640498177162505ce1a28c7080db2c1c02a80c101262c4c1e38f0500da0b740b183150d6a32ac0fb81f903ae064c57e812702e505de1e386ef1922049c57c81a315f9058e0418acf063a0cbc1fa84c51619056610c8ee115e904a668e8afa81832c1c58583b901062b3c19581291e0a01b4780815915fa07dc58081db160603045cc8f1282b3002431041559c62342c0de40c786563bea036cf0100d62c4c0368afb09fe2c1a048cea7007d022e2ad87e680db13bc02a8b1103b235540368b0b03ee14a43be834f183101b627780551622289c57e806d16262c1c0418acf076e0cb4587406d83b2200c0fb827d1da6154c2b2405581062b3c03684ef01162bec0638a1f02aa2be40108b0709e20cc4589803f07a618a402a8b08811701b427a8b06810f0084621406d82b2144c036850b00da0564589851301062b3c002800913660ed4583856702c62c2c1e583cd0e5e2c2458780911a162be404380ad011502460418acf05ba002c35c8d530662076410c80e7192e022c11a809103ed058e0418acf06620014487890d0252021c57c8d0b0256171c4de8b05014a008c35e86311df501b60368afb018e287c57c8155010e2c1a0aac083159e00141a3808a828b307c0b2408781062b3c1988021076a244a036c1591626020c567800903a601b403b8087160e0f1c09a406d83a6020c5678075076a01b458381358662188a036c083159e0014004808b00da1aec61f8237015902961dc831f0e3500065838afb038a04a41da857516260f4c1ea8b09161e0b7477b8c57000a002407c8af501062b3c12d86bb0d7a30fc31880a5000104ce58983d316120f545878ef705ba04a41da813315fa070c62b810b9e32039e07c80fb1e39031e00489b2814b08640564095804214cc01f86290ce200240e489af1ad22bf46d38afa8127056457f8b111602039c5868533079e02540638afd0c5219c40528afb03ce024a073c3cf1ae5031e0418acf079e0014487890d0876031c01f89fd0036008c6868b05045a08941a28ccb0e7d031e1978b06814b00140048c631342270427782191a1a2bd410e8b0303d20af42b485310e4d02560048e68812700242818da7142a15a457e8af90a6226ba048cb0305560a3a045c53315fe04a4585800913fa3c046614087959e14cc57f81dd03b2075c5898afb15fa13cc4d0866f0d7a2c1c198846a80db00240948b0b0a662bfc3788b1300ee2c1c1e5800b05ba2c2202acc5b04b5002e19889ac800b2c1c0488af7000a0f141df83b9161e2c2458584771795001600480c7161e00140058be51625) (ReplayFast.packedGroup 6 0x16b420780d1104206141f4836b1809068644385e3112e17944468ec90b0e220c17a84fb0c1e1ea428c827704f21d9c436880103da01340a081a089f7220c2bf85871132095c50181e081e303c4134892484cb179444682650a7e1742132c4fb04ca178c44b85e5111a3b241db848706ee03c41348a3a81e315441bb80f10a96135c39e44fb8ba2179444684fb0a7f11544ca44fb84ca3b242f2888d0bc6225c1db845f92de39f42d6853e876f221c448888307ee0c1c3bf42658bca223425085e5111a120c2e8860f0bc6225c132840308be0eda132c5e5111a174476487a904ca13ea3d4c8871d921794446860f0bc6225c28c8767090616d42f08dcd0f0e154c441830710020bd40268065125117462e8843b0bca22343d48995110d1ea62e884471131174644c87ad11221ea424b85d1110e179444684850806226412b84d88ba315fc2e847a9913217944468ec90f521eb444c85e3112e17944468ec91b7e02843b38519058a18523d6c8990f5a384444385e5111a12ec4ca47ad913217944468ec91c221ea64438d311d7e1d9a3bfc3df0efd14fe243837701e2236423e43ad875a22121dbc96f076d14666b285190a7e358a3cfc8cd0b651e1e24387188eff0bd453f477d8aa61832170c17d092a01743be82e105ca23a23bec27b0a8609a40774779844e38c23b6c51d1b0d1dae15e824488bb11744bd47618bca34423afcdc309c91d7624289888eab318c3148d928e7f07f4727473b85020174397c555037d1ca628a84cf14851c9e267851509c91c7e0c0897704e216bc102810f0df2250a38dc5b304d6391a38bc51f111d18963128af313922e7a312c7b50c4a2bba2c8cde90426162c2c88996871f0e3c622417184ae297a0acc47702b205c406d461784f209b229bc5370c2d1c562e48435196616a4385c5b10e011bbe16c86ee8e0327c45da46ef878e3252208c411081e0062376cb8f0aea2daa36ec78903da1ea236ac5e51d311aee07c83d3128500d601a814a8d6b154c26f817f0a911a6e25c83f6800300fc2d1801f000119f613c81810e1509d60508ccc82e305c413a46798656352a338c5b70fe910ce20484328cd722c422088c08ccf145440c454f86f611f423f873b0b5a153a32ec1c31935196e17a8df103c1196602e85551bb9035e08480d68caf24d40fb457d87be15f220cc27d0502106408f464b887625e43f8464787a60e022fbc165144e07640da4419883210ec2fb46099052182230dc75d014220da304c5c918c23b7a20cc4190bef0a0413e85f7023203fc21845f78502129c30586050bee182468140bb8176026c325441988a2116430d82790c8e195c0508dbf10d2106445e46578136215c5ff88a88c8f116414084510c3609e43b687d90cae191c3b046578cae3844327465798ea29b2324c0a10cbe391230dc64913160a0430d864d8136027c3b6461b8c36193421d8d8a8c9734a4680461b8502186c13c86491316192a327c09b0ed5193613c8649050213ec47684a10861192e3bc88691162179c325461b850209e432485c1081213ec25084590c35192e0508a3c8c930a0413e811e8bb714a42ed46479b7e026c04f875e8c3723b421941cd83a207345a743b78c360eda322c5a50b3a16ac2d88ebc8c77034c23f428f81f60a3a24fc263093d07a610481e88c4b0ca457446238b6e3b12310c27919f1186e2418c8e8c2f0e341ab44fd867e13f2039c3b900e5068e2e281a28bbf12443e944f798ba13da2d1c01d1ccd16862e28e288abb0f2c700454384f627d22a0c4090e0114e60e98c0a8a6701fc48c45238bd624fa28dc2071c5d14662448dfc8a1709dc72e4507832e394a282c27b05021ce21cfc03705be0e7c184428f83aa0a3a27ec0211df50ade15b82c30c190cf60f18543127104d609a8ae7065e0c9c1908ae4826b04d419e833906662baa19ecb93067a2b8a09ac1351729136e6458b7e89b3174c39186fb0e4a389c11b44d385ea10fc4c744b39b2a12ca24fc19f0aaa2ef2240c1e70e2d11d62918bce88d711d421a443782c2338a20ec5c5080210ba1f8c55512a10fae28c84cf17de396a09ac13517390ede1f884ca82d705ac5d3826c86df028420e436b860e0c2c01b8be2868f05044d2432d828231ea100c8c30ab6231204cc123004e199c2698cb50c3602e410080990d190c6e12180ac86331c041bd8077019712ac065419189ae136c0c843118a9a151c17ec1e30ad90aee3498d7e847f2a6c6bb4145847e09040f2814482d707940b542a988be177a14bc365052e14e214fc45518310a1e04d8e6c84c715445de425f8b76344212dc40912dd096633485ef0d3a1a4c2c784e684af147c28e889882ef07fc36a40d987a205da069c0d301b2042423c423d8f5a1eba048c325012108e606383b914f108de32a858709c908b617a8e848453147c28d421d8aa232820f9c553030209e40de41e99bf6269c149808d144e09120f0c2f509c9072e2c38bb6837317f41d941a389b214220bbc2df071105ce6048e8a82e33344136409d813a258a0b1c3d1141101b60368b1b162a065458c415d87da2f720acc2051555054640e8548826b2b9c19b8aec826716d42e18611179a3064704823f05aa345441a41298a2a133c2bc871509c904960508c750839042e0268bb281f3154c0c0854c81e30ddc41040978032))) (q (q (ReplayFast.packedGroup 6 0xbac735471b982607cc02b858306e21aec2d788cd019a25da1c0c181118a1c6c00680110eba0e042d788b512ed0e0607c86bb070113ce2db84f28b0706040d08ac50f5e0f4c2c144f38bd2154c27949ab8a3a2692276c2f509d926966c3878a932f09fc12782d4931f29846bd4411925a10420a2c0a9028920462f28810922f124c006857a8f5b245c3d6415b8526288a004c15b0011262630a88608b9b02845f58dbd0b990c3e2dd830e92f732e46f48e3292c7028452e8c88927f35ec49cc5e70f41186e30d8cb89123178c452486d90da2242498cb7116e60cac56b471b918a00dc0f940c58e360312494c44319fd1e7e2f4879e91e70f9c1d947898ea21f040268788916b385406a48ad825e22d232cc4950cb121e61f48be2876330cc1d8466990f2195231dc1eb1bd50eb631d83ac89d719cc33486b10d3a13ac2c684cf083622b2432c5e70bc6219240dce1b103523a639986ff09c1031e01080c6917b0bac474489f8bca22f2083c26d054e09b40838bfa8757124438c43759bbe0ec217cc2f90aa20dd41f683aa907301d46ed436b8a2a0daa419c5e5107118ee17882f311350df644f883286f3091c242837d0c760de46b747198bd21c621bec015090a0df431d485b8bca179c42d482186ea20821bdc37b11e5245e2d884388b7316e42e74911836a06fc2a98ebc8a732e8c5b28ba10a722e7a423c52f04ae24423eac5f50bd617cc2f4806f108e1f5244bc52f112d244e29287249223118c3f88b8c921f15943d88b9091ff171450c8510912f095c24e47d38fa61f923d6c9690f5a0062311c5e909ae188a449c517088a202a447c015061522061f0886d87ba1ef2419c88107be223a193c327106520ae4158ad290d700e4184483b89a614ba27ac7250ac513ce2458bf889e313c427984f5170913c65ab84f116c520ce5c08cc515bd20ae5ab832b16b500260048548893720ac24d8008905723342a447d796822c5c0cc8b4e8fab0ecc1c2407180e2046a312cd8f02350cee4368624866b0cec3ea833f066a2b623eacae1066e2df2392c86b0fa9136e26d872519462b72193c7d715ba0c9c56d47d7865e32fa3eacae117120cac5c147d38f820d943eb47718aaa340a392cb75063e2b62120c8bb04811c7e5fb83f486772e2456e833b16f1196e28a84cf0cb519d64db8a191129178644985ce89b312240678e1e861f07f438f41cf861e24c40e7867487430e8426c85e1089e111c226882b1066117441d45e189b20e8422388af0bc20e84226844f09b21c9422e88968e4b16ec28e85cf0e461a2c54a87708bc30e8422384d9115e0e8421d8ce489b313641d08447106e0e8421d851d0bc2386a26cc51d04bf178c12f43a191fe1e641d088ff0a3a16ec2e687230d161f4a1d0c51d0b761734391868b11fe0e843e584930e4a3a0c3ea840309b1243639d8d89076d241e1a7852e91ff14742f18d7a91db149c5c648e7993e24b404a47d3952a1dda3c3c8e71496294c16c82388bbf01d46f7447d8b4a1f4a21fc43f08f904ee24a813a8a0f17ac3c3440580f2141a0e5c57f0395068613c81a0848f10142ef4133848e04ca060c1c301810c66204831884730cac11c409180460242474c4871311236619f8eb2918b154c75d41d383a635a2098c5e7026122a62e2840108a61aa206cc06f01b210e244cc51d0ba6224e39186fb0e4a08da2ffc5fb0bfe06da446c1fd10e9222662c8e3a910f124c5d24885802a102c3544883907a10fc41b481d903a06da43ac0a114c919c62aa86708b0b16dc2c2486d972e32dc571833515d521ae43a8add06622dfa3fec401090a11e423f87fd09563b2a431ca2710c5208e20688228823104423c48698bc61f9a431c16503b206da15fc07507e50ad615a82be86bf115c1af4151944e0542426c0a9048920d62f38856904717245f8481d9bf206ea400c5c90802200240cc4010871032e20480ca8f8f3a4c3e34803881212ac3f64105840a0a4c0cf810482e7100440141059bf6269c0828172883b114c20e480388a61092400c5b70b6617d421147fd8b6e17ac20185b28feb11e430185b2853b0a6c14e80768fa716c411984388f6b10640de4035836e00d40dd47b3840a0a4c6e08dfa8e2b02a438a47af84f230d23d6c40b15991bb63768b868f53015c184477f87f62974680464388a2190a3b3c4a10865158e2b188988e3f028460d456381a220b412b825e8ac315842b180768e370414122462188761786175897e8ba30bac725458588022b322c1c0c9180d15ee69580ee841f083c18443b785020eda29fc1f7036d146609789c289f704fc4d24263919a250a09dc3f104c604ea269c5551bb111f617a84d30b02160c55884e484b7111c12d440f84fe125470343b78aaa01740de436b8c4e31e42bd4265811e30e212dce131b65087617a8dae842b09e438f41a18302342407c40d18bca2234068853f04ae22642f2888d01a21214201899508761362068c5e5111a102444380d1076e068476485e3112e09942f2888d06ee0dac31088010ece125c12d85e10b16161c10e84d71126145405081411542085210ec9250b6a0ddc410821d030a1c6c1ea85bf0ad90dae13d8d3b0b09096e448857f11321fc412b8c028343178c44b85e504b62232068c5e5111a12842f2888d0906178c44b8ec903420ddc2a8896f08fa) (ReplayFast.packedGroup 6 0x354408e4655801a223a313cc4707e9109620384248b97172c077456d879e15b2310cb57078a2d7a2edcac90bb50ba620582e908720f44256461b944e22ec13645d1905200643808d710b3d05162e48829028a00622e6c5eb090e134a2e5c0fd023913ae2e484ea86230f3c188459f8412367a2c6c92d075d126e49a849a8aff02843e64543901602843ac4521946e163452741338bda04ca1bac37507ed145e04d875882ab38b40aa44eb84122f9a265c3f7166905560aa84eb1d2a0bd445044c38156040c5b48984894f37dc6bb4133840a0a4c13b8132894b30cc1c3445f88a620241818e6a88871cdc1848424882f081449d40d18b0e162406884170a3e1d7a1d5c8a705ea22c21b9c1391d710d7e1028674861f17a431342ff8322345c55f42f982fa39ea126c5e90ef906861498d5682bb03c41d0855100b617a42e5824d02ba0a040d083ed0a5e147476784c2834324342a882f9029605fc35a806b17a90576126898b01e207e40ae824d0b9609440d083ed0f6e14bc28b851d08861e945b642f9892a01646c841a182ba09341d0855100b60bfc18080410342144c1af41a180b60934089815d05fe0e8446f830f034209ec17c430f89ae15846e48e3113b50bfe3db85170a42361a17cc0f1074209340ae88df0876016c24a85510602044c17c82ff09960684105830f133d0c0624a80591b190bfe12684a7094a03c41d088df00b615fc0d0415d849a03c41d0855100b612542f485cb05fe0a0402e890d06e635e45e082510b3e0fb40ae80950dee0c04683837708bd0dce02d80f107420bfc486828100ba093424a84c7098a12ec1d58bc31a0e112464f809512de385c180837308bf117c2bd42ff849a03c42e582510a86114417f859e8a87172c078825103f209341d0805b0a86167c1f681130b9a1f8447645cd8ac21bb22cfc5cb0a5e14745c645438b9603c4128824d0742150c3db852f0a3a237c2e987230dae07e45b68147169638ac41087a50f0100162b08004861f0fb417c855101ca03340ae86f706020c3a2bfc20b061e03344cf454388ae093227bc0cd17f50c3e46685d10e5a0c3a126c51d01e20e842a885e900b6172c12684f7121a04fc2bf85430ee628ac441457f9312211a2a1c05d049a15fc1bb8be10a8602522bfc90d1a0e017424a828101de15ec064811c8a870d0c1a28b8c88bf060433e845f141a20fa287cd350b4513de07885cb0a1e093427b852f131d13de3b984f68a1f13dc21d8cac89ef03c42e585cd0ba61c8c12684f70cda118c52c44f78ba61c8c3368a3309ee2964530802d06aa0d3c3c344e9888e3992078c51d01e1055632a8c011bc503c602d811700b6150c24a81550b6e26942aa805d04fe03c439186fb0222143c175857f0bd21c644138bd50e7605ec09f807709d21bdc1b984cd079e151a2bfc6fb17fa016c2a1849502aa16dc4d285551c7231cc413873b027e281a287c05b0a8605544d287a7193e0f2c72841a1834216ec42e8d1084c30d64297415580b609fc2a18495022226942aa805d0afe172c310824f108e03c4391826105a607c40aa8bbf0c3623cc1808041017e167c5e0852714bd098624a805d17aa1cec0b6813f1a0e1124096801901de0c0405b8659130e0982078c5d30b9e16ec07842618df61a64543850f04c2027c42a46218222093c423862103e2301c1f38373012918862aa805d092a2f5439d817f02f6052c18088f28b07160c33e461b8cca1bc46dd80948b3f36642cf85108ba3348c4ed8187003117362e58d870fd515fe08b805a8a871b2409e4449802e366a187c5cd0a85097e47b80ad041a34620d2c147027903c641e888308921dcc416405b8a3a097c1d087f5106e03c46c38a2b027e016c33c830e80b709e40c08c1303e6117c02d820b107e20e40d240f1906e0e843fa8d870fde03c4419857f0c35160609f85808b9b061c41f425f8a3a097c2e887f50922188212fc5d10ea6097c2e645d18fea1d6c2aa87af092217443bb85b7108207f471c8811155222fa408cc7317f117463d7875b0fea124441b80f11022174241bc7af0fea12442e884f7117a21723adc6791b0e0c3e3f7880d061e1d6a2e6c837088e17320d0cd870fdd03c61bb80f9034216b4078482185e624a2408c5e50fb11fd628e83810d9304fc61246218bc617466bd85d109ed0e061c087c28b0324ec60b8c12870318842f0851d09ee0bac3ae86790702390c2c0467989ee0bac3ae8d87102215fa313c4d71129188628e84f705d617843ae885d0b0316046bd45e18a3a13dc17a87ce8b0310ec4bf457f89ee18846bd44f78bc216042bf8a4e89e723dc4ab43ab8b6e0eaa22fc4dd10410a262f58bcb00de0a2427b8cef0d910e662f587f481e303c422f42bb877219e2060c07f018108b60fe81ff0f1904f628e822d027a21a43ef844d1af508b608b898b027a1f0c3a987cf0fce028475b822d05761c0a09ec7c3027a26ac27988b504fa23142f387df0ce635743528627073123164d584f30e361e8245ac7c30f9e10fc3ef44f3827a13cc3ef844d127d13ce4d58ea507021eba09ec9ab09e622d4462813d0f421f0c2f387cf05ea36d4747897a918b22d44d584f30f42179c0ff87531d821f3a45ac9ab09e6045c75287af8f361d4c18787ce8733154c2be8e6107be07ac2ac81bf0d6a012c02b8399080e)) (q (ReplayFast.packedGroup 6 0x2d441e08469038e01fc30e404f809e00945ad83f71652019456980af167202cc5ae802516b603fc1a78b6100ce1bc42788d850fc5019e0128b5b00522ca40328ad301662d745ab834316aa0b641a78b61063a02bc59c842d0c42039459e80bd01fe007c0448b5100fe08846d28c85038233842784065804a2d6c6258c2306a62d54031c47316c1013e594802516b613145ae80b300c500a60128b5b187a2b4c014811b098a01ca012c025009e018e61e8ad2809f018c027808d023613040394063809e2d5c1dc802507b227944f38063095e03a408c808300fa20ac0338065009e018c074811900fa019c03486130556279c4f2802501062d5c0c98d03036206bc5a88d67018d03a60128029987a00a203ec063095e013c5ab83b9004a0f644f289e7022a020c569882b010201f4032c06500be0e2c01b83e516aa0624368407d93ce2794012804f00c604540418ad30102184c1558b57077206c46818b41035606bc03e408391f61dc46524063804a30f4027811b005303fc014404f96ae0ee401283d901ca03b45948b3d009e2b4c41580af0166007c59c8b5d01fe018c08e80bd01062d5416c801f047102f607a842d16bd020e1558ad3010227944f380830572209c5a98b51038e234a041c0370dfa0ea45a08a1b135206ac03ecb5118522d3a031c0251652013c56980b316ba02040728b3d01d603b45ab83b913ca279c25d84c716be183407a807d16aa00dc37e83a91352018c0638b51035618b432e8b4e80fb00940728b3d1652013c56980b316ba12ec5af80f5095e02bc59c80ff003e0f64415808916ae0b6404083b91b4a314411081c1071a321403b8b5907a6157c5b1404f987a0092014c0e91671009601281591671009658b80ff00522ca401288f7167a037c02780ad0776003403e83d916ae020c5ac891d063a010c415408381fe2ca401288f7167a037c0568085002a0034009808316a603cc4228b4f03ae054c12f850b0231020e1608839141900a602787f9017a2c5c0148b55009e020c06e8b29004a13ac07f831b040e2d845ab8329123a2d64496803315a627b427881dd07a6086a05ecb1700522d54027808301ba2ca4012807d07b2238c56980b316ba10ac2168b5710562d7c310891d16b20b7c05e87f916a6074407d81cd00721b043eb89e8817b037458b8b29004a17244f289e703ae04e405e818b058209a4152418b96a6355c07d8152817b14140eb80dd162e2ca40128b3d01de03d424788d516a6355c0a94083965213ac10c80ff13ca279c08d8119156e262c15582c11c9a193c5a9831b1b9e081c59e80df11662d3c0eb8d3718d61ce41c085531ba1013e0148b55029a0f64415808301ba2c5c0148b55029a2b4c00e8b51009e2d0405c8d351df5013e04180dd162e00a45aa814d15a600745a8807d0072168c3158cb5080a02f4027415980522d540a680e998fe2b4a05ecb4f032634f2041c02916aa05345698b5107b215dc5b0882b0106320c1a480ff02362ca4228824281070534569807386022d72014cb17061e01cc1dd8ad307261fe4014819311ba18e434086e9095e1964041811b011b03fc641408383e20b2c169819311ba18cc5a983bb13ca279c0888c07010607340ea81a716c6183445b83d301d22ca45af8b59017a2cf2041cb5300fa1b0404180f701e62d7c59c8b3d07a2023447b85410636081469540298ff22d4c1dd807d0316037401486330d5a07d46c781c103ae07743608083169e2d8c07b80f316be14dc59c8b3d16b202340ac88f683171fe45a983bb15a60e4c03e818b0d9e1b343ba81f50382075c0ee86c101062d3c5b180f701e62d7c29b8b39167a10545ac418b8dd212bc3124073861e2b4c5a88b1700e60e4c31b86c5188a014c2ba8193032e2d045b18b4f025a0cf40f1818b16b214c41ab4073992601ca187cb17008200c45a0830f09c62d82187c04906aa0c3c5ae40b58ca202d21ddc3bd07762d8c45b8b5e88e7339c2718b408313324c3ab41538312054c0c98b63009e075465343e79a6a2372039c07316ad0c3e33b8b56818f2b4c0638b40860302cc59442b392ea25c4306428b81de05b46e94187819e06040c34243813e026c3b141d19052090a0d0c6ab0cc60acc31d80e2830f08546b140d58aaa0f9c18088e6800b0c3c28e8277000a035475281330a4e051c09e818713ae2d2c1688718830f172406a830f1d4a051c09e8133000a149c0e882770e32269c0c382050c360b440d041d1861e147413b89a7030e0814002861b0526086453b8a0103a20a2c34f8cc119a90a2e28e829314ee09541558219051511c643e89d6861f04cc3f44005934e06147528dfb026603f403b8147000a04f43f4415590fa251206acdfb040a0354237847108e605542e384d7073105563018ea501aa3ad424282770bfa141c09985270fc2051c1c0864f12e6055206acdfb01d237ec07e860301aa2eb40068015061e17240f446c9827a1f4a35accf510951a862d285b109b6089421c45c38492170c12944e989d219aa33ccb5b16fe22e45c54675838a33522b8c637192602942778526837317ec0dc409982460264750455b807200dc693436b9a2e00d21afc5ed06bd06360cf818c852f13445d882970dca1b9c36186a109ca15c470641518ab60daa004ca27001205420dec17b0379199603a81f68cb3) (ReplayFast.packedGroup 6 0x7f43f1832d0f1502c6220896d0d19023e032861106d21edc179861106d21edc0308089183217042ec8cad0c9a16d43c88a910d26023c2e68a850f89023e3c881fd0a26051c3c08e8d02821f2c16d84d71e0e023a032c061011218442e085d9195a19342898b3112ba01941b487b7088a08842468cbb09a61e02032cc19011232b43268591195a0562030c5dd0112306430885c10bb232b432685130b6a0bac47184f901620194059810d00c205663e487911522054e394868e80c301840a9410d91ee10244928a11021a303411141538f2632ec0fe878310ea10642aa844100fa1f42030c8f707f61dfc4b1878d19763a14030877b03021e62059c7430e921d3c0fe85bd099e32ec3a085cd0e9617940ee40658bba17041758089183232b432682bd0592099421a80650b6210243a4874b04de1dfc3a2406584ca10d41fc85b1081209bc03286910cc21ac420d87c5183a1e72058c5dd0c2217042ec88e301123064656864d0b6a0da444286551c2e1aa42d6808f1c2e0b34164830b10f9022604480b108961edc3088369088217042ec8c190b6a02cc0a983df0f1e1ee44ca816882a730642e086110bb20224058844b0f6e0da422087cf0b6a170422587b7016625fc1a28dc712ce12d2059c44b0f6e193404d80b3080225e44bf87470e9e17d4175834d068a0f7c6d8812915aa13fc57540b1811212bc30885c1183202c41b487b707ee0f8413b81528163022460c8159016105a639f87ba82b30f7c3a3878f013625b473640b18b82306405882770c9a0c1c11e8b30816330642e086110bb202240ac84af0a260d1415f897f02d21934595896d166602c427f8a5482b32ad435b41538c9a2cd2058c74f050e1e5a044c0b10c2217042ec85131832054c455874d0f2a1ef404d8a910d1e303c34e80890f6e0bc411b40898b8218442ec874d01362a44347869d181e144c1b487db195e0bac4ce808882a7054c22e87ce82a730640a9864d0f220c1c11e895b1cd902c63e1809f03c500ae01581170fbd022674187d0805718442e085d90a2630642da84af00563394058840f093e08b44cc8e750f961e746f280890f0102c667280b108821f3a058c0b107be1f0a058c61118320da4058809f02b21e5c3df81fd05ea29920acc09f0b823064258849702b21224279843282b3027c32d830f0f1d02c667287ce805702c401587b7089612bc30885c10bb21084183823d0f720f6c1fb83d6805702c43db844b05ee12bc3088c190b6a103c24a849f178226640ac88070f961e740158780816312bc3088c190b6a027c058840f093e26640ac40b18162027c20987b7089630643c781fd047a2992187ca730f7502c604f87b7089612bc1c583db0995023e27c8ad1164e023c058430b860e0c2c01b872e84ef1004656897f1c6a1aa2132c8f708d610c2030c27717f60994138405f80be018420c837e8447103423040b1816202cc58f408f9a1a023c4b440a383fa16f434a861f04460fe40518434860330f467381be85ef012431e42db96462c9c1998b2485a70e8c1fb40ed81da08fa165c84312610a962e18e58854336bc4614293932a1dba145c4030eba0e7c23f426d987a05345ee425f9432398a12ec5ef0e221a4c2c74243813e1642120c5bf0da508e6140824c8443112c22288aa8437201c2fe865280c7003403140838502020a0dec5530379040608084c283e3100c0f842178b8a1eb20fac5150da907c600a837883db0c744494105800a04120f1c2f50b2102260ff85e70d1a1cc40988eb10d2e02220eec3fb0b262d220e8c3610d8d073610b81c1827e06820cec0210eaa19d20b7c4d514e903ce6158a55071a293a06fc40108bd00ae0a084d103fe05bc67a8c1513fe1a3c344802b08ce1a8c34b8d59033a14ec29e825d00f6037c1c881d5078603cc65441b1852603120d7c1ed0f55016602c811e834f241454e8325151106361298240800301e44f180008317027c405418980b6193a0acc22d0d19054e2458806823312341f84115800a03c207ac0a10b21031610280c481db05043bd40eb90fa26fa074c60d0b3a09b206ac17901a9031e2e288a908a6381205ec5611a81023613b8179052a09c2044c13f092a0a0402e828b076d021603f89af00423602041c057037501f62468dcc80d321f40348c2500cd01ce246848f070101a628e806783f2051c36e887d04a62d12032c22d0425018e009871480a30214686404f84d2288a014c3cb073a13141f9402588ca0e2200ec04f15a601cc0148b17009e2b4c0128b5b003a0a84028831d06862d5c3108b5505b20c4c35e86310b4501460128b5b098a1c7c00ec02516b613140148b17009e2b4c00e807913ce0374031862707ea0fdc03a83b507960f3c1c5849516ae2d645b1805105ba18dc3198c930d5a002c1b68b610a622f4c41d818c80c700945ad834316aa2d5c16c834f16c20c7406e84c500522c5c0278ad30b4600a458b804f15a6007403c802516b618a43158c5b196a26b40288b6307160f3c1f9405999e6118a027c02516b6308c5aa804906a6018a014c02516b600a4594804f071601641ce83a516b22d5416d806515a6312c5f4831d16ba2d5c1df82f70d661aba032c02516b6013c1ce8b59074e00a40728b3d1652022407680dd13ca279c05780b316722d7442980bd085a0ae44138b5f16a6)))) (q (q (ReplayFast.packedGroup 6 0x1edc4408075070614e208dc09d023904360028205040e00ec080808f08a610642ad8d270062034a080c401060903b601d8207040a00140478453000a0814103803b011e11542978d4d0ace10dc23e40df8832001410282070076034c01b8039011e262c22a843b133216ac2e484010b6e01c41c0891106fa07ac35b87171335034e01d898b000a0814103808f08aa10ec4cc84190802109c1fb82050c0e124c242800d023e01c4322881d059a14bc19a408f883225e4303855b12fd00ee4c5803a80ab08a4292890e8077015408f8d9700761084129403b8076194c02a8207023e037c2d584190ce239fc6238205000a023c4cc856b01a608a42928b8917220df43d8844f1af5034e104847d11fd023e02a8c47141101562d58419007619c41038205000a015443080710c8a052c75c405580aa081c10482050b561004303808f1ada034c5fb811b02020a44663408f80aa0a7c2d58419007619c410380df07ee023c0d6813d0a5e095c086408f840e037c02185ab083200ec33883f70222015414f82090b5e172420085b705aa08c4117829900ee331c12f85250e4a1eda02ac29f040e082400c85ab083200ec3388205000a0b34224813d10ca0154303897908761f7474f87c080ab081c10285ab000a172420c84010b6e218401a80711d7900ee200803b08a212fc5ef403b905217f42fd82050b56001420c85b700aa209c01d824700e2191440e403b8b5617f42fd85b700aa0ae4413829f040e00ec10280050832100406f84270846091c047836b0475023e2fe85fb0412081c1028419046610b4208857b006a0fdc0d48e5f027a23fc1be867880ab10040ac403b85a217f44038252801b36d40474005800a0814076814508020c144c5814f00aa00ec01c803112fe05cc21d813f040a059c047851d0019059e1fb84db03660cea01dc553000a16bc076801108020c1402a816502f6053c102814513160e0401d88fb006e05cc04781670a8e20c42e484db044a01f421c41679c3a2f1c35041658a92191c2a6403b880203b41828005040a05141c08055029e10640de816502ce05cc024803a82cf08142e48401060600cc20f808f17be10d405582250a6a0c9a0b2c40101da0c140028205028a0e0402a814f131610642db8ba5084e023c019811f0aa606fc2f482c707ee14bc3924055800a053c10280ed028a262c10482070b5e154c2e48419090a1ff4401875d1ce60dec7118055037e301c30a41458832015c48b8e23037a0c62076c98b000a082410385af0aa617a42008019048e050c0a2892d0a8e15340a780ed10c2056408882d10ac239a411485250f6e22045c44159901e1fb408e40ed931603b408f414f8b92100422a8877043503b600282070412154c0768019040a07c40a285af125a151c0a1824713160a7c1c0885b0ab20df412b8a54828b0014103898b0b9210043ae84251cd6051421c811b8156046a0a2c209040e00642d7842d0b92040c174414385f605ca006c00d011d04361be8b8881db0014103814a801b174c391868b0d690016002898b001a035e249811e801b003422a80050177262c20c85b700bf1854126400d800a262c2008397023d00162f48c2109be00144bf89c3000a25fc20083970b9216dc006805f06061e7a006c005104602ea002c5e91842137426f86230aa6172420c84010b6e001400680a91a0e218c3b58144800b114c14f85e91842137c31180bb027e052c7118229000a133442e8de281770a7c4c586230b92106420085b70f3e0c142a9852b045204f4461809d037e00dc3ae87b7113e0fac3e0409d827a0df41fb82cd1711023e445884901761d92009c01300da023a009c013011f190c08f40138152082400a800d0026106420085b7013a167c2e8844308aa094c0478609130609a40c840a3855a167a04ec0131c6a155401a406d9046115c08f805f8b9210340548439013a028c1a483431a0e0bac10f80d70b3e11dc254846f08b610ec08480770152082400680130b920a641228da702c2076402f83af0bee1f842a8889900da206a06bc5c9081a02a421c80a308ae167c08480b397ee12b2051c40d01522a3405182990026059415e84ea8147167c2e4840d015210e454681e901ae1d9c1048013048a01c40b2409d88a6208a047c0a90412004c2e4818d1da1022617c819e80cb02240a6809d18de01940478c3d06ce010400789d105aa06e47838bab151902260328c6f01460f8c4e8828d0111028e1f1802b19ce31bc0328e31187a06d409e80a3011e274416a86130cd502c64a989550c19028e597887b031502761f18166811f0f8c13e827f0c160194673802b0112062443e8b20811310a401987fe80fb040c5f240658056093a030c57111b900ae01580890c2232b4326806100ca1d2404787b706d201f43a7408f888a0bcc598407d983201943a181fd011232b43a4864d094e346c20c855500fa02c43a640658112306430885c10bb232b4326851300ca023c04e87c90f222a4434786890d3a028c1a38780814732b460c879103fa1f24267838b0c2217042ec85cd0f8a179430f80a3029e14a418e83fd0286129a04ec08f00ca0224656864d016602242aa85cd08323064656864d05e61edc03e809d03fa02c43ef409d8f2617941fd87950882027203ec3ed00fa09b427c40b3983202cc07687968167) (q (ReplayFast.packedGroup 6 0x1e2a031ccfb00bf027c6c1405980b206640cd8a0480b326d40cb89b880ab03fc734404f8a3a193a023c0711215011604f88aa8087233407c401980ae01740c380c9019a060460980bd0032233424d404188b200aa018c45b005500be5d486cb0405005e2db84630fe2295a009c98b023e0046200898b002e17140088df3101e10e2008c011092610640888013002e1714077805d080239ac4c58421000a032c71a828b015a206466f852f0345005e2108005049e124c200801300221064077805d002e0e5c7358641131610841fb891300a9005e2498419131610842db824d0c2a100473580130926106400880ef00ba16dc12683970c82262c210800505a20fdc29684f4802b01741ba8c9e802310047358017048e004400a80131316001447b85b7005e171440c81090546083c06784ad00ea310412f402f8026262c00b824707ee124c403800504521edc440802e802f004c2008e6b00820c2400280170062010402184011cd6124c4038419001e015c0a28e210ab606d42fd8927132d010e2008e6b0926201c4c58013061214bc12b8e210139010600b84010926201c00985b70aaa0c140218041112e209a020c401060a01742aa84191a921cea018c0170926106420085b70bda03340188555060a017404b8827007500c601880130802032c064898b002e17b42498807002616dc0208827035a14bc12b811a8083124c20c8401008206fc01d80628083124c40380170026100473580050bf60c243998e21036a013c4cb4017800a004c20c8041002e124c4c58419008a01742e54045892610044c580130832032c2e540178926201c1d08251131600441238c471b2e0fbc07e8043054e005c1658562802f124c47b898b100e100473582eb04a20e84738824701ca03f46cb82a7188e0fbc3ea801105c6005c2db80cf095a331c10b810702d6030c46184f11d3101062498807017500c62008e6b0926004c18480cb028a38840f9402f8a5e093c5c44013800a004c443841d08ba114c4ca88a9018e029c0594013974a1214002802f006203c40b9889f11860bac009403b9a8e06fa018c98b005e001420c85b70062016c1d0849300bd00c6017817305d6230c150858b0bca05cc1758453080200c40a982128063026c1cb8292805f114c002802b1d0217f45d24019802e154c26f817f02c9004e3f08e98801b00641058e86800b10040028013001a114c0b9802f0b9210d401c85c901520104062402f802616dc00681730b92100428c400d8b6e10042e48005005e004c006803b006208a42958045093900c622488ac801b004c01d80050b92100402c8047131600e4711803112fe0c14735843b023e06c442c83f70a5e0cec0064047880216dc02385c90e6a004a02cc401005e16dc02389b7002601b4248886b080217240028013008e00bc610850100da124424984850916339c266813f007625fc21d8e43011e0fdc12b833b001a0b3c02c87b2811f122c06b406d808e16dc2e48013080204bc031ce210295011e00980050076100402385eb0b4e172402280bf00c6089c11580d880c714bc28640478bea3362009c01308a61dcc01780050b92106420085b7174a050c0b98801072e181c2fa830300da16140474013807600bc00284010b6e262c0318013008e39ac66d84270eba17d42e484a507020fdc12b837d0d922e8202cc5c90456095c1be8098808f004c031898b007600bc2e48401008e0164049813d112e308412b837d01320fdc1158b888133334c21a869b166e2bcc0578b3a8127024c02c815f0026011c20c898b007610042db84910aaa0c1412380190152034c04c805d0145034e2aa8491005e001420c85b7017e260c33882b702b617fa02cc09300c6004c02384ef007600bc4c585c9080216dc2d0805909220c1406980bf09d634b2069c5550b92225c15a884d1a5902660df8897058d016609e8309006e0fdc12b837d013a2aec5b28b4d16de026458e401380c600ec017898b0802004c2f986070aaa3084213842305a61334175843b04a6095c5c4837d0ba61c8c37d84e4802700ec4c5801300b225fa009c98b01ae1064049802f0076172420085b701a606fc625803701be17c44db8d2d06121cec00940df90261832069c4190b6e034c625839f01be186430640df812600dc017898b080216dc2f889b70612017408f40d38832018c049898b007600142db84990f6a075c2f682fe81971ea47354093807614ac4c5802f000a172420c84010b6e032c2488555048e034c610867109c204e409b81b7076e047c16382c30125034e01d822901a5032e4c5803b005e00142e484010b6e08a41fb80d31842032c47487b11cd615945d1838106f9034e20085f5093a011c21340cb805e00142e485b7184223a40178c21000a172420c84010b6e39ac213833b0c0e010c008808e818b17ac06282df17d9031605f8c3900dd018e297803b900e00ec22a802f000a172420c84010b6e181c2fe85f50922124c24286530bb2308437f808f0a360da4031855b0885023e27088ad001e0dca031c5c90a0232cc0318c39018900ee22a897e805f00141028207007604040478453019600dc01780d2819700141028207007604040768565011e115422985250452262c00885ab0b92086420c84010b6e04343038e2119b200cc06f891701960fdc2fb811b1222) (ReplayFast.packedGroup 6 0xa402cc00900b2247c48a8195123503ce013851301db16642ca80b18b6a02c203fc0270a2616642ca85b500fe02c628487e080ff013c0f3890a80f73a44013404f804e144c2cc8595020d009e0238009004e013c18e807b06860d3c0558a89120a28fc54e8d930c52316c6a2875709de0f141e38ac70e7a2b2a03dc5950b36177c02780470b6a01fc56089d300f6149a03fc047009e009c76a80ed00fe0d1405589df063a00243028601036e03cc314887d016103ce00486050c0206dc1a28c5b10fa0c744e38d45138901fe18e8009147e275c1ae8a9d00fe008401f862918b638ec5568e3713be03ca076c6030c0a17e4300805509de3aaa048c5950b36177a027c0470b6a0304297890513ae04245604027804e013c482834f1d51013e013804f09de00242cc8595012203b418e8343069e143454e8e0f151228fc0f382d900fe23443148c5b062a0f144858ac681db009c060c5b50b6e13142314091804e011c2da890713ad009e02784ef008e009c18e809111ae275c4e383450156271407680b18012364c4dc40919daa009c18e804f09de00240108091145a2a74534807f038e00fc3148c631d4627bc2818a9f018202c45078a9903be242a048c021009e009c03d831d09de00242cc859501220d1451f8a770a1a383c03f81c703ce00fc07d8629158e316c0b18e3b15590246010804f004e01ec18e84ef00120d740488a2900fe00fc3148c5b18c63a8c4f585031de62a2a07dc0fb01fd0246004809105b2008418e84ef00fe00fc3148c5b062d01ee18e84ef00122b0447e8a39152e0d14010807f150600fc16c862918b6318c18a83c71586140c4fd812318a5009e02385b50f6e0404013852f1581009e3db8047001216dc08488e111d623c40e3832111de0c1c1cd83a5071623d446583bf004e01ec0cd814901f62f6448041098f6e002430285b50b6e180419c832f14f628b418383a5037e24ac0cd81ec8203235c4e3832f13a5015674782b2809f013c2628055008e3aac5638a7701f624144eb8021001228fc0e3807f158203fc54e40f381e6287207fc32f078a3692079c5310109037e004807f01233a3c4a7404f80aa011c02783f7057e0c742b68eab01bd013e02380090c0a16d43008091037e0e942ae804f01e61edc29281a681e701542b280470b6a0c7429380df8012241451f89d714ee2b1c565807f0042071c058c0fb07923692057c50f00a501e6004807f00f2247a048c0470b6a149c2384055879a011c004805501563aac5448905147e275c03f8bd9097a0fcc18e838b007e18ac65a8053127a15745568091153902ae05888ef005a235a02ac5b500aa0d142924055808e00244828a3f13ae01fc0108bd9121612f418e82bf007e0e2c1d2862b127a32d4029404781e6011a027c5990c020c442a34047808e144c06f85990b2a013c02a80ab0a1a04044a040ab9d22011a02ac0df008e013c055831d015e233a027c5130b3216542da85b70fc2013c707850d00aa0f3c0b08253022201da057c0ff015e2562083c50d1d2103fe05780090b6a257c4a789030c52316c6a2805189de1f82023c0ab063a037c00486030c0a17e430080ff008e28fc5448a9d00460b6415980af13260404028862b1b25040600486050c0204ac1158e3101cb00d40a34051801228fc03f8a9d0b3216542868a0103a62b2c0728a1d0e3a33a410c805081cb0f3c17e40558b32165470784810a19011e2da80df0a4e051c055834f0012180c2cc85950c0a18042cd824f020208ac28880550376372c25e8bcb008e15740728a3a8203166c54640ff815624141a78ed481571edc75480aa81fb16d412b40f98b6e0b7c1cd830c81bf037c52380f38072002430285b70c02051c224814b061a0e9401d40df827e00242da81471442239401180df14be14bc293831d09de29246c980ed8c52316c6a240eb838a055c6c940df918e002451081930b6a16dc481862b196a14743e682f504ea1f04622875100ba248a058c02300422712055c1a7015633ac47840ab86460cc447740338f6e180c2db86011572241418f8a89060e195476380330b19026628687e080cf16d43e0400980ce16542ce80990012347c160806680130264033859d01be02c42da852f013208d4033822b001202c4524850314c6291405581d904320aac27785b50b6e0c7477986b91aa630b41478a5b085a13a452b40e98b6a0d5429740df859a0b044c140b180ce0b3430186050bf216d42db860114be147405887cc81b3051c075409980ce03c430186050bf216d42db860111620264058c09f016102662da824e80cf1fcc03386650c0200242cc86570b6a092c52286030b3218142cb85f90c020e8442180e91c6236b46e440678b2a16742da81f703b607644b040098b6a149c2da87e100120b3452f40098b6a1f847678d510132019c2cc85950b3a180403580d90012250c697896081b316d42b282011595026674880990e46232433640d38cfe1eda065c5b5028e093c07540c783823332062c2a50551030e26880f28177015c20b8205053a25dc35d80cd119902ce1b884d70d7502a603d819b03dd029e44087b68147343c047409d8dfe0ec204cc08f0b71025e0a08258812716c44cf408f811e262c047800500ea147422685d2811f14742e984470f9d01d63b6881680e315dc528406d835e))) (q (q (ReplayFast.packedGroup 6 0xc757801d13ee07147508cc118c61a1431481ef0556006c18e851f0a5e2ae200ec0091d5e18043028147006a04840c984ef004200741558037007e007c4a382bb12bd00de314862f18c61a1c75081ef0386277200ec0210b6a18040048605028e00d409084ef003618a46318ea104a60072010c5b5063a14bc46c401b807e007c76d40038002180400486050052051c01a8121037616d401384ef0046002c47c88db0aee3a84482866f0a5e1af418e804e8003008469f800b025a052c01c801b028e064c01380230b6a00dc00088f9119623bc2bb88dd120a15c447840018c02180c1d984ef0b6a16dc00189f7126629f44b2823d063a03ac000821901ba016c2bf400389de000c4f582bb14f5000e27780030c5218ac62d8cb5014a23744954037801228d4470891f14520f9c0014021801200a44dc88e10042002c51a802709de27b451640298b6a008c01384ef001600243028601006e011c47c88db0aee3a8c482866f0a5e00a435e831d037e013e4788e3b014a3b72023c0270b6a008c01b84ef0016002430286011d5e011c4fb8577140214bc014831d037e27bc468862918b6275405289f31d3627aa023c027006e00842778ea318c618a46c9851f00c100de27780230016235c4d88037139d00a601384ef0b6a14bc18e80290046002402784ef10fa235c4d880378576271a014c0230016002447c89f7146a273c75780871d45009e011800b001216d429387e1120a28fc55c8a011d5e07142ba8acb01a60c740138d43155a00a44eb819d11a208643178ecf0d0e0aac0f78193019500a60a38d3f032624f42d18d35071d009e2da87e10a4e2ae40048a3f0aea2b2c75786030c0a17e43008a1d004e049c014813f006e230c6bb87030d26011c10c871d003e0aca023c009147e3b3c1558cf506c500de2da85270fc2287401385650a6233b436540298012181430080368047002430285b50c02008c29387e1144e00a401bc9d7036e21f2014c0090c0a180409580e4804f064c0a38009147e275c0ca8a1c804700a4013800b006e009c03080230052002c028804680c3002c2da831d0a5e19fa028c14709de01442818ab9153a228c4eb40518b6a01a4155814709de01442ba89d9004227b454f40538456093a028cabd1526273c0e480211b2618a43178c5b0d0e38ec0548aa31d3624ca023c5b50046051c014802709de002c02985030a5e011c18e80511525014e33f835b0f6d011e05584ef0b3216542da85090a5e0c742ba8a9f00c22a2a011c029004e002c0118037920a140c484857511f1008e01480270016008c5498a9d0a0615d454f40238052009c277800b0012181430080230a062ae433f87b706b6039c0df89d71d3600846c980371559008e01484ef001616642ca85b50a1214bc18e804700a2014c545802300c3029435e86311b25014e2ba802880a3002475785b5157a29f40e486ef14a2093c113822b14de03dc4c640478012181430080e7037e3a6c02389cf154600844448d92808f15d44ec8aaf0042364c01bcc5913a900a601384ef001600243028601147e28d44708503010228b4520832b006e00a448f8051036e38c45108779045628944c081d501ee1bbc375804714510146004800b004e28fc5168a35006e013e43e89b88053002451f8a35006e26e43028601009600a201bc0090b6a039c63281471452247c0c98060804f002401388e1001628d419f87b70a2613bc516835b067e002407389b9006e13f2023ce9b146100de1dc8eac804f144c277800b004e15dc54983310f6e0d6c07380091d5e181430089cf004224645518e9b005306fc43e4027801615dc47c400b80fe002c01380290a260d72005c07f063a00a40138047009e024400588fd00a200dc5534051801228e44e986050c023a6c1cd8e37016206fc49b8381010900de014800b11fa002451c804713a6008454b80270a6613bc03d400b80a6002c02880df006d014602380270016014c03c802100a23b5a03cc9c700a2007c4a240518b6a01442994037808e009c00485b5145a26e401080511231002e029807f063a011c004800b07160e6c1d289cb146202bc497400b80a6011c013807f009e024418e80290a2600242db807912423a6c01b8a8f139628c418680211b260b5c3148c5b00162abc1e780fc80f3014c023802700fe013c048831d00f2011c30080090c0a06fc05c887d122902e602383810b6a1e22042c5310a2616542da85b7010a066c2a186670a8a252a03cc0790012037405889cb146224bc4688d35017102c63018605016203e2029c047004e013c04886030c0a014c47a8e9b073603e407980b19bce39da048c5130b3216540f380b080a7014c013807f0052024428980fb124203f64a683f281f7014c03f88f1008e235c00488e1063a009c2da88cb01e6037405c86371926014471d40f391ae002447088cb0336180430281bf0b6e16d41c08543119d014e03f88f105ba0efc0148091008e235c00488e1009e0c74013838b074a232c02986370c66324c35689ad1c760db448484ef0a62079c2b4407f81fa009a014c04700121814300804f00fe03cc1e781e7005206dc07d80768053013c03f807b004e144c2cc85950b3a166c0148c09177215141cc84c51c6216d4082806881f7166c3f68e308053013c07981e7079e011c30087850f16) (ReplayFast.packedGroup 6 0x4fc430871b0c29041e0c080ab0aa615e42be855903d6020e0418262807b06042a985ed00ba125401f8bd50c2a00f42c14105802e01cc13d810500ca15540a886db002229c402d410586ca040e2988017099e040404887e11b55039e2f1894902dd039607280e700ed04061ef807280e301741408495019e03ba026cc1d01c6019c02680708133262c08b8041013100a601480ec80df034c03740ff87f60a5a07ec3410f6d03ee19b87b681f30f843db40f7887a1eda079c465070d036e23280da81e311ec3ec40ed88fe1f62075c3770fb103a625187d881cf12a43ec40e589561f6206fc4a10fb1033e06787d881bb12243ec40d9890a1f6206ac4830fb1034e20487d8803f16a400f40ab84f602aa065c5c10bb5030608b8012817f147c3db40b985e21eda058c141010902be1ed87b68157083427b40a98e0a21ca040c7050101005e00b88c2814b005c1d540a3802e145a04ec0170759026600b864e8123005c100408f802e39c2043c0171135021600b88048103005c437407f802e1da203ec0170eb101ee00b87e880f3005c40a4075802e21fa039c017118101c600b884e80cf005c3fb4065802e1f0202dc0170f99010e04f8dc4806b005c3f2402f802e207a016c2691ba900a620187d8803b07dc33e4017802e26ac0088064802f14742f0801d002e03c43d185e1002e016c4d583a10aa60a04298801d032620bc2dd85cf0e461c8439586fb0d321a54355802910a200bc27d8284805320bc2dd80670ec21f6200bc51d002e096c0218029005a023c39586ab0e46147400e8851006a081433689ab0b02072a021c017003a010c44880a28087023c39186fb0a3a07842c380a28053005c28e825b003a04f400e851d011e1c8c37d8029027e2a1c4524029805a005c04787230a3a007408a8851022a26ac2a985e90df610fc276885f027e01cc0144035802e147400e825b10e100b62f380a2802f005c00e889c802f00740328071002e081401687d909b200d2016c06500e2005c1028255011e1c8c38386e30df614744d58193008622bc2688bfd06ca29ac01682ed02da073c13983ff1c91010e0328071002e023c39186fb0a3a2a1c4574017840a26ac04787230dc61bec28e8553022a25dc00b8067016e010c09f87d906c211b42734071811e1c8c41a866c80cb1fd400ec15d011e1c8c0388075027e00744d5855503020454032407582ba023c391851d039619b2038c15d011e1c8c434866c80770324066805d050215545ea803b01a9013e13f8495009d01be23c87d880d70bbc3db400f80de17cc13f800f037e30f4035400f8be601bc13f85e90bda01c4693800f02e901c661e818e80df339c035c0bf04fe0af403782cd0bd617a42b7806b1cf20e1431a83d30aea18fa035c5f50bd617a42f6805d17aa375c2bd40698d4e38f2021c0cd0302010c2a5806b0105019e06784890302061c562854f06e1019613c8e250a7d01865bd8b7708d22cfa02cc13506b21eda02ac5e31b6d0006000809c80a7000411c405180020d7a027c0010e31011e000813a807f000424f403d80020ada01cc001137900de0008bc0806b0004291403380022542014c00117f1009e0008826804700043064021800216ca00fc0010b5a1c2a00ec9390cd9006e24387d8802f02ec0f9400b87ba1eda004c2f30f6d000e08c80018002002c21d85950b3610d2000c0010b32000c00b85950b6a002430085270a22339c005843b0c0a30f40df806900ca08ac06c40178016000c30186050bf216d43008e0f0fc20152005c5b5001614bc0058017000600042cc85950b6a0d54293851100a6295a005c00300120074005801b1585002e00083510006002c00180ec803b000c000803d0b6a00746258e0f04522a740608032803b16d401040178b6a005c00e801f0043095c560401f9d52007600180171586002451c8001003a0d4c2ba8ab2803b005c0018ac30012006e51c85731581005e67b8003000216d400b8e0f00361f84001800b8012002a00dc4b91049005e074800080172b2c51f85751571000e0008ce70036000c00080090c061814300800b06a20d2c61e81bf076621f476680668017002c74780010012181430089d310fa30f40df400b8c0200243028017037e0552001c0030002002430186050b6a1804005801b0a3a0c0461e814d04a606941d9835306a22b0200dc0490001002e21d800b0b2a166c217400b80121814300800119ce040c6b081b70b6e002c3708c3d00b1002e00d896b00121814300800119ce040c6b081b707aa125c2cc85b5097601dc005807503ce007200dc0090c0a18040008ce7020635840db84970b3216d403e81e71d1e006c25d800b00ea00761aa84b319ae1f8200dc0090c0a18040db85b71d1e28e44e98a17032a027c4064017987a0002005c5b50b6e118a001c00100122884001800b14be3b641a880708017006c0004003800616d400b40038006294400587b7003a0ca4524401d9c06002e000800b14be006e1aa8ed8801700245108071000700042cc85950b6a000c1a98a5f01320004001835103ce3a5c5d740038b6a14bc2da81708003008c00580090b6a009c27780010006238450289e11d5e2684631862900360c7428f852f147d006e004803f003e253a001c5b50002009c27780230016002430286010052051c0c980350242)) (q (ReplayFast.packedGroup 6 0x21f403681f9137633c2007c7c3001e004600087ce801f02e4121400b80c61f3a004c07b00320024018800a801301ec00080090c9a004400c8611007e003c3ce80150261002603d803100f600440008009003222ac01585d7087603e405f89730d6d005600085568023004404f807b0b161624533802a8023027c03d802b087636da005c07b001200ac2eb800107ee0c1c053823d017e2e6a004c07b00121844065400980f611d4000800900221f3a004c07b002e008423a801d003e2f3c2898b2d00160094004802319761d043a680150e8d009603d8475003a007c00b8001165a002c3dc8025002a22aa012c001028e155c590402380f600ac21d8009024a1e82010c07b08ea005c015843b000204cc3a987cf0f360024446401f8132005c00087c6803b01ec01584c50e3e005e03d80170c22045c00f803f003a0004010886d008a2cb2010c07b003e00ac00b80210bca10ec07c86b6804300840c180dd019e00f2010c27f01ba033c01d8295030a09c200fc07b00420004015843b0c22007c42b809f00be015437988671d86013c428401f8042007c03d85e7179a144c000802b0876010c012402180f6000408b802b087622ac42f81ff013e29940188008803f01ec00f85130002045c015843b0042179c01188ab004b025c74f880d001e2272011c07b045a00ac21d809f14ca005c004402180f6000408b885f10ae00c4008401f98ee01ea00ec07b006201ec088811704fe00ac3088c7d07ee2f5c1fa85d5092a00fc1e5806f003a03bc62583a70512268a00ec0db081a368a00cc04100f5003e03d8611001e00da00ac48d0029004600480d10021005603d84d30092005200bc03100f50056000864d09f1004e04f805f0169004607b8009017e1482003c0d301be033c078400581d603b2000c07b08aa00ac000824904350006000848b000a115401580d6800b000406c85e5002202dc33980050cc2026c070400589260014248800680230004248800509260044003c00700f90046002887d0021001e03f814101b2179400340118002124400280d90bca182c0088085000f001c12e40118bca0044102826f1bf62fec141816d02160202008c09b009a30446ff4001900e0002003c2eb02e602e2000c98b000a17242008ba5084e02fc32582eb002201e407c80130002019c2f381770cda1afc37980fd1d86001c0588305048e20a401084cd149d004e05184b713221bd2008c401084e0bac5d280bf0282323438186930422162c705400380d6000a006c2f503e90006000802e800703dc71f40018022045c00180c9019a00340168001006a004c14d80bb0039004e2a989cd0df2020a000c0030022045c006802d019e032405b8001139a2f540098026800314c4001800d04ce004408b802d019e03242f6829b0b92005424781170aaa01745ea800110f2199401240158022045c0098003019e02dc013400d8022045c009800d1276185c0b681790022000c0678015006a032405b8d7d09a225f41b0806507d20252006c003019e003400ac3fb00b5003600180cf1d06000c13581fb019e02dc607800d006a08446be813f076e0192006cc0f002207ec00181171bda154c00c81f2800700442f6827b000609c4634826f041a044c056848f01de06ac01184c7097e3862001c011001a005425f8002802b00440068029022e043c13d80150b6209cc4cf817d003d0056008800d0052045c10a803509a2005400b80ab02da00e434185e50e6100a6247827b193a39dc25d84bd00b1005e0088117001a08540878db9002a09ec0148051133e0a9c2d285af03ca144401a80170122039c0324051806a1344102805104e6005c0b680390e120294361872680530304008400d8022045c0098011091e09ec0808283002a17940088117001a02a400880150bca045c17a8080801b004408b8283002a0034102827312ee05b401a84d100721c24387870d0d861b6435586a517fa00a45a4808710e60d941ca8577056100a604f82af10e5003600881170052003413d899f0b4a0834664403994d60192014c113002100360088113081600542d889770022045c014803904f617b4139817d091e01c402b81ab001a101c011821f098e1324030809d0cf630f41304071891e03ba030c25300c100e617280f2805316c41398179091e09ec2aa805d05c20fa473b8bdc802b0044247801501a603c200ac011022e09ec2478029022603a400a829d012603b2014c48f04f609c413781790b62253407480f0802b004408b807104f608540748e6f1b72043c01a808f053a0b9c03b899f03ca169403285110fc202440614011802a019403980390052037403a861500a6023c069801101da02940e840758052037401c803d811a00ee06980e501e100a600a80730bca00a401a806506ca179403286c700220292014c039005209ec2a9818112ee09c40fd828301662eec03a813f1bea2f1201cc029019202f406780b7002a00d4008802780ca016c05280fe802b00f401f86150206033424a8555005217b4162802701122f5439d803b04d600542e280388207125402e827b01dd00a613d8105019e03740148065020301740774029820a037406780170716040408380350122040c094836100520292082c105006a041e01e80650aa6005c26780730bda04043f081070e261bec2728d77014a) (ReplayFast.packedGroup 4 0x4400487ab0002028400a8419000a19246e2865f0f8602dc3d080e30aaa012c0018869018e17ba001c00912ee19f42d786568003000c3a9800700023a743ef40078012179449c886901a6033c07882150012051c43e806d03f226ea001c00700061d4a003c00900f6001c2fe800b04821f8c050860b0c0e1eac11f800510fa04fc3e181a1150a006a005c0090142182c30380010fbe1eac07b800b0f86006c2f28a6d00d21b7c3c586930399002e07b806b015e33f41b7400380021f7c24a80dd0f86000c03d84950f86037400385fd048200343f1400780f610ec00087df0826090c005801308b603ea000c0010f86003c2f280d51272001c00b400f80f6003c00087c30c1e005c247805310fa006405c825c803301ec307800f00021f0c00b848f00a621f43fd86690fc5003e03d80010f86003c3fd87e3003208743e74019801201ec00787fb0fc600043e187e7018a144c00c400f8002003a00bc0170ea5006604580c2802f0044002c2f501e9000600087cf000a123400d87df0bca3a72002c009000a047c03d80010f9e027c30780150aaa00cc6e287a0800b001403d860f008e1e8400080430f9d00163ef80010f9e3a742f2893910d2034c0678004802b00243d581470f16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26787 : (runProg 6 (evenMask 217) (s26787,get4 s26787 0) p26787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h72 h74 h76 h80 h84 h90 h99 h107 h114 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u26 := (R (R (R (R (R Z5087 u20 20) u63 63) u84 84) u90 90) u127 127)
  have u50 := (R (R (R (R (R Z5182 u20 20) u63 63) u84 84) u114 114) u127 127)
  have u54 := (R u62 (R u56 (R u50 Z2783 50) 56) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have good : Claims4 f s26787 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5257 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6442,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R u121 (R u107 Z2112 107) 121),(R u126 Z3204 126)⟩,⟨⟨(R u7 Z341 7),Z5661,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1546 126),Z6612,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2347,Z3545⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6018,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1751,(R (R Z6891 u28 28) u74 74),Z1751,Z1751⟩,Z2643,Z3782⟩,⟨⟨Z1058,Z6190,Z1058,Z1058⟩,⟨(R Z1919 u69 69),(R (R Z7750 u28 28) u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2939 57),(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5420,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1363 u28 28),(R Z6494 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2183,Z3322⟩,⟨⟨(R u26 Z459 26),Z5745,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1601 u127 127),(R Z6652 u99 99),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u107 Z2428 107),Z3610⟩,⟨⟨Z811,Z6060,Z811,Z811⟩,⟨Z1820,(R (R Z7085 u28 28) u74 74),Z1820,Z1820⟩,(R u50 Z2680 50),Z3858⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6260,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1960,Z7835,Z1960,Z1960⟩,(R u121 Z2955 121),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z5505 u63 63) u127 127),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1391,Z6530,Z1391,Z1391⟩,(R u12 Z2255 12),Z3386⟩,⟨⟨Z618,(R (R Z5852 u63 63) u127 127),Z618,Z618⟩,⟨(R u80 Z1640 80),Z6694,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u80 Z2493 80),Z3661⟩,⟨⟨(R u50 (R u26 Z882 26) 50),(R Z6102 u74 74),(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨Z1844,(R Z7491 u28 28),Z1844,Z1844⟩,Z2758,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z1129,(R Z6364 u28 28),Z1129,Z1129⟩,(R u7 Z1992 7),(R u121 (R u107 Z3047 107) 121),(R (R Z5146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5577,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1472 u30 30),(R Z6563 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2285,Z3456⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5986,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z6846 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2556 u114 114),Z3733⟩,⟨⟨Z961,(R (R Z6144 u74 74) u99 99),Z961,Z961⟩,⟨Z1871,(R Z7595 u28 28),Z1871,Z1871⟩,Z2863,Z4977⟩,⟨⟨(R u71 Z1169 71),Z6406,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u56 Z2047 56),Z3124,(R (R Z5185 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5270,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1277 121),(R Z6456 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 (R u107 Z2121 107) 121),(R u126 Z3208 126)⟩,⟨⟨(R u1 Z392 1),Z5682,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1574,Z6622,Z1574,Z1574⟩,(R u126 Z2384 126),Z3563⟩,⟨⟨(R u71 Z746 71),Z6026,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u114 114),(R Z6895 u74 74),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R Z2660 u99 99),Z3805⟩,⟨⟨(R Z1070 u69 69),(R Z6208 u99 99),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1923 u69 69),(R Z7761 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u57 Z2943 57),(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5446,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1373,Z6502,Z1373,Z1373⟩,(R Z2188 u74 74),Z3351⟩,⟨⟨(R u107 Z535 107),(R (R Z5767 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1605 u127 127),Z6660,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u107 Z2438 107),Z3616⟩,⟨⟨(R u1 Z827 1),Z6071,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1824,(R (R Z7097 u28 28) u74 74),Z1824,Z1824⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),Z3862⟩,⟨⟨Z1108,Z6276,Z1108,Z1108⟩,Z1969,(R u121 Z2959 121),(R (R Z5125 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z5530,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z6542 u28 28) u99 99),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2259,Z3425⟩,⟨⟨Z628,Z5947,Z628,Z628⟩,⟨(R u80 Z1644 80),Z6708,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u80 Z2500 80),Z3675⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z6120 u74 74),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1858,(R Z7527 u28 28),Z1858,Z1858⟩,Z2767,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z6376 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u7 Z1997 7),(R u121 (R u107 Z3060 107) 121),(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5586 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1487,(R Z6574 u99 99),Z1487,Z1487⟩,Z2310,Z3501⟩,⟨⟨(R u80 Z682 80),(R Z5992 u28 28),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1706 u99 99),Z6861,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R (R u50 Z2584 50) u58 58),Z3752⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6152 u74 74),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1888,(R Z7648 u28 28),Z1888,Z1888⟩,(R Z2874 u120 120),Z5010⟩,⟨⟨(R u71 Z1175 71),Z6416,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2058,(R u126 (R u121 Z3155 121) 126),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5291 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6468 u99 99),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2128 121),(R u126 Z3303 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5692 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1579 u63 63),(R Z6632 u99 99),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u126 Z2391 126),Z3569⟩,⟨⟨(R u80 Z787 80),Z6036,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1771,(R Z6899 u74 74),Z1771,Z1771⟩,(R Z2665 u99 99),Z3823⟩,⟨⟨(R Z1075 u69 69),Z6224,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1931,(R Z7768 u28 28),Z1931,Z1931⟩,(R u57 Z2947 57),(R (R Z5092 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5466,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1379,Z6510,Z1379,Z1379⟩,(R u107 (R Z2237 u99 99) 107),Z3359⟩,⟨⟨(R u12 Z555 12),(R (R Z5788 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6672,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R (R Z2475 u46 46) u64 64),Z3633⟩,⟨⟨(R u65 Z847 65),Z6080,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,(R Z7148 u74 74),Z1828,Z1828⟩,Z2719,Z3873⟩,⟨⟨Z1119,Z6350,Z1119,Z1119⟩,Z1975,(R u121 Z2963 121),(R (R Z5133 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5541 u63 63) u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6550 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u107 Z2269 107),Z3433⟩,⟨⟨Z641,(R Z5960 u74 74),Z641,Z641⟩,⟨(R u80 Z1651 80),(R Z6734 u74 74),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u57 (R u50 Z2512 50) 57),Z3691⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z6128 u74 74),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1862,(R Z7578 u28 28),Z1862,Z1862⟩,(R u126 Z2806 126),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),Z6384,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u71 Z2018 71),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5607 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1497,Z6584,Z1497,Z1497⟩,Z2328,Z3517⟩,⟨⟨(R u7 Z716 7),(R Z6002 u99 99),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u50 Z1724 50),Z6874,(R u50 Z1724 50),(R u50 Z1724 50)⟩,Z2619,Z3757⟩,⟨⟨(R Z1044 u5 5),(R Z6162 u74 74),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1899,(R (R Z7734 u28 28) u99 99),Z1899,Z1899⟩,(R u56 Z2884 56),Z5038⟩,⟨⟨Z1210,(R Z6424 u99 99),Z1210,Z1210⟩,(R (R Z2079 u72 72) u120 120),(R u126 Z3195 126),Z5224⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5305,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1341,Z6480,Z1341,Z1341⟩,(R (R Z2159 u46 46) u58 58),Z3318⟩,⟨⟨(R u26 Z446 26),(R (R Z5707 u63 63) u127 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1584,(R Z6642 u99 99),Z1584,Z1584⟩,(R Z2423 u43 43),Z3591⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),Z6052,(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6980,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R u50 Z2669 50),Z3830⟩,⟨⟨Z1082,Z6244,Z1082,Z1082⟩,⟨(R (R Z1950 u46 46) u54 54),Z7808,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2951 121),(R (R Z5098 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5487 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1387,Z6518,Z1387,Z1387⟩,(R u107 (R Z2241 u99 99) 107),Z3380⟩,⟨⟨Z606,Z5833,Z606,Z606⟩,⟨(R u80 Z1635 80),Z6682,(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2485,Z3647⟩,⟨⟨(R u65 Z854 65),Z6088,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R Z7217 u28 28),Z1833,Z1833⟩,(R Z2740 u54 54),Z3877⟩,⟨⟨Z1125,Z6358,Z1125,Z1125⟩,(R u7 Z1984 7),(R u57 Z3020 57),(R (R Z5138 u20 20) u84 84)⟩⟩,⟨⟨⟨Z291,Z5562,Z291,Z291⟩,⟨Z1461,(R Z6555 u28 28),Z1461,Z1461⟩,(R u107 Z2274 107),Z3446⟩,⟨⟨(R Z650 u69 69),Z5976,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1663 1),(R Z6840 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2547 121),Z3710⟩,⟨⟨(R Z943 u3 3),(R Z6138 u74 74),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1866 u99 99),(R Z7591 u28 28),(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2825,Z4935⟩,⟨⟨(R u71 Z1161 71),Z6398,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2030,Z3118,(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5631 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1535 126),Z6600,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2342,Z3524⟩,⟨⟨(R u7 Z723 7),Z6010,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,(R Z6887 u74 74),Z1739,Z1739⟩,Z2626,Z3763⟩,⟨⟨Z1051,Z6172,Z1051,Z1051⟩,⟨Z1908,(R Z7743 u28 28),Z1908,Z1908⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z6432,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,Z2083,(R u126 Z3200 126),(R (R Z5234 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5260,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1248 57),Z6448,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2115 121),(R u126 Z3205 126)⟩,⟨⟨(R u7 Z344 7),(R (R Z5662 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,Z6614,Z1553,Z1553⟩,(R u126 Z2377 126),Z3546⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6020,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1753,(R Z6892 u74 74),Z1753,Z1753⟩,Z2646,Z3783⟩,⟨⟨Z1060,Z6192,Z1060,Z1060⟩,⟨(R Z1920 u69 69),(R (R Z7752 u28 28) u99 99),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u57 Z2940 57),(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5423,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1365 u28 28),(R Z6496 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2185 u74 74),Z3326⟩,⟨⟨Z493,Z5748,Z493,Z493⟩,⟨(R Z1602 u127 127),Z6654,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2429,Z3611⟩,⟨⟨(R u1 Z814 1),(R Z6062 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,(R Z7087 u74 74),Z1821,Z1821⟩,Z2700,Z3859⟩,⟨⟨Z1103,Z6264,Z1103,Z1103⟩,⟨Z1962,Z7848,Z1962,Z1962⟩,(R u121 Z2956 121),(R (R Z5116 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5508 u63 63) u127 127),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1392,Z6532,Z1392,Z1392⟩,Z2256,Z3388⟩,⟨⟨(R Z620 u5 5),(R (R Z5868 u63 63) u127 127),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1641,Z6698,Z1641,Z1641⟩,(R u80 Z2495 80),Z3663⟩,⟨⟨(R u50 (R u26 Z884 26) 50),(R Z6104 u74 74),(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨Z1855,Z7510,Z1855,Z1855⟩,Z2761,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),Z6368,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u7 Z1993 7),(R u121 Z3048 121),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5580 u63 63) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1475,(R Z6566 u28 28),Z1475,Z1475⟩,(R Z2294 u76 76),Z3458⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5988,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z6856 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u50 Z2576 50),Z3735⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6148 u74 74),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1876,(R Z7596 u28 28),Z1876,Z1876⟩,Z2864,Z4992⟩,⟨⟨(R u71 Z1171 71),Z6408,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2048,(R u62 (R u57 Z3129 57) 62),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5275,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 Z1279 121),Z6460,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 (R u107 Z2123 107) 121),(R u126 Z3209 126)⟩,⟨⟨(R u1 Z398 1),Z5685,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1575 u63 63),Z6626,(R Z1575 u63 63),(R Z1575 u63 63)⟩,(R u126 Z2386 126),Z3564⟩,⟨⟨(R u71 Z748 71),Z6028,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u114 114),(R Z6896 u74 74),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R Z2662 u99 99),Z3806⟩,⟨⟨(R Z1072 u69 69),Z6212,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1924,(R Z7762 u28 28),Z1924,Z1924⟩,(R u57 Z2944 57),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5450,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1375,Z6504,Z1375,Z1375⟩,(R u107 Z2219 107),Z3352⟩,⟨⟨(R u107 Z538 107),(R (R Z5773 u63 63) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1606,Z6664,Z1606,Z1606⟩,(R u107 Z2440 107),Z3619⟩,⟨⟨(R u65 Z840 65),(R Z6074 u99 99),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R Z7103 u74 74),Z1825,Z1825⟩,(R (R Z2716 u84 84) u114 114),Z3864⟩,⟨⟨Z1112,Z6280,Z1112,Z1112⟩,Z1971,(R u121 Z2960 121),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5531 u63 63) u127 127),Z247,Z247⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z6543 u28 28) u99 99),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u12 Z2260 12),Z3427⟩,⟨⟨Z629,Z5954,Z629,Z629⟩,⟨(R u80 Z1646 80),Z6710,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2501,Z3677⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z6122 u74 74),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1859,(R Z7529 u28 28),Z1859,Z1859⟩,Z2769,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R u7 Z1141 7),Z6378,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u71 Z2007 71),Z3071,(R (R Z5153 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5596,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1490,(R Z6576 u99 99),Z1490,Z1490⟩,Z2313,Z3503⟩,⟨⟨(R u80 Z692 80),Z5994,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1712,(R Z6864 u99 99),Z1712,Z1712⟩,(R (R (R u50 Z2585 50) u54 54) u58 58),Z3754⟩,⟨⟨(R Z969 u67 67),(R Z6154 u74 74),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1893 u5 5),(R Z7693 u28 28),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R (R Z2875 u120 120) u127 127),Z5019⟩,⟨⟨Z1182,Z6418,Z1182,Z1182⟩,Z2061,(R u126 (R u121 Z3156 121) 126),Z5214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5294,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6472,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2136,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z5701 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1580,(R Z6634 u99 99),Z1580,Z1580⟩,(R u126 Z2393 126),Z3570⟩,⟨⟨(R u80 Z788 80),Z6040,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z6900 u74 74),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,Z2666,Z3827⟩,⟨⟨Z1076,Z6226,Z1076,Z1076⟩,⟨Z1937,(R Z7798 u99 99),Z1937,Z1937⟩,(R (R u57 Z2948 57) u58 58),(R (R Z5094 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5469,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1381,Z6512,Z1381,Z1381⟩,(R u107 Z2238 107),Z3372⟩,⟨⟨(R u12 Z561 12),Z5819,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6674,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3642⟩,⟨⟨(R u65 Z849 65),Z6082,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R (R Z7154 u74 74) u99 99),Z1829,Z1829⟩,Z2731,Z3874⟩,⟨⟨Z1121,Z6352,Z1121,Z1121⟩,Z1976,(R u121 Z2964 121),(R (R Z5134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5543,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6551 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u107 Z2270 107),Z3441⟩,⟨⟨(R Z646 u69 69),Z5964,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u80 Z1652 80),(R Z6808 u28 28),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u57 (R u50 Z2515 50) 57),Z3696⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z6130 u28 28) u74 74),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1863,(R Z7588 u28 28),Z1863,Z1863⟩,(R u126 Z2807 126),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1148 7),Z6386,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u71 Z2019 71),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5616 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1498,Z6588,Z1498,Z1498⟩,Z2330,Z3519⟩,⟨⟨(R u7 Z719 7),(R Z6004 u99 99),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u50 Z1726 50),Z6876,(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z2620,Z3759⟩,⟨⟨(R Z1046 u5 5),(R Z6163 u74 74),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1900,(R Z7736 u28 28),Z1900,Z1900⟩,(R u56 Z2885 56),Z5047⟩,⟨⟨(R (R Z1229 u72 72) u84 84),Z6426,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,(R (R Z2080 u72 72) u120 120),(R u126 Z3197 126),Z5227⟩⟩⟩,⟨⟨⟨⟨Z35,Z5308,Z35,Z35⟩,⟨Z1352,Z6484,Z1352,Z1352⟩,(R (R Z2161 u46 46) u58 58),Z3319⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z5715,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1590,(R Z6644 u99 99),Z1590,Z1590⟩,(R Z2425 u63 63),Z3593⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),Z6054,(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6990,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u56 Z2671 56),Z3833⟩,⟨⟨Z1088,Z6248,Z1088,Z1088⟩,⟨Z1951,Z7810,Z1951,Z1951⟩,(R u121 Z2952 121),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z5490,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1388,Z6520,Z1388,Z1388⟩,Z2242,Z3382⟩,⟨⟨Z609,(R (R Z5834 u63 63) u127 127),Z609,Z609⟩,⟨Z1637,Z6683,Z1637,Z1637⟩,(R u80 Z2487 80),Z3649⟩,⟨⟨(R u65 Z856 65),Z6092,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,Z7285,Z1834,Z1834⟩,(R Z2741 u54 54),Z3878⟩,⟨⟨Z1126,Z6359,Z1126,Z1126⟩,(R u7 Z1986 7),(R u57 Z3022 57),(R (R Z5140 u20 20) u84 84)⟩⟩,⟨⟨⟨Z292,Z5564,Z292,Z292⟩,⟨Z1464,(R Z6558 u28 28),Z1464,Z1464⟩,(R u107 Z2276 107),Z3447⟩,⟨⟨(R Z651 u69 69),Z5978,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1666 1),(R (R Z6841 u28 28) u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2548 121),Z3712⟩,⟨⟨Z954,(R Z6139 u74 74),Z954,Z954⟩,⟨(R Z1867 u99 99),(R Z7592 u28 28),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u56 Z2826 56),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u71 Z1163 71),Z6400,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2041,Z3119,(R (R Z5173 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5648,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1536 126),(R Z6602 u99 99),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2344,Z3530⟩,⟨⟨(R u7 Z725 7),Z6012,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,(R Z6888 u74 74),Z1740,Z1740⟩,Z2630,Z3776⟩,⟨⟨Z1053,Z6180,Z1053,Z1053⟩,⟨Z1911,(R Z7745 u28 28),Z1911,Z1911⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z1235,Z6434,Z1235,Z1235⟩,(R u57 Z2089 57),(R u126 Z3201 126),(R (R Z5246 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5266,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1274 121),Z6450,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2117 121),(R u126 Z3206 126)⟩,⟨⟨Z387,Z5670,Z387,Z387⟩,⟨Z1554,Z6616,Z1554,Z1554⟩,(R u126 Z2380 126),Z3547⟩,⟨⟨(R u71 Z742 71),Z6022,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R Z6893 u74 74),Z1756,Z1756⟩,Z2652,Z3801⟩,⟨⟨Z1064,(R Z6196 u28 28),Z1064,Z1064⟩,⟨(R Z1921 u69 69),(R (R Z7753 u28 28) u99 99),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u57 Z2941 57),(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5426,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1370,Z6498,Z1370,Z1370⟩,(R Z2186 u74 74),Z3328⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z5749 u63 63) u127 127),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R Z1603 u127 127),Z6656,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u107 Z2432 107),Z3613⟩,⟨⟨(R u1 Z817 1),(R Z6064 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z7090 u74 74),Z1822,Z1822⟩,(R (R Z2713 u114 114) u120 120),Z3860⟩,⟨⟨Z1105,(R Z6268 u99 99),Z1105,Z1105⟩,Z1963,(R u121 Z2957 121),(R (R Z5117 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5517,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1393,(R Z6534 u28 28),Z1393,Z1393⟩,(R u12 Z2257 12),Z3390⟩,⟨⟨(R Z621 u5 5),(R (R Z5871 u63 63) u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u80 Z1642 80),Z6700,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u80 Z2498 80),Z3665⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6114 u74 74),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1856,(R Z7512 u28 28),Z1856,Z1856⟩,Z2764,(R (R Z4907 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),Z6370,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u7 Z1995 7),(R u121 (R u107 Z3058 107) 121),(R (R Z5149 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5582,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1476,(R Z6568 u28 28),Z1476,Z1476⟩,Z2295,Z3498⟩,⟨⟨(R u80 Z680 80),(R Z5990 u28 28),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1703 65),Z6858,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R u50 Z2581 50) u54 54) u58 58),Z3737⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6150 u74 74),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1879,Z7625,Z1879,Z1879⟩,(R (R Z2872 u120 120) u127 127),Z5000⟩,⟨⟨(R u71 Z1172 71),(R Z6410 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2052,(R u62 (R u57 Z3130 57) 62),(R (R Z5188 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5276 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1280 121),Z6464,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 (R u107 Z2125 107) 121),(R u126 Z3210 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5686 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1577 u63 63),Z6628,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u126 Z2388 126),Z3566⟩,⟨⟨(R u71 Z749 71),(R Z6030 u74 74),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1763 u114 114),(R Z6897 u74 74),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R Z2663 u99 99),Z3808⟩,⟨⟨(R Z1073 u69 69),Z6214,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1925,(R Z7764 u28 28),Z1925,Z1925⟩,(R u57 Z2945 57),(R (R Z5088 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5453 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1377,(R Z6506 u99 99),Z1377,Z1377⟩,(R u107 Z2222 107),Z3353⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5781,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6666,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2451 u127 127),Z3620⟩,⟨⟨(R u65 Z843 65),(R Z6076 u99 99),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,(R (R Z7132 u28 28) u74 74),Z1826,Z1826⟩,(R (R Z2717 u84 84) u120 120),Z3866⟩,⟨⟨Z1115,Z6284,Z1115,Z1115⟩,Z1972,(R u121 Z2961 121),(R (R Z5127 u20 20) u84 84)⟩⟩,⟨⟨⟨Z267,Z5534,Z267,Z267⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z6544 u28 28) u99 99),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u12 Z2261 12),Z3428⟩,⟨⟨Z631,Z5956,Z631,Z631⟩,⟨(R u80 Z1649 80),Z6712,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2507,Z3689⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z6124 u74 74),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1860,Z7559,Z1860,Z1860⟩,Z2770,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u7 Z1143 7),Z6380,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u71 Z2012 71),(R (R Z3092 u58 58) u64 64),(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5597 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1495,Z6580,Z1495,Z1495⟩,(R Z2320 u46 46),Z3505⟩,⟨⟨(R u80 Z693 80),Z5996,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u50 Z1718 50),(R Z6865 u99 99),(R u50 Z1718 50),(R u50 Z1718 50)⟩,(R (R (R u50 Z2586 50) u54 54) u58 58),Z3755⟩,⟨⟨Z1023,(R Z6155 u74 74),Z1023,Z1023⟩,⟨(R Z1894 u5 5),(R Z7695 u28 28),(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u56 Z1197 56),Z6420,(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2067,(R u126 (R u121 Z3157 121) 126),Z5218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5296,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6476,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2151,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u65 Z431 65),Z5703,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1581,(R Z6636 u99 99),Z1581,Z1581⟩,(R u126 Z2394 126),Z3572⟩,⟨⟨(R u80 Z794 80),Z6046,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1788 u3 3),Z6957,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u56 (R u50 Z2667 50) 56),Z3828⟩,⟨⟨Z1077,Z6232,Z1077,Z1077⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7799 u99 99),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2949 121),(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5471,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1384,Z6514,Z1384,Z1384⟩,(R u107 (R Z2239 u99 99) 107),Z3373⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z5828,(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1633,Z6675,Z1633,Z1633⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3644⟩,⟨⟨(R u65 Z851 65),Z6084,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,(R Z7163 u74 74),Z1830,Z1830⟩,Z2732,Z3875⟩,⟨⟨Z1123,Z6354,Z1123,Z1123⟩,Z1977,(R u126 (R u121 Z2992 121) 126),(R (R Z5136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5547,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1447,(R Z6552 u28 28),Z1447,Z1447⟩,(R u107 Z2271 107),Z3443⟩,⟨⟨(R Z647 u69 69),Z5968,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1654,Z6813,Z1654,Z1654⟩,(R u57 Z2518 57),Z3707⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z6132 u28 28) u74 74),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1864,(R Z7589 u28 28),Z1864,Z1864⟩,(R u126 Z2818 126),Z4923⟩,⟨⟨(R u7 Z1149 7),Z6392,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u71 Z2023 71),Z3105,(R (R Z5168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5628,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1499,Z6592,Z1499,Z1499⟩,Z2334,Z3521⟩,⟨⟨(R u7 Z720 7),Z6006,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u50 Z1729 50),(R Z6884 u74 74),(R u50 Z1729 50),(R u50 Z1729 50)⟩,Z2623,Z3760⟩,⟨⟨(R Z1047 u5 5),(R Z6164 u74 74),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z1903,(R (R Z7741 u28 28) u99 99),Z1903,Z1903⟩,(R u56 Z2888 56),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z6428,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,(R (R Z2081 u72 72) u120 120),(R u126 Z3198 126),Z5231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5309 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1358,Z6486,Z1358,Z1358⟩,(R (R Z2162 u46 46) u58 58),Z3320⟩,⟨⟨(R u12 Z453 12),(R (R Z5716 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1591,(R Z6646 u99 99),Z1591,Z1591⟩,(R (R Z2426 u43 43) u63 63),Z3608⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),Z6056,(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨Z1818,Z7029,Z1818,Z1818⟩,(R u56 (R u50 Z2677 50) 56),Z3840⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6252,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1954,(R Z7823 u99 99),Z1954,Z1954⟩,(R u121 Z2953 121),(R (R Z5105 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5493 u63 63) u127 127),Z141,Z141⟩,⟨Z1389,Z6524,Z1389,Z1389⟩,Z2253,Z3384⟩,⟨⟨Z612,(R (R Z5837 u63 63) u127 127),Z612,Z612⟩,⟨(R u80 Z1638 80),Z6686,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u80 Z2489 80),Z3651⟩,⟨⟨Z859,Z6094,Z859,Z859⟩,⟨Z1836,(R Z7322 u28 28),Z1836,Z1836⟩,(R Z2744 u54 54),Z3879⟩,⟨⟨Z1127,Z6360,Z1127,Z1127⟩,(R u7 Z1987 7),(R u57 Z3033 57),(R (R Z5141 u20 20) u84 84)⟩⟩,⟨⟨⟨Z293,(R (R Z5565 u63 63) u127 127),Z293,Z293⟩,⟨(R Z1469 u30 30),(R Z6560 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2279,Z3449⟩,⟨⟨Z652,Z5980,Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z6843 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2550 121),Z3713⟩,⟨⟨Z956,(R Z6140 u74 74),Z956,Z956⟩,⟨(R Z1868 u99 99),(R Z7593 u28 28),(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u56 Z2828 56),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u71 Z1165 71),Z6402,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u56 Z2042 56),Z3120,(R (R Z5176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5649 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1541 126),Z6610,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2345,Z3531⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6014,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1743,(R Z6889 u74 74),Z1743,Z1743⟩,Z2631,Z3778⟩,⟨⟨Z1054,Z6184,Z1054,Z1054⟩,⟨Z1914,(R Z7746 u28 28),Z1914,Z1914⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),Z6436,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u57 Z2100 57),(R u126 Z3202 126),Z5248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5267 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1276 121),Z6452,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2119 121),(R u126 Z3207 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5671 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1556,Z6620,Z1556,Z1556⟩,(R u126 Z2382 126),Z3550⟩,⟨⟨(R u71 Z745 71),Z6024,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1759 u114 114),(R (R Z6894 u74 74) u99 99),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z2657,Z3803⟩,⟨⟨Z1067,Z6200,Z1067,Z1067⟩,⟨(R Z1922 u69 69),(R Z7759 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u57 Z2942 57),(R (R Z5069 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5427,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1372,Z6500,Z1372,Z1372⟩,(R Z2187 u74 74),Z3335⟩,⟨⟨(R u107 Z532 107),(R (R Z5752 u63 63) u127 127),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1604 u127 127),Z6658,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u107 Z2434 107),Z3615⟩,⟨⟨(R u1 Z823 1),Z6068,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,(R Z7091 u74 74),Z1823,Z1823⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z3861⟩,⟨⟨Z1106,Z6272,Z1106,Z1106⟩,Z1966,(R u121 Z2958 121),(R (R Z5119 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5527,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1427,(R Z6538 u28 28),Z1427,Z1427⟩,(R u12 Z2258 12),Z3424⟩,⟨⟨(R Z625 u5 5),(R Z5915 u28 28),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1643,Z6702,Z1643,Z1643⟩,(R u80 Z2499 80),Z3670⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6118 u74 74),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1857,Z7520,Z1857,Z1857⟩,Z2766,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z6374 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u7 Z1996 7),(R u121 Z3059 121),(R (R Z5150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5583 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1485,Z6572,Z1485,Z1485⟩,Z2308,Z3500⟩,⟨⟨(R u80 Z681 80),(R Z5991 u28 28),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u65 Z1704 65),Z6859,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R u50 Z2582 50) u54 54) u58 58),Z3738⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6151 u74 74),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1885,Z7641,Z1885,Z1885⟩,(R (R Z2873 u120 120) u127 127),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u71 Z1174 71),(R Z6412 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2057,(R u62 (R u57 Z3131 57) 62),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5288,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1282 u90 90),(R Z6466 u99 99),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u121 Z2126 121),(R u126 Z3302 126)⟩,⟨⟨(R u65 Z427 65),Z5691,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1578 u63 63),(R Z6630 u99 99),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u126 Z2390 126),Z3568⟩,⟨⟨(R u71 Z751 71),(R Z6032 u74 74),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1764 u114 114),(R Z6898 u74 74),(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R Z2664 u99 99),Z3809⟩,⟨⟨(R Z1074 u69 69),Z6216,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1928,(R Z7765 u28 28),Z1928,Z1928⟩,(R u57 Z2946 57),(R (R Z5091 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5463 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1378,(R Z6508 u99 99),Z1378,Z1378⟩,(R u107 (R Z2236 u99 99) 107),Z3357⟩,⟨⟨(R u12 Z548 12),(R (R Z5785 u63 63) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6670,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2454,Z3632⟩,⟨⟨(R u65 Z845 65),Z6078,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R (R Z7133 u28 28) u74 74),Z1827,Z1827⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z3868⟩,⟨⟨Z1118,Z6292,Z1118,Z1118⟩,Z1974,(R u121 Z2962 121),(R (R Z5128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5540,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6548 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u12 Z2262 12),Z3430⟩,⟨⟨Z635,(R Z5958 u74 74),Z635,Z635⟩,⟨Z1650,(R Z6713 u74 74),Z1650,Z1650⟩,(R u57 (R u50 Z2509 50) 57),Z3690⟩,⟨⟨Z932,(R Z6126 u74 74),Z932,Z932⟩,⟨Z1861,(R Z7568 u28 28),Z1861,Z1861⟩,Z2771,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u7 Z1145 7),Z6382,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u71 Z2013 71),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5606,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1496,Z6582,Z1496,Z1496⟩,Z2325,Z3506⟩,⟨⟨(R Z703 u74 74),Z5998,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1723,(R Z6867 u99 99),Z1723,Z1723⟩,Z2613,Z3756⟩,⟨⟨Z1032,(R Z6160 u74 74),Z1032,Z1032⟩,⟨(R Z1897 u5 5),Z7725,(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R Z2877 u127 127),Z5034⟩,⟨⟨(R Z1203 u20 20),(R Z6422 u99 99),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2078 u72 72),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R Z5221 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5297 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6478,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R (R Z2157 u46 46) u58 58),Z3317⟩,⟨⟨(R Z436 u74 74),(R (R Z5704 u63 63) u127 127),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1582,(R Z6638 u99 99),Z1582,Z1582⟩,Z2401,Z3589⟩,⟨⟨(R u80 Z800 80),Z6048,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z6961 u28 28),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,(R u50 Z2668 50),Z3829⟩,⟨⟨Z1079,Z6240,Z1079,Z1079⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7801 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2950 121),(R (R Z5097 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5472 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1386,Z6516,Z1386,Z1386⟩,(R u107 (R Z2240 u99 99) 107),Z3375⟩,⟨⟨Z599,(R (R Z5831 u63 63) u127 127),Z599,Z599⟩,⟨Z1634,Z6680,Z1634,Z1634⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3645⟩,⟨⟨(R u65 Z853 65),Z6086,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R Z7165 u74 74),Z1831,Z1831⟩,Z2735,Z3876⟩,⟨⟨Z1124,Z6356,Z1124,Z1124⟩,(R u7 Z1981 7),(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z290,(R (R Z5550 u63 63) u127 127),Z290,Z290⟩,⟨Z1459,(R Z6554 u28 28),Z1459,Z1459⟩,(R u107 Z2273 107),Z3445⟩,⟨⟨(R Z649 u69 69),Z5974,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1659,(R Z6839 u28 28),Z1659,Z1659⟩,(R u121 Z2544 121),Z3708⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z6136 u74 74),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R Z1865 u99 99),(R (R Z7590 u28 28) u99 99),(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R (R Z2821 u114 114) u120 120),Z4926⟩,⟨⟨(R u71 Z1158 71),Z6394,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2024 u99 99),Z3117,(R (R Z5170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),Z5630,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72)⟩,⟨(R u126 Z1530 126),Z6594,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2336,Z3522⟩,⟨⟨(R u7 Z722 7),Z6008,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,(R Z6885 u74 74),Z1734,Z1734⟩,Z2625,Z3762⟩,⟨⟨(R Z1049 u5 5),(R Z6168 u74 74),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1905,(R Z7742 u28 28),Z1905,Z1905⟩,(R u56 Z2897 56),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u120 120),Z6430,(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,(R (R Z2082 u72 72) u120 120),(R u126 Z3199 126),Z5233⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5312 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1359,Z6492,Z1359,Z1359⟩,Z2173,Z3321⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z5736,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1600,(R Z6650 u99 99),Z1600,Z1600⟩,(R (R Z2427 u43 43) u63 63),Z3609⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),Z6058,(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z1819,(R Z7039 u74 74),Z1819,Z1819⟩,(R u56 (R u50 Z2678 50) 56),Z3854⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z6256 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,(R Z7825 u99 99),Z1957,Z1957⟩,(R u121 Z2954 121),(R (R Z5107 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5502 u63 63) u127 127),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1390,Z6526,Z1390,Z1390⟩,Z2254,Z3385⟩,⟨⟨Z615,(R (R Z5849 u63 63) u127 127),Z615,Z615⟩,⟨Z1639,Z6688,Z1639,Z1639⟩,(R u80 Z2490 80),Z3653⟩,⟨⟨Z864,Z6100,Z864,Z864⟩,⟨Z1837,(R Z7354 u28 28),Z1837,Z1837⟩,Z2755,Z3881⟩,⟨⟨Z1128,(R Z6362 u28 28),Z1128,Z1128⟩,(R u7 Z1990 7),(R u121 Z3046 121),(R (R Z5143 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5571 u63 63) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1470 u30 30),(R Z6562 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2280,Z3454⟩,⟨⟨Z657,Z5984,Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z6844 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2551 121),Z3715⟩,⟨⟨Z958,(R (R Z6142 u74 74) u99 99),Z958,Z958⟩,⟨(R Z1869 u99 99),(R Z7594 u28 28),(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u56 Z2832 56),Z4969⟩,⟨⟨(R u71 Z1167 71),Z6404,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u56 Z2044 56),Z3123,(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5652 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1542 126),Z6611,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2346,Z3534⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6016,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1749,(R Z6890 u74 74),Z1749,Z1749⟩,Z2632,Z3780⟩,⟨⟨Z1056,Z6188,Z1056,Z1056⟩,⟨Z1918,(R (R Z7749 u28 28) u99 99),Z1918,Z1918⟩,(R u57 Z2938 57),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),Z6440,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u57 Z2102 57),(R u126 Z3203 126),Z5254⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26787 ok26787)
