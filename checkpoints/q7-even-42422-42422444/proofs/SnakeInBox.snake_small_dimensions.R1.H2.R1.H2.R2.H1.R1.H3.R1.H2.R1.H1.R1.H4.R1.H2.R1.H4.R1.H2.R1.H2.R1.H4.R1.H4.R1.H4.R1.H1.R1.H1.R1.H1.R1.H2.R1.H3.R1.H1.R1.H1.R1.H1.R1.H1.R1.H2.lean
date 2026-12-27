import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172022) (lf 57349) (lf 57349)) (node (lf 1450033) (lf 1008918473160097844) (lf 1450033) (lf 1450033)) (node (lf 53332690051161) (lf 1130494776270176282) (lf 53332690051161) (lf 53332690051161)) (lf 3350935)) (node (node (lf 9961448981879765155846) (lf 15301853284) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 106115288670369) (lf 1035944469373550646) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930565173291) (lf 138001997496390) (lf 59930565173291) (lf 59930565173291)) (lf 3391859)) (node (node (lf 828750302635262088) (lf 1035947767908483112) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12175328519691929477130) (lf 1008911878103760960) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 958517) (lf 7453250302382673575962) (lf 958517) (lf 958517)) (lf 125351036878859)) (node (node (lf 125355869642884) (lf 8043735273822407524396) (lf 125355869642884) (lf 125355869642884)) (node (lf 1098995421161226388) (lf 8634112170965712289876) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3547567) (lf 122052770775128) (lf 3547567) (lf 3547567)) (lf 8265060162915189489688))) (node (node (node (lf 106663500726404) (lf 12483280954) (lf 106663500726404) (lf 106663500726404)) (node (lf 1387172460461588500) (lf 119855223881780) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181492323) (lf 101166076616740) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 10403094675) (lf 94566456066088) (lf 10403094675) (lf 10403094675)) (node (lf 8338874188302428700867) (lf 126452293746742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315693645) (lf 6493992579054663139336) (lf 7315693645) (lf 7315693645)) (lf 3473789)) (node (node (lf 2080595991) (lf 94561624293420) (lf 2080595991) (lf 2080595991)) (node (lf 59928551661581) (lf 1035944475950366804) (lf 59928551661581) (lf 59928551661581)) (node (lf 1693419988264583272) (lf 882806693040783396) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1026940568519524363)) (node (node (lf 57727112241161) (lf 1008900882987483180) (lf 57727112241161) (lf 57727112241161)) (node (lf 1549291054346960920) (lf 1117012562812010586) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3293455) (lf 11543085096))) (node (node (node (lf 13221601413) (lf 15705112682) (lf 13221601413) (lf 13221601413)) (node (lf 11585104749883086422042) (lf 954865381221548086) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731139018789) (lf 1130514568285077542) (lf 57731139018789) (lf 57731139018789)) (lf 3277145)) (node (node (lf 954846693886673028) (lf 125351036895272) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377247941) (lf 8486484160886587736122) (lf 125908377247941) (lf 125908377247941)) (node (lf 17181819056) (lf 6272586616372495335436) (lf 17181819056) (lf 17181819056)) (lf 12885426187)) (node (node (lf 15033958561) (lf 1026915279751790636) (lf 15033958561) (lf 15033958561)) (node (lf 1513262256791060496) (lf 8265123241897275113548) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 958573) (lf 999900283486847014) (lf 958573) (lf 958573)) (lf 10201579544)) (node (node (lf 128654404575394) (lf 123151745204276) (lf 128654404575394) (lf 128654404575394)) (node (lf 122610245001371) (lf 1117021358905032810) (lf 122610245001371) (lf 122610245001371)) (lf 3244321) (lf 11543167020))) (node (node (node (lf 13422895236) (lf 136353669906516) (lf 13422895236) (lf 13422895236)) (node (lf 69823350956091) (lf 123158724870198) (lf 69823350956091) (lf 69823350956091)) (node (lf 108203214782563847118798918) (lf 16443179088) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506533)) (node (node (lf 18143619751945) (lf 116561655005224) (lf 18143619751945) (lf 18143619751945)) (node (lf 15503794375) (lf 109964048711744) (lf 15503794375) (lf 15503794375)) (node (lf 2007251) (lf 738671708655091732) (lf 2007251) (lf 2007251)) (lf 116553870016523)) (node (node (lf 8338730055520019054755) (lf 9150449846254446313516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698569875) (lf 1117004866230616140) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902398014) (lf 108864000032838) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1008889885857579032)) (node (node (lf 103915728511141) (lf 981890277923356724) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101305045) (lf 134699570298892) (lf 15101305045) (lf 15101305045)) (lf 3260721) (lf 1638452)))) (node (node (node (node (lf 155659) (lf 16643981366) (lf 155659) (lf 155659)) (node (lf 12953460909) (lf 112158642372660) (lf 12953460909) (lf 12953460909)) (node (lf 53332689952801) (lf 1130511268944838682) (lf 53332689952801) (lf 53332689952801)) (lf 3522881)) (node (node (lf 2214731785) (lf 136355146301546) (lf 2214731785) (lf 2214731785)) (node (lf 9445602263833815416992) (lf 1026940568519524406) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 109412288176133265261412394) (lf 138002265931850) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3408249)) (node (node (lf 10404224882845061103626) (lf 1035951066443415592) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 129206375243971) (lf 1026926276613275712) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023543) (lf 909828290536620064) (lf 2023543) (lf 2023543)) (lf 123151745204235)) (node (node (lf 88858040197222780681601030) (lf 8634031084182186917932) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16577716423) (lf 1053958869493825620) (lf 16577716423) (lf 16577716423)) (lf 3227913) (lf 8486457120597125791768))) (node (node (node (lf 4630585349) (lf 119859653066816) (lf 4630585349) (lf 4630585349)) (node (lf 11437512780695877238806) (lf 1117015860944044084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789603) (lf 1130514568150859812) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 14161240211) (lf 116553870114856) (lf 14161240211) (lf 14161240211)) (node (lf 112713432342723) (lf 8265006138411358617658) (lf 112713432342723) (lf 112713432342723)) (node (lf 69826438324327) (lf 6494001586253917896712) (lf 69826438324327) (lf 69826438324327)) (lf 3383707)) (node (node (lf 6375596055) (lf 954857684640104492) (lf 6375596055) (lf 6375596055)) (node (lf 112713566560397) (lf 1035951073020133472) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058410315284664) (lf 90165859713060) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 10200973336)) (node (node (lf 57727649128457) (lf 1026915281496997932) (lf 57727649128457) (lf 57727649128457)) (node (lf 52233044189211) (lf 1026943868799320160) (lf 52233044189211) (lf 52233044189211)) (lf 3162391) (lf 12885426216))) (node (node (node (lf 73735) (lf 119860458373196) (lf 73735) (lf 73735)) (node (lf 105015911211163) (lf 1116994970222805046) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678058756990325784612) (lf 1130534359494672422) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3440987)) (node (node (lf 84022336846697872777953286) (lf 8456159272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8412670172896167502018) (lf 8412724206189379584058) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 974947) (lf 738667310608580620) (lf 974947) (lf 974947)) (lf 14630469643)) (node (node (lf 2885984291) (lf 7084387488397454164012) (lf 2885984291) (lf 2885984291)) (node (lf 1728595) (lf 8634085144969901506636) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 855785095679164458) (lf 2056381) (lf 2056381)) (lf 981868287690604568)) (node (node (lf 1417261) (lf 8456159284) (lf 1417261) (lf 1417261)) (node (lf 9224362949183415074970) (lf 138001058430984) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227943) (lf 112161729380396))) (node (node (node (lf 352267) (lf 126458467762266) (lf 352267) (lf 352267)) (node (lf 12886466746) (lf 136352864600118) (lf 12886466746) (lf 12886466746)) (node (lf 1071983720075411622) (lf 1130512370872401982) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539303)) (node (node (lf 88520954929301) (lf 1008918473160097832) (lf 88520954929301) (lf 88520954929301)) (node (lf 110514274869385) (lf 8633995066380284166208) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 999900282278887444) (lf 2023635) (lf 2023635)) (lf 94561490010123)) (node (node (lf 29140078370853) (lf 1008916279237279788) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734814781461) (lf 8634058127770183745620) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105569) (lf 111063023288394) (lf 2105569) (lf 2105569)) (lf 83571339853848)) (node (node (lf 846773498580123788) (lf 1116998268757737524) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1826911) (lf 1103472078591655956) (lf 1826911) (lf 1826911)) (lf 3424565) (lf 15033172020)))) (node (node (node (node (lf 548899) (lf 112162668904506) (lf 548899) (lf 548899)) (node (lf 3959857203) (lf 1035944469373550644) (lf 3959857203) (lf 3959857203)) (node (lf 140752589668572) (lf 1130525562596212762) (lf 140752589668572) (lf 140752589668572)) (lf 3260741)) (node (node (lf 5436088337) (lf 94561624227880) (lf 5436088337) (lf 5436088337)) (node (lf 5033746499) (lf 1026943867054456886) (lf 5033746499) (lf 5033746499)) (node (lf 129207851638955) (lf 16845176912) (lf 129207851638955) (lf 129207851638955)) (lf 3506553)) (node (node (lf 12483518610) (lf 1053967664244621352) (lf 12483518610) (lf 12483518610)) (node (lf 129207314768067) (lf 1116998269160849472) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523800679) (lf 87967910199328) (lf 8523800679) (lf 8523800679)) (lf 1008908577555300363)) (node (node (lf 15436406946) (lf 8412697176895033917484) (lf 15436406946) (lf 15436406946)) (node (lf 135254830104726) (lf 9150593986731289870426) (lf 135254830104726) (lf 135254830104726)) (lf 3195149) (lf 8412724187497681911832))) (node (node (node (lf 4630683653) (lf 128655746220096) (lf 4630683653) (lf 4630683653)) (node (lf 136352328261784) (lf 1117018059967332404) (lf 136352328261784) (lf 136352328261784)) (node (lf 15772442819) (lf 1103512761596231716) (lf 15772442819) (lf 15772442819)) (lf 3342673)) (node (node (lf 46732801155093) (lf 136347495333928) (lf 46732801155093) (lf 46732801155093)) (node (lf 125907840311491) (lf 109963646058554) (lf 125907840311491) (lf 125907840311491)) (node (lf 1648386740300070958) (lf 828759097586614280) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3506559)) (node (node (lf 53330676293657) (lf 1053936877918650412) (lf 53330676293657) (lf 53330676293657)) (node (lf 120960038027404) (lf 1117021363871088746) (lf 120960038027404) (lf 120960038027404)) (node (lf 1007723) (lf 792724799788285990) (lf 1007723) (lf 1007723)) (lf 112160387203096)) (node (node (lf 90068884478223274941366282) (lf 9150638997438796218412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232909840411) (lf 1053965466563592288) (lf 52232909840411) (lf 52232909840411)) (lf 3293463) (lf 14630469672))) (node (node (node (lf 1122313) (lf 128656551526476) (lf 1122313) (lf 1122313)) (node (lf 9224227824150619963546) (lf 1008911876090232886) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134155788370084) (lf 1130514568553513002) (lf 134155788370084) (lf 134155788370084)) (lf 3244383)) (node (node (lf 10201784466) (lf 1053944574500093992) (lf 10201784466) (lf 10201784466)) (node (lf 8412670172895966150788) (lf 1026922978078392378) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1007699) (lf 909828289194442764) (lf 1007699) (lf 1007699)) (lf 15435874315)) (node (node (lf 11476967587) (lf 9150422824656682041388) (lf 11476967587) (lf 11476967587)) (node (lf 1745107) (lf 8634103159368411021388) (lf 1745107) (lf 1745107)) (node (lf 2007261) (lf 909831590682116158) (lf 2007261) (lf 2007261)) (lf 900814493674995736)) (node (node (lf 11068262641749675245580) (lf 1008908577555300404) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6241869909) (lf 1103472078054785036) (lf 6241869909) (lf 6241869909)) (lf 3244331) (lf 125355869110316))) (node (node (node (lf 9887797105876965343236) (lf 125359358771296) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1581121) (lf 1026932871938015286) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 134702925938750) (lf 66527500755045) (lf 66527500755045)) (lf 3457387)) (node (node (lf 101715094462601) (lf 1117004865827602472) (lf 101715094462601) (lf 101715094462601)) (node (lf 110514207752328) (lf 8486457142587358347328) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056371) (lf 7010456384819777716246) (lf 2056371) (lf 2056371)) (lf 981879282806915083)) (node (node (lf 55528894275589) (lf 7822338316140471222316) (lf 55528894275589) (lf 55528894275589)) (node (lf 51132995510293) (lf 8486511196778003169364) (lf 51132995510293) (lf 51132995510293)) (node (lf 3252619) (lf 122058139484248) (lf 3252619) (lf 3252619)) (lf 7527136356769936703512)) (node (node (lf 3288719399) (lf 119860189937716) (lf 3288719399) (lf 3288719399)) (node (lf 69825364451359) (lf 1130496975025029142) (lf 69825364451359) (lf 69825364451359)) (lf 3408183) (lf 16643981364)))) (node (node (node (node (lf 1597573) (lf 125356808634426) (lf 1597573) (lf 1597573)) (node (lf 29140480991253) (lf 1008926169741606964) (lf 29140480991253) (lf 29140480991253)) (node (lf 140752589652128) (lf 134700912541728) (lf 140752589652128) (lf 140752589652128)) (lf 3227975)) (node (node (lf 5570207763) (lf 1026915279751708712) (lf 5570207763) (lf 5570207763)) (node (lf 14161584323) (lf 1035953265466703926) (lf 14161584323) (lf 14161584323)) (node (lf 1126029114627145898) (lf 828743704423596040) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3375485)) (node (node (lf 2214846491) (lf 126452293746728) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 1053954476413370444) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040055) (lf 747687704002871332) (lf 2040055) (lf 2040055)) (lf 13422805003)) (node (node (lf 22542605918217) (lf 8412724198492798189612) (lf 22542605918217) (lf 22542605918217)) (node (lf 66526963769429) (lf 1026940570264436826) (lf 66526963769429) (lf 66526963769429)) (lf 3162383) (lf 1026904286380720152))) (node (node (node (lf 11074084997) (lf 14631370842) (lf 11074084997) (lf 11074084997)) (node (lf 34638576050203) (lf 1117021358502264884) (lf 34638576050203) (lf 34638576050203)) (node (lf 59930162520133) (lf 101166210834470) (lf 59930162520133) (lf 59930162520133)) (lf 3490133)) (node (node (lf 117108257235077) (lf 112155286749224) (lf 117108257235077) (lf 117108257235077)) (node (lf 112713432342661) (lf 8265096210403906191418) (lf 112713432342661) (lf 112713432342661)) (node (lf 17248936113) (lf 101164197281800) (lf 17248936113) (lf 17248936113)) (lf 425995)) (node (node (lf 10625756967207516176400) (lf 864785690750533676) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1958091) (lf 8412670172889455689804) (lf 1958091) (lf 1958091)) (node (lf 2056411) (lf 891813892429758502) (lf 2056411) (lf 2056411)) (lf 125354526933016)) (node (node (lf 129204227498147) (lf 105557411676212) (lf 129204227498147) (lf 129204227498147)) (node (lf 104576584816600607743361050) (lf 1035953267077333092) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277083) (lf 15704342568))) (node (node (node (lf 9740061028098481635332) (lf 123159530176596) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12685107373) (lf 105561572507702) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616135) (lf 1130534359763107882) (lf 61029942616135) (lf 61029942616135)) (lf 3514795)) (node (node (lf 48929945346069) (lf 1026926274868150312) (lf 48929945346069) (lf 48929945346069)) (node (lf 1468229558381068294) (lf 1116994970625966138) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 679987) (lf 909804097522712588) (lf 679987) (lf 679987)) (lf 3489988619)) (node (node (lf 12013854883) (lf 8043645201829859950636) (lf 12013854883) (lf 12013854883)) (node (lf 1794259) (lf 9150621000632472748108) (lf 1794259) (lf 1794259)) (node (lf 69826975227999) (lf 1071961177267748926) (lf 69826975227999) (lf 69826975227999)) (lf 837753097467363352)) (node (node (lf 97318390292645) (lf 1116994970222805044) (lf 97318390292645) (lf 97318390292645)) (node (lf 6241820749) (lf 1103489670241091596) (lf 6241820749) (lf 6241820749)) (lf 3522861) (lf 11543756844))) (node (node (node (lf 13691363460) (lf 15033417824) (lf 13691363460) (lf 13691363460)) (node (lf 106115691389105) (lf 112158642372662) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925227) (lf 134703328395332) (lf 1925227) (lf 1925227)) (lf 3309935)) (node (node (lf 101715631349897) (lf 1053958868151468072) (lf 101715631349897) (lf 101715631349897)) (node (lf 58829979623499) (lf 8486484164185122619456) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224480056518695862450) (lf 909828289865531414) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 116553870114827)) (node (node (lf 94569074278532) (lf 8486421102795223040044) (lf 94569074278532) (lf 94569074278532)) (node (lf 102762974726248130400518164) (lf 8486529211176512684116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3350935) (lf 104459510874174) (lf 3350935) (lf 3350935)) (lf 1035937875659374616)) (node (node (lf 7449468971) (lf 136352864600116) (lf 7449468971) (lf 7449468971)) (node (lf 15101321435) (lf 1130525562327777302) (lf 15101321435) (lf 15101321435)) (lf 3391803) (lf 1638454))))) (node (node (node (node (node (lf 90117) (lf 15301640246) (lf 90117) (lf 90117)) (node (lf 35737416622121) (lf 1026932871938015284) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332690051105) (lf 1130496975293464602) (lf 53332690051105) (lf 53332690051105)) (lf 3375425)) (node (node (lf 1140957193) (lf 128658296356966) (lf 1140957193) (lf 1140957193)) (node (lf 141300197630113) (lf 1117009263874179126) (lf 141300197630113) (lf 141300197630113)) (node (lf 61030076604459) (lf 1130525565549002822) (lf 61030076604459) (lf 61030076604459)) (lf 3424627)) (node (node (lf 1269787) (lf 1117012562409111592) (lf 1269787) (lf 1269787)) (node (lf 12175328519691862294538) (lf 8486529200181396406336) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2040053) (lf 738678305724858400) (lf 2040053) (lf 2040053)) (lf 102258474139659)) (node (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (node (lf 9003002017000365523092) (lf 9150621005030519259220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3383707) (lf 8412634115505134338072))) (node (node (node (lf 872488965) (lf 13423345728) (lf 872488965) (lf 872488965)) (node (lf 34638307581975) (lf 1026943867054456884) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504023779) (lf 1103489671851704356) (lf 15504023779) (lf 15504023779)) (lf 3391821)) (node (node (lf 12013707411) (lf 3624304680) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 136347898544182) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 828752500516749320) (lf 7315693613) (lf 7315693613)) (lf 3506557)) (node (node (lf 4228112411) (lf 864785690750517292) (lf 4228112411) (lf 4228112411)) (node (lf 100344827939109294114947140) (lf 1117009269243183188) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1693419988264583256) (lf 101166076330020) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 125352782102539)) (node (node (lf 26940786647049) (lf 8486529189186280128556) (lf 26940786647049) (lf 26940786647049)) (node (lf 1549304248486494232) (lf 8486529217773582450784) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3326223) (lf 426024))) (node (node (node (lf 11074183301) (lf 16644636792) (lf 11074183301) (lf 11074183301)) (node (lf 103916399648923) (lf 981886979388424246) (lf 103916399648923) (lf 103916399648923)) (node (lf 59930162274341) (lf 134701315129382) (lf 59930162274341) (lf 59930162274341)) (lf 3342681)) (node (node (lf 116558232961156) (lf 126450682740776) (lf 116558232961156) (lf 116558232961156)) (node (lf 117111747289221) (lf 8634058113476532584506) (lf 117111747289221) (lf 117111747289221)) (node (lf 2097328) (lf 828747003226963980) (lf 2097328) (lf 2097328)) (lf 13690830859)) (node (node (lf 123158188531864) (lf 1053936877918666796) (lf 123158188531864) (lf 123158188531864)) (node (lf 184723389906960) (lf 8412697194487219961932) (lf 184723389906960) (lf 184723389906960)) (node (lf 893021) (lf 101166210678822) (lf 893021) (lf 893021)) (lf 83566507917336)) (node (node (lf 128655344107691) (lf 125351036895284) (lf 128655344107691) (lf 128655344107691)) (node (lf 120410684874907) (lf 1103463281693196296) (lf 120410684874907) (lf 120410684874907)) (lf 3277089) (lf 102266124582956))) (node (node (node (lf 13423018121) (lf 14228111444) (lf 13423018121) (lf 13423018121)) (node (lf 69823350956087) (lf 125357748158518) (lf 69823350956087) (lf 69823350956087)) (node (lf 108203214782563847118798886) (lf 16443179096) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301)) (node (node (lf 48930482233365) (lf 123158724870184) (lf 48930482233365) (lf 48930482233365)) (node (lf 15503794375) (lf 7822338327135587500096) (lf 15503794375) (lf 15503794375)) (node (lf 2007219) (lf 828753600833699860) (lf 2007219) (lf 2007219)) (lf 119852807553035)) (node (node (lf 1351717) (lf 864785694911365164) (lf 1351717) (lf 1351717)) (node (lf 1744981) (lf 8265123246295321624660) (lf 1744981) (lf 1744981)) (node (lf 2105593) (lf 1071965575314260038) (lf 2105593) (lf 2105593)) (lf 1026904284635496472)) (node (node (lf 97318390243469) (lf 1008911876090232884) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101305037) (lf 137998105182220) (lf 15101305037) (lf 15101305037)) (lf 3309873) (lf 13690830900)))) (node (node (node (node (lf 286731) (lf 1032246) (lf 286731) (lf 286731)) (node (lf 12886352044) (lf 981901273039798324) (lf 12886352044) (lf 12886352044)) (node (lf 53332555800657) (lf 1130512368456482842) (lf 53332555800657) (lf 53332555800657)) (lf 3547567)) (node (node (lf 3288473609) (lf 15704506474) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 1053962166686400566) (lf 4765294659) (lf 4765294659)) (node (lf 109412288167125515646877738) (lf 1130525565817438282) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424633)) (node (node (lf 10404368998033136959498) (lf 1117015860944044072) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 129207314784459) (lf 9150620994035402981440) (lf 129207314784459) (lf 129207314784459)) (node (lf 8523817079) (lf 101165807894560) (lf 8523817079) (lf 8523817079)) (lf 125351036895243)) (node (node (lf 88859811084653856798556166) (lf 9150539918246993887276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966907031) (lf 1117009264277127252) (lf 14966907031) (lf 14966907031)) (lf 3260681) (lf 8634031073187070640152))) (node (node (node (lf 1409392645) (lf 123158187999296) (lf 1409392645) (lf 1409392645)) (node (lf 12886417560) (lf 123153758814260) (lf 12886417560) (lf 12886417560)) (node (lf 15772475619) (lf 134701180911652) (lf 15772475619) (lf 15772475619)) (lf 3211601)) (node (node (lf 7748434236364146507923) (lf 119852807651368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 117111478853827) (lf 8486367067296275890234) (lf 117111478853827) (lf 117111478853827)) (node (lf 69826438324271) (lf 828753600028393480) (lf 69826438324271) (lf 69826438324271)) (lf 3408255)) (node (node (lf 6375858207) (lf 981879282806980652) (lf 6375858207) (lf 6375858207)) (node (lf 121509793800333) (lf 1117015866312949856) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905708437688) (lf 90166933520420) (lf 136905708437688) (lf 136905708437688)) (lf 10200989720)) (node (node (lf 1400875) (lf 8634112148975479734316) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 8634112177562782056544) (lf 51133398278219) (lf 51133398278219)) (lf 3211543) (lf 1638440))) (node (node (node (lf 188423) (lf 123158993305676) (lf 188423) (lf 188423)) (node (lf 102816351084699) (lf 109964048203830) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076771388835266596) (lf 134702523826218) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473755)) (node (node (lf 10256524826167014998022) (lf 864793387331960872) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7822338331541218279556) (lf 1008908579568877626) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 974931) (lf 828753600296828940) (lf 974931) (lf 974931)) (lf 15033171975)) (node (node (lf 6644080675) (lf 7527109346167288709164) (lf 6644080675) (lf 6644080675)) (node (lf 6107603027) (lf 9150593979034708475980) (lf 6107603027) (lf 6107603027)) (node (lf 2105589) (lf 909820590197129258) (lf 2105589) (lf 2105589)) (lf 1008889885857480728)) (node (node (lf 26941055131685) (lf 864793387331960884) (lf 26941055131685) (lf 26941055131685)) (node (lf 9224371956382669815962) (lf 134699301928968) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309863) (lf 116559775957036))) (node (node (node (lf 614411) (lf 128657491050586) (lf 614411) (lf 614411)) (node (lf 12886466746) (lf 13422805046) (lf 12886466746) (lf 12886466746)) (node (lf 1108012517094375590) (lf 1130514569895690302) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359083)) (node (node (lf 84122774184073) (lf 1026932871938015272) (lf 84122774184073) (lf 84122774184073)) (node (lf 13490503876) (lf 8043735284817523802176) (lf 13490503876) (lf 13490503876)) (node (lf 2023603) (lf 101165002719252) (lf 2023603) (lf 2023603)) (lf 94561624227851)) (node (node (lf 55528357437477) (lf 1035937877001551916) (lf 55528357437477) (lf 55528357437477)) (node (lf 51133264076869) (lf 9150566961834990714964) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105537) (lf 12348751952) (lf 2105537) (lf 2105537)) (lf 1116976278525100056)) (node (node (lf 846771849111306380) (lf 105561572507700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 69825498701915) (lf 1130496974890811412) (lf 69825498701915) (lf 69825498701915)) (lf 3473717) (lf 15301640244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116560715481146) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959873587) (lf 1053958868151468084) (lf 3959873587) (lf 3959873587)) (node (lf 123709958095008) (lf 137999044902938) (lf 123709958095008) (lf 123709958095008)) (lf 3342661)) (node (node (lf 1204243) (lf 918828887084204072) (lf 1204243) (lf 1204243)) (node (lf 5570617411) (lf 1035951066443415606) (lf 5570617411) (lf 5570617411)) (node (lf 1126030764498763978) (lf 138004682096720) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3539321)) (node (node (lf 14631002258) (lf 1117018059967332392) (lf 14631002258) (lf 14631002258)) (node (lf 1053962173263995074) (lf 954875284611039308) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8523800631) (lf 87967910264864) (lf 8523800631) (lf 8523800631)) (lf 1026922976333217803)) (node (node (lf 1884327) (lf 8486484153190006341676) (lf 1884327) (lf 1884327)) (node (lf 135254024700054) (lf 1008926171754922074) (lf 135254024700054) (lf 135254024700054)) (lf 3244301) (lf 8486511163792654336024))) (node (node (node (lf 4630814725) (lf 136352327729216) (lf 4630814725) (lf 4630814725)) (node (lf 136352328261784) (lf 125352782102580) (lf 136352328261784) (lf 136352328261784)) (node (lf 15772442787) (lf 1130534359360454692) (lf 15772442787) (lf 15772442787)) (lf 3277139)) (node (node (lf 46732801122309) (lf 8456142888) (lf 46732801122309) (lf 46732801122309)) (node (lf 125908377182403) (lf 8412634134196832010298) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040943847) (lf 792708307113869320) (lf 16040943847) (lf 16040943847)) (lf 3539327)) (node (node (lf 53330676293649) (lf 1116987273641361452) (lf 53330676293649) (lf 53330676293649)) (node (lf 120960037978252) (lf 136352864649336) (lf 120960037978252) (lf 120960037978252)) (node (lf 1007707) (lf 792724800862027814) (lf 1007707) (lf 1007707)) (lf 116558433779736)) (node (node (lf 90068884532267570048622602) (lf 1053936879261270060) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 104576584825608357357961290) (lf 1117015861346893920) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326231) (lf 15033172008))) (node (node (node (lf 79790579942186610048679940) (lf 136353133035596) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 9224218816401005428890) (lf 1026926274868150326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1099004218327990436) (lf 134701583564842) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3277151)) (node (node (lf 1253401) (lf 1116994970222805032) (lf 1253401) (lf 1253401)) (node (lf 8412670172896167501956) (lf 1035930177333149754) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1007667) (lf 101164465651724) (lf 1007667) (lf 1007667)) (lf 15704342539)) (node (node (lf 12013838499) (lf 837764097147093036) (lf 12013838499) (lf 12013838499)) (node (lf 14698586323) (lf 9150611993433217990732) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 104465953325118) (lf 2007229) (lf 2007229)) (lf 7527046284777389129752)) (node (node (lf 11068532859376786292772) (lf 1026922976333217844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6241869901) (lf 1130494775330652172) (lf 6241869901) (lf 6241869901)) (lf 3309867) (lf 126455380754476))) (node (node (node (lf 81000834017446539126980612) (lf 126458870415456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 175926223028272) (lf 1035940071326974006) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273498665) (lf 138001460822078) (lf 57731273498665) (lf 57731273498665)) (lf 3539307)) (node (node (lf 88520954912905) (lf 1008922871206674472) (lf 88520954912905) (lf 88520954912905)) (node (lf 13490503816) (lf 8634031095177303195712) (lf 13490503816) (lf 13490503816)) (node (lf 1859795) (lf 828750302432985110) (lf 1859795) (lf 1859795)) (lf 1026915279751708683)) (node (node (lf 88255274378863047984037892) (lf 8043699245025388494892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102762974726248130400632900) (lf 8634085149367948017748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3260675) (lf 12348883032) (lf 3260675) (lf 3260675)) (lf 9150449835259330035736)) (node (node (lf 7449485359) (lf 123158724870196) (lf 7449485359) (lf 7449485359)) (node (lf 1576312652513886238) (lf 134702523662358) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3424567) (lf 1032244)))) (node (node (node (node (lf 1335443) (lf 126456320278586) (lf 1335443) (lf 1335443)) (node (lf 1387172460461703204) (lf 1026940568519524404) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1859683) (lf 134700912672800) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 1812127763) (lf 1035922479140667432) (lf 1812127763) (lf 1812127763)) (node (lf 15235326147) (lf 1053967664244621366) (lf 15235326147) (lf 15235326147)) (node (lf 7315742821) (lf 828744803935240200) (lf 7315742821) (lf 7315742821)) (lf 3391869)) (node (node (lf 2214846487) (lf 1117021358502264872) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 981901280421822548) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023655) (lf 747687705076613156) (lf 2023655) (lf 2023655)) (lf 1026932871938015243)) (node (node (lf 57727112241189) (lf 8486511174787770613804) (lf 57727112241189) (lf 57727112241189)) (node (lf 53332287332377) (lf 8634112174264247173210) (lf 53332287332377) (lf 53332287332377)) (lf 3211535) (lf 1035911485635477528))) (node (node (node (lf 13221568645) (lf 15034024032) (lf 13221568645) (lf 13221568645)) (node (lf 11585104751532957909034) (lf 128651317035060) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 59930162520101) (lf 138001058676774) (lf 59930162520101) (lf 59930162520101)) (lf 3539285)) (node (node (lf 83572884127876) (lf 116553870131240) (lf 83572884127876) (lf 83572884127876)) (node (lf 125908377215173) (lf 954865384040333370) (lf 125908377215173) (lf 125908377215173)) (node (lf 2097390) (lf 101164197412872) (lf 2097390) (lf 2097390)) (lf 442379)) (node (node (lf 123708011454617) (lf 109962705944620) (lf 123708011454617) (lf 123708011454617)) (node (lf 1827015) (lf 8486457149184428113996) (lf 1827015) (lf 1827015)) (node (lf 2056379) (lf 909828290939273254) (lf 2056379) (lf 2056379)) (lf 126454038577176)) (node (node (lf 129205167038635) (lf 13422215220) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510733439179) (lf 9150639028225121796196) (lf 121510733439179) (lf 121510733439179)) (lf 3293467) (lf 16643981352))) (node (node (node (lf 9740061028098951421958) (lf 125358553464916) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12953559213) (lf 112163608428598) (lf 12953559213) (lf 12953559213)) (node (lf 61029942616103) (lf 138000521101360) (lf 61029942616103) (lf 61029942616103)) (lf 3391845)) (node (node (lf 18143619768329) (lf 1035933474257109032) (lf 18143619768329) (lf 18143619768329)) (node (lf 13490512067) (lf 954873085050912832) (lf 13490512067) (lf 13490512067)) (node (lf 111830139851395718072385586) (lf 828744804740546580) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3624206347)) (node (node (lf 15235080355) (lf 8265006130714777223212) (lf 15235080355) (lf 15235080355)) (node (lf 1728707) (lf 1035940072937799756) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 909834889216999492) (lf 69826438225983) (lf 69826438225983)) (lf 109961363750936)) (node (node (lf 97318390292621) (lf 102263037575220) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101305051) (lf 1103490769752735756) (lf 15101305051) (lf 15101305051)) (lf 3178801) (lf 442420))) (node (node (node (lf 112161729912964) (lf 126459138850916) (lf 112161729912964) (lf 112161729912964)) (node (lf 106115691389089) (lf 981901273039798326) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030211084387) (lf 1130525565414785092) (lf 61030211084387) (lf 61030211084387)) (lf 3342703)) (node (node (lf 720660063086346376) (lf 1117009263874179112) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 58829979607107) (lf 8412724209487914467392) (lf 58829979607107) (lf 58829979607107)) (node (lf 991349) (lf 101165136805910) (lf 991349) (lf 991349)) (lf 119852807651339)) (node (node (lf 125355869642914) (lf 8633995055385167888428) (lf 125355869642914) (lf 125355869642914)) (node (lf 121510330671253) (lf 8634103163766457532500) (lf 121510330671253) (lf 121510330671253)) (node (lf 3416479) (lf 108858631192646) (lf 3416479) (lf 3416479)) (lf 1053952274168889368)) (node (node (lf 4228243495) (lf 13422805044) (lf 4228243495) (lf 4228243495)) (node (lf 1843423) (lf 134700241584150) (lf 1843423) (lf 1843423)) (lf 3440955) (lf 13690830902))))) (node (node (node (node (node (lf 155653) (lf 15435874358) (lf 155653) (lf 155653)) (node (lf 35737416605737) (lf 1053954470104891444) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690018385) (lf 1130500273828397082) (lf 53332690018385) (lf 53332690018385)) (lf 3408193)) (node (node (lf 2214731789) (lf 136354877866086) (lf 2214731789) (lf 2214731789)) (node (lf 9445602264933595545760) (lf 116556688949302) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 109412288176133265261609034) (lf 1130534361642156102) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3252619)) (node (node (lf 50031738740763) (lf 119855223881768) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758980291) (lf 8634103152771341254720) (lf 13758980291) (lf 13758980291)) (node (lf 2007269) (lf 828753601639006240) (lf 2007269) (lf 2007269)) (lf 112155286749195)) (node (node (lf 30239321546787) (lf 8412670155297269645356) (lf 30239321546787) (lf 30239321546787)) (node (lf 1098999269653250196) (lf 1035944470984310868) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178761) (lf 9150503878454858579992))) (node (node (node (lf 1409359877) (lf 112163071557696) (lf 1409359877) (lf 1409359877)) (node (lf 11437512784544503578662) (lf 1035951066443415604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772459235) (lf 1130512369127571492) (lf 15772459235) (lf 15772459235)) (lf 3457357)) (node (node (lf 14161191059) (lf 105557411659816) (lf 14161191059) (lf 14161191059)) (node (lf 55531042086981) (lf 900825491073138746) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315497005) (lf 738665111585325064) (lf 7315497005) (lf 7315497005)) (lf 3539325)) (node (node (lf 6375596059) (lf 109962705928236) (lf 6375596059) (lf 6375596059)) (node (lf 100344827939107644646129676) (lf 116561655349332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1693419988130267224) (lf 101166076461092) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 10200875032)) (node (node (lf 57727649128485) (lf 8634103141776224976940) (lf 57727649128485) (lf 57727649128485)) (node (lf 1549304248956297240) (lf 8634103170363527299168) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3227925) (lf 442408))) (node (node (node (lf 13221666949) (lf 1638526) (lf 13221666949) (lf 13221666949)) (node (lf 103916399583387) (lf 1008908577555300406) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280644) (lf 137999850012710) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359067)) (node (node (lf 116558434312324) (lf 128649974431784) (lf 116558434312324) (lf 116558434312324)) (node (lf 125907840311429) (lf 9150566947541339553850) (lf 125907840311429) (lf 125907840311429)) (node (lf 958515) (lf 7305604284502109274124) (lf 958515) (lf 958515)) (lf 14227767307)) (node (node (lf 1335331) (lf 1116987273641377836) (lf 1335331) (lf 1335331)) (node (lf 1513262256791060496) (lf 9150566957436944203852) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1711434936395595868) (lf 1071957877524906022) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 109961363652632)) (node (node (lf 1053944578930204834) (lf 126450682740788) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9224371956933029675210) (lf 1103469878763061256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195173) (lf 105564659515436))) (node (node (node (lf 106507) (lf 123159932829786) (lf 106507) (lf 106507)) (node (lf 69823216705591) (lf 126457259802678) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214755541699262988326) (lf 16443179112) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424615)) (node (node (lf 48929945329673) (lf 136352864600104) (lf 48929945329673) (lf 48929945329673)) (node (lf 15503777987) (lf 8412634137495366893632) (lf 15503777987) (lf 15503777987)) (node (lf 2056439) (lf 855785094202769428) (lf 2056439) (lf 2056439)) (lf 123151745089547)) (node (node (lf 29139809902627) (lf 918844286689706028) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933972369429) (lf 8412697198885266473044) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249018081) (lf 111063023091786) (lf 17249018081) (lf 17249018081)) (lf 1035911484024455192)) (node (node (lf 103915728511117) (lf 1026926274868150324) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832804045) (lf 1130525561656688652) (lf 14832804045) (lf 14832804045)) (lf 3375413) (lf 14227767348)))) (node (node (node (node (lf 548875) (lf 105565599039546) (lf 548875) (lf 548875)) (node (lf 1466419) (lf 1008922871206674484) (lf 1466419) (lf 1466419)) (node (lf 53332555800609) (lf 1130514567479771162) (lf 53332555800609) (lf 53332555800609)) (lf 3178821)) (node (node (lf 5435957257) (lf 16644030584) (lf 5435957257) (lf 5435957257)) (node (lf 5033730115) (lf 1117012562409111606) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176132714901618730) (lf 138003608223824) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3449251)) (node (node (lf 85232590957989897410068490) (lf 123153758814248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15772246211) (lf 1035933475868033088) (lf 15772246211) (lf 15772246211)) (node (lf 8121147495) (lf 101165808025632) (lf 8121147495) (lf 8121147495)) (lf 8456159243)) (node (node (lf 1368226) (lf 954857687458938924) (lf 1368226) (lf 1368226)) (node (lf 135254830104774) (lf 8412724223781565628506) (lf 135254830104774) (lf 135254830104774)) (lf 3326217) (lf 954846692342661144))) (node (node (node (lf 4630618117) (lf 125357211287616) (lf 4630618117) (lf 4630618117)) (node (lf 16644571321) (lf 1035953265466703924) (lf 16644571321) (lf 16644571321)) (node (lf 15504007363) (lf 1130525563267301412) (lf 15504007363) (lf 15504007363)) (lf 3244369)) (node (node (lf 1220629) (lf 123151745187880) (lf 1220629) (lf 1220629)) (node (lf 125907571876035) (lf 9150449853951027707962) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438291503) (lf 747672310840082440) (lf 69826438291503) (lf 69826438291503)) (lf 3441023)) (node (node (lf 1318945) (lf 1008900880973856812) (lf 1318945) (lf 1318945)) (node (lf 120960038027460) (lf 123158725116000) (lf 120960038027460) (lf 120960038027460)) (node (lf 140754200461496) (lf 828755801064947750) (lf 140754200461496) (lf 140754200461496)) (lf 102264782405656)) (node (node (lf 58827831877675) (lf 9150620983040286703660) (lf 58827831877675) (lf 58827831877675)) (node (lf 51133398278171) (lf 9150621011627589025888) (lf 51133398278171) (lf 51133398278171)) (lf 3227927) (lf 13690830888))) (node (node (node (lf 319495) (lf 125358016593996) (lf 319495) (lf 319495)) (node (lf 9224227824150620029098) (lf 918839882200645686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304034852) (lf 1130507971483648042) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490139)) (node (node (lf 10256632915856606773254) (lf 1026922976333217832) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412634141899923931268) (lf 8486529196882861523002) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 974899) (lf 855785093665898508) (lf 974899) (lf 974899)) (lf 15033171979)) (node (node (lf 2886000675) (lf 8412553061706957799468) (lf 2886000675) (lf 2886000675)) (node (lf 5704933443) (lf 1008918475173527628) (lf 5704933443) (lf 5704933443)) (node (lf 2105565) (lf 101166881767472) (lf 2105565) (lf 2105565)) (lf 1026904284635398168)) (node (node (lf 24741897609229) (lf 954865381221548084) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810525) (lf 134699302060040) (lf 1810525) (lf 1810525)) (lf 3326247) (lf 119858310889516))) (node (node (node (lf 1155085) (lf 136354072559706) (lf 1155085) (lf 1155085)) (node (lf 1573055) (lf 954875276826345526) (lf 1573055) (lf 1573055)) (node (lf 1108016365720617126) (lf 138001460625470) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391851)) (node (node (lf 88520954929289) (lf 1035940071326973992) (lf 88520954929289) (lf 88520954929289)) (node (lf 110514207752328) (lf 8265096213702441074752) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056419) (lf 1071957876316946452) (lf 2056419) (lf 2056419)) (lf 109962705862667)) (node (node (lf 55528894308389) (lf 1053952275511066668) (lf 55528894308389) (lf 55528894308389)) (node (lf 51133264076821) (lf 981901275455766612) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248821441) (lf 122058139484240) (lf 17248821441) (lf 17248821441)) (lf 900822190256504856)) (node (node (lf 846773498580074636) (lf 112163608428596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53332690034719) (lf 134702523645972) (lf 53332690034719) (lf 53332690034719)) (lf 3522869) (lf 15435874356)))) (node (node (node (node (lf 1204357) (lf 119859250413626) (lf 1204357) (lf 1204357)) (node (lf 12550824099) (lf 1117009263874179124) (lf 12550824099) (lf 12550824099)) (node (lf 1153045214564941984) (lf 134702523744288) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162439)) (node (node (lf 1543675923) (lf 954857684640038952) (lf 1543675923) (lf 1543675923)) (node (lf 13356277955) (lf 1117015860944044086) (lf 13356277955) (lf 13356277955)) (node (lf 1126030764498763946) (lf 16442523736) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3187075)) (node (node (lf 14631256219) (lf 125352782102568) (lf 14631256219) (lf 14631256219)) (node (lf 1679437) (lf 1008918480139583564) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 6494001601647080685604) (lf 7986798647) (lf 7986798647)) (lf 1116994970222804999)) (node (node (lf 15436406946) (lf 9150566939844758159404) (lf 15436406946) (lf 15436406946)) (node (lf 135254830006422) (lf 8634103167064992415834) (lf 135254830006422) (lf 135254830006422)) (lf 3293453) (lf 9150593950447406153752))) (node (node (node (lf 9463472261) (lf 12885934144) (lf 9463472261) (lf 9463472261)) (node (lf 1531963) (lf 1117019159478976564) (lf 1531963) (lf 1531963)) (node (lf 8634112179769926238370) (lf 1130496976098770982) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391829)) (node (node (lf 10182981044251920580612) (lf 102258474139688) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 117111747322053) (lf 8633995063081749282874) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958123) (lf 792708308187611144) (lf 1958123) (lf 1958123)) (lf 327691)) (node (node (lf 10625756950164884619280) (lf 94566456131628) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1663175) (lf 8043735291414593568844) (lf 1663175) (lf 1663175)) (node (lf 1007675) (lf 855785095410728998) (lf 1007675) (lf 1007675)) (lf 119856968712216)) (node (node (lf 90068884532267569981440010) (lf 1116987274044571692) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 104576584825608357357961242) (lf 8634112179761805312100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195163) (lf 15301640232))) (node (node (node (lf 9739988966106397196292) (lf 13691240524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9224227823600260169882) (lf 1035933474257109046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134155788124324) (lf 138000118448170) (lf 134155788124324) (lf 134155788124324)) (lf 3318163)) (node (node (lf 18143619768341) (lf 102263037575208) (lf 18143619768341) (lf 18143619768341)) (node (lf 1630279) (lf 9150639005135377612858) (lf 1630279) (lf 1630279)) (node (lf 811091) (lf 101164465717260) (lf 811091) (lf 811091)) (lf 16643981323)) (node (node (lf 15235063971) (lf 900825490133614636) (lf 15235063971) (lf 15235063971)) (node (lf 14295916739) (lf 1026932873683042380) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 104465953390654) (lf 1810621) (lf 1810621)) (lf 7822194189957278826520)) (node (node (lf 11068532857727317475340) (lf 1035930175722176564) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510321749) (lf 134702523580428) (lf 6510321749) (lf 6510321749)) (lf 3326251) (lf 128654404042796))) (node (node (node (lf 112711552835717) (lf 128657893703776) (lf 112711552835717) (lf 112711552835717)) (node (lf 175926223028256) (lf 1053954470104891446) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500754985) (lf 1130534361105285182) (lf 66527500754985) (lf 66527500754985)) (lf 3211631)) (node (node (lf 101715631349909) (lf 1026937269984591912) (lf 101715631349909) (lf 101715631349909)) (node (lf 13490487432) (lf 9150539929242110165056) (lf 13490487432) (lf 13490487432)) (node (lf 1859763) (lf 7010483406417541988374) (lf 1859763) (lf 1859763)) (lf 3624304651)) (node (node (lf 125905692565667) (lf 8265060173910305767468) (lf 125905692565667) (lf 125905692565667)) (node (lf 102762974726248130400632852) (lf 9150593983432754987092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293443) (lf 122058139566174) (lf 3293443) (lf 3293443)) (lf 954873082366558232)) (node (node (lf 3154468903) (lf 125357748158516) (lf 3154468903) (lf 3154468903)) (node (lf 1576329145188302878) (lf 1130512368188047382) (lf 1576329145188302878) (lf 1576329145188302878)) (lf 3522871) (lf 12482723894)))) (node (node (node (node (lf 1597587) (lf 128655343566906) (lf 1597587) (lf 1597587)) (node (lf 1387172460461703188) (lf 1035947767908483124) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6913040483) (lf 1103475378200330276) (lf 6913040483) (lf 6913040483)) (lf 3342663)) (node (node (lf 5570256915) (lf 1053936877918584872) (lf 5570256915) (lf 5570256915)) (node (lf 14161633475) (lf 1117018059967332406) (lf 14161633475) (lf 14161633475)) (node (lf 7315742797) (lf 828750301493461000) (lf 7315742797) (lf 7315742797)) (lf 3416479)) (node (node (lf 4228128799) (lf 128651317035048) (lf 4228128799) (lf 4228128799)) (node (lf 44535388872717) (lf 1008922878186094676) (lf 44535388872717) (lf 44535388872717)) (node (lf 2039929) (lf 792723700276658212) (lf 2039929) (lf 2039929)) (lf 1026937269984591883)) (node (node (lf 26940786663433) (lf 8634085127377715462188) (lf 26940786663433) (lf 26940786663433)) (node (lf 66526426865689) (lf 9150621008329054142554) (lf 66526426865689) (lf 66526426865689)) (lf 3244303) (lf 9150638986443679940632))) (node (node (node (lf 10000375941) (lf 15302459492) (lf 10000375941) (lf 10000375941)) (node (lf 11585104751532957909018) (lf 136347898544180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930430971973) (lf 1130507971215212582) (lf 59930430971973) (lf 59930430971973)) (lf 3178841)) (node (node (lf 954846693886673028) (lf 119852807667752) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 117111478853765) (lf 8265123232001670463546) (lf 117111478853765) (lf 117111478853765)) (node (lf 17181819056) (lf 74773770731528) (lf 17181819056) (lf 17181819056)) (lf 12482723847)) (node (node (lf 12886220952) (lf 918828887084285996) (lf 12886220952) (lf 12886220952)) (node (lf 1958087) (lf 8634031101774372962380) (lf 1958087) (lf 1958087)) (node (lf 1007725) (lf 101166210482214) (lf 1007725) (lf 1007725)) (lf 128653061865496)) (node (node (lf 129205167022243) (lf 116553870131252) (lf 129205167022243) (lf 129205167022243)) (node (lf 121510733373595) (lf 1053967665586847844) (lf 121510733373595) (lf 121510733373595)) (lf 3178785) (lf 1032232))) (node (node (node (lf 10201669764) (lf 126458065109076) (lf 10201669764) (lf 10201669764)) (node (lf 1564735) (lf 116561655005238) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 134701986414640) (lf 57731273252903) (lf 57731273252903)) (lf 3424613)) (node (node (lf 48930482233367) (lf 1116998268757737512) (lf 48930482233367) (lf 48930482233367)) (node (lf 13490512067) (lf 1008916280579457088) (lf 13490512067) (lf 13490512067)) (node (lf 2023669) (lf 828750302298767380) (lf 2023669) (lf 2023669)) (lf 102258474024971)) (node (node (lf 12013887651) (lf 8412580083304722071596) (lf 12013887651) (lf 12013887651)) (node (lf 1728659) (lf 9150639015030982262860) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529118) (lf 107764488208452) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 954846689523826712)) (node (node (lf 103915460059301) (lf 109964048203828) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832853205) (lf 1130512367516958732) (lf 14832853205) (lf 14832853205)) (lf 3211569) (lf 12482723892))) (node (node (node (lf 112161729912964) (lf 128658162139236) (lf 112161729912964) (lf 112161729912964)) (node (lf 106115691323553) (lf 1008922871206674486) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030211084363) (lf 134703328591940) (lf 61030211084363) (lf 61030211084363)) (lf 3482023)) (node (node (lf 828750302635278484) (lf 116556688949288) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12175256454401242972170) (lf 8486511185782886891584) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 958565) (lf 7010483408616565243930) (lf 958565) (lf 958565)) (lf 123151745187847)) (node (node (lf 125355399856260) (lf 9150503889449974857772) (lf 125355399856260) (lf 125355399856260)) (node (lf 1098999269653364932) (lf 9150611997831264501844) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3449251) (lf 111057654448202) (lf 3449251) (lf 3449251)) (lf 1117002668952191000)) (node (node (lf 7449468967) (lf 954875276826345524) (lf 7449468967) (lf 7449468967)) (node (lf 1827035) (lf 1130534358420930582) (lf 1827035) (lf 1827035)) (lf 3473723) (lf 14227767350))))) (node (node (node (node (node (lf 548869) (lf 15704342582) (lf 548869) (lf 548869)) (node (lf 11215841098488869093392) (lf 1117004865827602484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332690018337) (lf 1130507970409906202) (lf 53332690018337) (lf 53332690018337)) (lf 3440961)) (node (node (lf 5435957261) (lf 15436071014) (lf 5435957261) (lf 5435957261)) (node (lf 9445602264933595480224) (lf 1008926169741606966) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 109412288176133265261609002) (lf 134703731048522) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375481)) (node (node (lf 50031738707987) (lf 1026943867054456872) (lf 50031738707987) (lf 50031738707987)) (node (lf 14698520779) (lf 9150611986836148224064) (lf 14698520779) (lf 14698520779)) (node (lf 2007253) (lf 855785095008075808) (lf 2007253) (lf 2007253)) (lf 116553870131211)) (node (node (lf 56628540153895) (lf 8486457131592242069548) (lf 56628540153895) (lf 56628540153895)) (node (lf 14967005383) (lf 9150639019429028773972) (lf 14967005383) (lf 14967005383)) (lf 3211529) (lf 8412670144302153367576))) (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (node (lf 11437512784544503578646) (lf 1053965465221333044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789635) (lf 1103492970386636836) (lf 15369789635) (lf 15369789635)) (lf 3490125)) (node (node (lf 10403111059) (lf 112155286732840) (lf 10403111059) (lf 10403111059)) (node (lf 11953868503918561476612) (lf 7822284280641524072506) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1957999) (lf 738665112659066888) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 4228112407) (lf 918828887084269612) (lf 4228112407) (lf 4228112407)) (node (lf 121509793849541) (lf 1026943873765376096) (lf 121509793849541) (lf 121509793849541)) (node (lf 140754200477940) (lf 909817290588504100) (lf 140754200477940) (lf 140754200477940)) (lf 94568200896536)) (node (node (lf 57727112224777) (lf 9150611975841031946284) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794139) (lf 9150612004428334268512) (lf 1794139) (lf 1794139)) (lf 3277077) (lf 12482723880))) (node (node (node (lf 13221798021) (lf 116561923440716) (lf 13221798021) (lf 13221798021)) (node (lf 105015911276715) (lf 1035930175722176566) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678076773038304280612) (lf 1130525563401519142) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391835)) (node (node (lf 1237015) (lf 136347495350312) (lf 1237015) (lf 1237015)) (node (lf 125908377182341) (lf 981886981804605498) (lf 125908377182341) (lf 125908377182341)) (node (lf 1007735) (lf 8781343810401557757964) (lf 1007735) (lf 1007735)) (lf 14630469639)) (node (node (lf 2617548835) (lf 94566456148012) (lf 2617548835) (lf 2617548835)) (node (lf 184724396580880) (lf 8412724216084984234060) (lf 184724396580880) (lf 184724396580880)) (node (lf 2105595) (lf 91266445148198) (lf 2105595) (lf 2105595)) (lf 954846689523728408)) (node (node (lf 128655344099490) (lf 136347495350324) (lf 128655344099490) (lf 128655344099490)) (node (lf 9224371956933029675162) (lf 134702523547656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227941) (lf 13423181868))) (node (node (node (lf 221195) (lf 125358956118106) (lf 221195) (lf 221195)) (node (lf 69823216672815) (lf 128656283090998) (lf 69823216672815) (lf 69823216672815)) (node (lf 1108016365720846534) (lf 12349038696) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457383)) (node (node (lf 48930482233353) (lf 954875276826345512) (lf 48930482233353) (lf 48930482233353)) (node (lf 1892551) (lf 8486421113790339317824) (lf 1892551) (lf 1892551)) (node (lf 2023651) (lf 101165002588180) (lf 2023651) (lf 2023651)) (lf 8456044555)) (node (node (lf 55528894275619) (lf 954873083708735532) (lf 55528894275619) (lf 55528894275619)) (node (lf 51132995625029) (lf 8486484175180238897236) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018049) (lf 111063023157322) (lf 17249018049) (lf 17249018049)) (lf 1116976278525083672)) (node (node (lf 846773498580123812) (lf 1035933474257109044) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1008927827197329612) (lf 1103469879568367636) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3391797) (lf 14630469684)))) (node (node (node (node (lf 548883) (lf 13423296570) (lf 548883) (lf 548883)) (node (lf 3691421747) (lf 1026937269984591924) (lf 3691421747) (lf 3691421747)) (node (lf 53332287299617) (lf 137999044706330) (lf 53332287299617) (lf 53332287299617)) (lf 3227973)) (node (node (lf 3288604689) (lf 94561490010152) (lf 3288604689) (lf 3288604689)) (node (lf 5570601027) (lf 119855223881782) (lf 5570601027) (lf 5570601027)) (node (lf 131407411765419) (lf 16442523728) (lf 131407411765419) (lf 131407411765419)) (lf 3473785)) (node (node (lf 120409073868947) (lf 1035953265466703912) (lf 120409073868947) (lf 120409073868947)) (node (lf 15772377291) (lf 9150639008433912496192) (lf 15772377291) (lf 15772377291)) (node (lf 8121147447) (lf 999887084515360800) (lf 8121147447) (lf 8121147447)) (lf 1008908577555300359)) (node (node (lf 15436406946) (lf 8265123224305089069100) (lf 15436406946) (lf 15436406946)) (node (lf 122059885166742) (lf 8486511200076538052698) (lf 122059885166742) (lf 122059885166742)) (lf 3178765) (lf 9150566928849641881624))) (node (node (node (lf 2483200005) (lf 126456722931776) (lf 2483200005) (lf 2483200005)) (node (lf 16644513944) (lf 1053967664244621364) (lf 16644513944) (lf 16644513944)) (node (lf 15504007331) (lf 134701181108260) (lf 15504007331) (lf 15504007331)) (lf 3260753)) (node (node (lf 46732801122323) (lf 126450682724392) (lf 46732801122323) (lf 46732801122323)) (node (lf 117111747289283) (lf 981894682412531770) (lf 117111747289283) (lf 117111747289283)) (node (lf 1648378493627318318) (lf 747672311913824264) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3473791)) (node (node (lf 53330676293663) (lf 1026915279751774252) (lf 53330676293663) (lf 53330676293663)) (node (lf 112713499443340) (lf 1117018065336205412) (lf 112713499443340) (lf 112713499443340)) (node (lf 1040507) (lf 828759099599880230) (lf 1040507) (lf 1040507)) (lf 13423018008)) (node (node (lf 90067113590792198824411146) (lf 1035922480751755308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232909905947) (lf 1035951068054077536) (lf 52232909905947) (lf 52232909905947)) (lf 3277079) (lf 14227767336))) (node (node (node (lf 581639) (lf 126457528238156) (lf 581639) (lf 581639)) (node (lf 9224227824150620029082) (lf 954868679756480566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134155788370116) (lf 1130512369530224682) (lf 134155788370116) (lf 134155788370116)) (lf 3162463)) (node (node (lf 10268893331) (lf 1035930175722176552) (lf 10268893331) (lf 10268893331)) (node (lf 8412670170696942895236) (lf 9150611983537613340730) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1007715) (lf 882806691430170636) (lf 1007715) (lf 1007715)) (lf 15301640203)) (node (node (lf 11208532131) (lf 8633913990591875072044) (lf 11208532131) (lf 11208532131)) (node (lf 12470404363979179180050) (lf 8486529206778466173004) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2105533) (lf 891817192172601406) (lf 2105533) (lf 2105533)) (lf 1035911484024356888)) (node (node (lf 59926403915789) (lf 981886979388424244) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510321755) (lf 1130488178260787212) (lf 6510321755) (lf 6510321755)) (lf 3195179) (lf 123156845821996))) (node (node (node (lf 9887652990688889487364) (lf 14630764634) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1564858) (lf 1008918473160097846) (lf 1564858) (lf 1564858)) (node (lf 9076870067985174806694) (lf 1130525565012131902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441003)) (node (node (lf 101715631349911) (lf 1053954470104891432) (lf 101715631349911) (lf 101715631349911)) (node (lf 110514207752328) (lf 8412670166292385923136) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056403) (lf 5903651740395191353366) (lf 2056403) (lf 2056403)) (lf 954857684640038923)) (node (node (lf 55528894341157) (lf 1117002670294368300) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933972254741) (lf 8412724220483030745172) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 12348883024) (lf 3195139) (lf 3195139)) (lf 7822257240352062128152)) (node (node (lf 3288719403) (lf 116561655005236) (lf 3288719403) (lf 3288719403)) (node (lf 69825498701855) (lf 1130512368053829652) (lf 69825498701855) (lf 69825498701855)) (lf 3359031) (lf 15704342580)))) (node (node (node (node (lf 1335429) (lf 123157785346106) (lf 1335429) (lf 1335429)) (node (lf 12550824083) (lf 116556688949300) (lf 12550824083) (lf 12550824083)) (node (lf 140752589668512) (lf 138001058627616) (lf 140752589668512) (lf 140752589668512)) (lf 3211591)) (node (node (lf 1812111379) (lf 1008900880973791272) (lf 1812111379) (lf 1812111379)) (node (lf 13624713411) (lf 123153758814262) (lf 13624713411) (lf 13624713411)) (node (lf 1126030764498567338) (lf 134705073422430) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3219847)) (node (node (lf 119859250946194) (lf 1053968763756265512) (lf 119859250946194) (lf 119859250946194)) (node (lf 44535388921925) (lf 1035940077903855692) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 828753601907441700) (lf 16712130791) (lf 16712130791)) (lf 102263037575179)) (node (node (lf 26940786663461) (lf 981879285223211052) (lf 26940786663461) (lf 26940786663461)) (node (lf 1108007568218308758) (lf 9150612001129799385178) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326221) (lf 8486529178191163850776))) (node (node (node (lf 10000343173) (lf 13691846732) (lf 10000343173) (lf 10000343173)) (node (lf 34638576115739) (lf 126452293746740) (lf 34638576115739) (lf 34638576115739)) (node (lf 1876069) (lf 134702523793446) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 117108257235091) (lf 105557411676200) (lf 117108257235091) (lf 117108257235091)) (node (lf 125907840344261) (lf 9150503897146556252218) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958119) (lf 855785093397463048) (lf 1958119) (lf 1958119)) (lf 11543085067)) (node (node (lf 87046201075363972919787536) (lf 837764092583657516) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1827019) (lf 8265096220299510841420) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 882806693175001126) (lf 2056427) (lf 2056427)) (lf 123155503644696)) (node (node (lf 102815948431523) (lf 102258474139700) (lf 102815948431523) (lf 102815948431523)) (node (lf 104576584825608357357895706) (lf 9150621013826612281444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244315) (lf 15435874344))) (node (node (node (lf 9740061023700435124228) (lf 119860995244116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953559227) (lf 1116998268757737526) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 1130525563669954602) (lf 1892455) (lf 1892455)) (lf 3342687)) (node (node (lf 13745439023113) (lf 1008911876090232872) (lf 13745439023113) (lf 13745439023113)) (node (lf 179225160597510) (lf 1053944575842664506) (lf 179225160597510) (lf 179225160597510)) (node (lf 811059) (lf 101164465848332) (lf 811059) (lf 811059)) (lf 1032203)) (node (node (lf 11476983971) (lf 7822284272944942678060) (lf 11476983971) (lf 11476983971)) (node (lf 14295916691) (lf 8634112166567665778764) (lf 14295916691) (lf 14295916691)) (node (lf 1153058959936684220) (lf 104465953521726) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 8412490000317058220056)) (node (node (lf 11068532859376786243596) (lf 1053944574500094004) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510321741) (lf 1130507969470382092) (lf 6510321741) (lf 6510321741)) (lf 3391789) (lf 136350985551916))) (node (node (node (lf 11543879812) (lf 136354475212896) (lf 11543879812) (lf 11543879812)) (node (lf 175926222913568) (lf 1117004865827602486) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500738601) (lf 1130512371275055172) (lf 66527500738601) (lf 66527500738601)) (lf 3285391)) (node (node (lf 101715094446217) (lf 1035944469373550632) (lf 101715094446217) (lf 101715094446217)) (node (lf 1663051) (lf 954868682575216704) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691)) (lf 102258474123275)) (node (node (lf 125905692565637) (lf 8412634126500250615852) (lf 125905692565637) (lf 125905692565637)) (node (lf 102762974726246480931749908) (lf 1008922873220038740) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3318163) (lf 130854232637544) (lf 3318163) (lf 3318163)) (lf 1008916277895102488)) (node (node (lf 4228243499) (lf 126457259802676) (lf 4228243499) (lf 4228243499)) (node (lf 15101321435) (lf 1130514567211335702) (lf 15101321435) (lf 15101321435)) (lf 3359035) (lf 12885426230)))) (node (node (node (node (lf 1597603) (lf 136351925076026) (lf 1597603) (lf 1597603)) (node (lf 11363716796102272647188) (lf 1117012562409111604) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7181475939) (lf 134702523777060) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 10134659219) (lf 1116987273641295912) (lf 10134659219) (lf 10134659219)) (node (lf 15235375299) (lf 125352782102582) (lf 15235375299) (lf 15235375299)) (node (lf 7315742765) (lf 6125057697579801018376) (lf 7315742765) (lf 7315742765)) (lf 3441021)) (node (node (lf 6375612447) (lf 136347898544168) (lf 6375612447) (lf 6375612447)) (node (lf 51132458639373) (lf 1026937276695609428) (lf 51132458639373) (lf 51132458639373)) (node (lf 13872496543863466164312) (lf 792723701350400036) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 116556688949259)) (node (node (lf 57727649128487) (lf 9150593961442522431532) (lf 57727649128487) (lf 57727649128487)) (node (lf 66526963769369) (lf 1035947769519194202) (lf 66526963769369) (lf 66526963769369)) (lf 3260687) (lf 1116976278928293912))) (node (node (node (lf 11074117765) (lf 15436677222) (lf 11074117765) (lf 11074117765)) (node (lf 11585104751532957843482) (lf 109963645501494) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 59930430971941) (lf 1130512369261789222) (lf 59930430971941) (lf 59930430971941)) (lf 3227993)) (node (node (lf 116558434312338) (lf 123151745204264) (lf 116558434312338) (lf 116558434312338)) (node (lf 125907571875973) (lf 8412697184591615311930) (lf 125907571875973) (lf 125907571875973)) (node (lf 1949872) (lf 6125012663782550487052) (lf 1949872) (lf 1949872)) (lf 12482723851)) (node (node (lf 15033704600) (lf 981879282806997036) (lf 15033704600) (lf 15033704600)) (node (lf 1958111) (lf 954875279644983372) (lf 1958111) (lf 1958111)) (node (lf 1007709) (lf 101166210547750) (lf 1007709) (lf 1007709)) (lf 136349643374616)) (node (node (lf 102266125508770) (lf 119852807667764) (lf 102266125508770) (lf 102266125508770)) (node (lf 122610245066907) (lf 1117018060370149476) (lf 122610245066907) (lf 122610245066907)) (lf 3211553) (lf 11543150636))) (node (node (node (lf 109961364447364) (lf 128657088397396) (lf 109961364447364) (lf 109961364447364)) (node (lf 35738356244535) (lf 119860189937718) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808136231) (lf 134703329247300) (lf 61029808136231) (lf 61029808136231)) (lf 3457381)) (node (node (lf 48929945346057) (lf 105561572507688) (lf 48929945346057) (lf 48929945346057)) (node (lf 1646791) (lf 1117002671636545600) (lf 1646791) (lf 1646791)) (node (lf 2007267) (lf 828752501322055700) (lf 2007267) (lf 2007267)) (lf 112155286634507)) (node (node (lf 15235113123) (lf 8633941012189639344172) (lf 15235113123) (lf 15235113123)) (node (lf 14698569923) (lf 1053954471447314508) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529086) (lf 108863999901766) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 981868287690702872)) (node (node (lf 95119232770189) (lf 954868679756480564) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832853197) (lf 1103492968776024076) (lf 14832853197) (lf 14832853197)) (lf 3244337) (lf 12885426228))) (node (node (node (lf 385035) (lf 136354743648356) (lf 385035) (lf 385035)) (node (lf 106115557105825) (lf 1026937269984591926) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030211084331) (lf 1130514570432561222) (lf 61030211084331) (lf 61030211084331)) (lf 3359091)) (node (node (lf 828750302635278472) (lf 1008926169741606952) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12175328511995280900106) (lf 9150593972437638709312) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 958549) (lf 828753601236353050) (lf 958549) (lf 958549)) (lf 123151745187851)) (node (node (lf 1026915284114751620) (lf 918828890439909420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1098999269653364884) (lf 1026937271729553492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3514795) (lf 6980042832) (lf 3514795) (lf 3514795)) (lf 109961364357144)) (node (node (lf 7449600047) (lf 981896874993221684) (lf 7449600047) (lf 7449600047)) (node (lf 1843297) (lf 1130493676758532122) (lf 1843297) (lf 1843297)) (lf 3522875) (lf 14630469686))))))
set_option maxRecDepth 524288 in
private def p24216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x167434b86850b6a186416b8123020a019c0078291021a08e46144c478c520d1a082c105185b0cfc6c84c05867632025f1cbe31cd631525fec33f192517260ff806702460124040859d0d0a18646288c350b92313c1c58c2c8b93012470a41898b3a1a142e485990d2a161462c8e5b1892097463a80490a6e14ec6028199028e39cc0e3818901a6006c11180d117f930b65f8809b019b088c0664be5804601ca082cd91067204120d9c5890ba1041e0248e12820b041c6458c8d020a38bc6374105820e023408280670092048c2b78c5703ee02042cc859b0d2a1a5c31485cf06860c5417c8317063206cc63d8be50392387a2b7c0490a6e14ec72d81c7188e05440fd8e791859051604085990d2a18a41a14107820e0ec419c8e80820f041408381f70672019c1d88c89011a049402480810b3a1a1430c859b0d2e16d419e8c7f0212003c16b4107824a39f2082c105020e15bc29d814504de31ba2b7c3391cfe0ec4740414580ce14dc29d823918ae396c19c81c7188e322c0a2815103f630b40138c8d00920234040859b0d2e0cf42b78e3119053a067178c6a9cff08e40828e7d8762019c19c8c29809214dc29d8c511912396c04681c7188205440fd8c291cf302040cc80271cf1168e2d1808087eb156c1fa40cb81ae032a6d1c04901b6032a181c48306050bee2048da2836b1624316401183ee08e40078011021a0bec0da4e7b8b32020263acc7503fa07fc61e4c75989207ec63a4e798b321a542c280568b4316840c54e77801e042a340c69d0d02136a45ac261116906be0a68239039206ba73ac261101539ce0248199004e014a619c1c30392008c0374c0598b207146194bff97fe3012738c409068d39be2b885b68ba719542e941c582a20712307c6850c1d39b60a881e89cd714dc29d81db0385388671080809cd305440bc4e098472020470481089b4702041a38da30b31071629b853b03b20712733c881105a098440c4e658092020c03780551cc716242c94e6180d206ba720c4fb1c81397e10282769cbb09841394e5b8a6e14ec7254e598d5617e634e85f89caf18c472ac6010b2d16562e986550b29394e0118027179e2ffe5ff8e5183c6082a727c1e31c01393634586069c97055c0e34e498a42391e2a286890d3a1a6a722c4e509de0e32721c4a708dd148e27d834b073a0f442914e418a161482323c69d0c8d38fe2878521044a067c1394e3d840238ee25384bc8d171a3434546358d3a18d26f5c501042208722fbc2731bd617da71cc211043515ee2bd85449c6f11c46cc4e358426099411e46a78d521a9c6f84e3381da0172718c291002538be29d826e9c5b053c0bc45478a8e130a703c1b10102381c2e74e2b8b82162634285889c53012c06540cd80960332713c6a90bed37ee280821b1bde14822f1c5cf0bc6081a002c0370009164634b85909bbf37ec1034d9b89b615146cd867e8ac3377c2b04e2589f6377c6f845838b061a9c6f14e238d2e173a710c5990d2a163a70fc04100f538763e987ed02de21ea2bcc61d010215e42d14e1b8b3a020270cc6850c31385e2bb82069c2b117c709c29105b1384600d81c68bc71a5c2ee45718d0a16b2066c0810b3a15c42d680cc8aef15dc2f145a98d2a16a2707c03500ed16e633b85b89c1b1a5c2da46158d2a1852705c0810b3a15c430c82d69c1316d4703c6970b35381629d827d04d516f62de81349c0702042ce85710b5a032a700c03f00ed37f604f80d08cdb1aac2e5c69d0cd916862e580810aee16820c0c53b0a7237f20bdc17b002e06026ffc53b0a7204526fec0a7022d37ee04085db0d2a16626fcc03d00ed37de0a7818c9beb14446f9c55f1bbf1a9c2c186998d3215126c8c547097517d62858d908b03141c15a83e506f915fe2c085f482b7377c2fb415982b2056c27c452386ea18e4291857f0d2137c62858de29bb337642fb4def8d12179e34e85e68afb1a2c2be860704e537b610082728a4f140c2b185269bd7160c3014de98a2615826f3c275044e379630185ef8d5217ba6f1c52f0ac117a62f482750afa181a6f0c6a71bbf1aa42f24ddd843a36de2a28db70bd1376e27d85228d071a0c26d46378d1a18da322c6a90c89376635486869baf140c2934dd58afa17cc1134dd38a76093c12882150381374634685e8886b006c00e84349b9f0f7c185832c889f14142274dcd8a26098c1124dcb802a00741654dc982a605446e14dc782a207020eec15103ba06fa6e2c0e9013e02ea129c53b04b2094a6e1c53b04a514ae28c852a9b83096c2ab400581e6017a000c007000a000416b80cb1b7f186c6dec6770b5d36ee27e844d1b73151432e8db78d1a1a7a6dac15302aa13e21c7c335071d36ce28c85269b6303b409e4daf867e12ea6d6c3e3066136ae27384f3072136a6076813e8c9f1a543274da781d2027c05e452d8a0614b26d2c3410c2a368e34a8628872b0e54274838e9b0b1514139869b0d3a18122bdc69f0afa17a434d857b0d1236126d0c50f073e148a6cfc3d30a660be424e83b31b3b15143228d9b8d521a626ccc4fb0a42111c6cbc6890cb71a7432d4d9589de13846c9c3e30aad3646290855f1b1f1a1c6c6c6a90d4d02a605481129b1713ec28785229b130d541ab80209b0f13ec6c2c523099a086a6c1c5350426097c11d419582ae065228fc4fb0a3d) (q (ReplayFast.packedGroup 6 0x16a432e42cf852a0b3a33bc5711c51178e0f781490bc606c214dc5450c1209d214cc29b053213e22e8c5ef0bc9171e2e385d08ce303cc335c03700b9168602685a08ac314bc2b04667811a0d02332c52f1c49197e0328e648beb14bc2fa452b8a0614aa32ec11b1b4519660328be48caf14d471a4655808605e2329c52f1bd1015e024805680a7012402940598092016202ac04900a9016e024805a891b14c424644898a621222245c5310915121e2988486890b14c424243b78a660eda1d9c5330765112627e8448889713f4225410980ce04220d8c0690361042e033810a821b019c086406f80ca01ba17fc06b05fd0b5e02782d685b3013c16c418b809a062a17ec06b05f90c06035830080e30194038421f8a02087a10ec50104390886280822086f313fc1bc437789fe0dda1bac4ff06e9086e280821a8a4313ec290455d8a5e157211dc53504750ee629983b8876b14cc1da42418a6a090211fc535047d08f629a823c8a4b13ec292437389fe0dca2afc52f0abd113627e844c888b13f4222444789fa111a326c5031b65190e34686828c831a3433245f38d1a17ca31fc68d0cb9166e34e859a8c471a7431145d78d3a175a31cc6850c7d171e34285c68b4b1a142d2461f8d2a39ea305c6950c3d182630586088bff182c2ff45ed8c1617b22ecc60b0bb118ce32c864c8c63196431c46278cb2189a312c67d0ce1188633e86668c3b19f431246198cfa197a26dc6a909b5184e354866a8c03180433d45cf8c02195a2e4c6010c85171630086308b87180430945b58caa19e21a7c677069d16be33b86528b5b19dc32045a78cee170a2cfc6970b89151635285448b3b1a8c2a2459b8d3615122ccc6a10a8915d634f854489b719fc26d434f8c660d3a009c575002515ce2b980128b1f140471c44518a0a114224ac5370929093e29d824e86ff141c1bf43c78a720f1a24cc53709310f2629c83c8878b14e41e244558a0a1152229c50508a50e1628383848703141c1c0437d8a0e0df21c1c5070705125e29b8496892714dc24945298a0614a212ac53b04a9094629d8250849b14ec12643cb8a720f2a2bcc5170a4d15be0748dfc8a8f10c401044ef8ad21042272c25b03cd0c0e07680d084ef00f405d42239a76088c67c423980720172065c037019506be00e82d0802300445e4418182da36620a2c2e30725045e2898d9a820f00e403040818b3e0202082c7f504c62032066c3031b21032e075805c819300d402e407b8cee169a008ce2f0a8e3644008858f00221394277833f067a032403d80cb181d0326008833f035e0cf42bc80490a7214ec11c8c0b00d207dc0c0811701022fd404980a10b3a2fbc34280d70b5a03242b78223187d01ee008833f067a0ce427284ef00f63034065c181072d01ee0668e5b00220cfc0d78579009214e429d807b0302045c00d80930142063c22b8107020a186c0fb867717e22fac2d780ca80f701ac0668e5b00220cfc0d785790402012460181f7028a020418a8317063216646048bcf0d2a010403d85850412304c7298bff034e015a066c011067e06bc19c85790a7214ec2cd8c4104ee30340fd80690199166e008833f035e14e429b853b0b36045c00d81c70b6a07dc0fd8c348b6b0a4403585790092382a2cdc011067e06bc2bc8c0103f6041422e8c128b1f37fc6034579802202346ff8c0e8adf004429c853b1816045c00d818c819b060408b8bf7012603321fac6150b0908e600885390a6e14ec6058239189d09de00885390a6e14ec6068c510473384408b41af824e04ac5fc818118210516035804902890416024806b0af2041a008c0110116023462d8105002202240d741c38c16182413b4105820a00440458083011a0c0c29c85370a76316c6368c9317c608e40e18ac3191a120c19b8c8886070cfc19e8e44802300442a341c38a7214ec11c855b158d00466c88011096e064a008c53b04de00420d7c53b04d609e47028c16802300446368011035e041429c84ed09ca14dc29d833b067e0cdc5fe8c05188a3224237845f17362b045cf848304c2172457c8209038506be0918011020a019c02485390a6e14ec0d78c750102166434a858f191a324c2ad8ac7047231546198be2835f048c008806700920ce419e8c89188a320414881fb01021674342861905b211746484011985a00420c4c61700e71a5c31040118c3a0044634833d1b21004630e8049020a0044033812318ea020403981af031107160208078831314e419a859f0cee194c2cd86970c42041429d81c5031208e416f8aae838b048c082806707ea15bc645830318ad06be2cd86970b6a048c08280671ced01ce08285390a76320c61f8c850ab62b1c11c8c4f038a30940cc89048023048c03385370a760ce419e8c7f187e07ec04085990b361a5434b858f0b6a173c31081af05fa001c0088c4f1cd6070c5ee81c900e506be0fd8067062a0c5c18c8c7717ba39ac0208c4f035e01ea30ec61d18de30f40928d91020a019c024833918d60a445e9810708ba31ca5e9c6170c321a5c34286210b3a0bf4040831903ea2f5c7358c4c8c3b019c02481230c3a31d4040859d0d0a18642cd86970b6a048c0828067009239dc16b461d8672048c03380490a6e14ec624808103ee07ec6148c35052239ac0e182d717a6072430e83191caa2f92624c0490b36) (ReplayFast.packedGroup 6 0x2122797c3e106fd3cb620783469e5700dc04f80eb01793ca63e487d1054a1f2a793c555037207aa792c353078d0a6627c82991e4710bc0104f218ad6130217ec28d062e0bf278fc26f04da095c6e14f1d82ae070278dc4310612124a78ccf191e361efc0b687d09e3705a40b587ea9e331e843da816f0f453c5e28d84669e2b06ec0f34f1383b63c4602080769e1f386416b4dc1827e370409e4f0d89421112758c50d083a3ac42904f0b841e366a784c41d08e21484344865b0d0214f42224f0787a20d2c1b94f058aba363c6ed4ebd828e3af2781c0ad1d113c061e081129dfb046c77e4eff82f2114a77ec08f0ced3bee08d8ef9812a38a277bc1291c513bd6015808500e13bce27983829de3127c6054eef87ca0e122d1c5a31ddb17141a24eeb835a360a774c5ed04413b9e2908def04393b960a685a09dc71a9c7204ebd832e3af2770c35101893b7e1f28be49baf133410e45658a3215946eb40098c3638646de8e1b001238a276ec41f0936111a76dc42308a132d627984e7072532be65a8cae9db31074222446d8ad63aba234c46d09ce11a276bc5050aad3b56285855c9da70c2c2494ed184c237c2767c29105f93b363448ecb8bce086a764c16d0b1d3a5e2518e9699b70f3c2b04bf997f201c2350c20f0d411a0e341821a9967065c0cc8cb299733a3410d45278a32149a64dccb901ba326a070c0d51935035e06b80db01c2336a06bccdd01ae33ca763c2630ca63b161398ec38c121aca65ac197196932860cf8ca09d8307641054bf78aa62fda75fc58b0c360b5c00380548923123c24884669d7b07c42d04de78242048c6f34ebb84b2093a0acc15903193ae602282f3059918061ef8307082d1756090809b01aa1a12257c1b10baa18042574eb7826230a42924eb58b3218942424eb38fd61ce4058885a9d631a2432d84449d5f14ec12b85569d5b143428f4dc18ada3702755c41f08893a0626584cd1d013aa6285851e86d313541b4844a83bb07745604ea78846113a648c451089e011c6484ea5879e0fac1d942ad855a0afc01041af802a06ba0ebc4a302d608140eb4ea384c609d2743c5011d0d3a866968d3b0906351274fc1871a853a7621182e308d53a6e056821e9d330f5427f8e358426099471a4e9782d6113274ac63106e53a4e253855e9d2311dc6cc4e8f888e3a3630c85ea9d17083c10e41458a360512744c3e118d13a1e6db858e9d0b1a242f3858e9d07159c3264e8186ea087431dc5ed0c752fde5fb81ea8bfb18942fe4e7f8b3218642224e7d9ce6148273dc5350b3538d629a8e349cf30d2c1f58d9e9cef143c73b4dd59baa1ab271cc5ed1c7139de1138ddb1ce715fc3494e6f84223772735c3eb076939961ac83c89cc7008c02a8e630cb1396e2878213043a17441134e558a1e084c12f8de69ca7190c356428984b608241444c8b99160dca722c65b0b36133c2234e398d2614826fac52f093e12a46fa4e35893e06b434c8e27047505760ae815f09f1053e0a7818e9c6314442af4e2f83b238960a881be99d7335c0158cea8d4f1a9c3434e179b2e148270ac41f0895384e7238d8a8a5308ac2944e0380460c64038468d80621a3233bc04b1c0516de09086770b6e042222cc149039a398216cc45905b138462438e0b84ba06ac1264e099ba2181a702c13b07c210626ffc41d088d37a62b385569b670f842ab40c587c20df205fc0c5002a02fa6d1c2a306e536461a9858099f30d4c1be42d38c7e19ba164c2c900320b4a649c5630aad324614b82ca991b083c2f6821a991718c42ce4c8987ba0d4c1bf4c0f8936303a642c6350cb6111426a837299070f64152832499030d4c1c144898d32184c2444c7f857631ee1a8838098ef0e646ed4c758ada1042639cdaf082131be2b4841898db083c131822698d71664245c625091531a61a8837e98b70b042294c598376094a62bc4250925315612e824e98a30f7c18583c4989f0a8c1be4c4d8576113a624c20d043931162a784ba876f0fac1db46918c621a446ed4c418a16376a61fc6891bb530f61518444986b10a4213802098670d641e34c2d84b2155a601c3d1180530a67268274984b06ec24a4c179c8e147a609c1bb049930461088240981f01ac0348c04981b1a2c3374c0b9c8e376a604c649180f1a2c6ed4c05883e122a601c34b07713006124826e97ff00540bc4bfd87be0f225fcc5910c2d2fde282817c97eb10ac2494bf1806a01e220bc3fd06b20f121dfc0a7022102a61df80a88827105c2a6841297df0d641ed83f707892fae05081108bc7385c2d841cb8396178a2a3c4330a8d07de03481f71c110a0e1f1832c8447088c6a8427f850609fc2ab4be586a20df25f1c05517bb16342e2834697af37941394bd3884a113a07bc03701ed2f3e074813c97930f942ab45c7829206c42e38172973f0d442c04b9b881e0d02145c28b05ad173630085cc8b7f16442df4af983e2116c2574ac1884a1262557c2110475203618e80708d530f941bf46a58b0a1a8e2d4867e8d43086c2f3860504e51a7e6da817c8d3b38a434dcdbd0ae5197632e85848d2f0a5416546958a9e130a2dec61f0b791a361b780b481ef03dc02e46859c5239bc085407b80f615ca2cac59500dd05fe6da817e8d07136c2f2467f8242026c714467d883a366233dc629068119e66dc844a8cbb))) (q (q (ReplayFast.packedGroup 6 0x4006800888710e6400e2858f96a00313fc7c44fff836e15347fa8ffd0a0a3fe40d582f71edb3db44294ffd8846114422781771ff70a5c0104f6d90aa212c42783991ed93fe62b483db18593fde19c84c09feb0d8408783c6944f3e0c5134ff18ad6130a7abc3591f5d2e1e238852097030a947584b7b89423ac2517ca03145e3e245164a2783560ae419a82f7144e0d647ab8b7b1ec22cf45c484a117023e3c5c34b818a0214bc2cd86890a161484238838d0a362e025bdc50116722dec7c48faf16f13d5e1ac8a2703560ae419a82f71fe23d847ab838d09d6137428c826d1d760ef4616856911123fce1cc88749eaf3e3c7b0850110a212847ab88889fe30d6451381ab05720cd417b8ff1071a13ac26e851904da3aec1de8c2d0ad23fb45dd839917493fc6426887d0a0214c424e8c6b0b3a1354318837305460bac41e4fef8a02302a7c4c49d1f113fb64268871093a31da513c33504b214ec5138c9307763e3a513c335144e3fae2b483db185a13847b1c4dd0719289e17b82b903563fac7b184ff1e9e0cd47f68a27145e28ec50283990a1612846054fed9fda3fbc7ae84a70836108478b8a2c9fdb3fb42444fef98d63fb624e8f6114053fae5188f6114713fa6175803b05e50ae615c8f2104d93f9e727845485730ae412c8307049a094410b81129e4308247904fe58226094a7f1c26d04993f86298841f09363f7e6dc84469d9b083c7664fdd80ea07a275ac531083e126c75a4fdb98221afa65fc06700ca1b440ca845f197d3f6628d84f89e1f3c3c3164c2d8a7630b27ebc56f07293f5627d8c6b0836113a7e9c3e51fa30b041be4fcd836e3f3c6c48fcc9e93008405d8f489f9b06dc7e64fcf87ca0b0c03a83329f9b0f941be837f05860a5c010809f071d3f2e1be8297004202841bf4fc9802a044a603c5fb0a16301a7e3c25b1bd13f1605080ba9f8713ec27e8a309f833d7443f4fbf84be33b27dec26319d93eee00e801901813ec62808fb09f73083c10f4fb797463ed628d838d09e63c5a291c0b10a45301624d8c049f6714047ae8bbe9f633d745cb491d88ee2472725c233183d275e28982630abd122e5188a3d091628a215cc3070572392c4eb4faf8a360e327d6c51b08dd3dde29884210a1a1a047c9415b82b62aba737c5350a0239ba725c50103560bdc7d18fad1eba216c7d18fad05ee06ac2808f5d10ce0ce472583350696220440c82111eee11a443d4f778a6210842888f769f5b3e8c19c8e4b066a06ac7d4887d1112222c40e8fad08e211a44414fad9ee620c47d5c2611c8237645574fa98ac63e9e19c84ba93af0ae47d189d69f4b0a7c14b844e9f47071c0afc15f02a211424ebc1ab05ee3d944eb4fa18a160e64604cc0916613de67bc86ac9f3f13cc273838c9f3b37842af4f9b856e3a9a7ccc0a702253e5e1cc8c0a9eb7376c34485e70c6a3d6a7cacecd0a493dc62978f709b6336c41ca4f938d121482245c48b166131de29885011eba166c635887f0d12132463b4dd78b3615d43448dd11bae14827c8cd9d16613e3e28c838c9f1b145c2334f8b8bca086a7c4c42118d50ae6183833905723a7e2a684ba96630d2c75249f58042085c47cc35d09f10ae619c830509de12fc7c18335057209b410b8ebb014e0e5215cc1db06660a8c100853b04b2324c7c181b7066a0bdc0108113058a0ae44fa88f904da06dc0d582f71d7613ac27a818d045a119c2808e9e91f320c47c4825d11f209cc302863516620d2c4354b3186e62cc443a4f89836e3aec27584f5031a08b42338f8893eb14ec12c8c9303563dd43f78f5d13e92dce25384ba91f32e245c38b6916e62dec47c83eb08ee3b8a0c0c47703013a7e7ae887f0f6a21ec74f88029f1322243dc88071d3e220a7c3c54d0985324e2818c929f0b00640be44158ad21052245c41f0916192a7c1c56b1f0308242614f2186723c826f4c5031bd13dde7bb848c9eff1a9c6ed448d884212a42464f7d82a2114a7bdc5ed04391abe31286af0abd33b66148d8a99d30b140bb845299cb0adc177455b99ca33b42ad8ce89ef31a2c7204f778c8619ba7bac4fb09fe28527b9c2091e413dc62cd86891c813dbe2808f5d10e131ae2988c6a9edb142c25484211e7212327b5c52f0b361a247544c0d981a3ab27b4c39910852cbe1cc8b2e96630e645984f678d12147a7b2c4ff0fde18ee7ae87ea86f30de431d82209ec7283c5098f6189fa3d727afc0a101853d660a8817c9cb339642af49d7941e284c4eb84fd1eb13d762988f5989363d627adc37509b208727acc41f18d53d5e4458f558a5e142c6054e479c8e14927a9c50b0a1e27224ebc5350a62275a244c53109113d461168c6293f30e644fc4f4f8a5e14c451d476787320e6c3b34eb7873e3ada0fbc12303ed3ac62388eb09d7f023475f4e9f88ea3a7a799c49b1e652036043880c8b6f026c2db43b7879e0eda7a6c569098539c60488e708cbf008c32f45f589f617d2144c56b0511385624d8e149e97098c3294659810619626d0c4fb1b4100d601a80609e8b01e40208f449e930a5c1c14f47802e0702608c06700d230427a2c019007a32041894f4389d609327a0c16f03a93cfe1fb84109e7b11cc0b584a31bfd3cee00d801502f90a0614081409e7330346ed4f37884a114279ac04301853cc61e88f309e670a9470a4f3187b2) (ReplayFast.packedGroup 6 0x13fc4e48a2b0a1e0f547cb4b8787aa1fa24d2c49b0aea374434586370442087426c84cd06ee110429042d38a360b8c1c64253893e3e5a0e1c50d170d045e1298117079a0b4c42383d710b215a44d28253022e0b4c43187e50f96217c1e685430a76216c20f816f0386095c6f487fd10c2144c80a8d988387094c08b82d310b6211c1eb885910be0f342a182f7104e107c2b48f4d0976105410084a7025a070c24242d3879a0f6480b87e30ad20b4c4d2c5051d5e2e92169d0170ad20f6442883cd05ee0b4c42985031349323614e8f8e85a70f64426841f202e15a42a182d30cde2dce5b98484822f094c08b88630a5e1f94280885f0f96127c19a82f70b3218942ec885d191a216c6ddc3391e8d323617b885f093e14bc28085750c7e107c0b78eb5088e129c80a8f6310c131de01f807c8af3083c6e6415f840212fa08bc33504a63e2408b885111161f54252852f02be21f419c8f471ec6220c444850d039a0ce47b18889174a15a47f98fee82bf14bc252816f054a057c44484ff0aea18fc225841d0af2220a0afc52f1b7611c463b411784a63e2427f833505ee14c408b83391e8e3d8c0af863190a6145e4468885077712747b2415f8672057c0e6c56b0975057e29884ff05ee2e942b481cd093e166431283bb0a1617640af8872877713fc44388790a1a3e5a1b4c8550bb2213a0e6c5310f921f643e7849d0a16057e1cc8fee822f094c0af8f89066a0bdc3188f6d0a623e2427f83350a760bdc79485990c4a3e3412b8117039a220443f85d90a0637a443d83bb077a145c6e184f502b30564235411789fe14c47b685750c7e213442a8c8d0ff6107c0b78369041e045a7c6c53105ee3e340e68bab10fd3e365d588529e5313fc17b87d10fae158c0e946318c623ca27abc16f1703083c10d46318a6213fc7b685990c4a18c40e688810bb23d5c43d463189fe14c47b685750c7e15142f6884d02de2e04318836f1c293ca67b687d11e523ac47ab87d29f1313fc19a82f71e9e1f8c3f987bf0fde12747c483391e8e3d943f64f898fde3d3c17b87e30fd60736152849d09fe16742ba8f5d0c4e18fc19281cd1e653ba6774854496b314c44be8b6116b23dbe24f8f658b3218942ec4f638ac612ea7a3cedb1bee11a278ec1631db53bfe12b8de8991b13fc29886730b3218942a285ed05ee32342ec8b8116a615e45a74c8d8a6219cc2a285ed1919390e27f81d2991b2d545c0c16f044119ce24d8f628c77007c00c8efe8bb310842548484863f127c24e892683a72dcc75a415f84a60bdc0d58f4702be074c31d87e510be150c3e5884710b605bc602866f0ce618fc2ec8e15063e075231dc25303a60f345c083d910a618ec4284b818a06158c4d2ceaf175518ee17b81ab04a63d1c0af81d307b22134602866f07b21f8c169c68b1ba20f643e4816f1b0e0db411041d384a63d1c0af81d310be06ac17b8f6110b5074e1298f4702be06ac19a82f709fe074c169897b0fde222c3ea887d0a5e05bc4038489991a1512169c63b05a613fc7b08f6d109a31ac2448f890836129c7c6887a85a7214c43f82d30fad074e5c0856b09fe094c7a3815f1e3a06ac19a89a512f61fbc44587d510fa14bc0b785450bb2074c10084c2934b06ac17b89a507b63db42988f6109fe22048018870934b13fc75784dd09be3d847b6884d1f121224721887a92f7269425184a112f526964d284a516a13d8e24f849d12ed2e061298f4702be06ac17b8bab170213fc7e088889703094c7a3815f03560cd47b18b810faa214443e84a5054a3ac463bcf5711052e0617b81ab09fe3d745d58f6d1fda31dc1ed8b809ec70bdc7b2463b89fe18ea169c49d083e0a94602816f05a6112a5d5c563174b082c7fb4b8183560cd429d82f718660f0c1228f63071a137428d85570ad22d245d28bab133a128c5c04f639ede15a47b185569e8f006c0e0415f9e8e057c00f8eff853e0a5c77f415f82be0082129c30704a5406680b884707ae216280bc3d907aa212a80ac4770f5d3fae01f807884a70cd41298feb079a211c1eb84ef10b13fae1ec83d51fd6212a809cf8304d93ffe1078ffea02305b446e500f82da247a806c16d11bd402e10081e69eb70e644004ead87323a02513c4711d59094e5138f8304a60cd412c8f4295cb127424d8ae49d033a047ad5009893a126c5014f43871a09b47a1425389ee0f0c12950078952275a802c49d09362d1a7c0c49d09362d4a6cbcf0d1b2e3aa2318c4ff0a8a16742cd8c0b0bda18c434484cb0a1614946c38373088222027b6c49d093621326f7c4a91d692c4e6f7851e944f289c28282b91f523db48038c2d077a217c7c081b7200a3ea40d58b13042e09b475d5007857206dc5138fa91eda06ac2a68ff51ffa217c589c2f7200e140417b8b131f122172589d0011625401e7ba89fd1f1228427b6cf6d1112289c7b685051ff2401c7c088750732222c28588311bb61a4c30484c3040209cc1318806a00f289c7b681b70a9a3fd44209001855a113c22a829f02ee00827ffc16304353db651385051ff20ae47ff8f6d200a0bdc0d584ff2002401a802cedb03b23fda800c2f70356127429884ff1fee076476d90009edb06ac17b8ff703b23b6c7b641c3838619ca7ffc4ff0a0a3fe40db81ab05ee15347fa8ffd1ffe4014803cf891109401624e853109fe)) (q (ReplayFast.packedGroup 6 0x2612358c33505ee0c4c19c801f053e0a5c358849b10d62bac57b8aed07d6192c57889598a3616da435c6b10976126c280853110d624ae5b58b8b16ea0fac1e786991b1a3d2c541486b8a9e007c435826d125616dc275824d03563d841e983cf166d24ae1758b1a90d71404435890505d62c82482c49b0a62143423885210d12172c2cd85d9079e2dda435cb3516c62db45b383d71bdd1ac61758b1e8ab315645d2467582121f92330c49b0bb211c4606464b8bb219b41ba46438946166a31bce950cc118ce6dc8eaa8b7717643f645b7831a11ba084cfa904a604222bdc4291ef9042608b810905ee15ec084888a8af721d44358fa1111104267d481088ab314142b48259185a0f8c18983391fee007414f82971ee63d740ec84528a4715a425d410984a604221d9c3d110dd094e2b48fa68213045c08482530672073419a83391e8e0bdc5d2854f0766148c2a183d107aa2e3c5c885d90cde1a2c720847511fd148e17b853109fe148c2ac857b133e3dbc5d6457b8a6213fc59883eb0c661ac41ba89ad093e16722acc531132a3dbc5ce452385ee148c29884ff0ab215ec2db849f0b3a18cc601810304da374a2dbc50b133616dc3448e4108ea225a2dbc421069614c427f86470b961a046018ff3091915ee298898f1ede2e3a2accfa107323bc42858959132612a46ed86871b1a275c49f452389fe27fc291855916620fac7d08633146a1ac41ba45598a6224b47b78a248a4714c44958f6f14390ece31d833506720c4c7a38a3b111a361c19a83b307322cb422cc2b705d50ece1d985311fde0fb6286850f15410ece24f87d884a7094c0844375895214442ae4253822e094c604837484a7045c1ea82b904a50dd615c811704a70c4c00f801d053e400464841098a6213fc08b82f708b215ec08483ed04a60dd424d841f10da0f441a5852316620ecc75a8699152a156410784da8a47126c2988d9c86eb2e5c1e8901e84a7095c29884ff066a0bdc28582530936107c29183d106960dd43e7901b1b3611dc10788be8b6b083c3408c3e8a47219417b8399083e126c285856b1bb61a242e58b7289630a9464242538a1614c427f823504a60f441a585231f42266424f85750d3217cc3228613180617642db8ba30a362a441078d9b0452106c0c1846a84a7142c29884ff171a26441ea825287db27fc2b582f71c861faa1bac34b083e142c29884ff16620fac324864b0c66190c31286b1041a30147058df083a705ac6cc41098ad613fc17b8d870fe616d408481d3177d04266c382f7110221e411a839909360d2c29884ff1d6a3d842ba869903f21a2c31b8645144e0dd41d98c03015e0fb425881091c1a19d22dacba11732265c0b78fe108ee24122bdc4590a6213fc08b833505ee15ec2da85bb07a22c544ad8961203a2bfa4adc3d10a6213fc2858afb09363e844ad816f134a15d431f8e1506de302a57dcfa115f52c561e8853109fe2c5480f849b0d3219145988876962b0d2c1e8853109fe142c7d08b410936107c4d285751bd2366c1b7863f16292d0629884ff1332127c2cd86990d56184c2ec8fb7094e275c54845bb8b76150c1ea8b91131e2e34285816f083e2d022ddc86d0a6213fc28585bb0936107c4d285751bd20d9431f864306de2c5610c8e148b7726445c6849f073237a22dac9ff0b6a24bc29884ff0b763e4451445bb9f421fa22dac9ff125e14c427f8a192006287a2bdc2f70fe615ec446834b1b0e14c427f82351102126c75a8f61134a15d434c81f9015e1a2c32283b31806049408485bb0b6a070c258457b9b0e14c427f8b9317422e644cb8399093605bc2bd44599e421162245c3d107aa219222cc11716c2122c22c8117162a0ae4604c3d110c92d0674888fe962b0f5415c445983920cd411a82f70626286c14b8b151f022d045d3845916952d067c081c90a6213fc5a08f9108b22d125a0c4ff172e39e45a94b159436072411a8b41200a30241758459162930261758b269683142c1cc8c091682126c6f44b41968612746f4448b96c2045c24582b913ff0f441ea8a188917096419a82f70626402414e829713fe287c811848a94370f441ec83d5168127fe4ff82eb13e527fe28583991436107c60489ff054a365c23b88aa94370e642858c0914352d8608b87f316c20ae46c3c3d107aa2e4a5b0c53109fe0cd417b8313053a361c5df8ba116c23e041e885750c7e403c7994d8784b208d46c38ba9169a0f647b0902383563d0a6c3d0230392126c1cc83d50a6213fc7b085751d6a374434581f9144e12c433a8e231cc205246c3502387320f542988b55093a3fbc284838c9fe706ac7f9502187322a4280fc53109fe2e9c4d38b97203b127c7c8501b82de3f824d2c53109fe26924aec49f12b9405e2a78ba4a02b0f8c2084ff3820608346e14f5d822609b4128461d82d223d22cac20f1e32086a22cc2a507b214c427f8eb50b323d7425586190c3a3ccc192832302e2116404385949fdb05b44504fc1841612fa7cbc3d5100138de20e850d1c6d3e36107851509b524be24d849f125d3e261cc8a249bdb09746f64ef18a0214bc7784f65894e057a7a7ce8d044137a6297850b1fdd28ee51e8f4f126a28ec24f8de8991713fc6454117860e045a794c4ab012a3bf2766cecd1b150dc66ed86890cb6179c70a837104413bc62858ef09bd3) (ReplayFast.packedGroup 6 0x20d441487c506a23a940b784d9043d057e298849b09f60bdc7b081ab1d6a129c08483e502be0974622825504a209347e482151f95060620f849b12b6142c0c08983079e1ec24adc879079e21ba482c06d02120f9448282591f9e3f344ad898f88962f924adc3e505820ccc7f381e702ea36241be4905821210045cf883c8e5f20a41e7882a8d6308547f1466f9eba06ac635463f89f6305a318c25d04a116ee1f283331bf20e0a12ac4f706ae044c12a44ef87c213ba26ac4d51b3d145e189801f0382007480b8f5c8897096419481eb1e763d72206c4f50499100e1f284ee88030f945d282c10a9e0ccc2bd8077002a3d7210fcdd10c7e087c201844a80db04241ee806d07df141c23643bb89f63f840b588b2864b313c2254307815a3a2a036c10907ba3fd41f7806d060e10343f8853105ee140419284010c610da62988b4b175a0eec5d943258a020cd429882f706723d1c28b8b5880db0fbc084806d064a04241ee8ff509de26541b4840b86723f021b4c3dd06a60bdc12c840106d219bc6e8837d19120b1c14b80ad12b50da6482854306d217641eb8872864b0d4c1ee8fd080db04241a983dd00da3f441f7406d87de04241a983dd1fea1ac427d85310b7615d46e8806d0c76102a036c53109f61a64309859d0c4e15d46e883dd06a60bdc12c840106d20df464482a3058e0a5c056832500da08822ddc10906a60f74358833509f614c417b869906721fcc3098f470b751ac624e837d057620da205c37d19120b1c0568021044210a40b1845080db00840b1806d036e07aa200cedb02ea3ff21f7c10906a60f741f784010fe221fc3eb816f08151036277898a88170df464482a3015a26b2200c3ef0d62263c084835307ba27fc2c08a3b134a1a244cd8ae308161034200839f1912343c6b680f50e5d2b8e6ed850b108926964d2816f0f8d28ee1a985811079266e27783ef0d62263c084835307ba0f1c2a189ff06fa0a8c64480ad135a05bc75882c30a0e14ec4cd8fcb085e08547ec49a587ba0d4c4d24a2782d2241a4ffc3dd09de265c1ee835306fa322415180ad1e3226b67a78e14934b196c2f38e15080608824c7c10906a60f744c789948533146c14c499589de19d2358c3ef0d6204244c9835307ba160427d85310aea18fc41e837d05463c6470a49938936127c3e8495d89362572358c10907de1ac427d86730a6215d431f868b066a0f741a982f713263ad40e184a706fa0a8c70a8fb51c391ac61f786b10fd5263e2c087e08d630bdc27d8eb5094e3f02201c2a3015a0e0a1f7c30702120f742838ff906a614c4358850108063e044c583ef160e15d46e8863f202238541518a570706083c74d498b90a60f5c43b43ef9f02140412c853105ee15d434c859b1ba217cc6c6860513162234404887f0daa3d2c1f7820f04c6144c6e6841f1ec2366c10e822704ea07d404c80d5026619da4c5c5010a622ecc5d38a951ec2122413181ab02c6402c6c244038d6204242838ff90806262c084853107ba100c572898f06a60bdc12c8ae5132a140419a85310aea3ad47b08dd1094e12a40d59013049a13ac27a82150b6e24ac52a498f8a02263c52949958a0214c45848a590aea083c6e8900d0435100e08485071ff226542a189050a16265c20f818108061eca4cfc339097d100e1eb87fb04c6100c206840104ea3b0c329440384c6362c7de868708063634329499790e20f5c42649958a02042412c853105ee264c24d8f610aea06ac6e89013191209340568c48932714042988f6d1006263e2ba820f1ba208740568c88925724ac745498b90560f5c412498383021eca4adc2210042058c0db8f4503d524ae056837e920b21e41eb88548d6304243f98fc30a0e3fe433a87eb066a096417b8eb51ec2129c25481ab2026093427584f5042a16dc3f646758fd20f5c3f1466d87ba0d4c0238043070519261f586490d5a0edc08bcdf102063152084c109022e217a244c501091119861318d848c3b12a42ec866d1c61045e7d481168af715ec0e0457d86260ce47b9863a822f045c0e6c33903991566280859a891b05bc30e4459931e215a0afc15f1b090ae62be8520822f042408b82f70cc2156422c8aeb15ee2bb41e783eb0cea0ae4246895715e2127c3254675866a0bdc5718339093a3d1c3258af088b3045c33084590ab315a42ac4459822e042433a86610d620bdc246845916d62e2c5ba8b83079e0fac15c864b093e262a246c3351b7511664828109022e0cd417b848d12560f3c22c8b1c9257150c2858b6316ce192c2ec84011e71123628085310212045c19a82f705722e942a7848d093e166c34c86ab0c2617645b88b6707d63d2c540448d9306261c4c083eb06ea1aac32385cb1d4a12341a49022920b042419a8905056e2c92358cfa50625198612981090cea045c17b86b10936107c3308aeb15ee2bd457683eb0c962bc44ad84a71255256e242866d1da924ae19a8fb48cc3126c28085311256215c17b83350cc2256c4c7c3cf10b1258613186a0860b0c14010826d042e09324adc5011d6a129c7da490585d62c92435c49b1c2e3aaa330c49b0a0219844828b8516e20fac1e7866504c62a02330c49b16c62db45b386610952192c2008eb48d63045c08486750d622d945bf8b7d15de2dbc1f583cf10d6142c280856104c629fa435c49f0572)))) (q (q (ReplayFast.packedGroup 6 0xe7c58e4b7d873a0e643bb4ae38a162b8a591c50b1e09295e556826514ad1df63be8b22966708b46b94b25997635340ce8d429487157c521855c917b22f41f588be95bf0fa45a04add96662df45924a4393ae098452283eb148508fe1308e59047d29061cc8a4095b72b7c56d839915b92df61cc8b2c96ef098411d4b73808a03025b5caa704ca293a5b3c26304c229225b1c5f30d592d165a28d2f034232c25b0c35b0541056e2c7826102b52d7e108820f14892d667428e4095df2bbc4eb4b49830e3732350c25f0d412d160cf81a9195526de0c389b696833de476a475192ce0e743a843258a1e0c921bbc21906ed2cf60688392966f0bcc7f4805c882b05bc20a4b3594120f4c5104485883e1212595c52f0a622e22590c26304e52c6e1518eb0850f15ac1434b15841e0dfc056863a86d30da422344f98a3613e42168f22856b0ad41964b0781e20e524d6c39d0e951a0e1a581178d121a1c3238d8d022e0ed20e9c41f0936074a2f5c50b1efd0c960b784a309fa1a0c1a4816f041e086c2f586190649074e23b81d291ff11dc45d45b588e211dc48443718a1e16d21b5c37106d60db44d64683841e1a0a474c8e907a623fa57dc16f15f52bfe10b899a95f73fb449a4af59e962bbe6f08b808d5f1abc4bdc41f090d18ce29886328ce714cc2988b9488c7061c23142db85b60a82191c405064514b6339897a845708ac296439187220cec1c94ae5807a03020bcc44f008e05e2571cddb1b1e157a546c4fb1ea928ee26c857c945f0ab4227424f84da093a514c3d707aa27f250fc52f0a622f0250dc2e305e5281e107863a93130b8c78b49319436281a348c50f0d223c1a337c66f094a12744c4466f967a127c4b8431f863e19bc4984a07940e0f5c1e78b34940f2cdc1e98b62940b0be47d049f9869639aa4cec99d093a127c4ba499d969212944ce48e1964211d4470477d93f21df24ffc50f0a1a2a024fcc39b165526c6107850f04492696102827292b327cc4fc89ee925f35fc68984091b012416322824c87db142c1f646b189f6391a337c4a51409192e1278645842a085c010463b8a023772318c5050a76085421484f88c3b187424e849f12fd18764d984a516bd16ee21084a91c2238c22dbc5b7093a127c4be45b7936212945ae45a39d8a157a2bec1690435145e6da817889ab05a45c044898a1e3fba225c2970625105672084039b321a2426b8eca86d3133465c418183020da448243bb87ca0df21bac16d0f710da6036810906a216044204305815a31a20c0c30503020422182c109060a0f741f7430582120c1412c833507ba0d4c7fa8c8906fa011414b8021036e3d0a182c06d11120424036835307ba0da419a837d05463ebc182436982be0aec4204305910621f43ea84a31d610a7e2518304853b21f425187d480db01b4084829d066a0a7c6468312853f141c1f2856308da30b45d5412b8256168a14ec109030201b210fc16f02da225a0c0c353066a3e3a0afc3dd19f101b608484ef00da0604189829f003e0ce40af833505ee087c50f8a07145228f424e83eb0c96256451a425584aa0f4c1e78b4a84ab2e441eb8b44843f01b40c08339043e3dcc12c8501062600740af82f704aa3d740d5829d1ec23e047d88fb316a62e9c33783eb09a90a7603681810672087c7b98313003a09647ae8297053e0a74084845303b213042a6837c843f01b40c0815f0626007408982550c763e0400f829f06720cd417b851704ae374c2db825d043e1404298859b06d21aac446888507d60dd20c0c15f03021fc21dbc3eb1e950c160b78488843f2e7430e8ba0830304241f2815f00da14c417b821f09360c1412c8fcd03020eec1c180ad04aa14042ba86991ba219142018415111a0fac75283b70996040c3188560860b09544c1850105ee3ad47b084a703560c141ab8f5d0a9e082c260430585ee260c12a8f610356140475a84a70b760b0c62286b1060910567458a9488073a2c546440182de05b444f421f80da042410f8fcd03020f941be83bb93060b04225425590ee0f3c436421f8212260c0af806d080221fa0afc06d04aa0c4c14e8019003a007c0af8109043e1054189801f06723dcc2be900904ae0a7c00e833505ee26540898dd30b6e097420183bb0c3a289450e83eb0cc90eee49a8a3708e20eea201ca330c3a28b210fc10909de057c03682550806087c20f849b04b20c4c00e84fb05ee2654337421f821201b40af82550626007414e82970806087c12c8f5d125e12743f1492f86260a5c00e801f125e3ff43f5492f835613ec17b8a2f03560bdc7ea440380da145c12ac109130601b412a801b080609640db8f5c880701b412a8339003604244c1815f080613ec17b8401132a24bc3f5841f188a19ba12ac10904aa3f347e7825913060c122dbc99b09d616da4cdc1c11b850956084898302be01b420184fb05ee10044ca87eb1d6a3d8425381ab133613dc12a8d891f923c7a4cdc109130616ec1618c45060926563f483cf0fcd057e0e6815e882b0f8420a813b1e9119262758648931f13ec7098a9e9307141c1f2846c92b713ec605415f80da057c482c313052e0a7419c81091d3e0df210fc3cd06f9057e482806d086e04241f2815f1f9a263a0c0c4f706ae3f920afc41f0936042420183e509f614c417b81810aea1a64322815f1056) (q (ReplayFast.packedGroup 6 0x31c75a85050a06141c16a872d0e822dd45b78a0d14fa143c10782e716e22e6420e8465045215fc33447419836101c64b472d822e02b41b6838b01f519f61ff836d022e034c75a8c1b179a00940448e2d00a90db608b8eb50aa213742a584e106da0dbc6328c7d01e210641da82e907250ed62818f6910750db675a8c1b022e034c75a8c6501e22fec4bd85b30b920e842078c8e846f13742708392843305b44c24117822e3ad410c839d073e0db411b8c730a0a141c5b788f302da28321b6ceb5022e03945e64237847230ba10ccef91e15045e08b85030e7d045e75a850509c6154c281850704321d743b387630ec20dbc1b2836d0eb61da4782850b07d20fdc3af8ef50eca39047718d130d12045c3238759046e0ed210cceb51e3e0864283874702da19f43c48ef50ee919f626f84e30aa6141c28681c30cfa37ec343849b094608446c6878b0eaa1dbc61281bb094e09343c6825d1c6108661b2836f1e3e3ad426f85070e5a1dfc3a2850b04323aa420a886b0ef21db43a8877b03762ffa396cf1f1d6a1cb41b2836f04323bd43c9472d86da0d9478f8eb509c6154c78283e907ee1c943a087351d52390408b872c9e4315446374f1f8a0a141c7594f058aa2152c20843f587ea379a72cc4a31cb1086620e850d0a42344c34482190cb6112277cc503073a3c126d2cda51bcd3bc628285031de221fa5fcc0871bce0c645fc4c29824e3be2597c08d197918ce24d8632964f143c6144b1f964e2cbc58f4f178a9612ec26e84e11b5e0cf41c64f1596e20e7c3c44f0b8a06141c430479387320e743c94f0990c23c1605887f09df7083c1318dd49de31414283885b073221c2639c5510a9631ca75aceb51de21eac28287b508e23bd43db4ef19d6a140c3dd4eb59de23ad277ac4dd09be0b8c23384e11d553bc623984770a0622142a58ec5896e12ea761c50310853ad6282850310fe11d47618eb50aa214142a585030a0e3b14171841116f13b16282883c9d87138426e838d1d6b152c6d74eab867e0e32754c16d16b1118e28a84629d3f097c6c182731d3706ac8054e958a6a36125fecbeb17f939660b783689b2f32147b34d339cb231a268fc16d06d1346e132850f08ea32bc7398e40995f061c6cb4ca79a3632bc6534d1b9a3606740cc8d1e9a37346c0d18d32810307bc04044158a16128c20a4e9187d63b5273cc3db022539ae2aa81e88d230e643484e698a1621aa72cc04506f9353e132821304752fd62158bfe814b028405283c6961b12cc5fa4aab9a9e117469a4a55961a2aac1328a549ca7020c02b4e478a2a061c6c345f79b06097c2fb4e459d863a8a721c913116205bc44f4a3182d205ac51849219242270c0b48940924305b40b589208a2f00e428b45bf810a3bd42df813899f7009c02a4c9b9936039c06d8cfa9c7f0f842b6812d083133c608e8cf09c5b162c2d683a09c3b008c02a4cc185ee0f1211ec2130479170e03480671981165e2e185969c2b21cc39d8131105d2ede40087b3030e21ca0abc1570319030601b80c096f32e8c5bc8399176d382e025804d04511a6e1148e0b00961a6a201c30b17f90da620184c906d1100e20185208cfb143433e43718a020dc2709c8930a4e25f423a847712f225dc4b2846b85c6146c2118ea71db60afc716846a8abb1434254855c9c2313cc52b83c69c17089411481271c5138167298de295932b241328a909bdf129c7b94de986ba0e4a245c41f0c3218942458446850f096c10482869ac3011c7fd40a78c96029c01045d18a26174222fc45f08b635826eac5131baa194a5aecbbb09422d726f3c29105ad378604b8119021537761b782a69ba7109424a4dbb87ba3c926dcc42b184936761eb859a9b370bdc2494d97842608926c3c21304be0892245c48b02c606ac0f34c1384b2304a6c0cc25037610324bdc0d51df5121624d84848917126c4bd42b587ca0ad222cc48b08b135fe24d8eaa9adb096478a4ac78a5e2b1a56bc52f15ad35362808fc29a8f14047854d2b89f638fa689c4fd1e11343e08c8de699f315b470240098096002265ec02900a9190e27e8642997313f47224cb187a615d264cc045059530a661485208d4f1a9c7544c8d87d6194a635c2e718ab12dc78b40ab89d213ac05542b3884e0acc2274c4f89522842624c42902ea11425b3cb67162130fe2148450982f033c0554c0d9a5632f40cc8d469817071c0f540e184c23e742c740d781ae32740708c9885330d4414c4c0984222eaa56bc5350a622b5a563c5330a6a2b1a55ac4a5093e2ad25ffc4b309292f06252849f15d12abe0d58aae91f3146c47c4a5d84c229725d6c26304c224da5d5c26104792e2678389e0965310942288b8911c7011c22748e191c20e64594847511c52036016880c82f313d40a98178974b029c0684ba180362ffa5cec4fb1ed52e66479818716e12e5610481ec947328e449945e98bd2086a1d7c5f90d020ebc11e4b938a023dd25c8c51318d92d9e56c825f154529a6130827494bb2694704858e94af0cdc1e445d1970217446364a3f94ba29841cc8a6891972d9c52b4379947a0de45c548b784c228fa45ac8cb116a22da5c7c169171b08140e84a3993b206b451c4969837e12624b3c9690732259a5c4c425093239a42284b8389f60fb46054b7d89f63dda465c26304ca232a58ecb7d0eea) (ReplayFast.packedGroup 6 0x12943c141b3894612844bf417389421d4a0a4c39d073e2dba07cca5515a6097c55040f794aa098c1308a4681eb03d449c894904ca258a07acbad128e097c4a940ef9a16327406f8cf281b7232c5b340c191960304130878d04c62902060cb6b073202c652882651551014e39387cb01621efa023c5330a6a2b0a013c209004e011c0298a27178a03d40138bc700a7014c02385030412030411980f917ce03bc60c40c198c62dd4029c04701b6141c07b80c101e63052023c0db0412052402385070182014a023c047029205cc0658b7518c5069e1708c5482e704b4023814901b6141c07e80370185052610480271649014e28182330291009e0138047841206ca013c20900a604f40698053008e009c1048bca8213005c03c40538212036c283820900a62b940a4cbc301de318a029c047034e034c60a8089008e04240ed8c4b0292009c0e480530b0e16342cf85c502e6078c18a834318c1078e0e28c5f08823192084c20902122f540d9c5030459042653e8109011a011c0138503041207240698233036601bc2c9858900ae069e0d38c648213140c1048be30392197c5f04047821202340f1823703b2285410486590366034c5e8804717b2197465e40478a9612ec0f182370a0a011c2a8850703b22854168833906612f462828507062a2f4402382d097a3034c0468bd9062e32f45ef85850c2a0cd41458bda8cb304240f1823703b2285410481c917d2196418e8bd101a6197a5e8c50317a11966046865897d302342828507008e0b4418a8659948a1962084c1e3046e076450a85050a0e08240e48be90212011c168831517c22fb60418e628213078c5f0820917d2072404181091cc52fa62818be381a608cc630410983c604245f041b38a0608cc5ea4109862a078c11b81d9142a036c0d98109190e0c6c63c4bd18466317a084c5510a0e138408441b3804607640e4847917ea053c6218c8f18a605340fa81a1036206cc7294109866e0c4c0848111078d08de0f18bd1041208dc0698a7d8392197a11bc5031c95078e5f48bed17c6078c0ed8a7d0082308c19e8c1d18620cd4613828d046d29f60f18079185e2fb45f181e301b6082453e4be997da2f8c0f1805101b608246178be905de14147618bf3907a11dc3d54be983c601040e28a7d8a0e0c541a180c30c5a2fa42c4802514f908de18b8237090618ac03982fe97db078c6154be383c602346154bcd80aa19762c685c50685137602280c2872300f40614237862e0d0a06dc503041208b411b80db011a318206dc391013e2fcc11b82090a0a3cec60f802709ba305406d80930cba33ea26ec4dd01a62f2e0a083ff1732318226ec507017d0e461c882090a063d421c8c4dd09c208240778bc3019e0e425e1c50304662fb25ccc08d17c52dd60778bec846f152c25d84b7046d2aee19e84ba846f152c25d833d18e6006c0c78209002a2aec5ba8237002a03c47198c15186e3184631840f176d03d607a8bcb01de2f0a5bac209164b140c1168bc6957701745134a7d8a06015402b80d3034e392a522ce570685289e2818233178d285600f801917ed19de33b80091427003c16b4199942634946a181991975284e50981a10336328a509cd17034e32aa4e6c73b10ba02c43f648b7968a2c92430c17902f51d763ae87248f1b09841318a448eff0f543d7475d8f6604c43d441a9994e1dfc0d4875c8f17098c45b4789950a2aec12f8af68eff329c0d281a7033632a23bdc4a503a91de601d80608eeb3244164476f89f636123b6cd8b1bb2360a3b4ce451e951d9e15d8be48ecb09846f947618a9e19320d4c1a10352069c68a475f9c32379a3aecca1193d1d661ac83ca8eab0f941608ef318b513366bf886b0cc613347bd4751902e0f54409474590c20f5443b47418a861cb623b8d1e8cfb0f5442d4669902a0f3c40b455384b2124c26bc1b71209124e010810f0c9512361eb8816876b10940dd8c2506722b02140c1bb04b2087e03c81ea827310a40ba8c5a81df3ad4632821f02720a04077427b85be0e4a08bc4a106d103be09c811701f203bc0698eb50a062f345fd8c5d004a022c02a85850b5230a4638827b04590db61c582ec85cf22040b687bc8453143c71c8b80843f04e408b813b1d6a140c1168c6481df04e408b80ef1d6a319209ccf21027108664568a2302d624b209cc1390432140c3f483990fe1060e10f8a27133104e609c811706da086475a81831e4208a4778816d0f6508a628183ff07323bc40b687ba830702b407d820f0a06031c1da83991ed23b2c2f881830a2622320c1c5030f76137c26e84e10452060c0c382e711090ed624683b51e421eca246c5031e4221da1dac0ad01f6083c06384df09ba13842878e7d0452060c0c38f2110e60ed4173c2e31d563eb209cc219022e0db475a850302720ffc173446589ae086a09cc0ad0202140c11682710166034c60d8bcd01120154715813885cf3d6c40442198a0e1ff475a82e709be137427185530a06141c2708219142a0e3428783e90a421a1c6c68465142e37c41328b41139a129c126833702ae124c7d68c4f142511962838503142a09747718a1684333c2c1078117015a0db407d8503020208b475a80c70a1e148434486870bce17bc113825d17020a1c23285050a0e086444a44658a0a141c24642e78cfa045c056836d01f6))) (q (q (ReplayFast.packedGroup 6 0x15ba04bcc63193606c4040800d03ea202a040c2110d8e1b24432886f04c219b46208c07025e04cc3448693012e042c2fc86090b7208ec0408e5c869320fc23a87aa83eb0fac63241b184b21fd4006cc9b04b200340d881f50732205a0fac1b1001a318c12c8c9b0cd2205c40a87dd0d2214cc1a58ecd09120a8c221837102c6206420d84528363155412c800d015a31a4409419b8842118a05ac2b70ead003664d825b001a02b42aa80b518d220ac1cc8826816b326c631825b001a1cbc29a850f016a20a43ef834b1d9a12241b88ddb02c610ec20d8689105a18d46d18452816b155412d800d015a31a4413400d8426143c12f800d1b1633b473b86890d0e1a4c06a80950bf217bc3048d83044a09cc03481f51df90036006825f042614d428780ad0a3a13ec64d8c6304b615540e48c6908b2012c2f385f90b36360c11e80b5164e09d472a86070c06031c06c867f0be616ac1128e2303ea05340d8848109b60d241b287af08ea066c5c08959028a284205ac2130a1e097c02585f9047a343c04b8d830bce1474071823707e2089c2bf85f30d26181c2908273011e07bc2a882070bbe17742f085a51c1a169c3468de1026a1a443f280b5005e2e022a8c1a517021fca1f8c12d015a031c0f8c22d01f9012e12f82130a1e17c430286891a560894113827504e625ec0478c70801b097c10981f10cda31946208e7715c6047c3448693009625ec2fc86090ae2360c5908069001907c612f8213039207c476887691d8e375435586ad0d66023c4bd85f90d1617cc30485b11b0634ac2bb81ef040d07c66318c9b015a1554634845903e20fc442c83e904be15842c183eb080e058c5938e55087e031c5b28dab08a10fc650683eb141507c6056855518d2326c1cc83650fd2318c64d84590a6a143c27d88650d9a0fc40f885e30b3507c612f82130be2181434486ab136234ac5908e4113ae07c422d85508bc7179c2fc85e91702360c21d8481035621c443a80dd95820ce46e9409b8a1e097c1098e5b043a17942f685e70bde389c3498605136208f4695827504e607c4687809b01ba023c2f18e2886430c845f64cbb84ea39347204ca39946113a00cc01d0032030a654c1ab17e9329e3b38822993b0cec65a4c9b993a326a651cc3502ee1152650cc49145d327e0828ee2993b153c6d74105820a31f663e883504ca1fda64dc5550a9e104264bcf090e7d323e29a8820990f097c11e4c09904e0f544154af195e212a45794c07980e3022468c8cd0936234263ec25f1ce919b63368c4098f30fdc6154c7183e2178a636cc5f18d1171e0f785c698cb09842f54c6387fa0d642aa825918c330cc1e283bf066a0e5232ec4eb09c613c427b865c879304441e44581907616044254c5f816e02e4010408582320212258c4a109610026048800898bb02447964c5588ee3aa232cc3170cb110b628d842c98a7020c70e44e5841213922e1c0650b850ebe29a83ae8533141c14c46af89361aba294c5630a51313e2518f40972b096c5ca441987c610624fcc3d113f101b623c806c9897095c3254c4382f605f40a88e6a810b021409a4c31817602fc022815e985f0adc1964c2b8ad24052613c3d7054a0e646cb45158a2a32ba125c24b1fba1912611c0b9057a0e0260fc2ab06f912c61ec84b0983b13ec7b84c1b883a118a60cc33d05e603b41ca4b258a0e2c92336ce4d14d105fe336817e982b2bec6ff4bff8a360e4a353c49b0946257a08ec11f023a1a9a5fec2b7089d15be0348e06871f0d4c74483f717de0e3c2b7841297f72e8479a4b3d8726027c59e4bf784d2341a5f4cde504492f9e2878be389f639225f0c26512a118660b684468bd314d410986808b2f0d6462843778c6a14041bb86808b07142c108858f17be17a42f284070b0500b601682a70b2e01c2223c5010b32151430c85ed088d2eae251816f0cb6179c223c465088d24e649c84f3080517562538c448ac3144c131820f0a0214bc2cd85450ac218ec2f886050bfe0fac6368a690baa2eaa5efce8518812f760bd8e6d02f92f6e2a3849897b3193411644b98972155a5eac35306162ff41c14bd1856e11525e5c4710a1a37ea5e3c33505d917f612f826515c1133e2ba84cf0889121e24385fd04752f165f58e64978700f403c4bad894a12844c84b758672126231fc3990c7d2dae0dd825903d52d9e2b48d92964b15a46d94b1d8a023612248cb0d17ea0cd42484ae58a6e155a569c4b31b712b0e2678d9888cf1534199442d885a0b942334a8f8a16143c54747938f263c52077cc9b01dd2aa61a88fd29543169405a4a7d9b6e135252ac1bd055a2f4a2a8ce5d14d2023c75e855102b5291e0478dde948306b46a74a2784c6269250acfff1db5258e0dd84989293008421981bd12730c2c24c40d781a602fc06b48cb8142044a006c08f00191e0e048861e8efb055c6fb81ea80af10145ee80568cef00ec02e400d83e6386a004c11b01ba002400686768013037408d80088eaf10942294753891e071a0e0c1c71d76070239bc40517310bee08f82fa8e4f022407380548013002416b465f8c5a0d1a32ec15d038d196614682fe8b9b18b470c828a80af023402b44af83f212ba2cfc2e90ef115460348ee4831717340c54503934a38242be40478a62011a220cb1d0ef908de399873707321cfa0f1c75703b7) (ReplayFast.packedGroup 6 0x2ee65ff8bb8974704ec63747979746241a3a6c74d08ea1e5a638c51d0b712f166dd833717892dbe1ec8b6e9773245423a8bb898cb2d3c23a88ea98c7265c23884770c7623b25ffc47108ee24625d1c47517452f161ee8bc494370b8c1a88a1b01962ffa44ec2e3166d199624d889c8bab13cc1e242858ad613ec2cd86650d56097476a85d5050931561ed83f918e930c615e82f5006e0e02613c08103d5152e2a584c29613237c23b8b0893cb229423b89e4981b34cc7e542af87ca301c1bf837d055e317a603c3e506aa362462f82c3070919360f3864d03d125f64be885697db14b42cd44698ad236bc61542e1896e0b84234417f86a605fa5f4c3d110cd05fe283853902fd2f5e1eb83d516712f2e15e8be4977b14bc2988bbc962b09646c044f993ae38f4590435b86b613e205ec0a101792bd60c68c0c8ed32c5441c413384ca32341f586ab0ed23b1c57a85f9026605b40e58d82954b0fac107850f09f632343c58ee30d5610fc765480f87d223a2357c845107a203c3f08c550f55125e1a584968923146c24844198ad21062245c49b091517f60d686ae847b09946c68e270ca60fa42fe823c8f170fac66d45fd820636ea0a5c14b1496052c2fe8aa48297052c12f878b14d52f261078bca97670a8c0568c7a864b107c1924b8b86a213e25b2cd8906fd02960528c30962b0f4c41b4ae990760f5c41b431b86362ba418c8317199d2ba66ad831d19a10c6e6698d6506363572573c7410c3111267468448925f322c265895a8c6f0f64152892f0992132c31b8f0c95b312c47b34ab182da10741078f8d1f1510f6221843d1f292a3e1f18c2b066e0cb224bc5e908723c1a122c425061612640de824506be0b145e942458616109424c81bd080609246e78245058a0ac424942cd85860b32124c40318a20c2c124833f092d10360dd840d12c52526297884480fb01f470f803f0ead0b361668403021e2522529c3df0aad0eee15783ba949b092408a4a0b87ba32024bec533196125ee3528c52925f128461344c18ad21302474c3e10821208e76984f318a1068e0d18cac89e30f84637415989ea13ac27884f702b1204e31084628c63141429d863113e91dc612f8caf1ce6025a33ec03700c1086633e88708307060c10c428385062fc23b0c25904991b361f08384870736241c146cb98be0e021afc36106be0082336cf3509ba114a334c96306723092326c03f02f918ee1eb87b28c6714bc29a8ad88c0710cc0dc8494824f180c090811b024e33f2301c6030232048c67a460399e233ba2f1c259037607a2082c10518fa2082224c41d02da11222f0c4310866317a2efc507179117766c58d8f13ad16e62dc87bb08e21eda2dcc47308ee22122d8cc9d1b5516962d28d11080a24ba2d2c407125d160e57d88b30b0305ac0b6893487372e2c1cd8bb28aef09a4322824e8ac336fc33f4555917e231c1cc88ba83133b3c0c48de68aa30f8c196433199463124156432d86623c44196454f8a9e2d4c25289a68a9f128c250897c8a93128c2508e12889311cc224448984021a52191cd9f05f20c8a23dc51111190fc6151845483eb14441f58de283872fa413a41b184be2f5c72341a589fa18ca040cc63010200343b0886c8103153c64d800d0102193443b40818a9e0034040864d0fe102062a7825b04b2003404087610f7608b440f880904be09a44468d5707d62bd40d28ec681031934419400d810206c41088535001a318c2aa81c903ea070c1f8847b0ff21d9c5cf8489079e0f5c4244489973e18ec3fd84a1100511ee006808103ea070c6318c9b08b23ab40d881c90ffa0fc66f585ed0d26026c6c541c383ea02040068c9b18c6096c39783f11d5a208c4138081001a06c464d8c6304b61cbc10885350c7615545f28c6905562e7c23d8deb0bda1a4c10885350c76096c4168da10942070c62f87708387128424d81c315d22b9c0dc8bf488f7294c2508a4c87e3326c631825b0e5e07d4040800d0aaa329c756882683eb326c12d81f510550a6623a88d683eb020400681b103ea326c6318555039220ec3b3845910b23a0404d880083eb326c43880810362003464d8deb0bda1a4c0e1887303ea126c64d854f10ea083625984ba83eb02040d882110a6a003464d8c6303ea39bc22c83511dce2a3c1e9858083eb11dc31d845910762e7c47441ef89f6375a0d8cc9b04b2205c6318259193619a4040800d036207bc1cc881283df0964740881283630d446318259193619a40408555102a14cc4078b9f0ece204440c84a1162a1fd20a5c78b1561020664d8c63132a096c27d82590aaa15243ef87dd0fd214d4040839f07321ca43f087e518d202dc5f28b9f0ece1f8c3f584a10b3617c45cf87e305460d446118b7b0fda051414c87db018e0834287825f044d020612c87dd04b61f7c3d1851d0fb608b4287825f1b161a1c34985ef0c12361c139819f1ae50036040800d0fb50206006825b01021fda04bc50d08ea1482040c0ad193615540408c69012e042e43c839910c5025e056855518d206c46318261012e0e642c187af02160fac42b410b84c23b4477186b30c12069472e40979936003440040818362084429a84fb1936318c0e48081012e1b2c43c82610a1619b46328c4115c62f7c60381190d121a4c1d485f90b360ebc304823b029611ec72e81ef011e)) (q (ReplayFast.packedGroup 6 0x104a192c5691b5e13ba060c0c1064a32c2060c0c1064a0d245cf85bb0b69195663e861388e211dc46d45bb989a0aec63f84290caa11522daca9b177a16d423a84710f6916d62da847710f516d629788af121e0a7c44d44ed86a21b2c16e82ea88d714c4595839917610ab613189d70952116c4d887ee82f32e141cc8bae818305e40608325069226b4579840b20320ab40b185170eb214bc28e84ed08ea155447984fb08d60e6445644ed8eb214bc0b188d0855b1144156828589e6139c067827a82f30c9465883250b6a0304192834908162a9c638895d18f9030619282850eb20a1406082570ad614ec192834915e63b5c1e684ed07ce23140b181790a2e14bc28e84fb0b361a64355861311a211d42dd855511e61fba468c76f11e61e1a462c451187e0ab427a810f13351e1e7c48a108edf2a4c1cc8a80850b0c941428cb08d4f043c57f4285864a0a142dad019151a328c23a82998f5a12743dc42858ad60c941a484c309760ce4253832d13ca0f7c2da8b2307d627e20d6c7fb093a201a060c51d050a2b5c19283ed069213ec0d68af30eb2030420590190a2e166c2a2876f0d5617fc48089570abe0e6414c8afd07322bc20d6c285064a0d24353840b20322c141928a8d12be293c0d68475122e29ca205c40b1c022f420d6c4fb035a22d44628df511211a9e1428ad7064a0fb45dc8aa70d4d05260a48786850b0c9446889ad0ad60d2414284bb05be0cfc58382f28eb324341cc8cac850b0d24468832515e613b428b90190ad62b5c27d84bb05be0cfc19c82f3072a0efc6d487591962166c14286ab11ee11d443483eb10e523de28e85550f7223dc2548e3104ca1e9a579cc810a3a2de42da48d1864a23445794b0587da376c3448ad709f618742cd4af3a0322b5c1f684fb1bb61a242cd866f0c3a267465184750f4a1ee43d38e990f411e5e1ac8c608b6b16d43cb48d1864a15ac1f68349098612ec2538339065a0f341ef88d113cb2f4415b8e4f065d23465dc89e511a22a32542c97f07ae2682514c51b05c60d4459e8c68940328a450683d91401263e546898e92b72a5c1cc8a848d4f256c4ae86a68edf13ec34c8d8d0a3a142c54680c10ede3d942af4ad1904e0f644124ac99f2e1ff2553cc09149e3e5c47f4a9b932e11dc31dc63b0f592a2642d83d9109925765278a891519255e4ae8956949f362c34986090bba3d94590478984be1e241cc8aca920329645288901149d2a2654489410936250a544c49f09462a6a4aecaa714822bca353c6a712ba2c12533ce67151211dc5848a6704be232255fc4fb0a1637cc544c8b508ee399a533c8d508ee2b424f2c91d0a3a299c5f988ff093e27944ad84770aa927e63d8847710cd0a764c9829c91a3143c6ed8ae30d0e09946c688d108ee2b247488abe93cb2a7c548890187322a3245ec8bd08ee2a7c5448a911daa2cc41d889f8917b232445e8ed491e72e042f684fb1d9a145c2a2489d8ff60f5c400446b942e277c6778a0c864b0d2423583248ccb1ff41ec87fa8a7f24043d7436b8a363a72192c66518420f341a4832508ee200c1b587eb132e135463785e7025a181472f882d174622721b5cb9f08d20862192c7a50f6a1ee43d1850f079a14fc0b7832506d61eba3bfccc10efe23ca332c9e519ea33c4332889899eb127c251887c984333c43d049e593ca3084678c4770fa130864f287a097e7250423b889093cb14745f9822d02f613ec5de8cf108ee30843f789e50a6208143b782631465308626a81690bda30842a24cf18f6a2fcc28e822d177a05ec3d1829f02de30825dec7a508ee200a48ec52f0a6224745de4bf38ad63b1247fc8ff14fd299e54d8477118926ae533849f1275245e252849d1355233e1fb88e8835b245c461889b119e06b446d496d819e16c21a4c96d069124be151892e963312744f6496d98d62fca4b2cb1912ca12744b64b19893e129458c4cef8d3236347a58263080e0a6a5e0c5dd04c62f042f54ced84b2339613689049717141c5c54c6b884631aa66dc86707a62132497cccf125d334e2f285ef1b9933464648ecd1165333e268837299830f543d94cbd9d9a249243cc3d510f1326e64d81e6978312ac52341ad835a1db2523cd8b0d2618247de8b21023e291a5c3cb870fc91d763ae84751c29257e5e08e13093a257a205c2b708152816160844e86bf0d7c1e249098bb20fa4660490187b21eb247bc919122e23b44808909140a23da658c7bd08ea221a657cc5f1e5d2c5e23a8b1696e315a428285230986079619c8dad019a07945b3490d975e11d44864acd935a147456642ad88aa30fc15649ad8f2611d44d68b71073e1d1a4d6c3991359322e15d8c8a96e32dc423a88f2995b2e1423a88fc8a2f26741cc866e8817102c19744ed97fa139c27684f317a214142b58f830976145c19e8ce4994f1f1c252883699471f4c252884e993b0cdc0c04c9b9fd607a2645c2b3089e13cc21486ca96070ac42274acd8466050c05f8ce71a16273423a875c91b33e9c197479187b2213a3c3c79107321e1a2a5c54b004e082a466c4fb18c631c4466847516063a5456648cd919a3a5446c4bff8f6a1d3e23a887a8e9b1d3423884770b6a0e7c3a7474d8e9a0e7c3cb4b7987322ffc5bc4c8188e211dc2da839911ed31f6581847511b131d62388477094223b25ffc47511e9) (ReplayFast.packedGroup 6 0x8de1a98a571b75088e11b82230e790dc674483070fdd088e11b8371073a217c1b8839f046e21d44208ee105460f845cf82230ece21444418b7b10f908de11b872b046e0dc41ce87fd06e20e7c11b800d0ba61a341f087670ff11a36554853114c2227453782bb093a0a145f1850d1525174e1b8839f046e00342e98ee105461a345318e6914d51a3677082a304460fb443588028ba714c45488a610ba6126c1e681a517c60a8c28682851525133643584cd0a16272232ecc1d034a2a7a2e9ca9114c2126c5148be516362a4a2b9c3e918551216287828f8a622f8a11bc371001a0a3c11b84850e52143c29086890bce083c1148e8b02c601ec75987331db60d945be873a80f7143c29086890bce3a2c11486870bde083c705807a890b1ca4287800d06fb083c7818ee6846f0a3c28e8371001a08dc298837d079a0f945f3849d0e610a3e1b8800d051e12141ce87e5073a143c29086870bde083c77380d91722218a242c39d104d0a3e147850f0a6200341f085210d12179c2428e890ece2aa41c780ad0ed23a2c58c8be6890b143c00685210d1200ce2f3865b1dc23a2415180ad1afe00ca147c371073e0e7442c8371073e143c298800d0a421a242f3828f0ae60f341f28be7093a212a147c39f0a6212141e683e5200a2f9a03dc02f0a421a242e5853109f6107c607886b02ce1a0404c828f00f61a321bec50f0a421a2432d830506a21d6c1be82bb054635fc3b143058a1e148434485e7060915ce1cf876713e60c161828e8a890b0e7c28785210d12179c32d835118d20df405682a31d1635fc51143ad82da2e021d5c49b1005065e2878b810572065c4d843718a3a08c41a7c00d1ae500ce74587ea8027143c28f86890cb63b746bf85cb09361a1c2f785f90bce14c47f78f570066004a17dc2fb10f90bbe24f84ec8067126c6c586870a62143c10782ef1fdd004e0198c0f083e14c4287820f1d16059c1b88e0b051e026400985730ba60d3c1d583ad090a301464381f91cc1195624f849d1279192e1eb8be68c7f12743e441a7834e212231bc3990c6d17ae29c8a528bbb14343b844e3898e138a2dcc0911735103612c840c8adf109c5814247848e19722aacb750929133e27e84ce8a9714ec4fa424b8a5e3812121c243049513b61ea863e80af023402b44e38a7a2b0a26dc3df17a912de08f8782890714d4743442f92ce25ba1b3ccbf0b850d264168739026221c2197c56918590bee006885115b2217a17acbeb17890bbe27d841f10d60d9c26d42e1879e219a156c7fd07a21ffa142c2e30a360d4459e8c7a84470f8451441fd895217720fdc5ed09a907ae4568399115107964e083991379070642e83d510e5069e1e7884a831b1e4442e412b8fca0f643f1412790be0f6442841098ada233a060cc49031a0daa006c00d06922e7c0068349018203e615d8c8b029a08e417a40c181823e0c084800d01f22474093812b04020c940d3412b97723e0c7a684bf18c6129c55f4127821203047c1851d045a00341a4853b04b22c94095835118620704093817d03b2007c676412780f20d4412c81eb036e049c276826d02820aac1bd80a701f907063a6875c8257030400682590692130c2a6812b03da07145f241a781f2299c466414d85761152084c00d06922e7c0608109069104ae261854d04b22f2c7f58bdc824f0dfc60f8c5e81f331d4632849d122211d45da40d794460e64507400d801a03041a48f83009a035c2348acd15e60cc41428bfc81af01340c980c1069200347c1826d01ae2f4415b8bfd16e213d40a080f90ec2049c72882fa824f267c261854d185d03e67c18ec103be267c19740d781823e0c026854b07da00345dc84b7055a0794291404d86920b840c6842f034d003606083491f06042427183311892035c2dc851d045a00540c9826d03920d240a089ad0aaa1d6400682df06ba033c1c9839503e213ac19b833f1ebe088c12781c1024e03e46838d351aa635246ac8091009a07f40a684830add035e1a480c109c60cc400a80790212064c7c1826d0a3a08b406b83ff0ad2148c6d7833d067233546b58d5f1ace34fc6b88d5500ca021c18c804f03f604aa06bc0c106923e0c32a84e30662005403c801d189204240c9826d0282192c2f5805d05be0bbc15182fb00ba14741168ced0aa6029c76080d703321d2c3a387430d221d22325c0c11f0605040c9826d04b20bea2f5c0c106923e0c28e8141045a0cc400e8015032609b432581d9120a0bee658851d045a03e457185eb1a0e333469a8d530122019402681fd05f5192e198801d002a312460585530c96029c46580fc8cab0d2406084e30662005403c801d18923e0c1368695097e07a419f833d1f46029c1ca44e381820d240848f8309c62bcc2dcc5690a4636bc19e84131b620bca271c0c1069204245dc8f8307da19541568523094e17745de44b79f060fb45dc8ddb0d0e363434486470caa3d3426184bf0a9a129c19c85dd11fe105c45e4109896e0b84622818d02121df207cc0f708ea22d207bc0f701f105662718158855b19545798ddb0d0e36342f785b908ea11c415688c08b7314742dc887a8ebb050c3ae8d0a8f33127c5ab45558a3a1dbc23a85548d332f5c5b78b4681830d2406085690986148c19e8b3709de082a2ddcb7f073a1e622dacb85073a1e6a277c13b07f6))))) (q (q (q (ReplayFast.packedGroup 6 0x200c0f281a50c3207bc1b788ba824f004c08c800d023b307429889c90cba0d440f782a3015a0e0208cc49b093a29c2017c85f07aa21d2009c013005e1fbc287800d0a421a242f387d509aa1ee2059ce590fa902be290806d8d121a2c32d84ce806718d424b402f80da0724009800d0fde02cc21b8505006602bc1f1802f065e2072017c50f0a421a4c30486870bde1a242fc85e70452083c773802f04be360c13981970b8d02be009822300da1fbc059868d10be21d41cc820f001a143c0198ee7015e1b4c29086930c121a1c2f78d8d01a6222c4eb8b2117223ef40f98efc8167004c43e850f001a148434485e70fde02761d687b880db004c019806d013a143c00685210fde08a40b1820f0d0e17bc76d87b911062d24445409d8a1e003429086890bce1fbc4288e8b0cb61a2c093800d05f621f442f836f0942133a036c06d0a1e003429086890bce004c1b8406d80260034036851d10ea0f1442f406d802601b400687ef0452058c28785210d12179c74580ad10820aec03dc45309e60e02036c01300da01ec009800d0fde143c29086890bce2d441d688ee80f7128443e406d8a1e003429086890bce1fbc74580ad00da0bec43a839910bd01b6287800d0a421a242f3865b0d160d446448c7b0e920a8c5f384cf0ce500ce418801380da0034019822301a6004c554807b01662a3c08c87cb0f9e143c29086870bde1a24298839909da02743e141198a1e148434485f90a62127c775875117cd02762fc825f190e3efc08c809c8167088c019806d001a004c03d819b0392034c08e8081020a2c9c09684190a1e148434986090d1217e43f480b3102d0476287853109da0e6429086870bde1a242f38105164e04bc04e87dd0d7e1af44108197178102762fc850f0426321c2408227013a0d2c34240b38bd208a203dc013006601b4111811d00f62a3c554800d0816051c24f896701661efa0a3caa90a62143c5f384ed028e2e1a03dcaa9001a01ea08ec033002614ec282850f00da003429086871b1a02045b3811d028e28ac4eb84a9144a146c7538edb08460ac416281750a95051e114816317a220ea08ec00d044600cc0368013085a066a059c50f0a421a242f382291d16058c05780b31db60594114820f0a1e148434986090d0e17bc6c686890bce098c5908cbb13ae37340fe811d032e023c25581470da216820b2c1631db6143c290820f0d0e17bc06986d7110e2df41a687bd02ca061c34d442d8a3a0f161cc8b3283372aa403dc0d300f500d601a8caa80f7143c29086930c121a1c2f78d8d0d12179c36287e510c63a2c1318b211976275c7948b90802701b4019822300f62a3c287800d0a62034c0cd801313262f8a03dc0330a1e01b400685210d2618243438d8d078a01ec20c8569025a13e413a825f10410f16019807b07c631cc197407b801a088c019806d0392143c29086870bde1a242f380d30336004c03d83c509361fac2168733110110b6287820f1c1621c4367888107322f021e2c0d30336004c242407b801a14c45f3849b10b5004e5c3821900f6004a0cdc50f0a421a242f3835107ca0dfc3a38ede80db00cc234851d0a2e00cc55485310a1e0034604806d106a14845f186890d0e179c31a86471b1a0f14216819b08ae3e6c75385d315b60a8c5c4442d895211f42e989e3166227821e2caeb15da0f14748419b8d1e188421689e703362292216c68f0c421a242f385d303361ea2036c517006600342878aa9181214c42908be30d121a1c2f385f91b1a20d4036842d020a157a216c47f0952353c2e989ca80db0f7c1ac842d00da3b52216c4a70952174c4f3851b1d4e108c21682c50c61174e5c081631db620ba1e2c9df15ee2854578406d87d201b41e24517806611a428b800d181214c42878be3093620b228bc00d00660f941a885d306fd00ce39d82230a2e14c4287800d09f615a43ac87430a421a1c3458d8d00661a443a58f3102561d6c78e82288e970034298874b17cd1a46287800d0a421a1c6c686890bce3a2447480ad07d23a2c7a5831f166a2f9a019c50f001a1484344853109f62fb401986908ba702b42e9475b8eb62cfc8038b3a8843108425484628e77143c3a1800d0a421a4c30486871b1a145c2b487590e561d7439d84f910a91d7628785210d0e17bc34485e70d1613ec3ad8b3f13fa1ccc473475b893a25f2348c0d3001a2a24095807b0d211d661ed8bef07ee06043cb474d812e108425488130d1d1d0e3a6800d15a214c4287874317c51d3628b8e89015a00342e9472b8102033459245178a6200341a7874d0e56145c80c8be68e570d44287800d0a421a242f384fb0e922fb45f3872b12ca08a40b1814c8e9b0d3c298800d0e9a40645f3849d108e0e64425474d8a62003428785210d12179c1a8874917ce1274111874d106e31fc05b83308e9b14c4006850f0a421a242f383510e923db45f3474b893e18fa3a4c3cd125619d21a7c51d045a0d3a3a3c0ad05463a2c43587ea8e7714c439d4743893a209239ec3d717c517a60b18e9e8903143c27d876d090217a239dc49d07b22f9a399c263032d1cc604680548e57003418f8be68e531f8c1e987e68d230034009850f001a148434986090d0e36342b484f91101085612c821518bd1a3609c8c071fa5174e28785210d12179c74587de842b08540db88cb1b85) (q (ReplayFast.packedGroup 6 0x2dfa1c2c4a1094a1f421b9c3db1e7d0d7e7fd835e863f129c6cd42f586a21b2a0e9c63503a50b4e17a8c88856305a45ac428f8a7e0b4c2ce4241983a22ca0d4cd9d114d066e1098240829b2af47838ab8826f0e641c2407b893a0f12008c01100f61ff4257813703363b6c008807b13fe13b40a6853f01721f2a0a6c01100f6053433784ed183a218a0a6c07b002212bc3ab82991db627fc276814d0a41066e2578137002201ec4fe812b1db627fc2768929094a3cdc14787ee829b1a242f383a90f5d01ee257807b026f2e540e2845480f704dc1cc8f37002201ec33284af09da066c60e8a6b029a042a0cdc9ab029a267209bc07b1db630fc0c884af033608245ca8bf1026e1e920cdc19b002201ec3328edb09da0fc40d486890a3e143440241a98bce18d41b987a514761f020cdc7db00f73b6c61f8191095e066c03d8f37063e1fbc1048b95093a2fc40d488a683373b6c61f8191095e01ec79b819a853307145ca419b89da143c29086890bce0a6426a819b04122e545f881a8833718fc3ea407b9e6e00440cd901900f613b4287851f0d1218d4497845480f74064158807a83373cdc0cd44d1983a21120cdcedb095e13b40a6883f0f5621043a68844829b148c19e833f166e04ec209407b89da2f9a031c50f17c630746474011829a00442578b95038a2f0c03d40118f5600442768edb0336329c031419b93da24944fb84a503350e162878b1309a9018e0318385098e1434287889d09a10e1629086890bce13542be889d09a62f8a0cdc50d0cea25245f140b99c721352031c94915d22f9c49d4011829a00441f080630ef202e403040118b4212bc67c850507c213b428e822f002209fc0cd40b981720e122d0cff1095d167660e86b10a6a2352298cf5317c50df6287837c89a32f9c532432f89a20dcc19744af9e6e004a020c28100822daa246c51b0a950ea63f287cb09aa1ff21acc16904510b4e3d684a50f4104be0978e8b0e51074e667859a82cb1284251893c823b128425188928213061472086890bf2196c285852f095e2f8c08e8165025e1994084889c82cb14bc2858be3079a390434485f90cb6099432b8d4f1a363b8c08183a903560fa46198f3102ca074c74b82a317ca06345fa8b68823b047424687c306b20fdc2b688cf1e7a0b4c0c644af8a5a1284251894b127a353c68d81ab17ea25e20c2ce410d0e142c29784af17c614b4298818512821294538418584ca0612257ccdb10322a2411e8802830b390434385ef0d1217e42fa850b08f2346c1098d4f044a06ac0c28bf5095e12945a74531956612944a645178a92133a27cc50b0a5e39045f18689099e190c250889289db3cdc00644e98966148a267c899094a23aa266cd1b1279132e5c28b7f099623f2246c48d1021132e79e898c89570e644c244978a9a384217ccab705f22b12243c67105e512163c782f90f0912065a98b9705f22eea12fc25f11810f161e286b088ff3e045ae43c5878a2f8a23ec7b50f661ebc31b87ac87a721b41e9885284bf22ec45f88b904be230a235c97315b2260222ecc35145d077618581dc88af2f4c00642e185c221c2216c4fd0cf11066140803d16d50e0e20d8c3c836706cc1c1440b89920b921f1c41b12d10f3e43c886287670ecc43143cb990e0e3c6c143c58a1a143c3b7425f88e218da058c25f0f1a02c21d5c4b3085626221cdc4a1094625d21c7c1ab020624e2098c833026221da1c1cb55094a26a21c0cf0706e32eb45a1435b87d2129c411434f974a093a1a6c3e515c90cce252884c854313a427382a084bf2b2c580825f152d0cbe297853316d90c8e19184a1094625c2191c985094a2ce2184c3cd15c9076e25181da85f73e9c1e5419d896a0672172c4fd1fbd0b16089824e856314bc23542ad86121262113c4a9090d088e1cd879e83fb0fb4290415985ca05620d6c5a51ae9065e0cb891a834b23e41ad802083470cd419e8c5681bf34fc06f8cf6833b151c24a4137826e32cc652819d1a3904de69881a31a3102260448136833738fc686419791e20be448141399ac6351422e8d76807f00fc3aa407787ae0f4c432403f85820f94199803f070604e403b41658f920f4c3e6411d90220f4c40a41198f620f443d740c197d2216a009c0c10026201a060c0c1032e004c08c81650cc904660608013001a047454786550231047608e80c116e2003400981ad0231065e009811d018214c40068aa91d1202b41c7812f032e1cac32a4147983a2722097c7fb07a61ffa08ec0131006003400980c1023a04bc0a3816598f20ab20a3c00d0026030408e8665025f3a2477080ad0546133208ec00d00260eac08ccc1d1015030608c80c100262b2440083cf0ffe36443fc41198026200408c8013069e0e643fe411981822aa40608013001a047424d8b9f14c50306009889d002603040a3812f093a004c0068c1d12b503060068013023214c4060865517c61ac42658197015a322463f8c7b0546059452d419783de1f6a060c00d0446004c08c81470182065c63f8a5a832f3224298849d17c6132c63f8c7b05460596400853109f612742ce86270646297a060c531015a02dc060849d0662296a060cbe303de14344e280c11375051e00680130a6206b435841198026227408c412f94da0e645374127a04229fa08cc013023214c400681270d62) (ReplayFast.packedGroup 6 0x7ec23b872d00761474116814718ce2f9a026c1fb007601343a087de809b12840fd872d046e143c0fd803b0026128423b803b009a02bc5f1816b054a14d449189df0276272a11bc4a103f600ec39689b883f71eb401d801303b7076c23887b707561eaa0edc7a303b614fc31d837d0f49076e3d184a1015e076c15182a5015a1ebc3d28a0b17ce14cc3d840af89f602bc26484c71cfd04be366815f015a04ba0f7cbf1038a0bb20f1c3330fa1076e0f784c709a63b9a0d3c473183501de03b81a683670f7411b41a98a0e0d320c4c431055906161aa83ba8307098c3c441798a5e33ba0b9c3d10d0505962808ab0814b0f740528c88826f0f6409b413b8502010420c8015141619a427a811318b100ee7c1803a826f12842ac4127854a285a08ecf73094e122a084ce3b1d2102e612e84a7162901b61048f4c809b138c2058be2807700ec02680b9024e00ec00884fb021201b408e81db0a5e390434481a90a5e225c449864b112101b6008803b024e02e4084806d036616040f184e3150a111c49a406d802200ec09380b900da04247208689082a14bc33a864280db004401d81270172042472086890bce01b4297813715ce249a09bc0110076049c05c81091c821a242f3806d0a1614bc39e818306d224b2084c1090312076a084c2411c821a242f3810902e625da084ce410d12179c285852f0212129439e818314462e04548410993320f5c0c2894113323904345852f17ce095c283852d02f210ac58684b317ea0f7417b833502ae2644324846e8173049c00880b9023a076c2978e4104be1a241648bab114e22b431b88a88173049c00880b904820424117813b169a29e409b8a0882770a9431b8e9714562a5c0fd8662821326844bf8637131902e600881270212390434485e702ca02e43e841278276004409381da8593224c447889507b2156212fc8eb11ea0f6427c413b8276097c147c7d903c7078c5d587f283c71a240f1425f82760044120ca33153e0d644d4422f9cb2285a0f1c5211cb23d4a09dc13b0022390434485e701721f440368053183902e672086890a5e02e4029864281732a241998c1c80a71d04095403b802200ec05c8bb9064a014c0a4863b0a5e1ed40d7c471115e0a7c4614149913211c444d40538a5e004427d847708ea265c4d18b4f094a15d46e88052817300440a480b9035e076a0d4c415035222b20edc8a1122a396445941af8c7613e20c4c90711d60f5c27c4179831a14b205cc3ed002205e40d980b90b0238dc51b8e59135d02e65198a9f017226a20bcce410d12179c0a4817900da06220bcc179002206120bcc03b002205e41f7418d8ad62b920c4cc1d0e5a19d20bcce410d12179c29784fb079a05e4036859a82f3390434485e7183a1f442528173940613545384149802205240b98915123223244598afb179105ce008814907da22043ec81731f2505260a48011024f390434481270f422eac3d141738cb62eac79e87ec82cb01b460e4149807604ee09d8e410d12179c036856d183a1cb4467872882770044093ce410d12179c40185950fd5014e23b8475134628b426a8a988077004401d805282131a643a08a0080db128c0b284a10211014e80c805317722bcc6208a8d0d12145c2f3812680a740641f6805304be385c036813b03d6307460a8178827730740bc85811bfd014e80c83ed0a3e1a242f3847d024e2e740294127870a2134251816502130eb449340538cb6132c44084b10b0237fc5ad403b82e6004401d84ef18aa0424029851d045e00440938c1d0b76160c05f8d2119be0dbc43140538022042405f851d045e0fb428f813b1a46339c3448eb3139a014c32d844302de3cf4120411d823a133a084ca890a7e1d0439440d7861e0602036c69901ad00ee01d82a300220424036893102922ee4579818882930fb40d78e1704be052476c879280db04240368173801a12d4291406d8a3a08bc15183ed002201b4093817303b63074758818c83b700441f6851d045e01b409382a30b6a3b6433185ed0fe62bec5c0880a82e72a240e9412786460e740f181db02e5042601d82a307da004408484ef12622bcc70b825f01ae3b64226878702da05bc44d40d7824e148434485e701ae0a3c26a8c1d12290a3e255899884bf0c8c29083990d12060c1cd85e7024e2e0451141d3983a2202084c03b054600440848931035e2ee40c4cc410d12179c31a81d3031211c423b825f11363d5c45741d3864615241c041af926204ee1f6851f0d12196c2f386350276062476c8c85150228447ab898683130cbc4c7413b8a3e1a2431a83231e0e0dc4251846a8213034c0d7827107fe04ec26e8e1f08260cdc78c8cc91a5233846818d27063216fa036ce1f002206bc5b982a30a3e1a2432d8ce71a46335475989cd00a6073c76c403b802215ac1b982a3007606242b5837307da40640e990190a3e0b24151806d051e04240d9403b8ad6004415183ed06e640640c4803b0a5a0034036851e83130fb45798e17031100ee008856b06e6406401d81d3977214bc5c18517070a152423a8b4e831340640c48323070a0e641cd8b46831306241cc8c1d099506260c1844d183a2ea201dc56b04ae325418483ed0a3e00441d382a303a61eb401d82d106220a546be81891af500ee00b803b15e9074e1c2806d8d1213ec0e98c1d00da))) (q (q (ReplayFast.packedGroup 6 0x47c0e582071f56176c388870f0c3d018e7a985210d0e1a4c6c680631ea614843438d8d0fd2045c3f9403381ea014c01380af0026013401981bb15a606241f685210d0e1a4c6c68609021602e44058229106a058c5b5812700ea191205cc05307da14843438d8d04b2072405c810f0d0e363408c8857076e1ff208cc6871b1a1a2432385e700a6004c1cc811907d60d2c0b984f5013504663ff86c70d9221a44eb83ad1e9612b4523410f88b2307429785210d121164400886510e62164114841d0696110c1bb40b9802620a441583eb1d2202e4771410b80a610dc031c7f30c12004c0dd82590fbe018c3ed83b70fcd018e4e089d71642129c100813a8067009c07a8459015e00cc087880b0a1e042c031410f81022b1c029826908b2390460e86930c12046408781051dc609d408e84071af1047672086930c123b8c2048274821f390434986090d12179c28584fd16be043c773821b02c610ec11b868106ca2ae208cc053105220ac1f58c9e80671fcc02980f5004e3d4c29087df0d26182434385ef1b1a02bc0e48013148604641d5803303ca060c3c38f4b164209d4256808f080e047c37e86ff13a2391c6ef40339ea6014c29086890d0e36345638137022e13f450c8a0d138200cc4e84119886e1aba08bc1050fb632343f3410f9c821a4c30486890c6a179c5af821b087a058c11b814c81eb180402640c593ae0d6c7a5402780a6013400980af0a6e02045b380271e9902ce0dd8fe2815f0a3c02680af00a602cc06285210d12004c21b810f01ea014c0b540f580260d4c5cf8c51025e0fa42188ee301ea0b346e7410f8a5e196c25184150c8626541a9812b1b9e100c09782c3021e151a057c05301660314009804d022e04746e782a30fb2128c1178879015d045e02980b3018a013408b811902d71f043e287cf0f9a1efc0a4c2631549046608c8012822f14bc2518415026d02ce285850f01663d4a062c0c5051e15a429184a7101e2d02062c0530026013408b80c5023b0ecc29086890fb239643218533144103160268523094e15cc5a040539f06013421b805313062e7c357405380a6003421b80c50ad608345dc40c580a614bc08e856b01890476029800d009a046618583df065903160068477086e08340a48119035d014e08e80c500a6202c20f850f093610dc1738d98826f2e1c29840c5818a047409b880706ea08a209bc4b51ee5042e2908689021613f44108863101600cc437412b87ca0d4c18584db07920a8c00d83e308890316062811d80a61fca062c0531cb21f62059ce59128d027612d856d1b2a0312029ce4100a602cc12d868f04120472029c053100e1fbc72086890bce0272084c60b0cf502ce0298e410d12196c21b8f191dba02cc3f7409b9d220c7c752406d8616258c20684f30491014e248856b00a6013429b8e410d1214bc27e806d04b6177c095809b08b2166a04dc04d0ad601b412d812b0412014c72086890bf2179c04d810904520eb40b184e51ada06ac6a787a6821308242b587ff1c821a1c6c681091001026e026856b04b604ac29b85df041239043438d8d0d1e188409b816b013604240d38a0c813707ac04d8786834f39043448635041215ac3438d8d0d1e18840848f07144a22b421c8def08c505ae21b8a1d1156107468d8463139e129c0dd813b8c06193209bc9c1021226fa095c5eb09c2137c097406d80a63904344852f009a13f421b812b0b3601b478c836880db3904344865b132a2e1c1a9812f13060e0c26d405380da13a4029411786161542029c12b086e045c78c841500a504be7698c51094e2b7a095c4370946045e3e087bf1e3208a2026c437009a04bc08b812b08e2004c42783ab106d04be026812f08e211dc006803b11da12cc7b9817a825f045c026812b8076058c11487fa822f01343f1409b9ee6129c0d340539c6e1fb2026c04d00a611dc3de405380a600ec0b1811680a71fcc026c50b0a5e128401d8163009a00347208d990d12107c32d85e70fde201c2268fb9026e0a8c0568c7b10bd0136026847703b5013601d816309423904344865b089a0a8c2f383691972014c097867480770044026803b1099012e35989d6807700ec120804b02d60134008899709f621c4401888102f22a32025c16b025607ec12084a5009a00441a888711006078c12f820f010204ec6d08d8b10321ce404d804b110220f42fc8b77184606ac10f425f8d26182434485f91006078c040813b1d3e2062120c325025507ee008804d0fd504ae095803b8076004a095c1fb025600440268a8910e2216c1cc8a8d110107ee0958011009a2a240fd42379f563a6c72e41fb83f6074a095c16b009a00440958385010208dc438880310b60e646c586890d2617e43048e9f10322b4c5ff423d88ea1ed211bc08110e2200c42d83990a4a1a2434985f90c123a7c40c8d6d04022c84440412b8256013400881fb8f6a11d4274887a82570134008880303c6143c04085210d121a4c2fc86091d3e206409584f50cd105ae01d8011009a20b20a3cbc3181504ae1408c59002a044c73c866907f20c3c2ea4127982637b46b64053894204ac60e8127015d013602681fb08ee1fec28785210d12179c1d687e2809b051c25081fb009a1cb423b803b0026014c39487db0fe6390413186870d2608f430487dd134a04ec3df41478942) (ReplayFast.packedGroup 6 0x7406980c9003a01d468280d119c637e401e8bc31956013c069806f179e369c04e813e81a306c4655404f803a01d46828c371876013c0d88ce2809f034c5e18df90656370200ec04f003a01be06f8caa809f038c69b80d30ced008e18c8da4803b038c69b80d301a237f400a8ce3003a34fc0728cab05d2017a00ecccb01a637f4671802b0046021c69c804f003a2fe469d401d80ea34140698dfd19c600ac5d28cff01a2024c00e80150036042469a812303ee34b40378c4b0279042613e826c80af01146e240239a86034c0718d370cee2d143d58ccb19562d140118cab1a7e0bcc02b81091a8101c60438a4500e1038e665831d010e0d0c3158591101901d606980751956038c67b80d50cd6338a016c31d0059038e03a8cab1a7e038c0658ce280df01940df87530392351403781ff1c4106c60728d3e821f232c1d383c105fa34ea084c38b01bd040e69d83a702120bf2073c3371a7501d60738d3e8007012431686290b1212dc0018054809705a452e402f809608640138745005e129c7b1402f809608640138745079e2b2422c8539079a040c017810f18123f1c03a81b11dfe1d420d8c51304ca17f2087c3cf1592275c08780750102012c10c802703621d12081c04b0432009c3a283cf079a116456485392032040c3a8806d00ea3bfc60489d7021f1acc30483cf1592289c3bf41038a2609942af86ab0bf2353c1c7865680972b241e7851308b214e480c83cd0a0a012c0d987451f8e159c03a8eaf0ea20994087855f0d5617e46a78657148206ac0818939005d043e02590190a0a0f340d987450ace3abc3a884590a722e1c7e38075079e2b24253810f005e29042fd8dd109aa1dfa0d9c04b0a0a0f3c56483cd0366099423687508367012c80c8505079e116429c83cd08da15ac76b81b3094e17d427681dd001906ce02583cd08b214e42b58ed704b601d480c8b870a0a11b43a883cf021e1dfc00682b0835f058c276404b879e2b2480c8459181206bc3a28013084a012c1228750835f0f3c5648c0904c62e1c10781b10efe140c03a82590ea212240d741b1879a116429c8c92835f2b2435081b102c63b6c0e041a7879a150c484855c834b144c132878a834314bc3304173985615a42088173106e06840d28479093a00341e684d0834b12d442041a182e6159442141738826306419e8b3682bb390c0ae8a31080224ca0aec9131462269a0acc15903490446289822516c6194a085c25703760824272864d02aa19a2082c809110a061c3dd40d79f4a035c1898f370672037408584bf03b203f62b5820a81af267c0e681a1020a05741de8253066e14e47d285052032035c0bb855303c207647af83bf192612e40a08dd3066a08b4009884302c60bac15180fd192e156c0b940d7820a057406b8ba10221035e19b80d68343068419c8c44834304140ae83bd0a7214142ab856b034205d410541a182ba0ef41e18c0c820b094c1008fa505ee114422a8edb00223cdc20d842906723d8c25d8c450ad606841638493038a262c60585b7020a131428089e90fde271c4ec8a3d146a28e41318226820b287c2cd85990c0a18940828b0f162217645854105820a09ca0d0c451067212ec2b58fa51e6e3114214845502ba0cdc0d08dcb030204420d0cf3708aa0afc24981c51816082a0aec15d09e60cdc24b82fa82bb0ce40ae4189996e34d40d08d5683072f844a2417384460de20b5c2e90729057625d854d0ad60cdc0d983c719220d84650820a829b38bc25e414984b6326a09dc4491d9104de2808ee882670e241c38db481371a2434386471b1a026a097c3170ccd04ae2d4861514263bda093c42902ea114a08ecba1186904661858b28822f38942aa410f884a3b4a085c4b5097501d603a87ce81eb0c3415582da8173107421640b18a5e0b92057c15d043d01d61ea87ca80c73cec79a40539e3612540de8020803f007c7c2402780c6014c009802709662b4c29183ab00a6004c026842b1da601d43fc87e1108a20e40a4883a80eb25244ee8a4b12aa1cbc14f402780c6009c23b847100a6004c026861300ea230c3f68469110e21a40a4887280eb0f7c185806d0659018e031802700ea10dc3578053002602bc026404b8796012c76940af88e211e405784690756221c434881b105e04cc43940af88e20c2c58682b5110e20bc42e8a4f073231e4439407580a611c421b86af00260eac402406380a6009c238843700c61aba025c5ff094e012a031c01307561fb2019c25903762dac0c4807519c9009e05780530026013421b802701ea00cc28383e500c602c456983ed0a421a1c6c6810b04ba02e408782b9040235b40b182290ffe202c0fa8804821f02bc01380f5006610dc026805300c602c405c80130a0e0f94085825d15a60fb429086890bce043c52c83ad11bd043e77183eb105102e602680530026141c1f2810b04ba2b4c1f685210d12179c05c82b9040235b40b182291001042e0dd818904b214dc58a8c1304a212e412140b994a20eb446b40b1886e014c057802701ea018c01980b1009a0f94182880a8163014c0e48013009a142c72086871b1a02c405c8a43094e180c0828ee31d6e0fac1578734817339043438d8d00a604144148c8d0fed02c672086930c121a242f38053002611e40588b5f1dc617d410d816d105609cc13a808f03e6)) (q (ReplayFast.packedGroup 6 0x28467f83ff01d100de06380050002013467f8057008a32ac01b8ee10185011668280051a6e34fc00083ff003a014402280ff0b16169c04282771995015e0268cff1a7e00041ff801d0cfe16cc6de85c90b160e841b1804f0ce232aa027c01d019101360028d37009e232c0af80bf01e632ac0268d3c809f013c2098000809f001c19d8d38808b00a439340078002001c0028ee0800f0114665804f000e33da027c0c705aa001469b8001003a0e541fb88cb01ca33fa022cd3d000a34dc00083ff01c6021c2e68340800b34f40028d39003a011431686290b121d7c69d804f1996314c65580cb0cd603cc67b8d050236015a027c329178501160028d39008a013c00083ff00b632ac0468341062a0bcc64c405b9a7e19ac0798c5d1a09013e69f82971f7634ec3af862d009e32ac3bc80f3055234140e280750b71013e00083ff011a022403a83408047332c0438022808b0d8c69c8d3f00020ffc00e83a10c7a18546f38d3b066e3f5c2094005808a34fc00083ff003a013c02d8cab05d2017c00284dd01d60d8c67b8413074218f41fb806e80b734f402d8ccb00c20c640814061803a314c2c685c5010600041ff834080b7007469e806119560234044862d0b1233ec02d8d171c9e22da030c04505d20182027c00107fe0074049809f014233dc67f8121009e332c5e18d3d00b238a42d985c501121de465540899a7a2f0c00083ff011a002202cc01d05d232ac6a1808d001218b42c4805b013a2d12027c09f19ee028467f801d009e0ba44bd8caa809f027c67b80a119fe0484049800107fe007471485711b7a17042c580851a0a00146298caa809b00041ff801d0219002618a8340800f027c1c840039956007402c8c5301a5000669f8003009a34f4000840f090e3412000c04f1a6e00240038089000233da044c0451b4d00060278d37008a00240018d390002048406840758632332a001c00300e9000669e801d0002015c2c280890e6232aa044c671000f013c69b8d3f1a7a013400e8d05000e0ba40658d3919ee046c02b862918b9015e30a85a905ae003c71440079a7a34140018d41009e34dc69f8cab000e015c6654007812200746fc8bc3062a0ca469d83410c5a18ac2c480730e4e33ec0038d1705fe077c19f8ea080af024400e8c530b0e164470180e6800734f469f840507d2013c69b8045009a00240018d051b4e33dc044805702d632aa044c129003a16a4327867f07e633fc1d388ca80af02342028c46800734f41f4804f1a6e01140268009003a02440018cf700ae02f41ca8cff05d2037c33f4057825a0fa40b580fe800734f469f8405019632ac738811f01220074316862f000616242d38c5300b633ec0448ccb0406345c7278d2e809f34fc69e801d009e350420280571a0a042467b80cb19560436597858d0b8a038c3334109823e0244202801d021a0fcc1d388cb19fe19fc2d985c50211043604885af0c5e0426071834080af34f40278d411a7e101400e805719ee04240948cff11960e9c09f83f301e619446558589165d04260278d411a7e34f402b8cf7080a0074092867f01ca16cc69c85cf07e60ec4081c3351a75013e0818d050ce20134151810919ee34f400e8cab165e16142d4860b021e013a081c2a3009a040c67b810981960db2081cd3d1a7e103c04880e3021233fc0508f010206044a084cd3d01c634fc207809101d3007433f8eed0b6503962b0828a81c70c5418e8bc31995037e655801d1b7a162c629805b01a7332c45b809d9c9e0662045c0271085018e1078cd31d15013669f804d001214ac58f8959004e23940b680631a2d0136004852b1a7e256405680090a5634fc61c80d3009a10bc5fd8df91a2e073c665404d813a34dc69f867d195600242958441003a07240268adb0116114c4b683910642332a045cd3f001214ac0568163044217942f78a3f0af22b72026c09d1a6e34fc33e8cab005200242958441003a08241448d2f01d2022c67b85b100aa01342c286a319fd034e0178a07147d027604e800909b903467af8cfe8193314c1c88cca813b027469c8009003a027c0508dcb19ee33fc18a867f0b6636f42e28d3f019232ac0028d050b7234f2064c01d1d7e34f204ec04500120b3c14a82cb062a027467f84dd0036024c04f8cf70242007419a833b067a068c69d8d410cfe0ec42d58e0d00e604341808235038e3a8204ec009008a3d7a026c0a10cd90026026883b001234e469e8d3f080a01d619d8d4080df16a403a40099a7e34f4004806f081e341402bc0e9027d002602b8d3f1a7a0b540268cf7072a0fa404e8cab000a3414207800913e62cb45308267041e044204ec01d1d7e36f403ac67f119633fa02bc2d500ae0ff41ca405782be34fc69e806f081e015c682406f9a7e34f40268363003a1ddc1d080eb0b5a3afc655404d9a7e34f41b1801d00de2e7c2958bc3199601d416e8c5f013a16b42c58c5319560ba40798d05081e322c026409d803a30dc61d83a10746101401d81331a8101d669e8b9f1786332c0438d3f06c6007417980f31a0a103c1d086390cbd01365f8833506362d2c0268b4680df2e7c03782bb1a7e0d8c59b81c5199600741748cab18a6162c2d683a3004e1ce2037cd3f1a7a007469b82eb066a34ec18b8781081e04fc682404f8cfe33fa00ec01d1a7900f66e08e0e803b) (ReplayFast.packedGroup 6 0x11c0e2827d0bc609ba023c0810082087c0dc8a4d0042033c07d80ab0169006e14382ab06a2308c0668b9f0102141c0e2801b18d209fc05b81e903da0544010401b973e071400b82ab05760d4461183dd06f6006c020c17d02aa00960dc855480370104793811500420b7c06780ab0725005e5cf80470532009415583511846020400d84d705a62e7c00b844b0036011c01282bb05460d4461180cd0102141c05780770076142428c851b0099005e00b8e8906a2308c6e284f0802f3a245cf8047004a033404083510a0e051400b8b9f05a6112c01d82bb0546142428c83d3009b0134442401b85560d4465782ab18da011c15582bb06a2308c5cf80810a0e0dec10f80bd019e05140e3801b0a3205040f84047804a0aac15d8351184602040238f591209011e06682bb06a2308c283869f05a6011c06780b7022a02aa023c51b0a3214245cf82d30896011c012816305560aec1518351184600840a88d4d013a0f4c23f88850172013623f8d4d01b608b40288d51032e120409d804c8173146c28c8885173e0f4c15d82a319f202e454e8ba7172e2efc0d28ace813b004c1048148804b09bc15582df004a027405b82ab05760d4461180cd173e317c32281b7171602fc0758eb8817f32d40c98160813b0d446118b9f0102087c600824704de06dc60b8020804b0aec0128c8906a2308c040826f02fa3cec04e402585be0aac1bd802501960e5419b80be8013004c00440bf84de105c10a40bd98f60af40104017828e005c05740b585d237a2059c1310e7d02a62138b60813b044c6e4409b815234cc7e2837e812b26dc4ea401b8036005421a854a8127129c24a40918a8a10b42f68464811b15bc00f404593060b045e98012805b011462b856b005902262878dd10d162e040d78520810f10741d6816d08e63a3a042cf830025020e2808b1d0906151410081630bfe2abc0f3407586aa03d202bc53b08461414624805702b21232039c50f12c2098c0b184ed057101160228f3680e30764261406f84b202ca030c425022d017e62d801080bb1094626405b8576115a028ca1f147a01444f4876513b10166242879c80af238c228404f87f6013a02ac013003901463f784a91479013e2b481730975013617c8ad4809312942ba4045829a374a01ec01b0d4d00e649088a3112205bc4604009800200244424037816a004201ac34b013500c60c38000805b09ac06b402b8a0229f2012c2df05e5000e001845508a20ba415f8cb5186a033c02e4003804a00146fb836b0072149c61a845d089e0544174802b00ba00b4277819d0ad636bc1ca830300062edc0d6800d020900b6078833f072900ae0028039186a113c174845d17fa32846fb836b0a4e082c34a815102a608b47f1826901ae00745ed8012804b001401c8c35194212fc07e84ba803b221406d8022801f143423d400988be04e2002c0050072017400482e91bee0dac29380cf072a007400740239556355a00ec337096a315a007c013110a08b46fb800308be0cfc09c400986ba08e4067844f09ce09ea003c0db1a0d00167c18ba08003002400e80031956000467180251a7a02345e640038006167c69f8d3d000e34ec0008ce3003a34dc018828d062e0dbc153860d0c22182c2d6865908f2350c00683a2800700ac69c80051a0a001c69d800119c6007469e80031b5232ac012808d001d000e69e80051a0a00ac69c80071a7630dc61d83ff000603b40118bf1007a0cac14140039a7a32ac0038d3b0002338c00e8025011a000c02a8d370b1a17141a0831506320714665402b9a72001c69d8cf70012379c0008ce3012a001c69d8291003a185c30d80731b7a0bfc77b867f1852350467f8d35067e300475040099a7a0c540038d3b06320c5c66581c51a6d00160028ccb005a34dc0048315038900260028ccb001200ac0248034805700ac69e84090122001c69d811f00d600742de8005199600b469b8037008a0cf46a281f303f234bc7898d2c808b34e4003875f1a7500de0158d3d081202443168344805b00240028ccb005634f420480071a7600740018034801300ac69e84090122001c69d800119c6002469b8031051a0c5c1a0862d0c1e377469f4009801234e40028ccb005634f42048059038900260028ccb005634f42048091000e34ec148802d1a6e0b5c70c8008805b001c69d8291005634f42048091062e3c3c1a040098c5a00240e2402b9a7e34f46a0833f1a8a0cec69c80071a760a446a182d91c3218b462e4007800e00146658d3d005634fc20283e90002338c5f883291a6e3bbc1b78c2b10b100ae69f800119c632ac012801d0e6e34f2007c3f500a9001669e80870002338c015801d1a7e001469b836f101a00b42c9800f1541001669e800119c600ac0028d3b00530c640384005866a34fc69e80870002338c0158071063234ec0148d05066e34f469c8d3f003a35042028b99068e32ac314812b000a33da014c00119c600ac03883191a76021c00e840f18ba18bc2d38135023e001e19b8d40800b03b433b4003965e06d40974001800a00040038ee1000633dc04f8f2b009e32aa003cd3f00020ffc00e858b0b5a0e94002800319ee00040038d391dc20e2c04f8f35185600ea001c0051a6e007401b80a119fe011465580290d4a000a022c0370002001433580f31a0a34f40488d3701c6)))) (q (q (ReplayFast.packedGroup 6 0x3af2010c00b1df9007e12b88610499006e01388668017002c36d801b0d561a2430280250062362c00f8f4b07d23a8c09684070826002c372401f8dce002e00d868900ea009404b86d100160eac38c400b804a00c400d8689003e143c290847700ea025c368842b00161aac30289d7144e129c61284950dda01bc379401f80361a24028870c8017002c38b801b0d1217c4012803100d21c342878d870bee14840cf86e680171afc005806700d200c4012850b047e129c00d86ab1da21a243028c411cba29a4100840709821c22005c06700d200c4012850b047e006c34485f100ea11e4005807f1b0e17dc00f8e40803700840b1801b008e009401d8075006209c40194021804201d400d85e7076a0132010c5f90bce00c40338041190e304437a401b8036175c0108053008a01e403e809d014600da029c1630042006c311802509f6014c01b807d00b20f6404f403780ea009427680370e323904012405382c60094377871f0df205bc72084ed0e3901162f386e917021baa020c06b0ded00860238075004a009c367842500be058c2f385d70d722e04022805280371ae4032801b00ee17e403a809b02c6008402082c10ead008600d809b0bf23044010409b8bf230442f3806a80cb006c2fc8c110bce0194035cb810e0501962fc8c11003600940b18011008200860b686dc8037008400d80250076179c2eb81631702014e38280790dd5008600d80770042014c160817a80a701dc2f380310042058c11080ad0436136400d85d700ca01a450580530de22e3437140538c8e175c033806b00ca01a41dc854303aa1ada010c07700ea006c01082c30eae175c03280690d9e313c35b402180ee061403b801b00a600841f28075013606f45b24021813637e403a81bd0042028462f803104e2009428e806700ca08c4661409b841e009403a80a5015602a42e180a10a8e017c04d40ab80ea019c03580691a0212640508546815301d419487570137026c01240a5841e00943aa809b804e1c2a029c0770d0e36342f38075043a02b43aa809b09e60d5c02984a700620094013870b13ae1c8a04dc0770bce087405686a8803701d403b8025076a006a03bc6c500ee026c323806700d6300c36186c900ea01b4023409b80fa026c0b1809d0d6e028e03580670c8e300c0b185d70062019403481d1040a1b7c30086e2813b175c018806500d21bbc0e882050dc101f603e85d70062019403486b7189e075c36c409b8d6e175c018806500d2026c37c8b8f0dc1026e03580670c8e300c01280110c021b2203ec64700ce01ac38e871b180618043904077804a13ec18a807700fa0f6404d809d0022027e37984a50b3614bc391409d8bae058c03c86b681370c5404e81630135027601d80248137179c04d8b810d75026e2fc8075006201a438086f51b060ed437b407d862a179c012871d0022058c37c8b810e0d01e603280690ef501de31180590d8901d6012803104e2004a037c15706d50146012850b00dd00c602880250f5600c4287850b0e1900c6018806f804a148404b800d09221b42028c6b50dae00940188e41012e00341d586d080631b0401880510d9d016603580650942320a028c0270049013601280270e162e0438040418e023044389403180621a247c1856b04ae191c2f3804d00a218040d480410d762e0402ac1631e6d014621285551652009403e8011037a123c5d08d611d4e0cd40288c0101ad01460338065198a0d9c663404d804a327402680511b8e0042028c56b0a0a3abc0128c9d009a0034035806519b20cac2bd404d804a003403580691a9500c635f86890bf200c2020c06700d60102023c5f900ce01a402386f503361bda023c5f91fb5010637c8c030df500c660886b8804b149c36a401f95f2116c0cf818a803714740038017811620f2003cf8301020334592801f002e08c400d82bd05560aec003814306920094009887e804b0094322806e804b399c5fb4007973e007c013803100360aec00b82311a9a0af415581430166342c012837b19ba001c059814304aa02043228231069e33cc06c87850ee61dac3ca879f094205e2012c0170462009c00d8081057a0aac63480bb01460284012400784d2001a018c0270036020400b8231057a0aac1ee8c89014a050c05d80b30136028c012c577049e001a00fc0171d061464294401b80363e1c5f2401b841231ec0af80170036076411c804317ca15347708b9f028608ac11880bb178e027c077801f1582010200fc2310286004c02c80b31a11006e5f2854d002e006c1158017050a2e7c63d8bc3184e065400d8025178600ec018401b841202045cf804718f5005e5cf808106a2308c00b8be518f6009400d801f05ea049c0238feb1885011e5e181ec803f020416e80a9003e07bc0f6401b84120d446118b9f00f2005c040877d008e0b8c63d801b004a004c2938031845a221418d88f1006229da023c01718f6011c07582f0808f0d446118b9f00f2005c5f280810efa31ec0af801b004a15340a283930a320a8410a826f04122f6402a4025866a0cdc17680cb0729006e00b8c7b004a178403a82f4802f149c1558017008e00941bd801b06a2308c01080cf03e2011c1f0801b028100962198024808f005c1558c690bc20094636401b802e0204283818d0036005c15582bb06a2308c5cf83dd06f6) (q (ReplayFast.packedGroup 6 0x4a00fc6890bce0112009c027003a200c01688810022000c024887b0216004a000c027000228cc0008011003a012400f89db139228dc2ee8f8313d5007e00e851d00990006008801f0076053c00e80490a3a00a401a804d000100d600880490fda346c3ed4001812a0002014c003003a00440248027145a270c0168d1b0216274a00fc01d0022000c0248027003e00a451689c3146601b468d89d28053014c001401f809e000c00d8041084a017400880490fd21fb43f987e5006a025a000c0011f0608b200ec027003a007c3f5401d80220124013801f0e9e01240148169003e009c00e4029803e009c3e8401f806600ec0018061000600cc00b803b1742295406e4013804e200c68d881880231244001400d9db62fd425981d9097d000e0018017000e016c0018017173e004415d8c7b0576113c021811c8007016c6358003002600fc02d400380062b5c027802f002600340248f83003e00a401e849f078900f60178ad707da003401e8ab5078900f60068be30c3a129468d8a7480532b5c00680291366250c68d894e805307f43478621005e00a403d84cd12fd00a64a98421126d007e3e98ad7005e00341e289170f31000e02d8003009e004c12b805b001a00cc02a801118ee0f9c6e3803d003e3cd464e8ff104f2335c6758d69005235ba02ecb9f002d016e0138085110221f4006829d183a016c02e8cdb151e0b8202ec3511c821a1c6c686890b96009c0d3887b0a3605fc300803a80b70034013805b03a6016c02e8027151231e4060405d801a00bc01381d280b7021401387d1093e21f2024c7bd00be01240328059876a000a024c04900b2012402d8017173e1eba02dc05d07d6017c285852f07323e8459182f7094e315c00687b905de1e82024c05d00b60e64620868b07aa14bc27d87a100921eb202dc01700be01741ff863b0f421eb43d784a500b63072032c0270f6a005c03387a30f4e0194276816317be3342032c5250d12179c032858e80cf01741cf80170e4a322c02e83990f5d01960b18bd10021018e2cb801a80bf009c3da405d809e1eca028c56b00a10166300801a80af3c5c5b340559e2e11b2028cf170aad00e609b8a07007100961ef801a804314bc28080208037013c293801a80430084012401b90ca21b400d805100aa017400b405580a21f9c029803b02c6215c1cc8ecd0ffd014e2128bfd002d01460098e8310da006c741886d0fce00fc01d816300a21ffc114805b002d014678b804f1f0600ec0b1886f0a1614bc1f3846d00c200341148a7b150e24fc1778a8a807f3e0c019c033002d00de5e98327165100ce5e882b71c02119c46c402d804e20b40138881005a004c013849110f500b60168523094e098c28785a304023d32016c027047a009c131850f0026148477186890d0e179c6c6887107d6219c06280370fd5006627f83eb003100962cd85450d56009200cc34b0495002e0b685110066061c1078263001617444b080630032070a005c263041e144420e84fd1c622bbc35586ad0d6605c40b3843f0bce1a042f986410c1211847458099172209d414980d50236002a010c4fd0a8a17b42cd86ab0be2144420e8d4713ae3a2c1318b910536068400cc099095a035401040178a4e013c00b808b107a0064421800d0ff2143c29086890bce00bc3f08ae9060e00fa00cc0191086005c00689490ff2143c5f185210d12179c3e3849f0fde13543d54019811620f40048017802e109442187f900a6014402f8163003209c43f0820f01122e0430385e50bda1f1c2f78693009a052c69587aa8033014c00c89dd1f06249200cc843084a014402f816300a61fe4287808904521ab450280191f060134570814b1d2600b200cc7ab09220062028c0530ff2015c02a804f108601447c189dd15b63b3202bc7f910861f8404488450d5a01cc7b289d680a7210c02981c90ff2013c212805700b225643f489ef13f604646c5803513e10166212845102c6013c1148ecd0922238202bc425089e210c02981c90eea2ca2029c7f9009e109427d894900be058c5028ae90fc2022411480490f56124458b405192ce32f2026c3b50011010601387ea806f00ec7ff88028067059429e8086803b08a4401401988ea25aa00ac2610102020a004cf83000631246358269045a06440008013110a036c00e8d5708b60cf46ac4003802a0cfc7b18015067e0cec6248f8300ae063c00182330011000e00c8003189200da00ccf83009e0502001c019000600ca00cc0410a4e09646248f83045a066407f810102ee0134159801880833e0c293801507d208b407f8013118e031c45888dd1df6247a00acc49002a00de02b8190802b3e0c009818104b2312401b8edb08a213d402080151f3e2aec2a684170589010621384e709e601341cb8abb0ac60102026c26d014d00de0298057009a01c42b18036809b05dc12c8c491f0614147f1805109ee13ac27a82170566023422783310d2e3e1c1cb804d04da3e64128405382ee09646248f830a0a07647f184f709d613d42278051052a0e32028cfe309ea13ac2a5404d9fea0d7a023c51101c206ac04940458436083c10887f4806f3e0c1168013006d01061168037820a0002012cf4b04c6083c30485ed0afe09cc13a8b811b9a023c08f80248067041c3bc8454806305dc67480108017002c34e40258016) (ReplayFast.packedGroup 4 0x9600e8013002200dc12b853b00a20094299802b80ba01940158068806f14ec009825700a20194251849f000200dc00140138022007410780650062009c131850300d1001e00b80f9000e004c634854d1d89004e50d80078a4e01ec5cf800700e6000403c805d0026010c2978059176600e2009c079000210745cf8073002600ec23980b08087010c043805280b313f4048401b80b2006c5944085874e0f9a00dc30f003501de1fe801a8013149c004406f801201da036cf8300dd0176027806d00ba00ba041c52f004d01fe25080668003000443f407d8002060a03dc001110901e6000815c80ef000423f4075800218ca039c0010a9d01c600080da80df00042db406d8002262a035c001155901a600087ba80cf0004429406580021f5a030c00113b1017e0008a8280b7000448540538002247a024c001136901160008a948087000455140418002254201fc001149100f600087148077000451e403580022512018c001106500b6000881e8053000446940278002223200fc001113d007600087f080270004458401180022022002c00111f5000e4448001802e004c00e80270076058c001800100920ed4002801f012d00160018013004e00741da803b02ea1094018845d0022053c024851d1f0608b413480f7000a0622013c00300a6))) (q (q (ReplayFast.packedGroup 3 0x14dc00f808100ae3e0c00d8071075601ec007802300f60024000853d000a00f40358029007e002c00e400580f60014108801c800b0024000841d0936000c002800d008a006402f400580b60064002402380ee018a00fc0090002126c00183ab00f6003c20e84a300260104024807d006a007c006c2130a82061c28a81110be20fa41d78062801300cc624804d1f060024001800d031e01ec0d1807104d208b40114009806611e40044021805a012c034401b809a000401080030936006c00e4021a02612d458a401b802201740188021004d004e02780250026001c015806d00e60154042801a8057007400880830055) (ReplayFast.packedGroup 2 0x74032802700260082004c01300e9001600d8075003a0174000802d002a009a001c07b1952000a000c001000a12940324005800a019a000c00500de3e0c00d802d1f0600c400280011e6e0022000c00502c6019c01384a100020074212849102b6011c03d400980fe0002002c017004e0024000849b0006)) (q (ReplayFast.packedGroup 1 0x4c0048065004e002c030801100d239ec2a282651c6a084c2f885ff0a2a000c11d400b800a01a47c18065009e05a40178001090600b2002c031000a) (ReplayFast.packedGroup 0 0x149c00380051f06013c0178b930002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24216 : (runProg 6 (evenMask 217) (s24216,get4 s24216 0) p24216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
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
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h36 h64 h69 h78 h84 h90 h91 h103 h104 h107 h108 h116 h118 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u39 := (R u103 Z1977 103)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s24216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4959 u14 14) u78 78) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1182,(R Z5366 u90 90),Z1182,Z1182⟩,⟨Z2455,Z6244,Z2455,Z2455⟩,Z3613⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R (R Z5046 u14 14) u78 78) u127 127),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1649,(R Z5468 u91 91),Z1649,Z1649⟩,⟨Z2726,(R Z6636 u104 104),Z2726,Z2726⟩,Z3835⟩,⟨⟨(R Z598 u108 108),(R Z5167 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1895 u39 39),(R Z5637 u127 127),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7337,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4291 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5269,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2186 u108 108),Z5779,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3339,(R (R Z7849 u108 108) u116 116),Z3339,Z3339⟩,Z4852⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4978 u14 14) u78 78) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5396 u90 90) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),(R Z6363 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨(R u65 Z418 65),(R (R Z5072 u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1706,(R (R Z5502 u91 91) u127 127),Z1706,Z1706⟩,⟨(R u62 Z2789 62),Z6795,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3877⟩,⟨⟨(R u7 Z716 7),(R (R Z5193 u90 90) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1943,(R Z5667 u36 36),Z1943,Z1943⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7523 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4627⟩,⟨⟨Z980,(R Z5297 u127 127),Z980,Z980⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z5837 u127 127),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3388,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4998 u14 14) u36 36) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1472 u30 30),(R Z5421 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2576,Z6428,Z2576,Z2576⟩,Z3729⟩,⟨⟨(R Z490 u90 90),(R (R Z5096 u84 84) u91 91),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1755,Z5561,Z1755,Z1755⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6920,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,(R (R Z4071 u14 14) u78 78)⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u79 79),(R Z5216 u91 91),(R (R (R Z808 u72 72) u78 78) u79 79),(R (R (R Z808 u72 72) u78 78) u79 79)⟩,⟨(R (R Z2052 u36 36) u39 39),Z5725,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u62 Z3188 62),(R Z7594 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩,(R (R (R Z4750 u14 14) u78 78) u127 127)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R Z5320 u90 90) u91 91),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2336,(R Z5871 u127 127),Z2336,Z2336⟩,Z3471,(R (R (R Z4922 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5019 u14 14) u78 78),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1557,(R (R Z5447 u36 36) u91 91),Z1557,Z1557⟩,⟨Z2634,(R (R Z6550 u28 28) u104 104),Z2634,Z2634⟩,Z3782⟩,⟨⟨Z557,(R (R Z5128 u36 36) u84 84),Z557,Z557⟩,⟨(R u103 Z1797 103),(R (R Z5597 u36 36) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u121 Z2952 121),(R Z7091 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4151 u84 84)⟩,⟨⟨Z859,Z5245,Z859,Z859⟩,⟨(R u121 Z2128 121),(R Z5752 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3234 u64 64),(R (R Z7752 u28 28) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4792 u90 90)⟩,⟨⟨Z1113,(R Z5344 u90 90),Z1113,Z1113⟩,⟨(R u126 Z2386 126),(R Z6082 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3548,(R (R (R (R Z4940 u14 14) u36 36) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4964 u14 14) u78 78) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u120 Z1223 120),(R (R Z5372 u90 90) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2463,Z6264,Z2463,Z2463⟩,Z3619⟩,⟨⟨(R u7 Z339 7),(R (R Z5052 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1658,(R Z5482 u91 91),Z1658,Z1658⟩,⟨Z2743,(R Z6656 u104 104),Z2743,Z2743⟩,Z3859⟩,⟨⟨(R Z620 u14 14),(R Z5173 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1903,(R Z5642 u127 127),Z1903,Z1903⟩,⟨Z3018,(R Z7447 u28 28),Z3018,Z3018⟩,(R Z4343 u91 91)⟩,⟨⟨Z938,Z5273,Z938,Z938⟩,⟨(R u107 Z2232 107),(R Z5785 u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3353,Z4863⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4983 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1365 u28 28),(R Z5401 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2542 121),Z6380,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨(R u65 Z431 65),(R (R Z5078 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1739,Z5514,Z1739,Z1739⟩,⟨Z2836,Z6807,Z2836,Z2836⟩,Z3881⟩,⟨⟨(R u7 Z723 7),(R Z5198 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1957,(R Z5688 u36 36),Z1957,Z1957⟩,⟨(R Z3120 u108 108),(R (R Z7557 u104 104) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R (R Z4735 u14 14) u78 78) u90 90)⟩,⟨⟨Z989,(R Z5302 u127 127),Z989,Z989⟩,⟨Z2299,(R Z5842 u127 127),Z2299,Z2299⟩,Z3422,(R (R (R Z4908 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5004 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1487,(R Z5429 u91 91),Z1487,Z1487⟩,⟨Z2584,Z6448,Z2584,Z2584⟩,Z3737⟩,⟨⟨Z514,(R (R (R Z5101 u84 84) u91 91) u127 127),Z514,Z514⟩,⟨Z1759,Z5566,Z1759,Z1759⟩,⟨(R u57 Z2939 57),(R Z6955 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4091 u14 14) u78 78)⟩,⟨⟨(R u1 Z817 1),Z5222,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2083,Z5734,Z2083,Z2083⟩,⟨(R u126 Z3199 126),(R Z7643 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4760 u84 84)⟩,⟨⟨Z1076,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1076,Z1076⟩,⟨Z2346,(R Z5992 u28 28),Z2346,Z2346⟩,Z3501,(R (R Z4926 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5031 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R Z5452 u36 36) u91 91),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨(R Z2662 u116 116),Z6576,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3792⟩,⟨⟨Z573,(R Z5141 u84 84),Z573,Z573⟩,⟨Z1848,Z5604,Z1848,Z1848⟩,⟨(R u121 Z2956 121),(R Z7134 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4191 u90 90)⟩,⟨⟨Z875,(R Z5251 u36 36),Z875,Z875⟩,⟨Z2145,Z5764,Z2145,Z2145⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7757 u28 28) u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R (R Z4798 u90 90) u127 127)⟩,⟨⟨(R Z1126 u118 118),(R Z5350 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2401,Z6114,Z2401,Z2401⟩,Z3566,(R (R (R Z4945 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4968 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1242 57),(R Z5377 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6284,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3637⟩,⟨⟨(R u7 Z343 7),(R (R Z5058 u84 84) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1672 1),(R Z5488 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2764,(R (R Z6684 u104 104) u116 116),Z2764,Z2764⟩,Z3863⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R Z5179 u84 84),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1914,(R Z5652 u127 127),Z1914,Z1914⟩,⟨(R u57 Z3029 57),(R (R Z7481 u104 104) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4395⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5286,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R u107 Z2238 107) u108 108),Z5821,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3373,Z4883⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4987 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5406 u90 90),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u121 Z2550 121),Z6398,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3696⟩,⟨⟨Z456,(R (R Z5086 u84 84) u90 90),Z456,Z456⟩,⟨Z1744,(R (R Z5531 u36 36) u127 127),Z1744,Z1744⟩,⟨(R (R Z2850 u39 39) u56 56),(R Z6829 u28 28),(R (R Z2850 u39 39) u56 56),(R (R Z2850 u39 39) u56 56)⟩,Z3885⟩,⟨⟨Z777,(R Z5204 u90 90),Z777,Z777⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5703 u36 36),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7584 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4740 u14 14) u78 78)⟩,⟨⟨Z1046,Z5308,Z1046,Z1046⟩,⟨Z2310,(R Z5849 u127 127),Z2310,Z2310⟩,Z3428,(R (R (R Z4913 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5008 u14 14) u78 78),Z141,Z141⟩,⟨Z1497,(R Z5436 u91 91),Z1497,Z1497⟩,⟨(R (R Z2608 u116 116) u118 118),Z6472,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3753⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R Z5111 u84 84),(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨Z1763,(R Z5576 u127 127),Z1763,Z1763⟩,⟨(R u57 Z2943 57),(R Z6995 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4103 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),Z5233,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5739,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3205 126),(R Z7735 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4772 u36 36)⟩,⟨⟨(R Z1097 u30 30),(R Z5333 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u62 Z2354 62),Z6046,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3521,(R (R Z4931 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z5036 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1606,(R Z5458 u91 91),Z1606,Z1606⟩,⟨Z2668,(R Z6594 u116 116),Z2668,Z2668⟩,Z3806⟩,⟨⟨Z580,(R Z5146 u84 84),Z580,Z580⟩,⟨(R (R Z1868 u108 108) u116 116),Z5612,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2960 121),Z7179,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4223⟩,⟨⟨Z884,Z5258,Z884,Z884⟩,⟨Z2154,Z5769,Z2154,Z2154⟩,⟨Z3322,(R (R Z7763 u28 28) u108 108),Z3322,Z3322⟩,Z4827⟩,⟨⟨(R u7 Z1135 7),(R (R Z5355 u36 36) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2417,Z6188,Z2417,Z2417⟩,Z3574,(R (R (R Z4950 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4973 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1296,(R Z5390 u90 90),Z1296,Z1296⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z6334 u108 108),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3645⟩,⟨⟨(R u1 Z396 1),(R Z5067 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1694 65),(R Z5494 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2770 u118 118),(R Z6738 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3873⟩,⟨⟨(R u7 Z707 7),(R (R Z5186 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,(R Z5659 u36 36),Z1928,Z1928⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7497 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4511 u36 36) u127 127)⟩,⟨⟨Z973,Z5292,Z973,Z973⟩,⟨Z2254,(R Z5827 u127 127),Z2254,Z2254⟩,Z3382,(R Z4893 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4994 u14 14) u36 36) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1461,(R Z5413 u90 90),Z1461,Z1461⟩,⟨Z2566,(R Z6411 u28 28),Z2566,Z2566⟩,Z3713⟩,⟨⟨Z481,(R (R Z5091 u84 84) u91 91),Z481,Z481⟩,⟨Z1751,Z5544,Z1751,Z1751⟩,⟨(R u120 Z2913 120),(R (R Z6844 u28 28) u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z784 u14 14),(R Z5209 u91 91),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5711,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7590 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4745 u14 14) u78 78)⟩,⟨⟨Z1056,(R (R Z5314 u90 90) u91 91),Z1056,Z1056⟩,⟨Z2320,(R Z5856 u127 127),Z2320,Z2320⟩,Z3446,(R (R (R Z4917 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5014 u14 14) u78 78),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u126 Z1535 126),(R (R Z5442 u91 91) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2619,Z6492,Z2619,Z2619⟩,Z3763⟩,⟨⟨Z550,(R Z5121 u84 84),Z550,Z550⟩,⟨(R (R Z1791 u39 39) u43 43),(R Z5586 u127 127),(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨(R u57 Z2947 57),(R Z7025 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u65 Z851 65),Z5239,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5745,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3228,(R Z7740 u28 28),Z3228,Z3228⟩,(R Z4785 u90 90)⟩,⟨⟨Z1103,(R Z5338 u90 90),Z1103,Z1103⟩,⟨(R u62 Z2365 62),Z6070,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3534,(R (R (R Z4936 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z5041 u14 14) u78 78) u127 127),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1637,(R (R Z5463 u91 91) u127 127),Z1637,Z1637⟩,⟨Z2719,(R Z6610 u104 104),Z2719,Z2719⟩,Z3824⟩,⟨⟨Z589,(R Z5153 u84 84),Z589,Z589⟩,⟨Z1879,Z5627,Z1879,Z1879⟩,⟨(R u121 Z2964 121),(R Z7251 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4275 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5263,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2162,Z5774,Z2162,Z2162⟩,⟨Z3328,(R (R Z7787 u104 104) u108 108),Z3328,Z3328⟩,(R Z4844 u36 36)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5361 u36 36) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u103 Z2429 103),Z6224,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3591,(R (R (R (R Z4954 u14 14) u36 36) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4960 u14 14) u78 78) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1187,(R Z5367 u90 90),Z1187,Z1187⟩,⟨Z2458,Z6248,Z2458,Z2458⟩,Z3614⟩,⟨⟨(R u7 Z335 7),(R (R Z5047 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1652,(R Z5471 u91 91),Z1652,Z1652⟩,⟨Z2735,Z6644,Z2735,Z2735⟩,Z3837⟩,⟨⟨Z599,(R Z5170 u84 84),Z599,Z599⟩,⟨(R Z1897 u39 39),Z5638,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7407 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4315 u91 91)⟩,⟨⟨Z917,Z5270,Z917,Z917⟩,⟨Z2187,Z5781,Z2187,Z2187⟩,Z3341,Z4853⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4979 u14 14) u36 36) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1358,(R Z5397 u90 90),Z1358,Z1358⟩,⟨(R u121 Z2535 121),Z6370,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3672⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1712,(R (R Z5508 u91 91) u127 127),Z1712,Z1712⟩,⟨(R u62 Z2790 62),(R Z6796 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3878⟩,⟨⟨(R u7 Z719 7),(R Z5195 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1945,(R Z5670 u36 36),Z1945,Z1945⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7527 u28 28) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4691 u127 127)⟩,⟨⟨Z982,Z5298,Z982,Z982⟩,⟨(R (R Z2266 u36 36) u43 43),Z5838,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3390,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5000 u14 14) u36 36) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1479,(R Z5423 u91 91),Z1479,Z1479⟩,⟨Z2579,(R Z6430 u104 104),Z2579,Z2579⟩,Z3732⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5097 u84 84) u91 91),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1756,Z5562,Z1756,Z1756⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z6922 u28 28),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,(R (R Z4079 u14 14) u78 78)⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R Z5218 u91 91),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨(R (R (R Z2053 u36 36) u39 39) u56 56),Z5726,(R (R (R Z2053 u36 36) u39 39) u56 56),(R (R (R Z2053 u36 36) u39 39) u56 56)⟩,⟨(R u62 Z3191 62),(R (R Z7595 u28 28) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4753 u84 84) u91 91)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z5321 u90 90) u91 91),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2339,Z5958,Z2339,Z2339⟩,Z3472,(R (R Z4923 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z5020 u14 14) u78 78) u127 127),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨Z1560,(R (R Z5448 u36 36) u91 91),Z1560,Z1560⟩,⟨Z2635,(R (R Z6554 u28 28) u108 108),Z2635,Z2635⟩,Z3783⟩,⟨⟨Z559,(R (R Z5131 u36 36) u84 84),Z559,Z559⟩,⟨(R u107 Z1799 107),Z5598,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2953 121),(R Z7097 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4159 u84 84)⟩,⟨⟨Z864,(R Z5246 u127 127),Z864,Z864⟩,⟨Z2136,Z5761,Z2136,Z2136⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7753 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,(R Z4793 u90 90)⟩,⟨⟨Z1114,(R Z5345 u90 90),Z1114,Z1114⟩,⟨(R u126 Z2388 126),(R Z6084 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550,(R (R (R Z4941 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z4965 u14 14) u78 78) u91 91) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5374 u90 90),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2465,Z6268,Z2465,Z2465⟩,Z3620⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5053 u14 14) u78 78) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),(R Z5484 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2744,Z6664,Z2744,Z2744⟩,Z3860⟩,⟨⟨(R Z621 u14 14),(R Z5176 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1905,Z5645,Z1905,Z1905⟩,⟨(R u57 Z3019 57),(R (R Z7449 u28 28) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4347 u91 91)⟩,⟨⟨Z940,Z5275,Z940,Z940⟩,⟨(R u107 Z2233 107),(R Z5788 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3355,Z4864⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4984 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5402 u90 90) u127 127),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2544 121),(R Z6382 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3690⟩,⟨⟨Z436,(R (R Z5080 u84 84) u90 90),Z436,Z436⟩,⟨Z1740,Z5516,Z1740,Z1740⟩,⟨Z2840,(R Z6808 u28 28),Z2840,Z2840⟩,Z3882⟩,⟨⟨(R u7 Z725 7),(R Z5200 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1968,(R Z5691 u36 36),Z1968,Z1968⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7562 u108 108) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R (R (R Z4736 u14 14) u78 78) u91 91)⟩,⟨⟨Z1023,Z5303,Z1023,Z1023⟩,⟨Z2300,Z5843,Z2300,Z2300⟩,Z3424,(R (R (R (R Z4909 u14 14) u36 36) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5005 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1490,(R (R Z5431 u36 36) u91 91),Z1490,Z1490⟩,⟨Z2585,(R Z6454 u28 28),Z2585,Z2585⟩,Z3738⟩,⟨⟨(R Z515 u43 43),(R Z5102 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1760,(R Z5571 u127 127),Z1760,Z1760⟩,⟨(R u57 Z2940 57),(R Z6961 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4093 u14 14) u78 78)⟩,⟨⟨(R u1 Z821 1),Z5224,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u57 Z2089 57),Z5736,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3200 126),(R Z7676 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4761 u84 84)⟩,⟨⟨Z1077,(R Z5327 u90 90),Z1077,Z1077⟩,⟨Z2347,(R Z6014 u108 108),Z2347,Z2347⟩,Z3505,(R (R Z4927 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5032 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z5453 u36 36) u91 91) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R Z2663 u116 116),Z6580,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3801⟩,⟨⟨Z574,(R Z5142 u84 84),Z574,Z574⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5609,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2957 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4195 u91 91)⟩,⟨⟨Z877,(R Z5253 u36 36),Z877,Z877⟩,⟨Z2147,Z5766,Z2147,Z2147⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,(R Z4811 u91 91)⟩,⟨⟨(R Z1127 u118 118),(R (R Z5351 u90 90) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2404,Z6124,Z2404,Z2404⟩,Z3568,(R (R (R Z4946 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4969 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1248 57),(R Z5378 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6288 u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3641⟩,⟨⟨Z387,(R Z5062 u84 84),Z387,Z387⟩,⟨(R u1 Z1674 1),(R Z5489 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2766 u118 118),(R Z6688 u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3864⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R Z5181 u84 84),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨(R Z1922 u69 69),(R Z5653 u36 36),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z3031 57),(R (R Z7484 u108 108) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4399⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),Z5287,(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5822 u127 127),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3375,Z4884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4989 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5407 u90 90) u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 Z2551 121),Z6400,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3703⟩,⟨⟨Z460,(R (R (R Z5087 u84 84) u90 90) u127 127),Z460,Z460⟩,⟨Z1746,Z5536,Z1746,Z1746⟩,⟨(R u120 Z2852 120),(R Z6835 u108 108),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3886⟩,⟨⟨Z778,(R Z5206 u90 90),Z778,Z778⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5707 u36 36) u127 127),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7586 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4741 u14 14) u78 78)⟩,⟨⟨Z1047,(R Z5309 u127 127),Z1047,Z1047⟩,⟨Z2316,(R Z5852 u127 127),Z2316,Z2316⟩,Z3430,(R (R (R Z4914 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z162,(R (R Z5010 u14 14) u78 78),Z162,Z162⟩,⟨Z1498,(R Z5437 u91 91),Z1498,Z1498⟩,⟨(R Z2611 u118 118),(R Z6474 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3754⟩,⟨⟨Z546,(R Z5113 u84 84),Z546,Z546⟩,⟨Z1764,(R Z5580 u127 127),Z1764,Z1764⟩,⟨(R u57 Z2944 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4107 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z5234 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2115 121),Z5741,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),(R (R Z7736 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4773⟩,⟨⟨(R Z1098 u30 30),(R Z5334 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u62 Z2356 62),Z6052,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3524,(R (R Z4932 u14 14) u78 78)⟩⟩,⟨⟨⟨Z270,(R (R Z5037 u14 14) u78 78),Z270,Z270⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5459 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2670,(R Z6596 u116 116),Z2670,Z2670⟩,Z3809⟩,⟨⟨Z583,(R Z5150 u84 84),Z583,Z583⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5613,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2961 121),(R Z7192 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4231⟩,⟨⟨Z887,Z5260,Z887,Z887⟩,⟨Z2157,Z5770,Z2157,Z2157⟩,⟨Z3323,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3323,Z3323⟩,Z4836⟩,⟨⟨(R u7 Z1139 7),(R (R Z5356 u36 36) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2423 u39 39) u43 43),(R Z6194 u28 28),(R (R Z2423 u39 39) u43 43),(R (R Z2423 u39 39) u43 43)⟩,Z3575,(R (R (R (R Z4951 u14 14) u78 78) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4974 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2507,(R Z6342 u116 116),Z2507,Z2507⟩,Z3647⟩,⟨⟨(R u1 Z398 1),(R Z5068 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1695 65),(R Z5495 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2777 62),(R Z6754 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3874⟩,⟨⟨(R u7 Z710 7),(R Z5188 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,(R Z5664 u36 36),Z1931,Z1931⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7499 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4531⟩,⟨⟨Z974,Z5293,Z974,Z974⟩,⟨Z2255,Z5828,Z2255,Z2255⟩,Z3384,(R Z4897 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4995 u14 14) u36 36) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1469 u30 30),(R (R Z5414 u90 90) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2567,(R Z6412 u28 28),Z2567,Z2567⟩,Z3715⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5092 u84 84) u91 91),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1752,(R Z5550 u127 127),Z1752,Z1752⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R (R Z6846 u28 28) u116 116),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,(R (R (R Z4063 u14 14) u78 78) u91 91)⟩,⟨⟨Z803,(R (R Z5210 u36 36) u91 91),Z803,Z803⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5712,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4746 u14 14) u78 78)⟩,⟨⟨Z1058,(R (R (R Z5315 u36 36) u90 90) u91 91),Z1058,Z1058⟩,⟨Z2326,Z5858,Z2326,Z2326⟩,Z3447,(R (R (R Z4919 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z5015 u14 14) u78 78),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u126 Z1541 126),(R (R Z5443 u36 36) u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2620,(R Z6516 u104 104),Z2620,Z2620⟩,Z3776⟩,⟨⟨Z551,(R Z5122 u84 84),Z551,Z551⟩,⟨(R u103 Z1792 103),(R Z5588 u36 36),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u57 Z2948 57),(R Z7043 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4131 u84 84) u91 91)⟩,⟨⟨(R u65 Z853 65),Z5240,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5746 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3231,(R Z7742 u28 28),Z3231,Z3231⟩,(R (R Z4787 u36 36) u90 90)⟩,⟨⟨Z1105,(R (R Z5339 u90 90) u127 127),Z1105,Z1105⟩,⟨(R u126 Z2377 126),Z6074,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545,(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5042 u14 14) u78 78),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1638,(R Z5465 u91 91),Z1638,Z1638⟩,⟨Z2720,Z6620,Z2720,Z2720⟩,Z3825⟩,⟨⟨(R Z594 u108 108),(R Z5155 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1888,Z5632,Z1888,Z1888⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7253 u28 28) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4283 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5264,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2180,Z5775,Z2180,Z2180⟩,⟨Z3331,(R (R Z7828 u108 108) u116 116),Z3331,Z3331⟩,(R Z4845 u36 36)⟩,⟨⟨(R u7 Z1146 7),(R (R (R Z5362 u36 36) u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R u103 Z2432 103) 107),(R Z6226 u116 116),(R u107 (R u103 Z2432 103) 107),(R u107 (R u103 Z2432 103) 107)⟩,Z3593,(R (R (R Z4955 u14 14) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4961 u14 14) u78 78) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1193,(R Z5369 u90 90),Z1193,Z1193⟩,⟨Z2459,Z6252,Z2459,Z2459⟩,Z3615⟩,⟨⟨(R u7 Z336 7),(R (R Z5049 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1655,(R (R Z5472 u91 91) u127 127),Z1655,Z1655⟩,⟨Z2740,Z6652,Z2740,Z2740⟩,Z3854⟩,⟨⟨Z615,(R (R Z5171 u84 84) u127 127),Z615,Z615⟩,⟨(R u103 Z1898 103),Z5639,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4327 u91 91)⟩,⟨⟨Z919,Z5271,Z919,Z919⟩,⟨(R Z2188 u108 108),(R Z5782 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3351,Z4857⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4980 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1363 u28 28),(R Z5398 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2538 121),Z6376,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3675⟩,⟨⟨(R u65 Z422 65),(R (R Z5075 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1729,(R Z5509 u36 36),Z1729,Z1729⟩,⟨(R u62 Z2792 62),(R Z6802 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3879⟩,⟨⟨(R u7 Z720 7),(R (R Z5196 u36 36) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1949,(R (R Z5671 u36 36) u127 127),Z1949,Z1949⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7529 u28 28) u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R (R Z4733 u14 14) u78 78) u84 84)⟩,⟨⟨Z983,Z5299,Z983,Z983⟩,⟨(R (R Z2267 u36 36) u43 43),Z5839,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3415,(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5001 u14 14) u36 36) u78 78) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1481,(R Z5424 u91 91),Z1481,Z1481⟩,⟨Z2581,(R Z6432 u104 104),Z2581,Z2581⟩,Z3733⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5098 u84 84) u91 91),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1757,Z5564,Z1757,Z1757⟩,⟨(R u57 Z2937 57),Z6925,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4083 u14 14) u78 78)⟩,⟨⟨Z811,(R Z5220 u91 91),Z811,Z811⟩,⟨(R (R Z2054 u39 39) u56 56),Z5730,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7596 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R Z4756 u36 36) u84 84)⟩,⟨⟨(R Z1074 u69 69),(R (R Z5322 u90 90) u91 91),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2342,Z5970,Z2342,Z2342⟩,Z3489,(R (R Z4924 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5029 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1566,(R (R Z5449 u36 36) u91 91),Z1566,Z1566⟩,⟨Z2637,(R (R Z6562 u28 28) u116 116),Z2637,Z2637⟩,Z3787⟩,⟨⟨Z561,(R (R Z5136 u36 36) u84 84),Z561,Z561⟩,⟨(R u107 Z1805 107),Z5602,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2954 121),(R Z7128 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4163 u84 84)⟩,⟨⟨Z866,(R Z5247 u36 36),Z866,Z866⟩,⟨Z2140,Z5762,Z2140,Z2140⟩,⟨(R u126 Z3302 126),(R (R Z7754 u28 28) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4794 u90 90)⟩,⟨⟨Z1116,(R Z5346 u90 90),Z1116,Z1116⟩,⟨(R u126 Z2391 126),Z6092,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3563,(R (R (R Z4942 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4966 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1235,(R Z5375 u90 90),Z1235,Z1235⟩,⟨Z2467,Z6272,Z2467,Z2467⟩,Z3632⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5056 u14 14) u78 78) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1666 1),(R Z5486 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2745,(R Z6680 u104 104),Z2745,Z2745⟩,Z3861⟩,⟨⟨Z625,(R (R Z5177 u84 84) u127 127),Z625,Z625⟩,⟨(R u103 Z1909 103),(R Z5646 u127 127),(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R u57 Z3020 57),(R (R Z7451 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4367 u91 91) u127 127)⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R Z5276 u127 127),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5817,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3359,(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4985 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5403 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2547 121),Z6392,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩,⟨⟨Z440,(R (R Z5081 u84 84) u90 90),Z440,Z440⟩,⟨Z1741,Z5519,Z1741,Z1741⟩,⟨Z2843,(R Z6814 u108 108),Z2843,Z2843⟩,Z3883⟩,⟨⟨Z758,(R Z5201 u90 90),Z758,Z758⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5692 u36 36) u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7568 u28 28),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R (R Z4737 u14 14) u78 78)⟩,⟨⟨Z1032,Z5305,Z1032,Z1032⟩,⟨Z2302,Z5845,Z2302,Z2302⟩,Z3425,(R (R (R Z4910 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5006 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1495,(R Z5432 u91 91),Z1495,Z1495⟩,⟨Z2586,Z6460,Z2586,Z2586⟩,Z3739⟩,⟨⟨(R Z519 u43 43),(R Z5109 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1761,Z5572,Z1761,Z1761⟩,⟨(R u57 Z2941 57),(R Z6992 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4095 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),Z5229,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2091 57),(R Z5737 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3202 126),(R (R Z7695 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4762 u84 84)⟩,⟨⟨Z1082,(R Z5330 u90 90),Z1082,Z1082⟩,⟨Z2348,(R Z6022 u116 116),Z2348,Z2348⟩,Z3506,(R (R Z4929 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z5034 u14 14) u78 78),Z247,Z247⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R Z5454 u91 91),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,⟨(R Z2664 u116 116),(R Z6584 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3803⟩,⟨⟨Z577,(R Z5143 u84 84),Z577,Z577⟩,⟨(R (R Z1866 u104 104) u108 108),Z5610,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2958 121),(R Z7136 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4207 u36 36)⟩,⟨⟨Z879,(R Z5254 u36 36),Z879,Z879⟩,⟨Z2149,(R Z5767 u127 127),Z2149,Z2149⟩,⟨(R u126 Z3306 126),(R (R Z7760 u28 28) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4814 u36 36)⟩,⟨⟨(R Z1128 u118 118),(R (R Z5352 u36 36) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2405,(R Z6130 u28 28),Z2405,Z2405⟩,Z3570,(R (R (R Z4947 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4971 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1279 121),(R Z5380 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2504 u104 104),(R Z6310 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3642⟩,⟨⟨(R u1 Z389 1),(R Z5063 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1689 65),(R Z5492 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2767 u118 118),(R (R Z6694 u108 108) u116 116),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3866⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R (R Z5182 u84 84) u127 127),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1924,(R Z5656 u36 36),Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z7490,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4413⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5290,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R (R u107 Z2240 107) u108 108),Z5824,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3378,Z4887⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4990 u14 14) u78 78) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1447,(R Z5410 u90 90),Z1447,Z1447⟩,⟨Z2556,Z6404,Z2556,Z2556⟩,Z3708⟩,⟨⟨(R Z462 u14 14),(R (R Z5088 u84 84) u91 91),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1749,Z5538,Z1749,Z1749⟩,⟨(R u120 (R u103 Z2854 103) 120),(R Z6837 u116 116),(R u120 (R u103 Z2854 103) 120),(R u120 (R u103 Z2854 103) 120)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z780 u14 14),(R (R Z5207 u90 90) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5709,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4743 u14 14) u78 78)⟩,⟨⟨Z1049,(R Z5312 u127 127),Z1049,Z1049⟩,⟨Z2318,Z5853,Z2318,Z2318⟩,Z3443,(R (R (R Z4915 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5011 u14 14) u78 78) u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1499,(R Z5438 u91 91),Z1499,Z1499⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6476 u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3756⟩,⟨⟨Z547,(R (R Z5114 u84 84) u127 127),Z547,Z547⟩,⟨Z1765,Z5582,Z1765,Z1765⟩,⟨(R u57 Z2945 57),(R (R Z6997 u28 28) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4115 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),(R Z5235 u36 36),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2117 121),(R Z5742 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),(R (R Z7737 u28 28) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4774⟩,⟨⟨(R Z1101 u30 30),(R Z5335 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u62 Z2360 62),(R Z6062 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3525,(R (R Z4933 u14 14) u78 78)⟩⟩,⟨⟨⟨Z292,(R (R Z5038 u14 14) u78 78),Z292,Z292⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5460 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2675,Z6600,Z2675,Z2675⟩,Z3820⟩,⟨⟨Z584,(R Z5151 u84 84),Z584,Z584⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5615,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2962 121),Z7193,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4255 u90 90) u91 91)⟩,⟨⟨Z897,Z5261,Z897,Z897⟩,⟨Z2159,Z5772,Z2159,Z2159⟩,⟨Z3325,(R (R Z7766 u28 28) u116 116),Z3325,Z3325⟩,(R Z4839 u36 36)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5357 u36 36) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2427 u39 39) u43 43),Z6208,(R (R Z2427 u39 39) u43 43),(R (R Z2427 u39 39) u43 43)⟩,Z3579,(R (R (R Z4952 u14 14) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4975 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5392 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2509 57),Z6354,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩,⟨⟨(R u1 Z405 1),(R Z5069 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1703 65),(R Z5497 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2780 62),(R Z6783 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3875⟩,⟨⟨(R u7 Z713 7),(R (R Z5189 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1937,(R Z5665 u36 36),Z1937,Z1937⟩,⟨Z3071,(R Z7518 u108 108),Z3071,Z3071⟩,Z4567⟩,⟨⟨Z976,Z5294,Z976,Z976⟩,⟨Z2258,Z5830,Z2258,Z2258⟩,Z3385,Z4899⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4996 u14 14) u36 36) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1470 u30 30),(R (R Z5417 u90 90) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2572,Z6416,Z2572,Z2572⟩,Z3725⟩,⟨⟨(R Z488 u78 78),(R (R Z5094 u84 84) u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1753,Z5559,Z1753,Z1753⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z6879 u108 108) u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R (R Z4065 u14 14) u78 78)⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u79 79),(R Z5211 u91 91),(R (R (R Z805 u72 72) u78 78) u79 79),(R (R (R Z805 u72 72) u78 78) u79 79)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z5713,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u62 Z3181 62),(R (R Z7592 u28 28) u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4747 u14 14) u78 78)⟩,⟨⟨Z1067,(R (R Z5317 u90 90) u91 91),Z1067,Z1067⟩,⟨Z2330,(R Z5859 u127 127),Z2330,Z2330⟩,Z3469,(R (R (R (R Z4920 u14 14) u78 78) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R Z5016 u14 14) u78 78),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨Z1553,(R (R Z5444 u36 36) u91 91),Z1553,Z1553⟩,⟨Z2623,(R Z6526 u116 116),Z2623,Z2623⟩,Z3778⟩,⟨⟨Z553,(R Z5125 u84 84),Z553,Z553⟩,⟨(R u107 Z1793 107),(R Z5591 u36 36),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2949 121),(R Z7072 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4135 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5241,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5748,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3232 u64 64),(R (R Z7743 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4789 u90 90)⟩,⟨⟨Z1107,(R (R Z5340 u36 36) u90 90),Z1107,Z1107⟩,⟨(R u126 Z2380 126),Z6076,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3546,(R (R (R Z4938 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z5043 u14 14) u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1640,(R Z5466 u91 91),Z1640,Z1640⟩,⟨Z2722,(R Z6622 u116 116),Z2722,Z2722⟩,Z3830⟩,⟨⟨(R Z595 u108 108),(R (R Z5156 u84 84) u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1893 u39 39),Z5633,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7298,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4285 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5266,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2183 u108 108),Z5777,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3333,(R (R Z7838 u108 108) u116 116),Z3333,Z3333⟩,(R Z4847 u36 36)⟩,⟨⟨(R u7 Z1148 7),(R Z5363 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u103 Z2438 103) 107),Z6232,(R u107 (R u103 Z2438 103) 107),(R u107 (R u103 Z2438 103) 107)⟩,Z3594,(R (R (R Z4956 u14 14) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4962 u14 14) u78 78) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1205 u56 56),(R Z5371 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2461,Z6260,Z2461,Z2461⟩,Z3616⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5050 u14 14) u78 78) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1656,(R Z5481 u91 91),Z1656,Z1656⟩,⟨Z2741,(R Z6654 u104 104),Z2741,Z2741⟩,Z3858⟩,⟨⟨Z618,(R Z5172 u84 84),Z618,Z618⟩,⟨(R u103 Z1899 103),Z5641,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7444 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4331 u91 91)⟩,⟨⟨Z926,Z5272,Z926,Z926⟩,⟨(R u107 Z2226 107),Z5784,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3352,Z4862⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4981 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1364 u28 28),(R Z5399 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2541 121),Z6378,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩,⟨⟨(R u65 Z424 65),(R (R Z5077 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1734 u36 36),Z5511,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2825,(R Z6804 u116 116),Z2825,Z2825⟩,Z3880⟩,⟨⟨(R u7 Z722 7),(R Z5197 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1955,(R Z5687 u36 36),Z1955,Z1955⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7553 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R (R Z4734 u14 14) u78 78)⟩,⟨⟨Z986,Z5301,Z986,Z986⟩,⟨Z2295,Z5841,Z2295,Z2295⟩,Z3417,(R (R (R Z4907 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5002 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1484,(R Z5426 u91 91),Z1484,Z1484⟩,⟨Z2582,Z6440,Z2582,Z2582⟩,Z3735⟩,⟨⟨Z493,(R (R Z5100 u84 84) u91 91),Z493,Z493⟩,⟨Z1758,(R Z5565 u127 127),Z1758,Z1758⟩,⟨(R u57 Z2938 57),Z6931,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4089 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),(R (R Z5221 u91 91) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z2055 u36 36) u39 39) u56 56),Z5732,(R (R (R Z2055 u36 36) u39 39) u56 56),(R (R (R Z2055 u36 36) u39 39) u56 56)⟩,⟨(R u126 Z3195 126),(R (R Z7628 u108 108) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4758 u84 84)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z5325 u90 90) u91 91),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2344,(R Z5990 u28 28),Z2344,Z2344⟩,Z3491,(R (R (R Z4925 u14 14) u36 36) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5030 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1571,(R (R Z5450 u36 36) u91 91),Z1571,Z1571⟩,⟨(R Z2660 u116 116),(R (R Z6563 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3789⟩,⟨⟨Z564,(R Z5138 u84 84),Z564,Z564⟩,⟨(R u107 (R u103 Z1808 103) 107),Z5603,(R u107 (R u103 Z1808 103) 107),(R u107 (R u103 Z1808 103) 107)⟩,⟨(R u121 Z2955 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z873,(R Z5248 u36 36),Z873,Z873⟩,⟨Z2141,Z5763,Z2141,Z2141⟩,⟨(R u126 Z3303 126),(R (R Z7755 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4797 u90 90)⟩,⟨⟨(R Z1124 u118 118),(R Z5347 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2396 u78 78),Z6110,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3564,(R (R (R Z4944 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4967 u14 14) u36 36) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1239 57),(R Z5376 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2472,(R Z6276 u104 104),Z2472,Z2472⟩,Z3635⟩,⟨⟨(R u7 Z342 7),(R (R Z5057 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1668 1),(R (R Z5487 u91 91) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2761,(R (R Z6682 u104 104) u116 116),Z2761,Z2761⟩,Z3862⟩,⟨⟨Z644,(R Z5178 u84 84),Z644,Z644⟩,⟨(R u103 Z1911 103),Z5648,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u57 Z3022 57),(R Z7480 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4393⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5285,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R u107 Z2237 107) u108 108),Z5818,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3372,Z4881⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4986 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5404 u90 90),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2548 121),(R Z6394 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3692⟩,⟨⟨Z450,(R (R Z5083 u84 84) u90 90),Z450,Z450⟩,⟨Z1743,(R Z5524 u36 36),Z1743,Z1743⟩,⟨(R (R Z2848 u39 39) u56 56),(R Z6816 u116 116),(R (R Z2848 u39 39) u56 56),(R (R Z2848 u39 39) u56 56)⟩,Z3884⟩,⟨⟨Z768,(R Z5202 u90 90),Z768,Z768⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5696 u36 36),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R (R Z4739 u14 14) u36 36) u78 78)⟩,⟨⟨Z1044,(R Z5306 u127 127),Z1044,Z1044⟩,⟨Z2308,(R Z5846 u127 127),Z2308,Z2308⟩,Z3427,(R (R (R Z4911 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5007 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1496,(R Z5433 u91 91),Z1496,Z1496⟩,⟨(R (R Z2607 u116 116) u118 118),Z6468,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3750⟩,⟨⟨(R u107 Z523 107),(R Z5110 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1762,Z5575,Z1762,Z1762⟩,⟨(R u57 Z2942 57),(R Z6993 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4099 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),Z5231,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2105 u43 43),Z5738,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3203 126),(R Z7734 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4763 u84 84)⟩,⟨⟨Z1095,(R Z5332 u90 90),Z1095,Z1095⟩,⟨(R u62 Z2351 62),Z6040,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3519,(R (R Z4930 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R (R Z5035 u14 14) u78 78) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R Z5457 u91 91),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2665,Z6592,Z2665,Z2665⟩,Z3805⟩,⟨⟨Z578,(R Z5144 u84 84),Z578,Z578⟩,⟨(R (R Z1867 u104 104) u116 116),Z5611,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2959 121),Z7173,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4215⟩,⟨⟨Z882,(R Z5256 u36 36),Z882,Z882⟩,⟨Z2151,Z5768,Z2151,Z2151⟩,⟨Z3319,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3319,Z3319⟩,Z4816⟩,⟨⟨(R u7 Z1132 7),(R (R Z5353 u36 36) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2411,Z6144,Z2411,Z2411⟩,Z3572,(R (R (R Z4948 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4972 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1280 121),(R (R Z5381 u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6312 u28 28),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3644⟩,⟨⟨(R u1 Z392 1),(R Z5066 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1692 65),(R (R Z5493 u91 91) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2769 u118 118),(R Z6702 u116 116),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3868⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5183 u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1925,(R Z5658 u36 36),Z1925,Z1925⟩,⟨(R u121 Z3046 121),(R Z7491 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4419 u127 127)⟩,⟨⟨Z971,(R Z5291 u127 127),Z971,Z971⟩,⟨(R u107 Z2241 107),Z5826,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3380,Z4889⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4991 u14 14) u36 36) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1459,(R (R Z5411 u90 90) u127 127),Z1459,Z1459⟩,⟨Z2560,(R Z6410 u28 28),Z2560,Z2560⟩,Z3710⟩,⟨⟨Z470,(R (R Z5089 u84 84) u91 91),Z470,Z470⟩,⟨Z1750,Z5540,Z1750,Z1750⟩,⟨(R u120 (R u103 Z2857 103) 120),(R Z6839 u28 28),(R u120 (R u103 Z2857 103) 120),(R u120 (R u103 Z2857 103) 120)⟩,(R (R Z4055 u14 14) u78 78)⟩,⟨⟨Z783,(R Z5208 u91 91),Z783,Z783⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5710,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4744 u14 14) u78 78)⟩,⟨⟨Z1054,(R (R Z5313 u90 90) u91 91),Z1054,Z1054⟩,⟨Z2319,Z5855,Z2319,Z2319⟩,Z3445,(R (R (R Z4916 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5013 u14 14) u78 78),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u126 Z1530 126),(R Z5441 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2613,Z6484,Z2613,Z2613⟩,Z3757⟩,⟨⟨Z548,(R Z5120 u84 84),Z548,Z548⟩,⟨(R (R (R Z1787 u36 36) u39 39) u43 43),(R Z5583 u127 127),(R (R (R Z1787 u36 36) u39 39) u43 43),(R (R (R Z1787 u36 36) u39 39) u43 43)⟩,⟨(R u57 Z2946 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4119 u14 14) u78 78) u127 127)⟩,⟨⟨(R u65 Z849 65),Z5237,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2119 121),Z5743,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7739 u28 28) u116 116),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,Z4778⟩,⟨⟨(R Z1102 u30 30),(R Z5336 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u62 Z2362 62),Z6068,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3528,(R (R Z4935 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R Z5040 u14 14) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5462 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2681,Z6604,Z2681,Z2681⟩,Z3823⟩,⟨⟨Z586,(R Z5152 u84 84),Z586,Z586⟩,⟨Z1871,(R Z5616 u127 127),Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4259 u90 90)⟩,⟨⟨Z909,Z5262,Z909,Z909⟩,⟨Z2161,(R Z5773 u127 127),Z2161,Z2161⟩,⟨Z3326,(R (R Z7768 u28 28) u116 116),Z3326,Z3326⟩,(R Z4842 u36 36)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5358 u36 36) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2428 107),Z6212,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3589,(R (R (R Z4953 u14 14) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4977 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1312 u28 28),(R Z5395 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2512 57),(R Z6362 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨(R u65 Z415 65),(R Z5071 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1704 65),(R (R Z5498 u91 91) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2781 62),Z6793,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩,⟨⟨(R u7 Z714 7),(R (R Z5192 u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1942,(R Z5666 u36 36),Z1942,Z1942⟩,⟨(R Z3092 u64 64),(R Z7520 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4587 u127 127)⟩,⟨⟨Z977,Z5296,Z977,Z977⟩,⟨Z2261,(R Z5831 u127 127),Z2261,Z2261⟩,Z3386,(R Z4903 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4997 u14 14) u36 36) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1471 u30 30),(R (R Z5419 u36 36) u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2573,Z6424,Z2573,Z2573⟩,Z3727⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5095 u84 84) u91 91),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1754,Z5560,Z1754,Z1754⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6919,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,(R (R Z4067 u14 14) u78 78)⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u79 79),(R Z5214 u91 91),(R (R (R Z806 u72 72) u78 78) u79 79),(R (R (R Z806 u72 72) u78 78) u79 79)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5716 u127 127),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u62 Z3182 62),(R (R Z7593 u28 28) u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5319 u90 90) u91 91),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2334,(R Z5862 u127 127),Z2334,Z2334⟩,Z3470,(R (R (R Z4921 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z5017 u14 14) u78 78),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1554,(R (R Z5446 u36 36) u91 91),Z1554,Z1554⟩,⟨Z2632,(R Z6538 u28 28),Z2632,Z2632⟩,Z3780⟩,⟨⟨Z555,(R (R Z5126 u84 84) u127 127),Z555,Z555⟩,⟨(R u107 (R u103 Z1796 103) 107),(R Z5596 u36 36),(R u107 (R u103 Z1796 103) 107),(R u107 (R u103 Z1796 103) 107)⟩,⟨(R u121 Z2951 121),(R Z7085 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4147 u84 84)⟩,⟨⟨(R u65 Z856 65),Z5243,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2126 121),(R Z5749 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3233 u64 64),(R (R Z7750 u28 28) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4791 u90 90)⟩,⟨⟨Z1108,(R Z5342 u90 90),Z1108,Z1108⟩,⟨(R u126 Z2382 126),Z6078,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3547,(R (R (R Z4939 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5045 u14 14) u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1646,(R Z5467 u91 91),Z1646,Z1646⟩,⟨Z2723,Z6632,Z2723,Z2723⟩,Z3833⟩,⟨⟨(R Z597 u108 108),(R Z5165 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1894 u39 39),Z5636,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4287 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5267 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2185 u108 108),(R Z5778 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3337,(R (R (R Z7844 u104 104) u108 108) u116 116),Z3337,Z3337⟩,(R (R Z4848 u36 36) u127 127)⟩,⟨⟨(R u7 Z1149 7),(R Z5365 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2454,Z6240,Z2454,Z2454⟩,Z3596,(R (R (R Z4958 u14 14) u78 78) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24216 ok24216)
