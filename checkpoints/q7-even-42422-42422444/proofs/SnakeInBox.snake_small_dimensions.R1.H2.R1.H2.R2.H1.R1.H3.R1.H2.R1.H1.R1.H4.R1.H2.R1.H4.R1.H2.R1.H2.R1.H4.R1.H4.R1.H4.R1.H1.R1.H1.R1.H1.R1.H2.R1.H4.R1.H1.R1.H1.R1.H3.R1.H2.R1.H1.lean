import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38310 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 6494019610548032061466) (lf 57349)) (node (lf 94569476931722) (lf 1117015860944044056) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449862223) (lf 8412616117599299239990) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 1103512759985618956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269899) (lf 94567328989228) (lf 972874283515314224) (lf 1269899)) (node (lf 3959873587) (lf 12885770304) (lf 3959873587) (lf 3959873587)) (node (lf 2023641) (lf 1035951066443415610) (lf 2023641) (lf 2023641)) (node (lf 2105533) (lf 138001058660388) (lf 2105533) (lf 2105533))) (node (node (lf 10182981059645284720644) (lf 112157300195339) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105565935550622) (lf 864785690750566444) (lf 105565935550622) (lf 105565935550622)) (node (lf 105785658228184424664121374) (lf 1117002667207360584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178789) (lf 1130511270421233712) (lf 3178789) (lf 3178789))) (node (node (lf 10625756967207516225552) (lf 109955995041816) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172896167501956) (lf 112155286782004) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108202919607636519910162470) (lf 136347898544234) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3375445) (lf 1130534361642156102) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597573) (lf 105557411430411) (lf 792723701350400036) (lf 1597573)) (node (lf 95119232770189) (lf 11543461932) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101173961) (lf 100064014581814) (lf 15101173961) (lf 15101173961)) (node (lf 9224480056518695862450) (lf 1130494776270176282) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385055) (lf 125353654517812) (lf 111063023288394) (lf 385055)) (node (lf 1396180759362289702) (lf 126457528238156) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526963769369) (lf 9150485886046581620800) (lf 66526963769369) (lf 66526963769369)) (node (lf 17248821441) (lf 1103475378334548006) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738707987) (lf 7114276875) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197695649) (lf 8486367059599694495788) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321433) (lf 1026932872340865100) (lf 15101321433) (lf 15101321433)) (node (lf 3178801) (lf 134703329247300) (lf 3178801) (lf 3178801))) (node (node (lf 11476967587) (lf 1008906378532012056) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 1008916274136809524) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 1130494775062216712) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293535) (lf 134706147213416) (lf 3293535) (lf 3293535)))) (node (node (node (lf 2483200005) (lf 475147) (lf 891813892429758502) (lf 2483200005)) (node (lf 4228243495) (lf 15435874356) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 1026926274868150330) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 1130493677161185312) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 105557411708939) (lf 8781623065464292442182) (lf 1140957193)) (node (lf 136902151184567) (lf 1032282) (lf 136902151184567) (lf 136902151184567)) (node (lf 52233044189211) (lf 8486511185782886891584) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178761) (lf 1130525563401519142) (lf 3178761) (lf 3178761))) (node (node (lf 14832377997) (lf 136348770959466) (lf 14832377997) (lf 14832377997)) (node (lf 14161633475) (lf 918828890439909420) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 1026937271729553492) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 1130511271360757822) (lf 3391803) (lf 3391803))) (node (node (lf 10773348923200854310916) (lf 105559156588568) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564270217) (lf 1117009263874179124) (lf 14564270217) (lf 14564270217)) (node (lf 7315742821) (lf 1103503963624030216) (lf 7315742821) (lf 7315742821)) (node (lf 3359083) (lf 828743704692031500) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122313) (lf 16644137080) (lf 101166479114282) (lf 1122313)) (node (lf 35737416605713) (lf 13690830906) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330785989) (lf 1035940071326974010) (lf 121510330785989) (lf 121510330785989)) (node (lf 1121531563521802424) (lf 1130514567882424352) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1204243) (lf 9329164346) (lf 1204243) (lf 1204243)) (node (lf 1548461) (lf 94561892728876) (lf 1548461) (lf 1548461)) (node (lf 6510321749) (lf 8265096218100487585864) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 1130514568553513002) (lf 3326223) (lf 3326223))) (node (node (lf 10805829787) (lf 868376) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 1026915280154820652) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788370116) (lf 8486529217773582450784) (lf 134155788370116) (lf 134155788370116)) (node (lf 3227973) (lf 1130522266879852612) (lf 3227973) (lf 3227973))) (node (node (lf 127005875364007) (lf 1035940071326973976) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688581) (lf 8456585268) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105583) (lf 1130496974353940492) (lf 2105583) (lf 2105583)) (node (lf 3162487) (lf 792710507210866700) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 548869) (lf 3408255) (lf 891813891624452122) (lf 548869)) (node (lf 26941055131661) (lf 125352782102552) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 7822338321638029361206) (lf 1958095) (lf 1958095)) (node (lf 2007251) (lf 1103478675661520916) (lf 2007251) (lf 2007251))) (node (node (lf 9887652990688889487364) (lf 100064886702132) (lf 909831590682116158) (lf 9887652990688889487364)) (node (lf 100067571941522) (lf 116561655005256) (lf 100067571941522) (lf 100067571941522)) (node (lf 2023647) (lf 1035953265466703930) (lf 2023647) (lf 2023647)) (node (lf 1153058959936684220) (lf 1103489671851704356) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12282224787) (lf 116554273030155) (lf 12282224787) (lf 12282224787)) (node (lf 1581121) (lf 94564040261676) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 954875278302806092) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 1130514568956166192) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 123151745187864) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 125351036928052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 138002266234954) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 134703731245130) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 6039994379) (lf 7453376408669798318116) (lf 1335443)) (node (lf 792728653582860428) (lf 11543593004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679505) (lf 1026920777712959542) (lf 1679505) (lf 1679505)) (node (lf 958549) (lf 792718205067329562) (lf 958549) (lf 958549))) (node (node (lf 1187979) (lf 136348770959412) (lf 130854232637544) (lf 1187979)) (node (lf 12416639155) (lf 14227816532) (lf 12416639155) (lf 12416639155)) (node (lf 15101272277) (lf 8265060184905422045248) (lf 15101272277) (lf 15101272277)) (node (lf 3219847) (lf 1130500274633703462) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897410068490) (lf 8456454151) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9445602264933595480224) (lf 7822320301741961707564) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101305049) (lf 1117004865827848268) (lf 15101305049) (lf 15101305049)) (node (lf 3309873) (lf 134703731900490) (lf 3309873) (lf 3309873))) (node (node (lf 12013854883) (lf 100064014286872) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 109959619084340) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361843598311496) (lf 1130500272620437512) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3440993) (lf 828753600028393480) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 12886040640) (lf 101166210678822) (lf 10000343173)) (node (lf 11879702695) (lf 12214288438) (lf 11879702695) (lf 11879702695)) (node (lf 51132995625029) (lf 105561572507706) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 1130496975696117792) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 116557561364538) (lf 972888577166475338) (lf 3288473609)) (node (lf 16644513974) (lf 136354475212896) (lf 16644513974) (lf 16644513974)) (node (lf 52232909905995) (lf 9150611986836148224064) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293449) (lf 1130534359494672422) (lf 3293449) (lf 3293449))) (node (node (lf 990879889287708812) (lf 11543085080) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 55530236715075) (lf 954857687458938924) (lf 55530236715075) (lf 55530236715075)) (node (lf 1035953273856082082) (lf 1117009264277127252) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162431) (lf 1103500668712976446) (lf 3162431) (lf 3162431))) (node (node (lf 94569074278532) (lf 105561572507672) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 126450683035700) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693613) (lf 1130534357481406472) (lf 7315693613) (lf 7315693613)) (node (lf 3506539) (lf 7453151215494289850380) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9740205143286557491204) (lf 819749699509993516) (lf 8781541985277836836906) (lf 9740205143286557491204)) (node (lf 1369129474381430800) (lf 15301640250) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510330671253) (lf 116554273030202) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007723) (lf 134700912672800) (lf 1007723) (lf 1007723))) (node (node (lf 1220755) (lf 1116998270033264704) (lf 1220755) (lf 1220755)) (node (lf 69823350956091) (lf 954857684640104492) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305037) (lf 954873080621727816) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 134701583761450) (lf 3424537) (lf 3424537))) (node (node (lf 1302683) (lf 94561892663320) (lf 1302683) (lf 1302683)) (node (lf 125908377215173) (lf 1035922480751755308) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1035951066711900256) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 138001863475268) (lf 3227975) (lf 3227975))) (node (node (lf 126456052433063) (lf 1008922871206674456) (lf 126456052433063) (lf 126456052433063)) (node (lf 13758980293) (lf 1008906378532044854) (lf 13758980293) (lf 13758980293)) (node (lf 17181819056) (lf 1103486371706159116) (lf 17181819056) (lf 17181819056)) (node (lf 3424633) (lf 7453376395475658784780) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548875) (lf 196619) (lf 972862188887408666) (lf 548875)) (node (lf 26941055082509) (lf 136347898544152) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 8265096208204882935862) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 1103500665894404116) (lf 2023635) (lf 2023635))) (node (node (lf 11611021453) (lf 112155286732807) (lf 972885284000301124) (lf 11611021453)) (node (lf 11363716796102272647188) (lf 126457259802696) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332425) (lf 1117019159478976570) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529086) (lf 1130514568150859812) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143619751945) (lf 116557561544788) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926222913568) (lf 94565114003500) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690051105) (lf 1026932871938129996) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195179) (lf 1103503966308384816) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079184) (lf 136347495333912) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127007083520195) (lf 918839882200645684) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805189808295) (lf 1103463281693196296) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 1103503968992739416) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 125351036649483) (lf 972867686445547556) (lf 1089541)) (node (lf 1433647) (lf 475188) (lf 1433647) (lf 1433647)) (node (lf 1843345) (lf 1035927978309894198) (lf 1843345) (lf 1843345)) (node (lf 2007253) (lf 1130511268944838682) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 864791188308672523) (lf 972881980096708670) (lf 1302667)) (node (lf 12416639143) (lf 14227947604) (lf 12416639143) (lf 12416639143)) (node (lf 16711950553) (lf 8265096213702441074752) (lf 16711950553) (lf 16711950553)) (node (lf 3285391) (lf 1103489671985922086) (lf 3285391) (lf 3285391))) (node (node (lf 10805797005) (lf 123152416636939) (lf 10805797005) (lf 10805797005)) (node (lf 5033730115) (lf 900814491930394668) (lf 5033730115) (lf 5033730115)) (node (lf 17248821409) (lf 116555346821204) (lf 17248821409) (lf 17248821409)) (node (lf 3473717) (lf 134705074077790) (lf 3473717) (lf 3473717))) (node (node (lf 8338730055520019054755) (lf 116553870163992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745161) (lf 1026932871938015284) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076801067) (lf 1130507969201946632) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391845) (lf 972878683709308936) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 1138778) (lf 855775195645329446) (lf 11074117765)) (node (lf 12819226795) (lf 116560447045686) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076821) (lf 1026930672914726970) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872496543863466164312) (lf 138001058627616) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11879456909) (lf 125351036928011) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 136354743648356) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 1116998268758081600) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 101166479269930) (lf 3244301) (lf 3244301))) (node (node (lf 990895282853150860) (lf 12885426200) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 55531042054213) (lf 94565114265644) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930430971973) (lf 123153758814298) (lf 59930430971973) (lf 59930430971973)) (node (lf 3350935) (lf 134702925938750) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284114751620) (lf 1008916274136809496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 1026943867054456884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 1130488178260787212) (lf 69826438324303) (lf 69826438324303)) (node (lf 3244399) (lf 8781316788803793485836) (lf 3244399) (lf 3244399)))) (node (node (node (lf 109960827576452) (lf 900814492802809900) (lf 855785096081817648) (lf 109960827576452)) (node (lf 12953460909) (lf 1032250) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 116556688949306) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007709) (lf 1103473179177041956) (lf 1007709) (lf 1007709))) (node (node (lf 1269907) (lf 109960491647048) (lf 1269907) (lf 1269907)) (node (lf 96111964126363120197550110) (lf 1035922479140732972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810637) (lf 8412724213885960978504) (lf 1810637) (lf 1810637)) (node (lf 3244315) (lf 101166881873968) (lf 3244315) (lf 3244315))) (node (node (lf 1826975) (lf 1008900880973791256) (lf 1826975) (lf 1826975)) (node (lf 117111747289221) (lf 900819985864507444) (lf 117111747289221) (lf 117111747289221)) (node (lf 65427989127207) (lf 123153758896224) (lf 65427989127207) (lf 65427989127207)) (node (lf 3195211) (lf 1130514570432561222) (lf 3195211) (lf 3195211))) (node (node (lf 58827831877675) (lf 1117009263874179096) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738445) (lf 7379562420672666271798) (lf 14832738445) (lf 14832738445)) (node (lf 974931) (lf 1103490769752735756) (lf 974931) (lf 974931)) (node (lf 3539321) (lf 972854492306014220) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328558104) (lf 7969903254934091546656) (lf 77978150488493595035746308)) (node (lf 11068532859376786292772) (lf 105564659515436) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695949) (lf 1008906378532306998) (lf 1695949) (lf 1695949)) (node (lf 2056371) (lf 1130491477735243802) (lf 2056371) (lf 2056371))) (node (node (lf 7527046280383705464964) (lf 6040223755) (lf 972886383511928902) (lf 7527046280383705464964)) (node (lf 65425170161703) (lf 116561923440716) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972287513) (lf 136347898544186) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249018081) (lf 134701181108260) (lf 17249018081) (lf 17249018081))) (node (node (lf 1261056276323049492) (lf 123154631229530) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 106115691323553) (lf 7527136367765052981292) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517664) (lf 8412724216084984234060) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326251) (lf 1071953476592713776) (lf 3326251) (lf 3326251))) (node (node (lf 2886000675) (lf 900819985864507416) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 1035933474257109044) (lf 15503843527) (lf 15503843527)) (node (lf 1108012517094375590) (lf 1130491476527284232) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490139) (lf 1130534362850115672) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 11543863340) (lf 7969786164642314584102) (lf 4630585349)) (node (lf 7449485359) (lf 14227767348) (lf 7449485359) (lf 7449485359)) (node (lf 12470404363979179180050) (lf 918839882200645690) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8523800679) (lf 1130525562596212762) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695903) (lf 1026920777309929483) (lf 7969903275824812474438) (lf 1695903)) (node (lf 12282388647) (lf 15301640282) (lf 12282388647) (lf 12282388647)) (node (lf 136903762026697) (lf 1008911876090445888) (lf 136903762026697) (lf 136903762026697)) (node (lf 3449251) (lf 1103492970520854566) (lf 3449251) (lf 3449251))) (node (node (lf 10805747853) (lf 1117018059967332363) (lf 10805747853) (lf 10805747853)) (node (lf 13624713411) (lf 8412634126500250615852) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1008922871877861460) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 134706147819630) (lf 3408183) (lf 3408183))) (node (node (lf 55528894275619) (lf 8456192024) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490512009) (lf 112158642372660) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176133265261609002) (lf 1130512367248523272) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539301) (lf 6051198665889813790732) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 15301959780) (lf 882806693443436586) (lf 13221798021)) (node (lf 16040583343) (lf 12214681654) (lf 16040583343) (lf 16040583343)) (node (lf 102762974708232082422267924) (lf 954875276826345530) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905775325369) (lf 1130511269347491872) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187977) (lf 9329000506) (lf 1187977) (lf 1187977)) (node (lf 11585104751532957843482) (lf 15436071014) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810525) (lf 8412634141893413404744) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 1103489672254357546) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 737304) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115941660810297348) (lf 8486511174787770613804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678058756990325784612) (lf 126452293746778) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522881) (lf 1103490773510832196) (lf 3522881) (lf 3522881))) (node (node (lf 10847144907794593103878) (lf 109959619084312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113263389532298) (lf 125352782102580) (lf 113263389532298) (lf 113263389532298)) (node (lf 13503584176538181550126) (lf 1130493675819008012) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3482023) (lf 738667311682322444) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 1008900883859898412) (lf 1071957878195994672) (lf 221195)) (node (lf 3691421747) (lf 12885639232) (lf 3691421747) (lf 3691421747)) (node (lf 14967054535) (lf 7114276922) (lf 14967054535) (lf 14967054535)) (node (lf 2056413) (lf 1103478676735262756) (lf 2056413) (lf 2056413))) (node (node (lf 46732801122323) (lf 954875280517398604) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691372719) (lf 7379517379178834346028) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701903) (lf 9150611991234194735176) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178785) (lf 1103486374122078256) (lf 3178785) (lf 3178785))) (node (node (lf 35736342700049) (lf 1116987273641295896) (lf 35736342700049) (lf 35736342700049)) (node (lf 7822338331541218279556) (lf 1116992771199516724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 1117018059967381604) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 1130525565549002822) (lf 3391821) (lf 3391821))) (node (node (lf 90068884532267570048622602) (lf 8456454168) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 9150449851752004452406) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 1103500665357533196) (lf 1007667) (lf 1007667)) (node (lf 3391869) (lf 972858890352525332) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 7305703371390492999706) (lf 90117)) (node (lf 95668988559498) (lf 1035953265466703896) (lf 95668988559498) (lf 95668988559498)) (node (lf 1695947) (lf 900819988146356278) (lf 1695947) (lf 1695947)) (node (lf 2023669) (lf 1130534357749841932) (lf 2023669) (lf 2023669))) (node (node (lf 1400971) (lf 1116987274916986924) (lf 8781623053369664536624) (lf 1400971)) (node (lf 3959840787) (lf 136352327729216) (lf 3959840787) (lf 3959840787)) (node (lf 1827027) (lf 123152416636986) (lf 1827027) (lf 1827027)) (node (lf 2007261) (lf 1103486373316771876) (lf 2007261) (lf 2007261))) (node (node (lf 14295408787) (lf 112159515033676) (lf 14295408787) (lf 14295408787)) (node (lf 105565935485086) (lf 900814488306401324) (lf 105565935485086) (lf 105565935485086)) (node (lf 12913288357932668928030) (lf 954875277229064268) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195173) (lf 1103490772168654896) (lf 3195173) (lf 3195173))) (node (node (lf 87046201075363972919787536) (lf 112155286732824) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 116553870164020) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118569510) (lf 137999045009434) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391829) (lf 1103500669518282826) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 109960491499544) (lf 855785095276511268) (lf 1204363)) (node (lf 97318390243469) (lf 123156845821996) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679561) (lf 8412724203990356328502) (lf 1679561) (lf 1679561)) (node (lf 2007157) (lf 765696607303057434) (lf 2007157) (lf 2007157))) (node (node (lf 647199) (lf 126453166161972) (lf 999917876880851032) (lf 647199)) (node (lf 1396180759832092710) (lf 13691076684) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 66526426767385) (lf 900825487046672448) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162371) (lf 1130496976098770982) (lf 3162371) (lf 3162371))) (node (node (lf 10404224882845061103626) (lf 9329000538) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 141300197630113) (lf 864785693569187884) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025179297) (lf 9150611993433217990732) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211569) (lf 138001864130628) (lf 3211569) (lf 3211569))) (node (node (lf 12013838499) (lf 1026920777309929496) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1026930672914726964) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 1103475376321282056) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 138004682096744) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 1138746) (lf 909828290939273254) (lf 4630683653)) (node (lf 7449468967) (lf 868404) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 1035933474257109050) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 1103473178908606496) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 109960491499578) (lf 8781650087062056714310) (lf 2214731789)) (node (lf 12886417590) (lf 125359358771296) (lf 12886417590) (lf 12886417590)) (node (lf 51133398278219) (lf 1008911876761583680) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211529) (lf 134701315325990) (lf 3211529) (lf 3211529))) (node (node (lf 12684796045) (lf 8456585227) (lf 12684796045) (lf 12684796045)) (node (lf 15235375299) (lf 8265096202707324796972) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 1035944470984310868) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 1103490773108179006) (lf 3440955) (lf 3440955))) (node (node (lf 10773348927598900822020) (lf 1008911876090232856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 972888033719779464) (lf 116556688949300) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742797) (lf 1130525561388253192) (lf 7315742797) (lf 7315742797)) (node (lf 3391851) (lf 7010429357724455305228) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9739988966106397196292) (lf 1032203) (lf 7453340383171314171946) (lf 9739988966106397196292)) (node (lf 11215908654132681342992) (lf 14227767354) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 112157300195386) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410180837560) (lf 1103500666699710496) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1812111379) (lf 1008911876090232843) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 864785690750517292) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 8412670170690432434248) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 1103500667370799146) (lf 3195157) (lf 3195157))) (node (node (lf 1319071) (lf 16643981336) (lf 1319071) (lf 1319071)) (node (lf 125908377182403) (lf 9150611975841031946284) (lf 125908377182403) (lf 125908377182403)) (node (lf 134155788370084) (lf 1026943867457142880) (lf 134155788370084) (lf 134155788370084)) (node (lf 3342661) (lf 1103503967650562116) (lf 3342661) (lf 3342661))) (node (node (lf 100067236438178) (lf 112157300195352) (lf 100067236438178) (lf 100067236438178)) (node (lf 42336231399437) (lf 136347898544180) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936113) (lf 1103478675124649996) (lf 17248936113) (lf 17248936113)) (node (lf 3252619) (lf 891813890684928012) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 3441023) (lf 972878684917268506) (lf 155655)) (node (lf 59926672416811) (lf 1117019159478976536) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893198023) (lf 918834385582129206) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 1130500273425743892) (lf 2007219) (lf 2007219))) (node (node (lf 9887797105876965343236) (lf 9328607284) (lf 972881985465417790) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 13422510152) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023623) (lf 125351439925306) (lf 2023623) (lf 2023623)) (node (lf 69826975227967) (lf 1103490771363348516) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1499283) (lf 116557561413716) (lf 1499283) (lf 1499283)) (node (lf 35738356162593) (lf 1008900880973905964) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269275294) (lf 9150539935839179931724) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309863) (lf 1103500667773452336) (lf 3309863) (lf 3309863))) (node (node (lf 12953329809) (lf 125351036878872) (lf 12953329809) (lf 12953329809)) (node (lf 12027736542807803314182) (lf 136347495383092) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805726941383) (lf 138003608412254) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539285) (lf 138002266128458) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 9328869400) (lf 7969885242734605287460) (lf 1597587)) (node (lf 846773498580123788) (lf 136350985551916) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1843401) (lf 9150611981338590085174) (lf 1843401) (lf 1843401)) (node (lf 958517) (lf 1130500273828397082) (lf 958517) (lf 958517))) (node (node (lf 1302673) (lf 8456142859) (lf 7453376422963449479230) (lf 1302673)) (node (lf 105015777091751) (lf 123159530176596) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 918839884214009920) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 134702523793446) (lf 3227907) (lf 3227907))) (node (node (lf 10671579283) (lf 8456454155) (lf 10671579283) (lf 10671579283)) (node (lf 9445602263833815416992) (lf 900814489514475564) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101304993) (lf 112158642618444) (lf 15101304993) (lf 15101304993)) (node (lf 3375413) (lf 138002266783818) (lf 3375413) (lf 3375413))) (node (node (lf 15235080355) (lf 105557411708952) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 954875276826345524) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621361843598295112) (lf 134702523547656) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3490145) (lf 828755799051681800) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 13422911560) (lf 1071957877524906022) (lf 11074084997)) (node (lf 12819243183) (lf 105565330604086) (lf 12819243183) (lf 12819243183)) (node (lf 51132995624981) (lf 918844280247222330) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023607) (lf 1103478676466827296) (lf 2023607) (lf 2023607))) (node (node (lf 3288604689) (lf 6040272907) (lf 8781623067663315697738) (lf 3288604689)) (node (lf 136352328261814) (lf 15033417824) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909905947) (lf 1026926276613275712) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 1103478677137915946) (lf 3326217) (lf 3326217))) (node (node (lf 990895282853200020) (lf 426008) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 46734412128323) (lf 1008900880974168108) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 1026943867054456922) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 1130522266477199422) (lf 3244351) (lf 3244351))) (node (node (lf 125355869642914) (lf 918844280247222296) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979639883) (lf 7114276916) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315497005) (lf 1103463281961631756) (lf 7315497005) (lf 7315497005)) (node (lf 3539307) (lf 7969660049559096819724) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9740205143287027277830) (lf 94561892663303) (lf 7969903260431649685546) (lf 9740205143287027277830)) (node (lf 11879702701) (lf 15435874362) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406084) (lf 1008922871206674490) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007707) (lf 137999447556128) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 105561572507659) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956087) (lf 94564040212524) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843421) (lf 1026930672914874440) (lf 1843421) (lf 1843421)) (node (lf 3490073) (lf 138000118644778) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 864785690750451736) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 1116987273641803820) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273482279) (lf 9150621011627589025888) (lf 57731273482279) (lf 57731273482279)) (node (lf 3260743) (lf 1103512763743715396) (lf 3260743) (lf 3260743))) (node (node (lf 1035927981531652258) (lf 1026937269984591896) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13758980237) (lf 1026920777309962294) (lf 13758980237) (lf 13758980237)) (node (lf 958547) (lf 1130507969470382092) (lf 958547) (lf 958547)) (node (lf 3449251) (lf 7969885229540465754124) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 1138712) (lf 828753601639006240) (lf 286739)) (node (lf 59926672416805) (lf 11543150636) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714439) (lf 8412670160794827784246) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 134700107366420) (lf 2023603) (lf 2023603))) (node (node (lf 11610988677) (lf 112159514787892) (lf 999906881764573252) (lf 11610988677)) (node (lf 1387172460461588500) (lf 13422641224) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769429) (lf 126452293746746) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902398014) (lf 1103500666968145956) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 48930482233365) (lf 1117009265149542484) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691421857) (lf 1116987273641410604) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690018337) (lf 112157300310092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 1130525564072607792) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 8456142872) (lf 1335331) (lf 1335331)) (node (lf 13893181639) (lf 954868679756480564) (lf 13893181639) (lf 13893181639)) (node (lf 1108016365720846534) (lf 1130484879457419272) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391835) (lf 134704670769240) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 125353654517784) (lf 6494019617145101828134) (lf 872488965)) (node (lf 3288719403) (lf 12885426228) (lf 3288719403) (lf 3288719403)) (node (lf 1008919579920498832) (lf 100064014712886) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8523817079) (lf 1130512368456482842) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 954863185889493046) (lf 7453376426261984362564) (lf 1433739)) (node (lf 135802102669479) (lf 136353669906516) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 8412670166292385923136) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 1130511269750145062) (lf 3293443) (lf 3293443))) (node (node (lf 14832378011) (lf 123154631311456) (lf 14832378011) (lf 14832378011)) (node (lf 5570601027) (lf 7822338316140471222316) (lf 5570601027) (lf 5570601027)) (node (lf 9445746397716005191840) (lf 116556688998484) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3506485) (lf 138003608961118) (lf 3506485) (lf 3506485))) (node (node (lf 1351717) (lf 123151745237016) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1035940071326974004) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 1103489669972656136) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 101164197412872) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 15033171979) (lf 972868785957175334) (lf 13221601413)) (node (lf 16040452267) (lf 12214550582) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 109958276907066) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583272) (lf 1103486373048336416) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187981) (lf 125353654517818) (lf 1187981) (lf 1187981)) (node (lf 32439015923739) (lf 15301853284) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 105561572851776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260685) (lf 138001058709546) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 13422362648) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 1116987273641672748) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 125351439925338) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 138001460822078) (lf 3375425) (lf 3375425))) (node (node (lf 125355869642884) (lf 1026930672914726936) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 1035951066443415604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438291503) (lf 1103469879031496716) (lf 69826438291503) (lf 69826438291503)) (node (lf 3285391) (lf 5903651734897633214476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13422895236) (lf 954857684640038923) (lf 891813893100847152) (lf 13422895236)) (node (lf 11879686289) (lf 109964048269376) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834291348) (lf 123151745499194) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 893021) (lf 1130494776941264932) (lf 893021) (lf 893021))) (node (node (lf 1466515) (lf 1008916277022687304) (lf 1466515) (lf 1466515)) (node (lf 96114251527134608856825886) (lf 94565113954348) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1826911) (lf 9150593976835685220424) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 134702523875376) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 1026915279751708696) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 954863182198259764) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 1117015861346893920) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260747) (lf 1103500669249847366) (lf 3260747) (lf 3260747))) (node (node (lf 32438747488291) (lf 123151745499160) (lf 32438747488291) (lf 32438747488291)) (node (lf 990904631520952460) (lf 864791190053584950) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974899) (lf 1130512367516958732) (lf 974899) (lf 974899)) (node (lf 3187075) (lf 828753600833699860) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 100064886702104) (lf 828753601907441700) (lf 1138821)) (node (lf 11068532857727317475340) (lf 109962706092076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101190345) (lf 1026920777310224438) (lf 15101190345) (lf 15101190345)) (node (lf 1859795) (lf 1103472078994309146) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 9328869428) (lf 108864000032838) (lf 253969)) (node (lf 1396149973036711974) (lf 13690945612) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 66526426865689) (lf 7822320312737077985344) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018049) (lf 1103512761596231716) (lf 17249018049) (lf 17249018049))) (node (node (lf 1261056275853246472) (lf 125353654517850) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 141300197744801) (lf 864785692495446060) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457348640) (lf 1008918473831350348) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391789) (lf 1130534360165761072) (lf 3391789) (lf 3391789))) (node (node (lf 3422904355) (lf 918834384642424856) (lf 3422904355) (lf 3422904355)) (node (lf 1035941177416278210) (lf 1116998268757737524) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1108016365720617126) (lf 1103472077786349576) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539291) (lf 134705073422430) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 425995) (lf 8781442903887011250214) (lf 1409392645)) (node (lf 3154468903) (lf 737332) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 954868679756480570) (lf 1745107) (lf 1745107)) (node (lf 8523800631) (lf 137999044902938) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 100064887128118) (lf 8191264204709729747014) (lf 1695919)) (node (lf 12819292327) (lf 15435874394) (lf 12819292327) (lf 12819292327)) (node (lf 136904298930377) (lf 1026926274868363328) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 1130514568285077542) (lf 3514795) (lf 3514795))) (node (node (lf 12684894357) (lf 125352782102539) (lf 12684894357) (lf 12684894357)) (node (lf 14161584323) (lf 8486421102795223040044) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 9150593983432754987092) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 130854232744046) (lf 3424567) (lf 3424567))) (node (node (lf 55528894341157) (lf 900825483422728216) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270277) (lf 116554273030196) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133265261412394) (lf 1130514566271811592) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457383) (lf 6124985642184786214924) (lf 3457383) (lf 3457383)))) (node (node (node (lf 73735) (lf 15435874315) (lf 891813892698193962) (lf 73735)) (node (lf 8781505959783715651750) (lf 12214845494) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726246480931749908) (lf 112156226453562) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153058410315284696) (lf 1103490771094913056) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11879587985) (lf 136347495383051) (lf 11879587985) (lf 11879587985)) (node (lf 11585104749883086422042) (lf 16643981418) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 918844282260521032) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 1130511270018580522) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 15033171992) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 1008900881645305900) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076771388835266596) (lf 136347495776346) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 1130512371275055172) (lf 3547567) (lf 3547567))) (node (node (lf 10847144912193109417990) (lf 954875276826345496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112163810721930) (lf 1117019159478976564) (lf 112163810721930) (lf 112163810721930)) (node (lf 16040911055) (lf 1103473177566429196) (lf 16040911055) (lf 16040911055)) (node (lf 3359091) (lf 828753600296828940) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 1035922481624170540) (lf 7453376415266868084784) (lf 352267)) (node (lf 3959857203) (lf 123158187999296) (lf 3959857203) (lf 3959857203)) (node (lf 1827033) (lf 136347495645242) (lf 1827033) (lf 1827033)) (node (lf 2056381) (lf 1130500274499485732) (lf 2056381) (lf 2056381))) (node (node (lf 46732801155093) (lf 112159514902604) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691372703) (lf 7527091331768779194412) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451407) (lf 1026930674659786824) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211553) (lf 855780694478536752) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293657) (lf 94566456066072) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412634141899923931268) (lf 100064014286900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65427854647335) (lf 125352782151780) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457357) (lf 134703462809670) (lf 3457357) (lf 3457357))) (node (node (lf 90068884532267569981440010) (lf 1026943867054456856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 7822320307239519846454) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 1103503963892465676) (lf 811091) (lf 811091)) (node (lf 3416479) (lf 1071938082557460500) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 7969786158045244817434) (lf 155653)) (node (lf 1417261) (lf 125351439925272) (lf 1417261) (lf 1417261)) (node (lf 1695943) (lf 9150485880549023481910) (lf 1695943) (lf 1695943)) (node (lf 2056437) (lf 1103472078591655956) (lf 2056437) (lf 2056437))) (node (node (lf 1663115) (lf 94566456066059) (lf 882809992917844030) (lf 1663115)) (node (lf 12282388643) (lf 12885934144) (lf 12282388643) (lf 12282388643)) (node (lf 1728711) (lf 1117015860944044090) (lf 1728711) (lf 1728711)) (node (lf 2007229) (lf 855774097408770084) (lf 2007229) (lf 2007229))) (node (node (lf 14295408773) (lf 1117004867103031372) (lf 14295408773) (lf 14295408773)) (node (lf 864796144030826654) (lf 918828887084318764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913288357382577569822) (lf 8265096220299510841420) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 891809491497566256) (lf 3162407) (lf 3162407))) (node (node (lf 12953329823) (lf 116553870114840) (lf 12953329823) (lf 12953329823)) (node (lf 56629748359235) (lf 6040272948) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526599) (lf 134700912828448) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424597) (lf 1130522267282505802) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 112159514787864) (lf 891813892295540772) (lf 1335435)) (node (lf 103915460010125) (lf 125355869110316) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758963857) (lf 8486511180285328752694) (lf 13758963857) (lf 13758963857)) (node (lf 991349) (lf 1130496975293464602) (lf 991349) (lf 991349))) (node (node (lf 647215) (lf 9329000500) (lf 118759604682840) (lf 647215)) (node (lf 105015777091763) (lf 136353133035596) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691792317210304249880) (lf 7822338327135587500096) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3187075) (lf 1103478676869480486) (lf 3187075) (lf 3187075))) (node (node (lf 10404368998033136959498) (lf 136347495645195) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9445602264933595545776) (lf 9150449846254446313516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821471) (lf 1026932873683042380) (lf 17248821471) (lf 17248821471)) (node (lf 3244337) (lf 134703463465030) (lf 3244337) (lf 3244337))) (node (node (lf 15235063971) (lf 1035927976698888216) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745223) (lf 109958276907060) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 1130496974085505032) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342687) (lf 5460866824533992112136) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630814725) (lf 12885426183) (lf 972878685722574886) (lf 4630814725)) (node (lf 7449600047) (lf 16643981364) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 105560230330426) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1130494776672829472) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 112159514787898) (lf 1071965570348154950) (lf 3288473613)) (node (lf 136352328261814) (lf 126458870415456) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398278171) (lf 9150593972437638709312) (lf 51133398278171) (lf 51133398278171)) (node (lf 3227913) (lf 1103512761730449446) (lf 3227913) (lf 3227913))) (node (node (lf 14832279693) (lf 136347898544139) (lf 14832279693) (lf 14832279693)) (node (lf 8338874188302428700867) (lf 954857686116761644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 1117009263874359380) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 1130512370872401982) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565667) (lf 1026926274868150296) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 123151745499188) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 134699302060040) (lf 7315742765) (lf 7315742765)) (node (lf 3441003) (lf 7231790286609372577804) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760533807327459983364) (lf 1138814) (lf 7453376411968333201450) (lf 79791760533807327459983364)) (node (lf 1369121227842879504) (lf 737338) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510599237829) (lf 1117004865827602490) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056315) (lf 1103503965234642976) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 1026926274868150283) (lf 3422724115) (lf 3422724115)) (node (lf 35738356244535) (lf 900814488306352172) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 954873079279550536) (lf 6241820749) (lf 6241820749)) (node (lf 3227925) (lf 1130522265135022122) (lf 3227925) (lf 3227925))) (node (node (lf 12819112095) (lf 1032216) (lf 12819112095) (lf 12819112095)) (node (lf 117111747322053) (lf 1026915281496997932) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099004218327990436) (lf 9150612004428334268512) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162439) (lf 1130525565414785092) (lf 3162439) (lf 3162439))) (node (node (lf 126455515504802) (lf 1117004865827602456) (lf 126455515504802) (lf 126455515504802)) (node (lf 12249124504285601153092) (lf 900819985864540214) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1958065) (lf 1130500272888872972) (lf 1958065) (lf 1958065)) (node (lf 3375481) (lf 972878683977744396) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548871) (lf 3506559) (lf 101165405372442) (lf 548871)) (node (lf 24741897609229) (lf 126452293746712) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 8265060179407863906358) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 134702523645972) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017446539126980612) (lf 105557411659787) (lf 104465953521726) (lf 81000834017446539126980612)) (node (lf 1387172460461703204) (lf 123158724870216) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1108007568621060294) (lf 125352782102586) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 69826438225983) (lf 1130512369127571492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1499295) (lf 1008922874092453972) (lf 1499295) (lf 1499295)) (node (lf 175926223028272) (lf 1026915279751823404) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 954875279644983372) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 972874284790382640) (lf 3326247) (lf 3326247))) (node (node (lf 15100813457) (lf 126450682724376) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106405347334) (lf 8456192052) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941351) (lf 1103458883646619656) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178841) (lf 1103512764146368586) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597603) (lf 123151744958475) (lf 8781541981979301953572) (lf 1597603)) (node (lf 846771849111306380) (lf 11543756844) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101141137) (lf 1026920779055136822) (lf 15101141137) (lf 15101141137)) (node (lf 2040053) (lf 138001058578458) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 9329164340) (lf 891817186803892286) (lf 1433745)) (node (lf 12819308727) (lf 125358553464916) (lf 12819308727) (lf 12819308727)) (node (lf 16711885013) (lf 9150503900445091135552) (lf 16711885013) (lf 16711885013)) (node (lf 3252619) (lf 138001058676774) (lf 3252619) (lf 3252619))) (node (node (lf 86871821664394) (lf 9329164378) (lf 86871821664394) (lf 86871821664394)) (node (lf 1597507) (lf 8486403088396713525292) (lf 1597507) (lf 1597507)) (node (lf 17248821465) (lf 1008922871206723668) (lf 17248821465) (lf 17248821465)) (node (lf 3391797) (lf 134704671424600) (lf 3391797) (lf 3391797))) (node (node (lf 12013887651) (lf 109955995090968) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 112156226453556) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084331) (lf 138001058430984) (lf 61030211084331) (lf 61030211084331)) (node (lf 3514795) (lf 855785093397463048) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 14227767303) (lf 7305766428382346068006) (lf 13221568645)) (node (lf 16040468655) (lf 109963377180726) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 954873077803057210) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 1130500274231050272) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 9328869434) (lf 1071975465952804952) (lf 9731940489)) (node (lf 16644571321) (lf 126459138850916) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 9150620994035402981440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 792727001160351786) (lf 3178765) (lf 3178765))) (node (node (lf 990895282853200012) (lf 12214255640) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 46734412161093) (lf 1026915279752085548) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139264549) (lf 123152416637018) (lf 57731139264549) (lf 57731139264549)) (node (lf 3277119) (lf 1103503967247908926) (lf 3277119) (lf 3277119))) (node (node (lf 1026915284114751620) (lf 954873077803057176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 136347495645236) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 1130484879725854732) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 8191020978444014092300) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9664798852) (lf 94561892663307) (lf 909820590197129258) (lf 9664798852)) (node (lf 12953460911) (lf 868410) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406036) (lf 1026937269984591930) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007675) (lf 1103512761327796256) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 918844284475113544) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956063) (lf 1008900880973856812) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 1035937872303833160) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 1071950178057830442) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 900814488306286616) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 94566456573996) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 1035951068054077536) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 1130534361507938372) (lf 3293511) (lf 3293511))) (node (node (lf 1400875) (lf 1035944469373550616) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1035927976698921014) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007735) (lf 1103489670241091596) (lf 1007735) (lf 1007735)) (node (lf 3473785) (lf 8781541968785162420236) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548883) (lf 94560952975371) (lf 972878685319921696) (lf 548883)) (node (lf 59926672416781) (lf 100067101294636) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845519) (lf 8486457137089800208438) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 137998642249748) (lf 2056419) (lf 2056419))) (node (node (lf 13758472325) (lf 116553870114823) (lf 107764488405060) (lf 13758472325)) (node (lf 1499191) (lf 136352864600136) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 136347495776314) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544365527102) (lf 1103503965503078436) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 48929945329673) (lf 116556688949259) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691389105) (lf 94566456180780) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332555800609) (lf 1117004865827717196) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260715) (lf 134701986414640) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 100059450884120) (lf 2617548835) (lf 2617548835)) (node (lf 15503794375) (lf 105559156588596) (lf 15503794375) (lf 15503794375)) (node (lf 1108016365720846502) (lf 1130488177992351752) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 138003205652568) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 136348770959384) (lf 828755801064947750) (lf 1409359877)) (node (lf 3288719399) (lf 13422362676) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1116992771602710582) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1130514567479771162) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 100064886997046) (lf 8781541999571487998020) (lf 1695883)) (node (lf 105015642841255) (lf 14228111444) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622493385) (lf 9150539929242110165056) (lf 123709622493385) (lf 123709622493385)) (node (lf 3318163) (lf 1103490771497566246) (lf 3318163) (lf 3318163))) (node (node (lf 10403094669) (lf 1117015860944044043) (lf 10403094669) (lf 10403094669)) (node (lf 5033746499) (lf 918828888023990316) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 8412724220483030745172) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 16443179112) (lf 3522869) (lf 3522869))) (node (node (lf 29140078338083) (lf 125351036928024) (lf 29140078338083) (lf 29140078338083)) (node (lf 110514274869385) (lf 112157300195380) (lf 110514274869385) (lf 110514274869385)) (node (lf 58830516477995) (lf 1130511267736879112) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 5682263784414951669772) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074183301) (lf 15033524320) (lf 828759099868315690) (lf 11074183301)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 1117002666804314170) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583256) (lf 1130507970812559392) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805715081) (lf 126453166161978) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957909034) (lf 15435907174) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357895706) (lf 1116998269160849472) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 855777395943653418) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 13690830872) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 94566456442924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 125352782102618) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408193) (lf 1071961173174108222) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 109958276907032) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 1117015860944044084) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503516619794991923246) (lf 1130491476795719692) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3309935) (lf 7453178237092054122508) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13422952585) (lf 954857688331354156) (lf 972878686393663536) (lf 13422952585)) (node (lf 12953460881) (lf 112163071557696) (lf 12953460881) (lf 12953460881)) (node (lf 14564352199) (lf 125351037190202) (lf 14564352199) (lf 14564352199)) (node (lf 1711434936395595868) (lf 1103475378200330276) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1728659) (lf 109958276907019) (lf 1728659) (lf 1728659)) (node (lf 96114251527134608588390430) (lf 1116987273641361452) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034767) (lf 1008916276150272072) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 101166881923120) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 1035922479140667416) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 1008906378532012084) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808365607) (lf 1035953265735155812) (lf 61029808365607) (lf 61029808365607)) (node (lf 3293515) (lf 1130522267014070342) (lf 3293515) (lf 3293515))) (node (node (lf 90067113590792198824411146) (lf 125351037190168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 8412580088802280210486) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 1103492968776024076) (lf 1007715) (lf 1007715)) (node (lf 3219847) (lf 972878684514615316) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3892510731) (lf 828755800930730020) (lf 1204357)) (node (lf 97318390292645) (lf 112161729380396) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695945) (lf 1035927976699183158) (lf 1695945) (lf 1695945)) (node (lf 1859763) (lf 738675009538785306) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 123154631229492) (lf 1071965575314260038) (lf 385041)) (node (lf 11437512784544503578662) (lf 123158993305676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 900825484630753344) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105569) (lf 1071946879522947108) (lf 2105569) (lf 2105569))) (node (node (lf 1269787) (lf 126453166162010) (lf 1269787) (lf 1269787)) (node (lf 106115557105825) (lf 8265006130714777223212) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401323098144) (lf 9150593979034708475980) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3440941) (lf 134702926594110) (lf 3440941) (lf 3440941))) (node (node (lf 6644129827) (lf 954863182198259736) (lf 6644129827) (lf 6644129827)) (node (lf 1646665) (lf 954873077803057204) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 1130493675550572552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162463) (lf 138003608305758) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483134469) (lf 1138740) (lf 855785095410728998) (lf 2483134469)) (node (lf 4228243499) (lf 15033172020) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 105559156588602) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 1130534358689366042) (lf 7986798647) (lf 7986798647))) (node (node (lf 927837191354318986) (lf 1116992772475125814) (lf 909835983359918150) (lf 927837191354318986)) (node (lf 16577454263) (lf 868442) (lf 16577454263) (lf 16577454263)) (node (lf 1117015867454554312) (lf 1116998268757950528) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3547567) (lf 1103500667102363686) (lf 3547567) (lf 3547567))) (node (node (lf 14832378005) (lf 125353654730852) (lf 14832378005) (lf 14832378005)) (node (lf 15235326147) (lf 918828889097732140) (lf 15235326147) (lf 15235326147)) (node (lf 106993846205060452603936802) (lf 1008922873220038740) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3522871) (lf 138004682702958) (lf 3522871) (lf 3522871))) (node (node (lf 55528357404677) (lf 918839882200645656) (lf 55528357404677) (lf 55528357404677)) (node (lf 13490495625) (lf 1008922871206674484) (lf 13490495625) (lf 13490495625)) (node (lf 109412288167125515646877738) (lf 1103500665089097736) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309929) (lf 6272559594774731063308) (lf 3309929) (lf 3309929)))) (node (node (node (lf 319495) (lf 15436177510) (lf 909828291207708714) (lf 319495)) (node (lf 1450033) (lf 12885426234) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 1008918473160097850) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315284664) (lf 1130512368859136032) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319057) (lf 136348770959418) (lf 1319057) (lf 1319057)) (node (lf 12953559213) (lf 1032298) (lf 12953559213) (lf 12953559213)) (node (lf 6241869909) (lf 9150503904843137646664) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 1103490771766001706) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 15301640216) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 9150593961442522431532) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304034852) (lf 8456585306) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178821) (lf 1130514570298343492) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120685952352403462) (lf 1008918473160097816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263322349706) (lf 126452293746740) (lf 113263322349706) (lf 113263322349706)) (node (lf 16040911023) (lf 1130494775330652172) (lf 16040911023) (lf 16040911023)) (node (lf 3391859) (lf 828755799320117260) (lf 3391859) (lf 3391859)))) (node (node (node (lf 614411) (lf 94565113888775) (lf 7969885249331675054128) (lf 614411)) (node (lf 3557187619) (lf 125357211287616) (lf 3557187619) (lf 3557187619)) (node (lf 16577667271) (lf 8456454202) (lf 16577667271) (lf 16577667271)) (node (lf 2105589) (lf 134702523777060) (lf 2105589) (lf 2105589))) (node (node (lf 10182836929063844724740) (lf 1008918476045942860) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 864796144030826654) (lf 8412535047308448284716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364451359) (lf 1035937873914544200) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244321) (lf 1130507971886301232) (lf 3244321) (lf 3244321))) (node (node (lf 10625612834976808763408) (lf 100059182432280) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412670170696942895236) (lf 105557411708980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798918) (lf 1117018060370149476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490125) (lf 138001997692998) (lf 3490125) (lf 3490125))) (node (node (lf 783720904639398026) (lf 1035951066443415576) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 900819987072614454) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 1130525561656688652) (lf 811059) (lf 811059)) (node (lf 3441021) (lf 7969714100451206758426) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 8781442897289941483546) (lf 286725)) (node (lf 26941055131685) (lf 1117018059967332376) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827023) (lf 900819989488533558) (lf 1827023) (lf 1827023)) (node (lf 2007267) (lf 1130494775867523092) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 94567329153068) (lf 891817192172601406) (lf 1155085)) (node (lf 12282388627) (lf 112163608428616) (lf 12282388627) (lf 12282388627)) (node (lf 1827015) (lf 123153758814266) (lf 1827015) (lf 1827015)) (node (lf 1810621) (lf 1130507971080994852) (lf 1810621) (lf 1810621))) (node (node (lf 116558232961156) (lf 112158642372619) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015575691422) (lf 954857684640153644) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321423) (lf 8412670172889455689804) (lf 15101321423) (lf 15101321423)) (node (lf 3211559) (lf 1130512369932877872) (lf 3211559) (lf 3211559))) (node (node (lf 15100813471) (lf 6040223768) (lf 15100813471) (lf 15100813471)) (node (lf 12027628456416746422278) (lf 123151745237044) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526567) (lf 138000521404464) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473749) (lf 1130525565817438282) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 116557561364504) (lf 101166076461092) (lf 1597579)) (node (lf 846773498580123812) (lf 126455380754476) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1843405) (lf 1008906379203444790) (lf 1843405) (lf 1843405)) (node (lf 958565) (lf 1103478676064174106) (lf 958565) (lf 958565))) (node (node (lf 81605370723245044590002182) (lf 136347495333899) (lf 1071975470918910040) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 13691240524) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900403601361141784) (lf 918839883140268096) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195139) (lf 792724802137096230) (lf 3195139) (lf 3195139))) (node (node (lf 10404369013426501148682) (lf 136348770959450) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9445602264933595545760) (lf 864785694911365164) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101321377) (lf 1035940072937799756) (lf 15101321377) (lf 15101321377)) (node (lf 3260721) (lf 138001998348358) (lf 3260721) (lf 3260721))) (node (node (lf 11476983971) (lf 100062672109592) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 1117002666804314164) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621353597059760200) (lf 1103478674856214536) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408225) (lf 828739306377019400) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 12885426187) (lf 999900283486847014) (lf 9463472261)) (node (lf 11879702699) (lf 1032244) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 1116998268757737530) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023655) (lf 1103475377931894816) (lf 2023655) (lf 2023655))) (node (node (lf 2214731785) (lf 116553870163979) (lf 8191327257303536304202) (lf 2214731785)) (node (lf 136352328261814) (lf 15033253984) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398212635) (lf 1026926275271098432) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 1071947979034574886) (lf 3260681) (lf 3260681))) (node (node (lf 846764701211852940) (lf 136348771008632) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1613893) (lf 9150539918246993887276) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 116556689129556) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 1130514569895690302) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565637) (lf 105560230330392) (lf 125905692565637) (lf 125905692565637)) (node (lf 50033081294923) (lf 125351037190196) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693645) (lf 137997836943368) (lf 7315693645) (lf 7315693645)) (node (lf 3457387) (lf 7305577262904345001996) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205138888510980100) (lf 94567328546860) (lf 7969885246033140170794) (lf 9740205138888510980100)) (node (lf 11215908654132681342992) (lf 15033172026) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 112158642372666) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040507) (lf 1130525562998865952) (lf 1040507) (lf 1040507))) (node (node (lf 5570207763) (lf 105560230330379) (lf 5570207763) (lf 5570207763)) (node (lf 35738356244527) (lf 918828887084269612) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 9150539933640156676168) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 1130525563669954602) (lf 3277077) (lf 3277077))) (node (node (lf 14966595743) (lf 94561490010136) (lf 14966595743) (lf 14966595743)) (node (lf 125907840344261) (lf 9150620983040286703660) (lf 125907840344261) (lf 125907840344261)) (node (lf 134155788124324) (lf 1026943868799320160) (lf 134155788124324) (lf 134155788124324)) (node (lf 3211591) (lf 134703328591940) (lf 3211591) (lf 3211591))) (node (node (lf 126456052375714) (lf 116554273030168) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344827939107644646129676) (lf 100061598400566) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2105521) (lf 134702523580428) (lf 2105521) (lf 2105521)) (node (lf 3408249) (lf 101164465848332) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 3539327) (lf 7453376403172240179226) (lf 286731)) (node (lf 59926403964965) (lf 8456585240) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714443) (lf 918834386655871030) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 1130514567077117972) (lf 2023651) (lf 2023651))) (node (node (lf 9887797121270329483274) (lf 109960491499572) (lf 909834889216999492) (lf 9887797121270329483274)) (node (lf 1387172460461703188) (lf 125357748158536) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777753) (lf 126450951569466) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 1103492970386636836) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12215107730) (lf 116555346771979) (lf 12215107730) (lf 12215107730)) (node (lf 175926223028256) (lf 1035922479140782124) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690051161) (lf 1008918473160212556) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162411) (lf 1130522265537675312) (lf 3162411) (lf 3162411))) (node (node (lf 15101075617) (lf 7113965592) (lf 15101075617) (lf 15101075617)) (node (lf 12027736546106338197510) (lf 900825483422728244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 1130480481410842632) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 1130534361910591562) (lf 3277145) (lf 3277145)))) (node (node (node (lf 873787397950750852) (lf 123154631229464) (lf 7969903257133114802212) (lf 873787397950750852)) (node (lf 846773498580074636) (lf 12214255668) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1646737) (lf 1035927976967716918) (lf 1646737) (lf 1646737)) (node (lf 2007269) (lf 1130507970409906202) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 100064886734902) (lf 7969903271426765963326) (lf 1695889)) (node (lf 135802505339063) (lf 126458065109076) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272265) (lf 954868680159297600) (lf 15101272265) (lf 15101272265)) (node (lf 3260675) (lf 1130507971215212582) (lf 3260675) (lf 3260675))) (node (node (lf 10805797013) (lf 1026943869671735392) (lf 10805797013) (lf 10805797013)) (node (lf 4765294659) (lf 9150485875051465343020) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 1026937269984641108) (lf 15101272225) (lf 15101272225)) (node (lf 3424565) (lf 138003206307928) (lf 3424565) (lf 3424565))) (node (node (lf 15235113123) (lf 112155286781976) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 1008918473160097844) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564976683) (lf 1103486371437723656) (lf 59930564976683) (lf 59930564976683)) (node (lf 3162467) (lf 891813890416492552) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000375941) (lf 14228217940) (lf 7969849215037097885734) (lf 10000375941)) (node (lf 11745452199) (lf 112162400469046) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076869) (lf 1008916274136809530) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528440295513) (lf 134702523744288) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10805715085) (lf 123154631229498) (lf 10805715085) (lf 10805715085)) (node (lf 34638576115739) (lf 15301689444) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 1035933475868033088) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 1130500274902138922) (lf 3195149) (lf 3195149))) (node (node (lf 990895282450497676) (lf 475160) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 55530505183301) (lf 1035922479141044268) (lf 55530505183301) (lf 55530505183301)) (node (lf 55531981545509) (lf 1117015860944044122) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309887) (lf 1130525565012131902) (lf 3309887) (lf 3309887))) (node (node (lf 125355399856260) (lf 109957203165208) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 8456454196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 1103466580496564236) (lf 69826438324327) (lf 69826438324327)) (node (lf 3211631) (lf 666609717644263436) (lf 3211631) (lf 3211631)))) (node (node (node (lf 109960827576452) (lf 94567328596012) (lf 972870984980430890) (lf 109960827576452)) (node (lf 106114751766673) (lf 16643981370) (lf 106114751766673) (lf 106114751766673)) (node (lf 9002984002601856041108) (lf 1117009263874179130) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007725) (lf 1130534359092019232) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 954873077803057159) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705591) (lf 1026915279751774252) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810645) (lf 109959619231816) (lf 1810645) (lf 1810645)) (node (lf 3195163) (lf 1130534359763107882) (lf 3195163) (lf 3195163))) (node (node (lf 1564831) (lf 954857684640038936) (lf 1564831) (lf 1564831)) (node (lf 125908377247941) (lf 1116987274044571692) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 1117015860944126048) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 1103492972668338246) (lf 3342663) (lf 3342663))) (node (node (lf 32438747504683) (lf 116555346771992) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758931085) (lf 1116992771199549494) (lf 13758931085) (lf 13758931085)) (node (lf 974947) (lf 1130511268005314572) (lf 974947) (lf 974947)) (node (lf 3506553) (lf 7969903243938975268876) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 94567328481304) (lf 101165808025632) (lf 548899)) (node (lf 59926403915789) (lf 11543199788) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893214409) (lf 954863183674900534) (lf 13893214409) (lf 13893214409)) (node (lf 2056403) (lf 1130534358286712852) (lf 2056403) (lf 2056403))) (node (node (lf 13758734477) (lf 116553870114827) (lf 1071964475802632260) (lf 13758734477)) (node (lf 34638307680295) (lf 13422805064) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 8456585274) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105593) (lf 1130525563267301412) (lf 2105593) (lf 2105593))) (node (node (lf 48930482233353) (lf 123151745499147) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691389089) (lf 7379562415175108132908) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457348696) (lf 112158642487372) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309867) (lf 138000521297968) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 864791188308672536) (lf 2885984291) (lf 2885984291)) (node (lf 15503777987) (lf 1008911876090232884) (lf 15503777987) (lf 15503777987)) (node (lf 1071983720075411622) (lf 1103469878763061256) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473755) (lf 1103512765085892696) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 8455913483) (lf 828759099599880230) (lf 2483101701)) (node (lf 4228259887) (lf 13690830900) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 900825483422728250) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 1130522264061280282) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 1008906381418037302) (lf 8781623064364780814404) (lf 1433759)) (node (lf 12819292339) (lf 15033172058) (lf 12819292339) (lf 12819292339)) (node (lf 136904298930389) (lf 954868682575216704) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 1130512369261789222) (lf 3350935) (lf 3350935))) (node (node (lf 12684845205) (lf 1117015862219309152) (lf 12684845205) (lf 12684845205)) (node (lf 13356277955) (lf 8265060173910305767468) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 8486511196778003169364) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 16845832296) (lf 3359031) (lf 3359031))) (node (node (lf 55528357404707) (lf 136347495383064) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564270279) (lf 1117004865827602484) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133265261609034) (lf 1103490769484300296) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506533) (lf 5903624713299868942348) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221666949) (lf 15301640203) (lf 792726999885283370) (lf 13221666949)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 109959619084346) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988130267224) (lf 1103489671583268896) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11879456905) (lf 7114014731) (lf 11879456905) (lf 11879456905)) (node (lf 11585104751532957909018) (lf 136354877866086) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584816600607743361050) (lf 918844281186779208) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 1130507971483648042) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 14227767320) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 8412724198492798189612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 126450951569498) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440961) (lf 1130534361105285182) (lf 3440961) (lf 3440961))) (node (node (lf 10846928735012479320070) (lf 1117002666804314136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 927853687049044106) (lf 1117018059967332404) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503584176538449985582) (lf 1103472078054785036) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3342703) (lf 6272613637970259607564) (lf 3342703) (lf 3342703)))) (node (node (node (lf 106507) (lf 94567328858156) (lf 101166881767472) (lf 106507)) (node (lf 864788446912544912) (lf 116561118134336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777875) (lf 126450683035706) (lf 1777875) (lf 1777875)) (node (lf 2105595) (lf 1130496975964553252) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 109959619084299) (lf 1220629) (lf 1220629)) (node (lf 96114251522628260181950494) (lf 94566456131628) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701915) (lf 1026930673317609544) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 138001058758704) (lf 3326235) (lf 3326235))) (node (node (lf 35736342749209) (lf 94565113888792) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412670172896167502018) (lf 1026920777309929524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 65428391780391) (lf 1035953267077333092) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375437) (lf 1103503967784779846) (lf 3375437) (lf 3375437))) (node (node (lf 90068884478223274941366282) (lf 136347495645208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 8486367065097252634678) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 1130514566540247052) (lf 1007699) (lf 1007699)) (node (lf 3375485) (lf 7969903248337021779988) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 9328607256) (lf 765702103586127908) (lf 1335429)) (node (lf 97318390292621) (lf 116559775957036) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843407) (lf 100062672404534) (lf 1843407) (lf 1843407)) (node (lf 1728691) (lf 1130493676758532122) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 125351036878859) (lf 972888582535184458) (lf 647185)) (node (lf 1396180759832092722) (lf 125358016593996) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 53332287234073) (lf 8265042170506912530496) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105537) (lf 1130534359360454692) (lf 2105537) (lf 2105537))) (node (node (lf 50031738740763) (lf 7114276871) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288670369) (lf 8412580083304722071596) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321437) (lf 1008918475173527628) (lf 15101321437) (lf 15101321437)) (node (lf 3457325) (lf 138001461477438) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 100061598367768) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 109957203165236) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755045) (lf 1103473177297993736) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 1130534363252768862) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630618117) (lf 12214951990) (lf 882806693175001126) (lf 4630618117)) (node (lf 7449468971) (lf 15301640244) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1008911876090232890) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086666477748278) (lf 1103472079396962336) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 1187857) (lf 105557411708935) (lf 8781560015069509140550) (lf 1187857)) (node (lf 9076653869361651925158) (lf 16643981402) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52233044189259) (lf 105561572720704) (lf 52233044189259) (lf 52233044189259)) (node (lf 3383707) (lf 1130522264866586662) (lf 3383707) (lf 3383707))) (node (node (lf 12684894349) (lf 136347495776267) (lf 12684894349) (lf 12684894349)) (node (lf 13624729795) (lf 9150503889449974857772) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 9150611997831264501844) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 1103489673596534846) (lf 3359035) (lf 3359035))) (node (node (lf 55528894275589) (lf 954868679756480536) (lf 55528894275589) (lf 55528894275589)) (node (lf 119310502109321) (lf 1026937269984591924) (lf 119310502109321) (lf 119310502109321)) (node (lf 109412288176132714901618730) (lf 1130522262853320712) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342697) (lf 6493920523659648335884) (lf 3342697) (lf 3342697)))) (node (node (node (lf 581639) (lf 16643981323) (lf 972878685991010346) (lf 581639)) (node (lf 35737416622125) (lf 13422362682) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530389) (lf 1026932871938015290) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445854497302812229816) (lf 1103492970118201376) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1450129) (lf 8456192011) (lf 1450129) (lf 1450129)) (node (lf 1581245) (lf 16644030584) (lf 1581245) (lf 1581245)) (node (lf 6241869901) (lf 918844283602698312) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 1130512369530224682) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 15435874328) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 1008900882987483180) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 136347898544218) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 1103500669115629636) (lf 3195205) (lf 3195205))) (node (node (lf 127005875298467) (lf 1026932871938015256) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 136347495776308) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 1103475376589717516) (lf 131407076245678) (lf 131407076245678)) (node (lf 3424627) (lf 765688909446594572) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155211) (lf 94565113888779) (lf 7969903263730184568880) (lf 1155211)) (node (lf 3557187603) (lf 126456722931776) (lf 3557187603) (lf 3557187603)) (node (lf 1777863) (lf 1026943867054456890) (lf 1777863) (lf 1777863)) (node (lf 2105565) (lf 101166076616740) (lf 2105565) (lf 2105565))) (node (node (lf 10182981044251920580612) (lf 1035940073810214988) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105565935550638) (lf 819749697295401004) (lf 105565935550638) (lf 105565935550638)) (node (lf 12913153249393756454942) (lf 109959619362888) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277089) (lf 1103489672657010736) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164884619280) (lf 3892740120) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670172895966150788) (lf 109955995090996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 1117019159479009382) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277139) (lf 1103512763877933126) (lf 3277139) (lf 3277139))) (node (node (lf 95669055742090) (lf 123152416636952) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731143) (lf 8265042165009354391606) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 134699570495500) (lf 679987) (lf 679987)) (node (lf 3473789) (lf 828753601236353050) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p38310 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cca909c19903b14846783920f8af2483a8d8c07f2361483e19a838ea41b00a4101520b82623932904c3fb07fe481e78491271e0d48162d98335099a0f4a901d1271ef1480671991271c6947fe36791fd8fea1c8a8fdc04900d947e604291f7880602f28fac7e30db547ce30a860d23e310142c951ef8d6a1ca28f6c009071147ae03c807b1c4947a612a816f23cf0aec1834af18b9e2bc28f2c063232b029c8ca86c0a3c7095415581e2a3b71f4c37951818cf619dc05580cf23013cf60f88a710b9e29aa180ca29145a173c51341d38cf6074c8ed807f0602468412a8f3d044e069c1014f3da34246cc79e51d587660dea8e1c569071d46ce18a82ab05fd46861808e9f1d92065402e81d3040a19ec8d9809b0142054c8d08e6f23963c6c1138251060e0c0c8ddc295061247828d9c3011d3e3b240ca805d23b601fc8ea81d323763c6c125821f1dde01ec11d91c323660c1c14a81d70e121f8c36d80bd07ea029a8d9c1d323b6087c777823b00f601740b98f9f231e029c36d86ad0e12467414a91b2a387476c8dd8f1b239639bc8ea80c7235637228d9d1b305fd46ee1808e9f1d9206548ed807f03a6081433d825d044e09441018029237a38f403c91bb236a032c73791c31e7946ee12891db00fe47541fa918f017a05cc7cf51b5846a017405391990db60c2435682ff0e120a540eb430182de0c0270bd1bb0e090c061808e171cde46d417f4e179c2e478c6e44e17a3b6074c1108eef04463c6c119830105fe0c2470b51e3a3b601448ea806ca3c3098c89181d6a3bf1fcc38251dda3820caa8edc1d323ae472c33d867923b605ac0a651db83a6475c12591b30605473626691cca3b31fd437751d78cf608ac117808304a247428eac1d30cf602a405580ad060609bc069822b23a708bc8e8c1a10405473e3f98764a39b04943b9c0a70dde1ac63fa86d8801b049437786f30d521ac436c8773014e00341e751cb82ca092c8e4c3190605074e0e98f3ca38f1be40bf51838cf619dc8c151c5815609da8e1c165062e0c0a0e9c1d3238305bc1568306a37b05ac8b841d383a6469477780ad016e08c41258f1b040e082474f8e0300a20ab417f8309062e39bc70b806d1b91385e8de81111c2e46fe074810ea37b032c8d0817d0dfe1ac43938268a3771fcc36046e38fea1b8a8dcc06f236f0ee424651b5862e3cf28d9c3151e79469604191a4a3630fac1ec5115810a44528d7c6b50e1546ae023806ca34f20248cdc7fb0f85074e41c867b0cf219dc0b7919b03a605340a5804f01d2469c8d5832b235b0ab408751ab82de092c06880bd083202628d4c70b014e1ad436f51a786020bfa8d2c25103fd074e8d18f3c8397072c00f81d2a3470ab418b82fea343054c0aa8e3d233f02048cd519d8332075a8cdc0f1025946661319197814e1c848cac7f30dad464e28591918a1a06028c7c3fd07f246367c091271f1d462e05580ad060d46260cf81e2a30f119c0835185833e07928c1c0ad01ae46061958302a2ff4374328517d804245ee01681c8a2f3013487d5177819a01c28bac6390d2245ce40286bf0fef1fdc33a5171810204b286fc63321bd0c061568f3c85ff0c0405b82fea2df09642ef80b906051cf6318836509da11aa35ec6bd0e79453e8a7873ea2db18c4256865e835306a40d586208d77115c3c486550d761fba8b5c6350b4619428b4c63322a5459e26d8516a283450439f51658fce1cb63fd872c8d731fa435c875706194556142802e8a3719d428d91550ff1458e322862d0d360b0432f47a78f4e145a8b0c64b0cb718b434b865aa2bf0694017515d8c761a4a8adc17b061d4566187829f0ea61cde4038736a2af145c3c191558ff61e9a8a9c6670d251cbe397830f0d721d5a8a8c805229f201c395514d89de1a228a5c28f222f19d488b872ea2930e5c1a251478c4a19528a2c69b227d1f7e3ef86008f0b1fac3c246eb8d761baa8a1c7810f23201c3c85141900e1f9289fc62d0cb544f635c873b053d44ee3f5872ea27309d413680bca26f06bc12981fca1df185430390eea26b0b7c3445133849e07f23d4c5170fd21fac3d451318c5e1582897c63b05d60a72896c01d00560de2895c25103f944a606b806c87ab0cfc1ea5127810a102c19f83dc8003001c000823503b2449613291238e0a1fcc39046618c8619823a4c7f30e91448616e8688a23f0354037511d82ce142a88dc0b5005d446633a87b3222f1fac3fe41a5834606943105115881a0f72889c6430cb5444606e910f878201ba886c4150179198e34d8662a21703540365109a20244123cec7f30f39441e31686628a63035c03843d5810a102c1ea452b8a6214ac34445258a4a147c34451059b7613346e150f9810a0ce487c5103880a0ecc19b839aa203059c29390ff880e142a87ec40507720e6a87dc0d9077a01ba87cc3e908060f5287bc675061a1fe43fd8754a1eb18dc2508654a1e713c41708688a1e3185c30490ef85be13c434450ed89a219d43c890eb900e1fda874c25303fd439e31286530aae43963f387b18ff61ec2871c2190cea1c7c3ec87fe89d313a434450e18cd6137c1e484d6a1bf194c34890dd8fca436e4038804a1b3186c30885990b26435e12b81e2a1ab189431b8654a1a710f421f802ea1a3189432a85f30519433e336828105ca0b52328c6250ca1) (ReplayFast.packedGroup 6 0x16b603c840102a616b47a384cd268316cc9a045ad8cca1a341688c7d05ee325c26684cb098216c42d68ebb1b120a6614c829721d54d169a28e54a69316cc63c534782c605bc0b89287016e031c06480c11c3239547338e6f1c9a37543a791b11c924d16730934385a216cc2668c78a35346a40ec534187a60054092533f87f60ffc97e533da246076a99dc5b31dad4ce6121805b01924be299bc235017202dc2ef856903b2448e8918268a66b080c724533382ce05cc72a533187360e7403347dd8ff61f74300532f85d22922996c7e30e12075a610cc2105ca0bac63e4bf397e632fc1778c3ca657016c01b8062a65309c41945327a4be1c92992c20526414a6e05b80b10326066494d532380b601aa990c03301114c7e2b485dea63b3bbc96f8e9ea637177c78d53198112377298bc23d04663bf298ac0b9016e0fdc1fd8f791f3e4c4e2c785dea62316cc7c3530f80b600e41d78064a61b0914777530ba5c219dc2f4858f1dbe3c1c72e8f45047a0324984c30b04d14c1e05b9188a60b0e8c1c453038ad20792980c09704594bfe200918ea3eb47d40ed4c2198420ba45f352fd9cc2449c72e42f58d1a0bd297dc7d30e994be605386d70fe61c8413452f78dbe07d438bc7a30e2d4bd673d8ecf23a3020c8e852f3a5e638f296fc1a125bd4bce1688eeea5e30f7478446f582b601e437a47618fc61d82977c1cb039e4bb60d0822aa5d7091c75152e981d246b23b7c7510edd1d3e03f821f03fd1bd617881230e9e1e8c37a522ba456029a110c05104424b9e0d081c8a5cb1b6405352e39d9e0b4477e52e181064afa96fc083043a080296ed26102f94b6e138822aa3c7067c8f152d980b60304044806525af497c36852d584960c0a969c07b03e94aa631292a8a3e7176c8f952d1a2e203ac0a852cf810219ec33c801d00aa0144096816102a147c62ed91f0a59b0ba418652cb8cf608bc11692c9848e080a963c6150c0a158a3a0c7fb0e811c563e987148dab1c5c3d186d4a58b03441118276a587472c71552c18fd21d5a95fc1a7049e080a95ec051029d4aee1d18e30a5731e8c35952b78492078a95ac653256719d43f387fb0ff14ac63e986dc8d77189421b849b09ba1aea957c24923114ab62ca8c8ea5570c5417f52a98c66194a3c9c7fb0f254a9e12e92a38b9a17a23f4c7eb0fd1468e36f80a68cab290c9518a6d157a2b7433c86050c2e18ac13d865525420a3c07b92872346258471780fb05d22ac4540846d031e2b1c27b847b1c711cfe8e591d68cab4a8456e8a6d04f6199439588070e7e0b5c1748a812506296439a875b0fe218ac95182c115b6258431986550942063c56352a394da2b7433d867725460b8c17482ef1502296419382c115b6290c4b086250c6609ec953828f0e6a1d6c3f886550942128c563842b15254a9e33d867901ee4a96943814aa5474a7495082ad14da2b743328a59050218ec14f87390ff61d0416b52a1a50e38b23c1c7fb0f054a7e315827b051d4a769438e2ea537080c76b5299862a38b294bc1fb0e261c443f187f50e121c8c94ad19d05d609a2949c27b05194a467a383fb1ead4a36040928ca51f05ac183528d840207fc01480b722e14a2e1d7803900cd4a262cf90e6a50f05a48cf528385020bbc16b4805900e20148b443018c2a183494181d323d20c02942ce250b6638d28c1c0ab01aa460a882d1051b294a0e0b7825924b619dc33d825d06060cac41c84092503062c05e44fd823e13f471c527f881202f293ec233046a3a8a92ac3fd07f2495293dc0eb237949e60cf81c8a4a718ac92951ad82de46b2929c27b24a548c62ce912724611ac60fb80a70d621c4293bc7f30e1d490612e92429cef39dc9208de0a4eb0334036527387fe0fec1fa924723da37dc1dc9177808e45da356cee1224e3b7a352c05d0472029c36d86ad0e121b5c352872124e546d6041825103fe080c1028193236949ce8ce829505fe0c2413452718b662af2937d1011f0d49b61ec924707be00cc045526b833215e40ee526980ba46740ed85791dbd499e3f18708a4cb03240628d8e860316541804e778422082473b526381b201b2930c6fd24bf1f8c362525d9b76449c6dc525b82de0ab48d1810f233e19ec33c80e9029549662d98ebaa4af0fec1ff92559d76449c75b5253851a453c16b5251900e1cfa927c0dd249b14bc0c8524b819203148d88d8ea49302e41835247810a449c1ec83eb1be5491606580c91b3147f638891fd04c9490e33b85e8a483081c6ec511f8092447a91fcebb0af23dc291ec7f50d9d465e8cb8264a47746c46ee5239852a46728b9ce211c6a15e48938e32a1d7180433a90eb0fb51a4e8b986928d7f1afc40291528d5305bc2438ee7099a057403e805d233e1aa405380bf01923694913c3b9244d1aa603e805d0db21b6c35486ad0dde1c240ec8013024948de3fa8710a3eb47d43845235831e0caa919c05d242548c675d8dbb24260324892522f82aa48b6053808b24571b5c3f986cca45303141088264a44f01bc912c67b0cf2011c024814ea363100c8d851ed87f60ffc7b846b78ede029c35b86e08d6b1c1438586a50d6a1b043b691eca4471ab4910c6db014d487e05386d70db61a9435686c10ed247b68f68066a43b1f8c3b4521b8e161e8c3b6521980ba017c75b52178326080a90ace672346)) (q (ReplayFast.packedGroup 6 0x487e02d921e8d6f39040e080b9016e177c2c785690d8a4a1c97091eb02a6016c99993051c9239ac72e8e6704661ada982c6c5266639040e080b9016e177c2c78569250e4b848f5815300b605948e68f531e8a3d3c35bc3a907fa1adc1c64e418d8a39040b18e6ea3db0e1c1d18f6c9c83016c94381c10d8a47a497091cd23da47ac0a980b901624d949b385b3260e029c36d87e30ed24c147208e35224e0f7471992bb865a0ce495d8386a60b4c1c05c80b100b61a342e7930502ce398489383dd1cba0cb419c838907463962982c0b90162016c7c3912707ba3de4196833926094c1e99f840126c5390616886c5250e070497091eb02a6016c05386dd0fa61d3417b829502c64b8433d93071c82089c9b4c20716294d9632a936526cf058c724536585a229b29b1c3ff02ce480a9aed1271f0d4a6e0fd8013024547b60b18e548417082c87546c58cee1b142f4518fa3da3e041fb8f8e8d8b463c362935d040e4a6a9b0c6d7014d4a6e0e081711d2e4a6c799535fa3623d1a9aec1c1231e4b840b88ee68d8b070405c80b70bbe163c8c7928725c247ac0a9805b0cf64d7411591b10d8a3b9c76f8ee102e60fdc8e691968d8b070433d92e126ba08ac8d880b9016e177c2c7918f250e47ac0a9805b04664d7c0b993590d8a0c2c7198e3507ee46629afc1c1017202dc2ef858f250e4b848f5815300b63de47c383f7232d1b161198677038219ec970935d045646c405c80b70bbe163c8c78175250e47ac0a9805b06524d6418582d12332099c61e8c450e4a1c8c1e587e30fea3e2c7b886c50e220ea40fa800700cd4d768c781750cf619dc180832926b20c2c50c535982e23d3a99ac30b05a22c028c7c17503824a1c05c80b70cf619e499a840107f20ff48c785df0b1e3dc49abd1b102994cd694381c125c247ac0a9805b02de473405387010dae1fcc39093091e3e4a6e1589306a39b4c5c11b8ed68e03029c8cb86d70fe61c849848ed7040e3a1a0e0d28702a6016c0b8816f02c61c048e68e211c8a3abc760925500f2031c05386d70fe61c840e093091d5107062f281c0a39b02dc0e0816302e202c402d929b239a399c06385e51e260c2c99b81930332080c77351cd8e0202e405b81c10bbe15a40b1928702a602c402d91cd1c32031c90092fd040600b40c983dd235201f471a52fda3d638940cc91a8a4030fe41fe9200a39b1c0405c80b70382177c2b4816302a6016c03c91cd266a4d548d483f907fa4bf29aac0c90bca393299ac0b70162064c0cc9334a39b01e494d8701017202dc0e085df0ad2054c058805b0c2a183406385990706449c9aa81930026066410186ad07f247329aad1a903b20fe438287f30bca1c849848f08a5371c0405c80b70382177c2b4816302de05c40a9805b253a395494d8f4f00f2031c8d4934f87f20ff47a39347a24e3d12380c0b702c605bc943867b0cf24d1c120823504763b5c3808efca68f02dc0b1816f250e19ec33c8eaf047a08dc7518ea90e031d3c0a641c182de07042d6c5ad0486091475745ad9d9209047ab41c1a68e058c0b78171250e054c05b80b100b616b47648e3d1cde3d5c7cf918f00f2029c36b87f30d821c049a78eef040607fc0c981a1040a3a7c01b91a900ce07042d08fa2a69f4a1c71e807902a6016c8c780a70db21fd437780b901620b440918127000a13347c783d907be48bc97ad1b11c0516b69a3816f02e24a1c2d68ec11e9e38e497a8ee705a24d3c1fd83ff2407480c7c3534fa5ea3b9c0cc92871c7201e40a980b90162016c05386d90db61fd43f187110ed207ec2d98f87224e0f747bc832d067215e4982d3051ec94bd69438e3900f2054c05c80b70162016c101802d032606841ee8e971f0e00dc1fd91a9014e15a42bc86d71ef21fcc99845ada68e058c0b7815300b619ec33b840126aa0ca42d6935700f2029c36d87e30ed24d3c97a8e451d5e3aec754868d26b14ce61858cbea5eb4ce433b867b02de058c19480b70162064c0ca929b04064bd43468e491dc24d6618584cd197d4ce6200815300b601e405386db0fc61c2436b87f30e4219dc33d816f02c60ca40eb829526ba1a349ac93391cc21334610535d816e02c476b8efd03fe4d6e1028264a6b31a3499c830b26b2308299cc079080232fc99c9359899a3c229abc6770cf605bc0b1832908024a1c0a98e211c5e3864715868d061623ac99c45ad82de058c9aa8401250e054c03d85ad1c4238bc70c8e2b06164ce29aac401268e4a1c0a980b90162016c9aa86551c424d5c8f58e25250a029c2d9912707ba1b6c8b98e33065a0ce43f18e310ed24c129abd28702a602e405b80b100b6080c3a7802d0326374403b8033014e46a436b85690af21fcc71993318d824cc29aac401268e054c02d8079014e1b6c3f187690b5a4d3c36e87d30f3e1b5c3f986cd02de02dc05893570d1a4d542668ee103fe1d3c10293211bed4d5e03c80b701623b5c0ff874f040a4c846f5535582a614129a9c68d099a14129a8ced71dc21a342668d58a69f02e405b80b100b60f141ee802d065a0ce41018edb1d464d2c35645ad88024d1c0a9805b00f2029c36e87d30e9a1b6c3f187090db21fd43b886ef0dae1fcc366816f017202c42d683d907ba0f7c19c91b126a24d3c936535180f23acc6ee803901154d3e02d934d8af2484a9a5c5792609) (q (ReplayFast.packedGroup 6 0x48403c820b224e0f641f4842708464d8c7b48f5b075e3df27b4c3a907463da22b8c05b07fa488c2b8470f819203046f2457180b61da438483890746484c759456b899a057403c805b23661ab476d80c100660ff49b3420b84a6095c126823100b619946c48ee11e123aec06481990bba3e2c9b58f7122063d7401c83af00ce1b043f987050e1e484c0eb81f50ae215ac14b820aa6d703241fe85730d894d9e1d181c18382029a394c3a3243d0bc6266815d00f2066c02d82f10812177c2f285690d9e48bc7a38ee11e120c0c0648233061209a439287290fc61e8c38486df2426029c75d83fd26263dc29b1cc5709ee313a9afd1cb1e110bc62668121033610242ef85e50ad21b3c178922f10df066c20485e50d9e4d5c05e8f090cf621ba178c4cd02ba01e435691b305e23bac1fe80c1046e1b12437c07f1bee08ac104886ea6af3c2477082e30cf619dc06e80d31cc20ca499ecdf704564cd61049334a45f02149af83d88d9f19ec04181ff040602f40d093548d5700541c341f3840e0c02090c12103e63d3c12c91c11e6507ce0cd867b05a23b9c041825303fe080c0d0840926ad04860cd805b099a48bc0908e5904b20c1c181829505760c2420493650bbe449c2f285691d763c2406482352679048691784cd0242047c03c819b00b60e0c1fe936308124d949838f47018200cc04283d907ba0f7c196808b0da21b3c3f187f50d561b6400c81f3014d4d9620486150c1a096418385df057616629b1c19b08124ccc7708ed7010a0f6412c935f885202f2917c4cd033619ec168922f0d16020c12981ff040606849a28f71080a4d5e05e85e526ab034c11753458106094c101802d081e0f72917c2d1099a047c03c819b00b60e0c1fe922f01ba10249998ee1236602141ec80c1006602f41ef808b046248aa917c3fd0706133403c805b08124ccc7708e49236602141ec80c700660f7c917933f846e0bc2999c4090c2a183404192bf04a64bc62cc85de83831b6c92f806683374a1c0cd80c9018207047158dd123621794978531ba626179478341c182c60702986d1b11bf94c1e7a78deb099a4d7a8d9cee71bc213348c6d1b11dc10bc62f28ece8383066c06480c70382393417891b31ca10bc60cd80c7018237548d881c125c239241788e6f268a05c473342f18336031c9aa419b83824a1c05c80b705e2066c719912726264bc20cdc163033506761688128833705c40e092e1231a067405b80b905e24c340e9823f033646cc769518d833a07040cd82f1260e463494392e123d6054c02d80a702de1b643fa87710dde47ac0a980b90156049c092801526360b447a28f57224e0f4c7a3531b8dba1f4c3cf86d90fea1dc476b8edf0d5a39247738eef079e1a341ef85010a1a144c77283b708654c4634693108dc31b84053518d82e2463298ad2e11dbe4c4c981530da61a08f411f8f4526263d5a986d2e11dae3b7c9898e40a6071ab41fd8eeea40b3904902518d8382066c178930725c21a2c94391eb02a6016c0b78e5905a208f405386d90fea1bbc388819d0246004c0fa81fb040a46347bc8f9f224e4c428c6d28703824b848f5815300b6029c36e87d30e9a0bc40cd80ab016e13348c6868d26060bca983c5e525fe3de498a935c9cb33d147a79127099a3d1a345c6ad099a3b9a178d28703824b848f5815300b6067434582f11c7a389472c823f014d481676b823f1ead0bc6178868b033a4a1c0e092e123d6054c02d816f26b23b5c7ab823f014e1b643fa8771260e48147a35307a50e070497091eb0d16054c02d82f1033a3d5c76b823f014e02e405b80b107ba361c19c8f40a60b1a342824e598d1606740e09287017202dc05892f107ba361c19c8e309bdf0f7c1ec42f1a50e070497091eb0d16054c02d819d1c82029c36e87d30f3e37bc97882f11dde3b840b88e5885e306746f792f1250e070497091eb0d16054c02d8e41014e1b643fa871105a24c140fa820505e14c160ce81c1070602dc0c986150c1a164c0f242f1833a37bc97882d1250e070497091eb0d16054c02d8e41014e1b743e9874d0706066c05580b70c2a18342c981e904ee0a5418482f0a6070c2413b52f183824b849438e6b8caa4a1471e43d38b660f4a72cd3531dcd390611e930c9bdf1a2c0ce928703824b848f58153017202dc058805b07b20f741f491b107be37bc7778edb048a361c0534def8d164a1c0e092e123d6054c05b805b047a029c6c38e311bde00cc91781631cb1361e36d87e30ed20cb4016805b07464c0c1c446b78cf619e40a6468b833a0ffc1fe81711f3d06762f2819b8d6e066c0b78efc8337070435b9287017202dc33d86790336482478d93131e0e0ff41fb8f131e12059c9ab419b83824b8435b8ecf047a4a1c71582d11b0e47ac0a980b9016e016c33280a70db21fd437787110ee2390478391271e120f349898f1b0b66325c63c81fb03f20f4434584c7099e06740cd85cb21d50f3611e82d1002a005c09483cd03f5390694381c125c247ac35b8ecf047a054c02d80a70db61f8c3b480b901623c5c1d48e4107120cb419a92f09c8302e405b85690ada4c6a35bc1630d6d1b161d4921e8d6f1adc11b80b9016e39040e085df0b1e15a4362928725c247ac0a980b10cf638647248e6b1cba0b441d4921f07ee39841ec91b1084608ac6ea82091605) (ReplayFast.packedGroup 6 0x23c7cf8f8707f60a647a784cb1dce16cc17884cfa3d23b02178c121011e3e7c2658ee700f204741788f1315ba1a9427e8a6c85e3066c12582f10605132e03c819b00b6020c95f8251234a3b041018307060608141218193052a0c240eb870b0e0a1e8c3f986df0e42029c13181551e26472c73342998242023c7cf83fb00f2016c0ad8245014e1b643fa86ef0e220a649708ee70b660b4494d42998242023c7cf83fb00f2056c02d8245014e1b643fa87111d820a6477385b305a206640fd4299811e3b040908f9f07f601e40ad805b048a029c26384cf0532132c78945718af20e3a265c083048a029c36d87e30e12362c3329197040a08040c981a12352075c74b85770aea0a5c10990ea8533020c36b87f30d9a023c03c82470e9e07fc9928dfc811f048414c808f0ae2132c72c80c123d24c1a72cc08f02420a642b884cb0d1608fc04292ff02ba01e402d80a70dae1fcc3668edb23d23bf472c93069bdf08246f74edb853215c4720c19b0e9b09246c344cb82ba01e41688e410492132c0428e4101760f740168249047a4bfc02d80a71db61b7436f868d0fa61e8c3a687d505ee176414a856903cd3b6e97f823d00b6029c36b87f30d9a3c6c04292f51cb308242018def9bde23822b8c08f0532048476d91ed0ae20304983824b099515c60908299011e3b6c8f6868b010a02ec1ee8339065a08c489392ff02ba01e402d80a70db61f8c3b48e590496448c2b8857923653966090868b00b63964757934b1e8147b604280bb07ba0ce419682310c1a449c30a859d25fe057403c805b05a247b405380c1248e4bd43468c930af248ea8f6d1ed0d1a29c28f6c6db0fc61da497f805b23da3e028d9d25b1d59448e3458f451d6e1a947834f57852a0c1a6c3c0851b0d3b6e14c8e418336383e201922e9b0f100c2b5c0df0179023e0cd808f0ad64b8476b872984aa479a2b5c121011e1a2c14c808525fe057403c856b1b0e02ec1188251048e0f7472c8eaf1dfa0ce42bc80c90e523d026c3c56b05320214707468b83a63d5a2b5c08f1dae0bcc0908eef1d46090c14c808501760f7419c856a85e74704769408f8532021409092ff02ba01e402d867b1b0e02ec11883d907ba0f7c0168021065a0ce404792e104921a2c76d8ecf00720e8c06491b3014e021c36b822b0fe61b343ae808d06ae39dc2a581cc811f0a640428d8701760f74016823105e6091c100808f099746c4387408f840a048414c9127010a0f7419c92ff02ba01e402d80a70dae1fcc3608e410d1a46c403c805b014e1b5c3f986cd010a0f641ef808f24da37742bc84ca9c83016c7c08f6d00720e8c03342f385e603048d94d878532021409092ff02ba01e402d91f722464b843458e41014e43e42018edb1b0e0f728fbc085033602fc8fb5123853202141798e0f840600b46c4c40307b92386019808c85e7048497f807902ba0b8c2d6805b014e1b5c3f986cd053202148d98403006637bc0454299899a048497f815d00f23e3c14c88e11dc20bcc7a3825504964a5c6c442f3899a23847708299046202b40908f8f25fe057403c819b00b60b443468e0f04923c2406480a70dba1f4c3a6879f05e60c241858e61032214342814e0f824213347c7868d11c23b841688299046205740cd8ebb0b62066489182951372043c23f80e91f0a0454707512380b60bdc996874a91c3048497f807902ba0a64118805b099a091c78480c901664afc75d8f8f04a23d1c34684cb0ade3e2a265c0a70dbe1e8c3ea85d8853304842668f8f0982132c97f815d00f2066c02d91231dc208fc91188e11e8e4a5c05386d90db61b743fa87e30fa61c44384874d23d20a6294bc0c701924d7c73048e19dc20b4434688e1017a037c9ab5223824213347c791231dc208fc97f815d00f2016c91180a7018e03247308f0923963d1c168868d080a3dc48f98f8b0ada324a911c121099a3e3c8918ee1047e066c36d87e30e124a5c7a38307052a488c8f48ebaa52f1b7c3d187d51f1e08fc97f868d080a3dc47c785d90ada3e2a2d8cf8f0c2a18342d85123824213347c792ff02ba01e49989123252d4cc606480c11e121d3c6fb4d899d761a9478445b18b3a48fc6494299847e066c75d82991e8e0c1c14a922285333aec0cc823f1b12057403c866505a21a340fa81fb05ee17142d88298a52f016c04192bf04063aec01681930342090c74880a7006e1b5c8d487f30ad24cc491f522380b64672891c0b5024213347c792ff02ba01e40cd805b257e080c75d80290326090c05386db0fc61c247b4c1d704170a54087412180f2066c02d812104163da40429127081e4d141ee8f791dce0ce47b28039074646c46fe80c11efa08c412682571e263b04104819903ea019c92f87129efb103c9174f698416048403c805b1f0e3da4118824d04ae09641298f131d823d3c77380c90332056c7be8f7922460f2c94b8c96a247016c05391a90dae15a43f991030d823d949458f9c9efb0fdc8d485731f393da6204820b1f0e048403c819b0bca3c4c3678f9d1dce3da40aa8e6701ba210c05e4f69846603242ef856900b63d6c7bc93131d82066490991a90e120f2c3f1871303f53d6e06483f70d893cce891919c85e30c54799420b80f205741788231049a095c12c820b1cb23bf4757936b1ea5082e17880bb0166130426584cd02ba)))) (q (q (ReplayFast.packedGroup 6 0x3b5a1e6c38323da0f1c04780790336016c720868b07fe4bd470387690fc61b6c0538155079a44047308e5524db092c6c343cd878e0e0c8f68e410d160ffc03c819b25ea016c0478e070ed21f8c36d80a7023e055408e867b0cf20f1493683cd245d381e1ff83830336142c02d8e07065a0cd4983923f241e0e32983c08507b94bd6118823f04863a8c95fc0830ad5381e1ff819b0a16016c1c3838f074e15e470352ad8472090c7544c618b9e31821e3c08f078e031c9569101090e3972956c08f078e031c0608dd500fe032491d922f05a202fc0cd91ed253646c4936529b849202f26ead1011ba949b61c186150c1a39042ce91011cc239bc72285b309f948ee8808e4ca45f440472482f11ba947de77782f11c05390630a860d23ed1f0e37787110f850f360438e40878f0f341e3522384ae3df27b0c085081a066c285842707b137661d383a31ec10f36042808f081a0f6408e867b0cf20fac72043c79bb2023c1e68411078e48ba437c25726250f1e0478dd9079a066c1fa850b05a20f1c1e5842718c515ee1858c448823066c1fa850b0a1a0b440ad805b07060fdc8c7920f220214844378e611f0a093408b8f09061601ac9308182879b376411e815b011e01e402d80a70db21fd43778711079a10443e1922e88230f346ec823d00f2056c02d80a70dae1fcc39082e3011e104476d92230af648be2438f70a447095c2ef922322024c2a911c24904ba4c6a2bdc08f033610442858dd9047a01e40ad805b014e1b6c3f187090db21fd438882d105c619ec33b8f69033207ec1e4857b2202109c1948c6718720bac8ce521580b615a48d4457b8bca3b6a208c411082a3e021e6cdd9047a01e40ad805b014e1b6c3f187690db21fd438886ef05a2023c0cd83cd0f8647b4285920f0af60e1a907c3a70a423e122bdc6ef0af547b6203808e8af701e42bd47c385a208f40ad80790b664a6a2bdc01502450f366ec82d10af60f347c7825710dd0f366ec823d00f2056c02d80a70db61f8c3b486d90fea1c44377808f03360f3490780bb04ae47b4285457b9bb208f403c815b00b6029c36d87e30e121b643fa871105a2023c2798665242a3aec0cc81fb03ea484c2e2853b0b6e15ec3e187fb10121a3c53852159bb208f403c815b00b6029c36d87e30ed21b643fa87110dde023c0cd83cd080e142c1c383a9074e14847ca520f9bb208f403c815b00b6029c36d87e30ed21b643fa87110dde023c1e68f64a3ef093497851ed870e14848c3c3a71f313d960cd805b080e142c1c3838f074e15a42ef85211f3137660478dd91d67047433d86791ce746c4720d1010299376604782991eca3904122815b011e01e402d80a70db61f8c3b48dd925c23b848d984cfa5c20cd4203819b00b6142c1c383a7099d3766720824502b6023c8918dd91ce6023c0ad80791d663da62438eb69d67091402d80a7090e3aca75fd35b04013ace04186db0fc61c2436b87f30e4209140cd805b1e0e3acc10282010052064c7b44eb3848a0992739c24500f2056c02d80a70db61f8c3848769070639cc75d923f03b2005c1c74e7380f2016c05386db0fc61da40cd83350ae237cc05d850b070e0e9c703c5211d7d37ce04186d90fea1a9c36b87f30d8201e402d8203003e00a40c981a11ce600dc00c806701c60e9c1d18e071d7e461c7594571866a016c05386db0fc61da42b84dd9810601e402d80a7011e066c12392df05e207fc1018205032637646f98e8d882215aa6f9c6d70fe61b3403c8e8d1be600dc0444dd980f2016c05386d70fe61b346ec803726321d3e02d874e9bb31b5c3f986cd00f24c846ec5123848a01e40ad805b014e1b6c3f187691dc23a8c89191b3890e3b7a891c05b241d390604782991f1e39047b2c487231d39067778083257e0b8c2d6815b00f2016c05386db0fc61da47208edb890e3e02720c19b066a39041d38f991d2f101c290850a9c83016c1c346a58db61f8c3848eef01064afc76482e30b5a066c02d931d048e065410181d70052082a14cc15b00f2016c20a86a525c2095c9898edf1c820a643b487e30db64cfc05346a58bca362c3528e59890e390609093331dbd04861c183f70241362e11b82411d511a9620a815b00f2016c05386db0fc61da43848299090e3b7c3528c8f84a64c7a36fc2530d9d1a9602d8eb71dbe020c12982030326076214cc19b082a142c02d8299066a0e3c1c38569074e177c12984cf8a423b9214cc38302434ccc770408f8242023c14c91271ef21a9436f85771e9e133c0aa9214899f3e7c267823f07fe01e402d81990e9f15e48d445778dbe01e40ad85768dbf030498645779f3e08fc8938f7907fe021402d80a70dae1fcc36685771e2646c42018def1bf915de89385771f3e3de41ff823f00b6029c36d87e30ed239047cf8f7907fe016c760857907191a96090808f1f3e0a648938f7907fe021403c8ee7257e3b0412185790dbe132c7a7815b0d491b7e0478ee7053203248fb82471e251a962bb9127243e3de22bbd1271ef20e8c87c8f64853304840478f9f033618543068f87053202fc06380c90182399c7898dfd239601fc7a782f11dce16cc1688577049202f42028f790b263e742b68c8e8aef3e7c76085770ade3e722bbc6150c1a4ab22bacec11f3e18543068f790b3a13f62bc8c8e85e3091c3a742998242) (ReplayFast.packedGroup 6 0x47861c1860d0c2a167477e8ea91e363c4c8d0c68d0af23562355c07900b6067498b80a70db61f8c3b486d90fea1bbc0f6808f25c61aaa739c07900b6029c36d87e30e121b643fa86ef0dae1fcc39086c1011e3a8c76b8067000a001c09481d705ca09a2491cefd0e9a3c6a2e8c5ad255a46822b5c0bb016a080c0ff8193040a47821e3c0670d821fcc3b28386833b023c0cd825d078e4b84124819d07ea15ac98a931b1ce61a2c06f80bd125a17444914e73a5fe023c0cd8f7905a239cc4668e8c8ad709241c18d870bca463a0cec3c70492066c0ce815b2626472c8808e66833b0f1c124819b23ce06741e3824925c20974047819b1eca4c6c94892170ad6483a948c68b01be361c94880bca41f3bbc76b868d01be24b405e4f65880e102426786a51e4e1d347bc4f27880a3d123a6c2d10d1a31f2352c409080a3e02267c4051dbd06761e382490336479c1e3824925c2023c03c819b00b63c9c2f29205014e1b6436d87f50fc61dc43b492eb0d4a06742bb850b0e9a133c90783351e563d92352c07900b60f1c97082491e4e179490280a7011e066c352856b85a223342b54f27878e4b8403c805b1e4e102490280a725ea101c7a752f58db21fd43b88409078e4b8420385769e4f0f1c12492e1011e01e40cd805b0812481405386d90fea1dc479392eb9dae1a2c6c38f2b1e8d4a469758f46a42f0924970808f03363de476d874d23660b4463c88cd0b663a347b84f799ef23b9c7cf912705a24d247c3419d8db61f8c3b486d90fea1dc437783c725c2023c03c819b00b615dc3a68387099e00540ce4577811e01e47cf8ee70aee3e1c795c33507a5133e36d87e30ed24b842678ee09e4f01e402d80a70db21fd4377808f24b61a9636e87d30f3e023c98286a49ccf056c0ae8f4e878f066c1e38e670bca092c0e992ff07f6361c8c784871f0d399e1e3824b0336023c7338f2701be361c2f280bd1d76074c04189230b663a8a793c3c7011e399c2f281d30496066c1818315242e3c9c89380df1e5602f404189230b663b4a90bce67078e092c0cd808f0c2a18341c18e4103a616742bc891d0ad5399e1e391cb242e101c7335217878e092c0cd8303062a485c2028f268997132c7734e518336092c18183152396394290bc409078e074c125819b06060c54756819b078e092c183829500f2016c121857923eb47d40534e6782ba05547334e5d847646721e3c08f03360f1c06f8e5d07ea17949489217268d39761e380df011e066c72e8f4f080e179490b83cc9cbb0f1c06f808f00f2066c02d815d1cba17942d6868b014e1b643fa86ef0ee2485c7a291271e8e4bac05e824726823b5a975c0832676248a90bc68b1d5e185430683830af2167448e8d5718ee02f41238ed704d607c45a74e5d878e3abc03c805b080610142048f471e8a16b434583350af2029c36d87e30ed20e241d48f52878f023c0cd83c71cba17947bac4871ce7047433d86791ce6463a72ec3f50bca4bfc7cf83ff07f64d7499843c7a42e101c0ad807900b6066c2f285ad014e1b6c3f18769078e381c36b87f30df2142c28691010a42121c72e8f75230f045c0bf43c78336142c02d8edb0a42461c1e35217811e066c90b85e525ea3b04764868d01be31f449680bd05a24baa97ac15b00f2016c90b85e50b5a029c36e87d30f3e023c986912725ea4d2c1688c79262231f29a5c19b263a056c0479304a61b023c0cd86150c1a1674998930d0af231dc6ac82d10d1a4c7695f8ee6a42f10242d69217080a48fa90bc15b00f2016c05386dd0fa61e7c04786150c1a0e0c2ce931d02b601e402d80a70db61f8c38480bb016a023c97a857918ee356416882ef0d1a3b9c90b81dca5eb056c03c805b014e1b643fa86ef011e4bd299fc083048e02f21ecc08507b11aae3558128a6633de47c0868d18fa0b4476f92bf848e4afa996c05b014e1b5c3f986c100ce001c8d4532184e602f298ecec1260a3b22986c6d90fea1bbc0ad808f00f24bd6352925b85a2049a91fc08f1ef23e046eec68d1581375675182f11bb90f1e1c18387071a0cb419a9307247e3e3a08fcdeb05e23b5a047c19b011e0f1c08f80bf018e0324060931924763754125807f23db101c05e411f823e023c8f6848724b63c9a8eec68b04b2066c181867b0cee44048ee51ed823e023c1e383cd890e3d1208fc08f033647b428583c700f2016c1e6811f25ea1a2c8f483ff1dfa4c8498c8239074e055408b80a70dae1b6c3f987e30d821da40328009070d4bd61c1808f03360f1c03c82570bbe4bd42b491011efa4c4c9b28efd262e3d4c7ad8f46823f0f341c191ed078e023c03c805b0c2a1834986868b0b3a0ffc70392ad0ed21f8c36d80a702aa047c8808e450af229aa986d1ed07064bc498e83f7011e0f1c08e867b0cf24c3412c93259ce63d1a986c38326194bc630a860d04624bc298ec383011e066c8f6850b078e1854306931d074e4c8412c92f0a64314847a5531d870647b403c805b263a4c7e05386d70db61fcc3f186c10ed20e1c0048066a63b0f1c0478155261a096498cd1011ca94c3630a860d25e10f361c1808f033647b41e3807900b60f343a6824922021794345918f25ea08fc98980a7261a479c7a3531382aa479c72a530d866a09240cd805b0db61f8c3b4838f0ad20794012930b81be4a6a97ad2e123ce)) (q (ReplayFast.packedGroup 6 0xb8c0cd82f31efa3b841fc91dd1dcd10461858c3c824300142088121269e0f347a745d185a22992090c12105a2023c53244118ba20484002811d0cf619e41fb83fd08224c947a74411800a0ff41fb819d011e0b443568f6108211ab60f6867b1f0e46c41158dfd0d57082458445d1833a00142e88f07240e0fe42438f128d5330845f945d1800a06741fb83fd1e123d847894121800a0674047812125fe0a642e883ff07f63dd490145d18cf619dc3458f9f22020ca4737830b14f10a669048f1a824300140ce819b05e63b5c09086ad078a0fe414c8ee682430ff40908eb31dcd0bce1fa86de824f1b7c7674005833a023c3558005024e074c8f485d105e6132e02d80610c2a18345328ac1157a173c0f885b324622aea179c19d000a049c8f485d103a61aac047819b0c2a18341798ef71d462b0455e85cf157616741c186a90d590bce002819d024e47a42e881d300f2016c20382f3014e057426542f38336001405d8307052a0c0c18486ab080a067409391e90ba20bcc2b58df31d6d15ae02d856a824f00140ce808f033619ec33b825906060c1c20481270aef0aac195885101ba02f2093c00504b206740cd86ab024e08cc2bb830306121734171807900b64774760815d25f115de35581270466066c00283d384b20c1c14a830306120f3e02d8f32824f066c0028259060e0aec355819b033a001412c84091dee177c2b48f7d1dc218543068ea30b3249f435440058d560674047807900b6478400292e1239a029c36c87f50dde1dc409383d30aee0f3c3458f45224e4d047a343cfa3c20f3a2bbc3d3024e478403c805b0d56067400292e1239a029c36c87f50ee21b5c3f986cd011e15dc3458f2b1e8e02148d884031bde37aa2bbc3d323c201e402d86ab033a001497091cd23cd0f4e09391e100f2016c355819d000a4b848e680a70dba1f4c3cf8ed71da60f4c777808f23664c147bc43d3800a4b8476b81271dde478403c805b0d5606748e680a70dba1f4c3cf86d90fea1dc4047867b0cee0ac46108bf3065244049828576824f478403c805b0d56067400292e1239a029c36c87f50dde095c09383d30812177c43785691e8a1b147a943d3811e0f3e03c925a824f095c97084090bbe21bc2b48edf0d8a3baa002d1e10d56023c03c805b124616b405386d90db61fd43f186ef0e221dc43848127000a0f3c7a28eaf0d16449c7a3921307a615a419891031e810f3e04781ed1eca16b48f0807905a231e4094801303ea082492383cf24b23b221e7d1e100f2023c168812901c2066c02d820b2339001609391e100f2016c49185ad014e1b743e9879f0db21fd43b886d70fe61b04355819d011e066c0028f451e4e3abc76b91270d9e3d1c056892d22063d0401c833100ce0f3c1ce83ad07be3d2c21984790a1a13fc7a7492d810615a47394005824e478403c805b124616b405386dd0fa61e7c04780051d923da49074005824e478403c805b124616b405386d70fe61c84355808f125a381c2b480051582173c63c82e904d1001603c805b014e1b5c3f986c11f02001488180671eda0eb47cc492d824e248c355819d011e066c33d867704b63bbc3568f65078a448c7bc868d125a02f406e832926723922703c083014e1b5c3f9872123ea46a414a8193184208041028262824f478403c805b124616b405386db0fc61c2436c87f50dde381c09382d11d5e4d343454127811e01e40934e07924616b48f086ab00f2016c7038eaf1dae1a2c04185791ce746a40c98201040a465a703c08f1246478403c805b0b5a029c36e87d30f3e1b6c3f187691ce63b247518df31c0e483e9828ec09be702ec2018df3066a3aea739c08f1246183430a83830b3a478403c805b0b5a029c36d87e30e121b5c3f987210d5639cc041919704d208146108201052a064c0eb4e7387063bbc934857918ee0bbc6ac4923a3c2067403c805b124639cc98b80a70dae1fcc360920f1e8a3abc0cc921522063d049458f52a41f01e402d91e7814e1b643fa86ef011e496a772c05b014e1b6c3f187090dae1fcc39092949ce710240ce819b1ce61b7c76b4e73a3c21024355819d00f2066c02d8237014e1b5c3f9872123ce39cc13493091dd60c2472483b101ba493477251e182b6055498c8e669247248c0ce93170d56023c03c805b014e1b643fa86ef23c2496c75751e18db61f8c38486d70fe61c8402d919d24260a542b9826918423d4a491c3830d56102499992f11dae056c73983a91dd51aae0ce808f03361aac4918f1b1d2e3c1c9038f17880a3bdc9388ece9def09443674e97a3d23aa478d86150c1a0e0c2bc859d1575248e35582e3033a01e40cd805b0b9a102412c86cf060e177c76782950ad2248c98d8ea923ba08ec789815d23e9248e0cd82590812177c18386150c1a0e0c2cc82ab1ded1aae0ce807900b63bf40ad8f171e36091405386dd0fa61e7c3558f071dfa3c6c0ad808f090e4c1478946ab833a3bf40ad807900b63c5c78d8245014e1b6c3f187690db21fd43b8808f033647849708ecf0d56248c1d385771d2e3c3a8f0cf1b23c2101c7034f17833a3bf40ad8409241e4b8412b931b1d9e1aac1d48f16a41f06742048efd02b6023c03c819b00b6362c05386d90fea1bbc36f92e3024d3e6623f8f98800b01e402d80a70db21fd4377808f000a04928f3c19b0dbd) (q (ReplayFast.packedGroup 6 0x48ac04644cf800a489c6d843dd83a61794735829707a7035c912806c878f0b441e385b3192e1a342ba43c78c1a18542ce8f811f3e1334168874d18ee3b242b98fa2852f001430a860d1b4236c46dd8dc905a216cc63c9105090e167427e8db883a700146d2811fa44a498a050cee11dde0fec751805d0db61b743f187d30ed21e7c050811f1dcd02867708eef07f60284712419b9dde18543068edf0b3a1ab49a8411f890e3b7c19a86ad071d02869a98ed680d7011c93a4005833601ac3949287078e021408f82970136028403580050336388471581d31c4a0944181830704060c2414a802d0ad60f720e9c11f000a38ac71083c7224e0f1403586550c2a18341e981d30b3a45cc79e8a272362475a1e9c29701360284035819b07a50f1e94383c689931f4c37343c7823e0a5c04d80a100d600140cd805b1c4238ac1e38083234a0944101820506060c1c0c991ba878f001414b809b014201ac0cd86a507a6389214bc06b078e132414b819b0e511326035819b099249b43624297a50e0f1c08f912700d6001402d86150c1a38847198e2b046a0a5c0e9859d07fe15e497e885b23690f1e035819b0e520f1c94384c98192031c0358005258638621e3c3c7250e01ac0cd8231060600147108235253238aa1e3d287023e01ac17180051c5638d471083c707f20fec8ee8e38878f001471a807d00d6066c02d80a7236a1b6c3528e250fc609643849239060d047e03580050336092c1818315254101ae002806b2539028e1fa83f710de3d12035c11f000a066c03580a325c2132c91183c702ae023c206850b250e149c70c43c7a24e0014267800500b64a1c71591eb1c7a03241ff80a70db61f8c3b4840325764c1a051c06b224e001402d84c90136028c047840d260e0cb419c928708f638c47198dd900720f1a264c06b224e001426484cfa50e38ca264c11f00d64a1c6c58297078a001402d8e3d1c5638848b983ff0192100c98383391c620e8c99686b5001e076214bd127000a066c02d840f268a4c1c015833922e238c47158e331c42389401c83a30192019c36087f30e0a15dc909406b80d6132414b806b023e16b494380051c7a1a947158e351c66388403e83fb099e121c04744cf8192016c05386d70db61b743f987e30fa61b0439087090f3e03240418005090e38e434684cf00523afa267c083000a016c267932b00c6387c0188039034200bc19b8e30899f00140cd84871c72016c087829508fe075c2818e37000e127c033429780d60a5c264d2e1250e1a920bec30b02f90a5e035811f0b5a4a1c1c1918f000a38f471a8e21099e01f40028e2b019215c2096c68d15b101ae002819b081201ac14b825710de38cc040812d017a03ac264429780d6102408f9287052d16be50c8a1705d228b2264c67b0cf21b3214bcd8b000a38d47198e21090e00140cd86df1c4a066432a85af0b6a01f471580c91b06016c332808f1c7248048d480a71dca1b6c3f18709232e46740f8863d052e31f426484bf21d51b3606e80d302a101ae943806a8d8b031c064920b0e1d01ae204811f000a38ac71a823700fa01ac12b85df0ad238ec7ad84cf82ae023c8808e1880d70cd41fb811f000a38ac064819b099e142c03585211c6d01ae002805b074e0e1c3b287f30d82440403581171c31133e0028e2100fa08dc0478e3926d638ea265d317239a3b3a08fc0050caa066c2f284cb1c5e1a2c040812d0056047c2d98d891e8d047e265811f048e3b5a265c5e50336133c36292e10492132c36646c5899e00140cd86cf0d8a021489383dd1c6600ac09646cf8bca16b426780050336016c36783c5010a0f74016802b065a45c471e8e2122e60ffc1c7876d0f461c2c964800500b6484c71246cf8bca16b49438383231e001402d8e3d1c4238d43528579066a4b7c1c78e1f0eda06543d1870b03b11b162f284cf250e066c95f86a4899719ec33c84ca8d4b001473544cf800a19540cd80bb0d8a4b8436784cf0d491b3e05d85e525c21b3405a819b025a00a40f286150c1a0e0c2c946cd800a19540cd8e3d1b0e4a12362c005080e02ec05a865503361b1435286cd025a00a410184cf899e16cc6c384051ee11b362028e328d8b02ec0cd8d87000a023c2f285ad250e0fd405d80b5000a195471e8e211c6a4a1403e82f1040637440c980c10e9d1ab677785791d4515de2b98e3a8997020409680eb017a034406d81508243473c360411f800a066c7178ed701024834096408f82be4a1c71c40058336023c00280bf0192047c090870f00fe46c494b812703a63a5c78b8f06824f096493f4121823e00140638e50823f047c0478005018204840938deb0d1646c49388f46833b3abc34586150c1a16747a285791aad049e04785d1023f023c00280c90242031c08f923b1dfa3c6c6ee8f12823f023c00280c10242031c8fb922f023e049c9708ddd1dcd049e00280c11baa031c917812123ee066c04781271bba4c72093c08f0242185430684050b3a48fc2bc8d59024e1a341d48f9c824f10746764121800a0324047819b0812179409385d11df90016047819b033a00141fa80a5024215dc0e991e905320ffc77b84cb260515de090800507ea0674047819b0cf619dc2e6825906060c1c18482950d5a3df42bb82e3014a477436283cf24aa3b02362cf0907f23c4a356c2590b9a) (ReplayFast.packedGroup 6 0x4e42868d930a02038c3d281250ea21bda14bc9290b62499405680a703221b7428687d30f3e1402050c19d03ea060414c819b0d4a0f2c05082971dcd02860ce81f50302066c35284cd0e9a3a8c0b180a0879700146d291050e9a370a14cc3cb05311a966c5815b000a37247648f9f01aa017497f84cd0d5215dc14a8e9f02c606540c881d70a1a1c2c3d187a109fd066e0c081f5033a362c0ad8079000a0c240cd8dbb1d763c247c3857700ba4bfc74886ad0dbe37da2bdce911e1219ec770822705a24da20cdc19d030207d4002819b0af61b146d08ec1099a1a3449486df0d491b162bd805d0d4a1b7c00291051bba370a352c3fb0796020c6c5815b00f219ec2d880ad0d4a15dc117856b04011ab610880c523311a9600291051b86499405386dd0fa61e7c982457b87960c246c5815b00f200146e48f9f0aee4bfc2bd806b1c0515ee74f80c5042215ea1e5c083000a36a406a85770796174600f8047259608021e5c00500da36a20cdc19d0302001414c819b0142368475182978ba20f2a0cdc185030102860ce81f503020a64352818107f60284067807f03ea067412d80bd0336174414b419b880a066a050c05d033a060414c81f51b16056c03c83cb1bc2031405080a68d4b001433d8dc91dde4bcc7cf8577099a089c74f820716110a663738ece830307d40ce8d8b0d4a0a6475d8f091cc2017418580cb030205c47c342998d4a05c414c457b9d9201748cc42998cee19ec0ce832903ea1ab47548e4d05323c6c789805d0af51a960ce81f51b16056c03c80050d4a36ec75d8f091f1e398402e830b019606047c386b7010e101c28591910dfe1f4c36e9273014d06060028dbb1cc2056c03c867b0cf24bfc05386d70fe61be4912814d03020334289910f1f091a960ce81f50d4a1ab435b86c5000a01ac6cc46c59b16056c03c830b01961b147649257080e142c8c886ff0fa61b74053848724311b16065830b02b601e402e86c507f6029c36b87f30df2101c8c946c580ba032c185815b00f2101c28591910dfe1f4c36e80a707ee3b6a356c6770cf6067419481f50d6e01ac0028dc91b3244146e1830b0d1a32fa352c6770cf60ca46c58ea91c9a0a6478d805d0af63c4c362805d02b601e46f280c3014e1b6c3f18769090e48422d8c0830cf6474c0ff457b9b16056c03c84cd0d1a32fc4fc817b02f2140405392b10f3d10460028dc91b4a36642d982d10af507d60fa8163082107d633d819d03ea020c12981ff040606841178411019e49fa208c1f504a6020c101819303fe08140ce8d8b02b601e42088ebb1e12398402e830b0196466499b82f2882306740fa808304a607fc1018205082202e42ef8171015619dc33d8329003e362c0ad80790c2a18342d886a509f61662352c0051b860fe435245b19e26133408686a8882319ec041825303fe080c0d0822f040a0bcc6c5815b00f216c420886a5800a36846cc924500ba0c2c8cc45b1800a36a4208c0cd24fd07d60fa816303ea05c420844fb877201c21eec67b045600146d286a51b5107d60ce8d8b02b601e400285b11b763aec770805d03320b441ee86df1dc23c2433d822b1bee08240628b0903ea2c5438887f50db2029c27d926e87bb3b8416880051b763c2433d86770652398418586ab019a011c1ee84150a1610ac03843dd987a31240028dbb0cf219dc7c384f7187e0f7429946ab9dc23c2433d933c8b63067435691010d9e1b9c1e586df0b611746023911101ba44043068617237116c68808005220a17421e5c2d1033a362c0ad80790cf608ac35585b104120314584886b162213341e58ec1014e066497b46ab800a44143558d8e8dcf0b4406e9101000a19ec30b8da91e2613344668577044e39ec584820d1bca011c04c813900de43ec888873d1c163c04787845318d11b7e023910a8d9f00146d286cda44a442a356c409033a362c0ad80790cf619dc19486ad1d463aa472282d10616032c45f8c45187a0f2c26680a71d821b5c28587f30a1a1be40c046ad8cee19ec0ce832908120174208850b0d6e1ab416886cd00d614840028d991b7e0c2c6228c3d079230e41f784211b6a30dc243839f1b711b360ce86b70d8b00140358da88d5b1024285850d1b163b3c724830b0196056c03c81810dfe1f4c36e8e59014d1a960028d99266a363a332c6dd014d104633b867b033a0ca4208806b0d6d10460028da51b52366488282d1082116c633d822b1bca37f42668b091cee15de025910a87bb12bc03742f181c6048a0cec3dd016202dc0a9819d1c5e38d4710807d00ba09042f28e6b1c7a4b7c17881ff04060fec70f8dd1040a007c01e857709fa030c0b18e188aef00146ca83e321f638c20cec57707ba067405584ce8aef17940ce83dd0156058c0b89227078f001433d86791b9244146e1874d0ae236920cec3dd078e3d1c05c8e410d1619ec33c816326b213340ce85b30ae23b5a1e3c3dd078e02e47208f8f0cf619e40b181711f0e1a342d882d11dc215c6178814c878f0f7405c8e41016e02c40b88571078e19940cdc19b1dcd0f762bb80051b620f7404182470ccb15d4101457787ba020c12385770b6b037c20280bc8aef0f7404182470aee16b606f91ec8aef17941ee8083048e080c2b8857581ae15aa2b8c60d0c2a16740028da11b9236e488291a11b8515ae00f806c89fb))))) (q (q (q (ReplayFast.packedGroup 6 0x189c2aa45578c4e155a280c62d0a011eae3f587de8e771fac39d46e98fd61ba23d2c7eb0f651c7e3fd871e8ef31fec3bc471b8ff61c6a372c7e30dc918fe3f9863e8a7b1fcc29e47a38fe64d82351c7f30d451d6e3f987cc8eb31d6c3ac47478eb61d1a39ac75b0e691e863d687aa8f331eb43cc47898f5a1e223bec7ad0ef91e7e3ec87c68f1f1f643dd477b8fb21dea3bfc7d90f69180640386008ee3201c3e047518ea21f5a3b4c7510f7d1d8e3a887628ecb1e8c3ea475f8f461ef221cc7d308711d3e3e9879e8e9b1f4c3c746ff8fa61bfa353c7f50d4d1d2e3fa875e8e071fd43814675900619d2394c8010ce91c7e3fc86748e2b1ffc33a46b38ffa19d231fc7e10c7d18063ed86008a7b1ebc29e44398efe10e200cc6b300311abe35780188d4f1a9c00c46a38d4600622d8c0c700b616c2388c25104051c3e02e8e5c8e17055417847098c564a4a382c64322d91c0604191368def020c89946f3810644aa331c62d0cc5026603f80988ac718bc2b143d7810a0f5a1edc08507b5080e041820283fb020c0fe41ff810607fa100c083040111b6318846c8acf18bc2b345658c5e1592239c63108e511be318846e88d718c423544718c6211c232ec62d0cb9197e316865e814f0f1405346ef81064b22047c15b011d1bb6002925c8dcf190432d4531809614c236ec0051b911b6e0028dbe8db300146dd46d7800a36e2367c0051b691b360028da88d8b00146d246b7800a3682356c0051b391aae0028d988d5300146c946a5800a363a345c0051b2918160028db08ba300146e345b1a5ba018a2bdc163237d0bc603c82f08ae31f6438f456185ba089a0a4c163021d051e0a48687028d1406259911284c708dc065830b04c513fe03d815b05a213fc091417d819605f227fc1fb0e2a1bca267c67f0d0e0c921e9c24102b60b448ce82f70e121f8c3a540a7a50e0f4c05344cb809644a2053c11f0142092c18a83030156029c8d580a123961ada053c0a70142092c18a830302e600148828abc814f02848e5867b0cf215c405344118fe61bb2053c0a12396029c35b80a104960c5418180ab2355029e00280a687bb01dc0628211007a02221e6c01925721c2a0c0c02b06fd047e0028dac814f36942d985e51b91028e33c86050c2e01bc8bc8107078211aa050d28701424b840518e351cd6060471983f7066a047c0538e2d000a36540e9c0d500da00741e540a7a5c247ac7178e1902ae0604719805f1c4a08f471580cb014e1b6c3f18769061619dc33d832904ae074c0cf91c303c9074e71592e11c4a19ec70f8227040e286208fc0a301424b842f28e6a8147047c05180050d9a36c208fc11f03a50f2e0b182b1021d074e0e982d101462994002910883a7028497081d2878f058c05e419d805a0dfa051c0a125c247ac0ce83c71e8e490c77e8e55019605540028db125c2132c12b818101463d1402f8335014e1b6c3f187690812177c2b48f5307120e848bc8f40878f19dc33d819d065202849708005078e36ec730806b0d550f1e050819d0cee19ec19486b7078e489493a43c7a5c200146d28da91b320f741688411061606046228c3d1b720f2461c8dc708460fbc61b83a11b69067605092e1000a181430a860d049206742f283c71b623d1c76b868b0b660f2c7a285931ea607942b6801f033e43ec74385631e82154c6ba43c78bca0674050824925c2001430286150c1a0f1c6dd8ee11f1e0b441e58f710b263e2c0f2856d003e067c87d8e910ac63d742a98c88878f17940ce80a10492185430683c70796164c0f2802502e216b21e5c40701ae19e41dc80710036011c0268e8d07e6142421943c7a5c2481412480050c0a18546e48da507f616cc16887c30fea1f3c1e38db90baa371c2b481e52206067c6da85611b3a154c64543c787f600142ea856d1b8d067605092e123d60014733819d1b623d1c76b8e551e9e035c1fc84cd0bca1a2c90285b3123e133c7a28f2b0ee21fd436c80a7018646ac6f54297814e1b743e9879f09fd06762f283c70cf619e40a680d723550606209886e814306048808181014238d403e819d1c5e38846c582971c5600146ca867b0aee0f2c70f8e25044e081c2d742979c5e023c715805d1c7248040028d95061215dc70f86ad0dbe37420c0c0a11c6a06747178d8b1c56386414b8e2f1c4206041fb84871c65060603e80cb02ae01740c04299810643a214bc19d014238bc7108d8b1c5638640658e3500fa055c02e8e392402060605386d70fe61c8498440a1833a02847a3818122023d3c26680051b6215dc1e58efd1d0e19ec76b8227040e28820c0c0a1033a3d1c9218efd1caa3abc0c08299052e0fdc1e64297800a36c406c81f51d0e065420a80cb02aa08d402e80792352323c14b44fb84a6177a14bc0051b6203640aa8079052d0a6620a842b02e2142a14bc0cb046a01740028db10e0207d60258070830339540aa80051b6201e47a783f901b2060404182532666080c0cdc3b9003e01ba0c0c0051b62036477e80cb00ba08d405386db0fc61c2476b8f5324261c042b9804b09f63d12050c181220206040fa819d000a02846dd8f8f1f0e1a341e580051b7615dc2bd40a1833606040fa819d000a1a9414c80a1052e370c1e5c0d5010615dc2e8806c852f0fec6c5815b099a1a340b1811f00f2001414b80cf0322) (ReplayFast.packedGroup 6 0x452a8e1c03300ca4b5c3df51bb8c6e0a0414787fd053d456631b828105ca45628dcc0230162043a8dac2dd04e20caa772cee50d6546ce7a98454a3571fc432951a9849e069c0f251a1875e154c547519d849246128c9c053013146465568a99069e2a2210bc62b0e5a1c7c10b8292a2eb199c2e285cf22e9463e2e281f10fee494416a5181835a06bc310517385c23d928b6c0db063e09da8aec3fb066a15e41c751538af20e3289bc07d07f21e8a899c24102be4882895c0d1043e0262894c6390d21448e06d911382ca02f2402c8050fc9443e8728652a21b14e42ad510b8596190c0b2819109621a6432fc2c30cbd0a8e726838c85370a6c2f982a2a213015408341eb8b1e07aa882c24b04ed43ee3d08728988b010c62245d78b66175a874c08304a202f286fc453094938c60a08e30a1971a9c36147eb8fd61b0a863c059005d3e8e0cb820d25a53e7e2a286490c413e761198197040e07da7ccc3ff0ada0e227b8c40b1ee13e3e06880989f1744ec3ab4f8785de435486e91529f0b13c404b81509f0336e41954f7d8d361a227bcc4e70d113dd6273846a9ed318b47b44f71867e0e6a7b6c097045d0e0614885fd0ab50dde1bb802107013da634b86889ecb034c04c4f6180a60fb47aec33906f13d6e13c873505193d4e3c487289e9f05d42994f4b89ee136c28c4e978b823a5a7a3c7830f6215542fd845487cf13941a983e69e8310ec254846c85b30ba416c45bb8b8a1fdc3b885ba9e7b0da4237c43b08dd3cce1b484729e5709e4175829e9e4f1c543cf85bc8677186c2b1913100b20cec1bc4f1b887611b278bc36f0ac93c4e3a18f0fa2764a7a784c69d0d110c9e0c783268eef1dc43bb4f07868e11aa780c36922613bf62a1802e9def10ec777c4ef08d5135627b84d49dd701e403e8e77086e3b9e3ca8ee58f0a115a770c633228d3b7e12883029db71f9c8a34ed78d3e1a22769c10508e13b3e2a18541005d3b260ba851c9d8309ac9904e7789ba39da75fd2c1061d06362548532830f06340c380bc9d7719d42f691469d6f1fdc13d925105b53ace95986509d5f1dec3cb4ea984f60b6a25cc4b90cb53a8e1298e9f834207f274bc07d00f639ea748d2b3228d3a363ca87e9228d3a1e2038431017939ee29c85bc9cef10dc26b4e7384a24a3a737c05d0eda48748d79221001e0762735c07d07f61e8a730c01d0391397602a81ce9cb348f43b34e55866a0ea4728c3891c9b04840334e4982ce03748f64e458c5e073a71dc03901920ebc0334e3989d605426d0c0891b4205fa71bc30b02ae16c2403c207100d38c609f86889c5f0f0403a458b8b0a162c3104e178a921882191ce1703b10c76191831d0d1138b60a0813f0bcd38ae202839a9c3f041c277814c9c3310ec2354e0b886e1342703c1952656385c0eb4e038d3e0c9a6fed117052137de0b780bc9be7149c0c84def80ca37ae96b808a9bcb05c40874ddd8bc61a226ecd1ad1bab00740364dd189b61aca6e4c23f2441371e13b8dc3817610ca6dfc4ed0d1136ee168815b0245179e2f386889b73092c0b985ac9b6b05cc6c74db189561cf621d873c9b5b0cbc1c34da985c208b2093c16f024d36960bf808b1b4348f437d4d9d8ef60f926ccc4e50ce9365614a81da857b0af415b86209b2708d42b785d49b1f09648864d8b8dca1b426c4d0cb0802431a36ac03301821b526c3c27b05a9360e01681ce9aeb10142194225844a1a22676c33706f1323e016837a99131ef407e4c77846a15bc89281d898930764386876f0715311622980fe98431e8c8e344c989921aba169c2d321d507460d281d097e7019c4fcce170e1d1f8e300872a8e271f8c389492d82de46fa494c2591247104c05e491f877207d2401c2331005238688c855a917f0d9c877913090df034c1f7809890d70cdc1be46d581121b540fb48078466065c401d1fd03ed200633a8759061d1ffe19e833b0c411ff639b872a8ff703548fd47f98f42145a3fac0dd08651df63be87288fe710dc1a684548fd748f404447e3a4ce1c3a27fc0e309fd1f8690d83888fbf00cc044400d80fa003227ec07709f91f6e02e91a88fb3017499b47d780ba47d2349c6670d25028e02480a28fab01f47ad43cf846a0f3a35ac05f0d6913fe11e84fe87a701741e947d3846e4c223e7c40126091f3602f926a8f8f01dc96c47c38cce437a3e0c62d2225198631686608f7f01dc47047bd8cda494a3ddc66d25051ed600291048f6701540e447af8cce45723d6c0ad2301019e02d806680c7016c031406980b601a2032c05b00c916fe33485be8b7719a42dd45bd8cd216f22dcc6690b7116de33485b689ab19ac26a44d18cd613422acc6270ab1156e313855a824701e409141d780ba075a046c077011907de03d81f6824b01e4092412980f204a21c5c05f07150e2602f8388811301dc04443d180fa0f421c3c05f070d0e3e02f838e871b017c1c641dd80ba07720ecc05d03b1076e02e81da811701dc04542918c560a42147c62b051d0a4e315829288b318a422c445d8c52117222dc62908b5115e3148456851b18ac14641fb80f607ea329c6250ca51a3e333868e85ab19b416a44d78cd6135a269c66b09a50b6e33682da85b319b416c42d78cda0b5a32bc6250cad115631484548d23199c34846958cce1a520fcc07b03f11576313855c8aab)) (q (ReplayFast.packedGroup 6 0x18cc8bf868e8def069c37b53a381821fac03153a181e246b29cfc0db032209dc9cec4eb05c23c229cdc0e90552043a9ccc6470b254e5e12481e4a72b171c2aa52918c6a14dc9488652a72709e487553918a6e167c32987e70f621f743378554a56315e4958538f89e205429c6c4ef08e14e2e26e843708a94e263f3937d89ba10dc9be53878d1e43748a353858d3e0b329c1c0f71e8143ee87d851ca70307242b2537f89e20fca9bec78308a94dee07b8146a6f305640bf536589de4d929bbc3af1eb14dd622280fea6e70ba49a75371810e051a296c5290a594dbe03d81990d4d4db601d80c301154dae2778f1aa6d300ec07f4d8b8076030c6c553678c3611c29b2c43b08e114b62968688a6c713c4238408d842202329b0c7ed0cad4d7e3c18458a6bb090c27e535b832a075a9acc1f1219d4d5e39a8292a6a7194c8b2828ea6a306643ed5233847648ca9a7c80525514d3621d8f74a69746ac91141f383e61b129a4d307268f029c36c534189ba22ba91cd239253d4cf62768e18a67717cc14753398fce1cb491153378fce1e0c22e53358c8612c434c913ea66314e42e08556a64f14fc2b153259cd61b02990c5370aa9166e39682928b2f166c3078596a63b13b478d531b8066479298cd05b041241ca98bc62f0d114c569488656a62718cc347531188ce12f2986c2e922d14c163f393038e5a0a322aec1bb0b92157297fc69f2269362e0458d8b01fd394600b80071ca14bf634b88b4a5f30d5c3a586c2a5ef136c34952f58d824bce8e78386a5e3191416088baa5d703ec22e51458c8645123f1c7e305194b8e912828ca5bb4c9c13252db8c86196a96cc69b0a014b5e16f8190901b1d6440747f9901a138c3fc4f8585c23e12965d207253d4b2600b838ea58714fc2cc52018d0a480295fc2350fb51ad635a81d8a5770cbc1cf8386a5730654958c24303b14ab688d839aa543104c1cd529d815e02b42ef52998472031491047758352078a1e8c3d10baa1d943ba4129899a04a20eec23b03b94a5e2bc85b30332076494b870c8e3307dc38c92978ea2175294ac17b1d7e195a949c40f06860f5a4d2c9a50b3e268a948c7e70f621552947c5cb07c94a2e21d864b0c4149f62e3927ca2431a8489045fb809201ca1c0c351070211642fd85ff0ab6489414743818f0e1e2c3bf873507014a1629c8554a50717c42f9920aa4fb0d3c2d28554a4eb059487452738c661942938c5fb089a156a937c14d0296013c04c526d8a7e44c27aec563226201647ae526b8c961232934c4db09ee134292ec2e1012e08aa92dc35d06da00ba0c0c01d030149663159214a4af3ea481f83a32081495681a90430b66412a929c53f249b0e542cc520da3d2206a47cc64111771a6c32e4877a2760a32191c32300cd206e40d8842904f19a446c481b9192209c41288f9010a020c45d88831036249c43b8905249a250243bc4ed10ed244e31e853b21d5206e41388bb126e206c48988831282251c270862905020bbc8ee4ec98d3e17a2499c2111fb922f62e1920c9177209445bc69b116b190c32e48b3804a078a40dc827104a22f446488b50d361c1440d4869a1f6146240dc86911660b7c45b869b016a02a4883881b096622ec2788432917718a426d88bb0cda01fc040814f01ee3d4c90848758962441a413c82511f221d4413890b119202140418ec909e223f448c8933249b07c41e4905ca48f1e2422a4ec985be244603f802300360204083814e904f21d447c8827121713bc43bc2df247d209e41384e109b6242a413c50d0cda3b24413849310ed209e41385c5122121de0ba88770f421472764c2df1c3d22262e5888890ef189433687ef0e52435445d487590d2491c43a8637119221e424984e1228e1f9c3f787830f423b2443b524790d213bc40b862500fe020416f88c9029e21e407b90f510ce1f9c396929ea47f18c476b523b851e48e639a87f1228d21de03f8081028e03dc4578876a463170c440522f80fe006c0418025039e08b2915c4b508d5489e2ab92258efe1cc28f4c2dd23d1488e13c828e91930b7c03f80811191485e07b814e9e83139c7a04825904a0b2290ad1170e11484e3f3872d0e11243641e81bb10b1240e29c855691f302cc0588085060e0282464c4eb031e0532413c625104e22cc48692b321e922262e28902904b1a6c16f8e1f062e063c444883d010a0b7c70f83170142063c18f869b0c5a453403f80230036020c0408107029e1364278822b10a209e4412881f1192233c07d828f240e4842412c8f9104a215247cd29f109e03ec40948258cd618ac39a9213104a03ec47c921510e9209639a866b104a205c90ac5cb0ce9484e40987330f12213c908c495115f10dc22b4889915e206c44488b704f6484414787330f12484c459849509c2115c21b88b4a4270214050862d2299484603f808101ee03ec0a784ef1165483e27186b2a41b14e40f883c90b79482e22b9209851e481e39a878a9c3f01fc011801b0102387c0a3520580fe020c11652038066018a900ce45045947f63cf8744a3ef1c543bf85549cab0fdc72a51f58a7e18828f6c22d23d7006c01281cea3d301fc04192daa3cf19b438f51e190ce171445251dd8cda463a8e9c63723a544f689e880aa39b473414f51ab8e6a46aa8e9c29f228e473635e87f09177171445d51c784f6) (q (ReplayFast.packedGroup 6 0x3442a65c4ad0dcd53260dd8a22a98f12b42354d159a2a137c26d8d1c9a2b353c2718d149a4306ec69054c58c92151c31053eb837628aa5e2cbaf09be2f126a8c62527d5345e6a884db09c6345aa61cc2309b6306aa60c6251d21354668f84df1aa132e6a608ca909be32e2a60c4db09c6329a6a5cd1909be352aa5fc5a514e552f60dd8a20a97717145a64eb38c4a3acaa5cc347221d52de8728650a96b015c1bd53c58b464f14a2d53eba88e1acc2f993eaa96718cc31a8d26a8e751cc71a53a78c8e4e9aa41c5c12905489e91382928a2b0baca5985150a1e0c3c40687aea9670bac86a942f0fca144486d87aea96319249d354af9ace138c69254ad80b201542384d218c5634828d3c5cf28b6469c89454ab9a66137c68654a98b86170468354a788060f62a52c62b0e3d528e0dd8aac8d731ae432954a18bba061a887c5c1221e4a12a35c25d28d5527e2e4871ea48f491c3db549d83762862a4dc4dd09ca344288cd119250952663b2876ca9131cd4a4454978b8e0d4c8d9548588065212a4ac4dd09ca345aa49c05906f9524631a9446a91f173c31c868ea91b10dc8d94edb84f21f7476d548b86a63d1aa44c5f30519343e26e84e509c2343aa43c4dd09c23542a04c0fb2811521621383d8a907171458f54818c2618742c9445da4121172a3fc75f0ed951f62cb8547256d51ee27287148f5719a431485b70f8a1e7c89d87ab0e2a112c14754798b9206ec944c5370c6a4a22a3bc2790c7a1802a3ac5c10b8a2bba77ec5670ac60dcc77e5473a44a0a4aa38c6670c66511aa37c61d226147d632591f4a36718a48d9546d83764c1698290d4a8d705d41884af195e22bdaa34d38107b5519e25d865aa89718d4a2554658926511aa31c1bb28c309e41465357a6ae19d2a2fc7150f3e516aa2ec1bb05252ce62e08b38a70300b40109380a8b714ec2e785b6a8b317142e18ae6a8af17a4a2ac2491eb7037c13b4d219eb619d25b0cb610b92171c59e4b6196c2172c6904b398b8a170c59c538186860ce49c0545384ba089aa28c49328134a0ca04544f8b86170468c544d8b861704691544b8b3e194a22dc7330e6a1e2433a85f708b551262e3928aa88f18ac7484f539ea61172a22ca41148e290c2e79128a887170438f54418cd214e42e091190aad4c1613c9304a87f191c310543d8b462b322cdc59b228d50ee04290d308d611b419c9439820600ba8b2d1650cad50dea1b8cf1094627eaa1bc49d0942274aa1ac419260d3b4e27683711da53df616e8f7c9e0f123c78354338c4a189c5eb543185ca4fbaa17c2eb27dd50b605c810ea85700a4015820301764c1a934c0b7017249a2a14d171242d509e06c80709d5304747545425805600840835423a21245c40a7542181ee0a3a148c2790521109621280bca83f03ec147541d891a186c9cc541b81f61aea73dc5c11cf550661668e7ca82f18ec1758690a29f453c6c351c78c56471a9f4c6690a7618e49f4541585d24aa4a09d1411b0d504694f91652551503e1a1833922614fb60d781a10ac549a6101802d260d3a3631984931d1a49a2405d3ed101550368a88690a8170d9c9365409a28e4f5e3f3872d0f064f5a22bc5ff08ad501e247920aa7c3199c9f053c58c664f143e254058fce195a99dc71f0d661f9c89d933b0ca5500629f9400a8073d4c22d54018c82164a9ffd13b0525166e2cd87e6a4d310dc93453fd897a12328a1c4371cee450c22a53fb80b2073a9fcc021039d4fde137822e9efb18b47be53f5816e06429f9cea9229e1c229f4d3e90b7d201640291468b7f14ec2e785bea7e31cd41475339a67243529f7cebf21a94fb63f492a8a7d744ec14753e98f561f129f3c6250c522f029f2c16101794f8e0d98292a7c31c7c9efc7e7255149ce333871f0fce49ca9eec491092633e29edc7e70ca14f6622e920705253c9e3138f26990f0edc2cb4c819902173c6434f278cd2170479353d788ae17fc1474eb78cda3ada793c5391e4d4f5633386331d214ace9598656a7970b14796537b8922124c5d3536f8cce4da63348be09323124c24a8990a53305d49bd43d187f60f4294bc233252d4a5625092949f0f18ec7c34da181863682948c40f260d4a2e2cf9290a45701dc94c513380ba44ca8c3c0c7230d028e06c80a2879f03241e74d8f80fe363a046c0e326d100f601e808ca42301749b751b589ba4842094c15d0251454e318928aa2470ffc8a9510d8496448a26ac4db09a91f4e06587d28f9f057c3e747cd847e1f323e3c0330f8d1f0e31287c29dd7139c9154e3d8d3e46d271ac5c1221907ae12b81ea9c670bac3d74e2589ba3baa3dfc0c10f7d1eb606887ac9c4301e403e8e35224e38cc03d8e2525c238849a28e3d0c2a18349e550f58c4a43d243ac69910e948c62e59230904f19b441353d38af21ad29e8c4ab1c314f3e03c807b1d514f3620a825301794f2e2bc859d10b54f26315866d0e294f1e0dd821aa78b1fa432953c38cd216ea9e0d26b0af54efe12481e8a77b00a400e81cea777067c0f353b98c3a1662885c31722154ede08880351c6d4ed6197838a84c7081c13146b59ca21ad20eec19903b94ece85090a90b6641829d8c4e708d94ebe324853f0b254eb61a98351150d4e8e01993a29b1f03346c753ab878245da9d4c1950482075a9d3c6210ffe4e962a3802ea2ff) (ReplayFast.packedGroup 6 0x1aee56f8ab515b22b04523896501f618d435d44438c96110c143862097cf1a445f3868eaa1f13bc869802f020611b2662c4970926313a077cd0301de33129c4cadf2a3a43449c58ac0a1a31e2c3c487350fde43445235337a28e4cdca8e516ba71245aca884be9aa1e31ba5f3d41705d22fa427b8be6aa1f31941a68c549d6f18ac75b4a019402328465a84911989280650084970926327a9c4cd011a9212446b9516b892e124c67a40ef81de543a65fccd5199e328c65b8cbf271245aaae3c2e905a9571617289b8ab87015c08355c185d60ba45f755bf98de31ec6328c852a7e3152077ccbd09ee3312076c0ed01de1882adec0af01720642addd109029d56e616682beab6f45c40a34441986a301c2d18c30868b11041a255b58e120ba48a74c39986e30f461c953f187556ce90992a8aa1f32b465e8cb52a7e3282894c2e922512e4e5cb8b8f172a2e445c984f72a7d3c262758f08a627194c954950e9017202c98954ab812208aa137c2e1012209bc1155495a92a52aaad8c6330c4e443c22793e0a44f06ec9134ba59662128c4bd498f974a128c4c74a0f99fe128c50755af9752128c4c9496dab5e125c24d896cab5f2ca4251896eab5b56b424b849b13a956b667284a313dd1f8e31b87e2ab5710d43ee55a98c8e1652ad1cde509192f2e29c927c976b4dbc5e595a31769536e0dd94daab4f07b41e285bc860b02b40558304ab4b14e42db55a389be3a42ad0c24b0609567e33386691a8d56761a3928a99bb0d4c66e559b8036041ca8155998376287a903d2072715565e2758f68a8cf1914a33480d901a1a4266ec35119b95656277846c8a3313dc28c55938d3e0ca2ac8c4a113d5562e13c958b29d145261af91488deb038c37a558f8d3e44e4195558b891e562c236558d89be346a3c8c66909be1e42ac5c0f72295535ea6b8556a74b15149d255898936256aab7c5c92add20163198804a5c74d842ab4f0789c22aa23f1c1bb0b92189c3f18435037618dc13c828d0e621cd43bf87f10ab63c1c8a34e35a5c638d2ab7c62703761acc3d2913b05260a3407b85fd2ade11c2481c5c11205561e2478f1aab0b12ac78d55838c961652ac0c5c90b822daa9b0c77f26c155fe2cf8ac49db718dc76d49038ca24394481557d8d2e190a3f1c2790fc5521ea438d3caaf72a7426f8ab6aaf302549c75577810a02f2a0fc279283d55d60dd8a2c9a67138426d8d32aae704740a55571895a3c6a321c643095a44fa22bc49501f61acc8a5878508ad4d5e27080fb26ad55be1a3855aaadb173c590471d8a7216e210dc1bb0e3a086a88cc669223155ae0dd92e3120555a606a8150aacf456c212cf8b051d105e20b8424aacb48942ad556387920f92ab0c17b12e5557e06a8074aabb136ca464b6196722d82a20c6272881556e0a5814d2ab3013c083555781f64f62aaac2570ee9554e07d845caaa344c4aa7c059039155368a390dd0d21552e24f8ce6aa9302e421955478c4a4f52aa2c6970a01550e20683d8897f12fc9e255418dc61d9a5f0c49117c154fe1a6849122ae4e2aa9ec053029d482607d9209236954ee92d9130a2f701648bd8378aa73067c2cc553789e23da2a9ac4e309c22eaaa99c6670cd23602a98c71f10121a52a97c40d07ad54b63f6878f0afd343e29f8d0eaa5703ec8da524d8c8e4932a94d4ed27a9548e24d94089a1f0e549cc4d039a1e340a5f0c437069a548c9c583c90f062f843d35527886e0f24a92c4912a470d3422a83e50ef61e1aa84c11d028d2bee57d85cb0b862bfa57dcc0f0b8a2bea3d4c7a9228d5166a2c85cb0b862d12a2ccd090b8a2cca579d4592a122bcaa90cb310b462da2696c34d19f9340e69684e309b6340a696cd0509be34b29bed37d29d947d631791f49d1b0f2474654eb8cd253aaa8fcebb0e6a0a342fc85f31d2153b6a7685c30b8a2cd25adcb5b0b86171459b4b5b9a36172c5ad551d955e168c5445513aa26275aa8dc493092e126c4e85519a24e1232a8bc055029d54562788021012a0dcca1a5513892a126467955119a7a12746744cb189c213746a74a01940232c2a87c63517b954366a784371a754dee9bd8ba717aa12445e0537baa1a4dec24e8b9caa1b2e8424b8bbc9403127464d49d79402275c24889f0a28713748a1550b8c6618dc31a8c3097c32f8427b8bcaa567189495955098b962ed2a83c4e309b62eb2a82c0a90162064470f5503810201fc0a75501832205328a5c62b229550b6a1683d8819f052c0a780cf0321307e3358669183d3aee3f88eba9817138c26d8c0aa86b50d41f954ff89be2cda870c345005d1e463fb879121c153f61b7833907ad53ee319923aa9f31df494754f7a9ee170c2e28b40a9ef2db42e58d2aa9eb128424e89d8a9e718ac27193d4a9e3128424e89d4a9df53bc2e185c5167d53be5b585cb1a5153b65a885cb1a25508621a85ff2841531e277843b298d4f8e07b93e2897f168c95493e10fca436c25f948ea843508423853ff823a135a38ed3ff0e3953ae333866b1ab953a631b9446a91b19aca4654e78e3e53963aa8310a9c714fc2b254e184220a4aa6fc33907b530ce3198637186535466a885ed0bf248eaa6ec6351d65536e95494d9a1ce1f9c2fe9302a9af17cc97154d589c6136c68954d3891e534607b8f1aa99f17249454d218b923482a66c4e309b6)))) (q (q (ReplayFast.packedGroup 6 0x1fce63d960f1ab51eb6138822e8e47124c4d8426787924fa2095c12b0d3e0b7c8bb862f04ce13bc34486150e464c9c2b28f1700a6529c05087f3031e1eb435682df062a1b340f982272482440c99947f382561a7c31782df04ce13bc34486150e463c5ca5380a122ee1fcc18b811e8fe704ac34f862f05be13bc34480a10c2a15940298f170fe61eb671e87ad01311fce095869f0c5e0b7c277868922ee028430a8f170d5a0c5436681f30122370c8e0472382561a7c31782df04ce13bc34491770fe6063c3918d7f25d23d026bfc69f065646c49a347f382561a7c31782df04ce13bc3449177023e1c8c18a83170fe6014430b84ef026a573423881c906de0244aef47238d3e18bc16f84ef0d1246c40504693a9de2cbc27b95bf0d2617cc31c918f1afd099e09582670e4613c42b380531905351634f8271044e2e96388832896a735d42464b2f967e2d4c5a394fd165d202e5d28b0909ee202a633cb5b27a91c8e34f82df22ee18bc3448615023e1ab42b28f6101420c5418b86cd0e461fce974814a83e746940f947239ec202848de95cd225a025c10081f284cf04ac16f862f04ce13ac78487f32bf907de2d981f684cf0144095869f04ce1fcc2788379005a1c8c0e447f38d3e3514437426784ce03a4884426782561a7c8bb826709e23cac391c09104e2577a37ac72d0f061bd438495eb17862ea41a68bb88deb31c463e8c570fe6319a354cd3b1a3a2f546798d4f190a0d34903870884cf0884028869f05be0c2431786890d9e047c36286a900861bd40e48205012e09c4a5386cd01421b6411991e3062e0cc435b814b248a46f413380e124221c8a37ac6a905be0c240cf86b7047657340a5868b062e0b2430282950de95736016802922e246f405c911ba60e02821a0c34107ad3cae0288f64825704ac8bb862f1e56050cae64f2b82563d04afc412b8256159c79581c50122025c02895f909de04ac898861b0a8211c4081911a9e570144795560f84f6463ab06cbcd16a631ecada8d5a965f54fc597472f8e5e0a32b05cb510b9e2d3a9f3c62b27cd582611e86f4ac0f109c7b246f585a21bd2802c2590bbd3ff6802830b1ff957fe0b1814aabf357fc02895f91e5704ac0e48543226132d665a8b46993318ec7954c3599320b9461a5603a2d6580a347ca0129d6340c077863327da1a3c75996058b9629d29fec60f0c364ff2b01cd3329d653dc9598adeac030ba418753c58b8a4f12afcc12b0c5e0b84afc8f092bfb1854898511ba23610caafcc0972bfa57e4048812b24da38ac307861b2a264ff2affc12b0acd57f60959130abf7422c851868d214d57e609595f78a8244c23fed4610ffa3caaaf9cbfb17fe124c60255e3abc6286aaf8c4bd24d5577eaef85e8ab8318cc8e68ee0a7db29ec27b8a788257014c03f862f27da4c9cae084eb0d3a21bc1708091038a088c1128d450bd247cc1b185dd005e02f40c38103025535167b0807f0c5e024411182250bd2049c0504cb5996a31bc6a28bc12b6b07c4ada50d1a1a21152144c647274e166415c8288ab8321bcaf9836f27da4c9c04881c52b8257c2afac6492ada1882af8c433017610142cb93af03c5570604895f097f357045fc55f390de4fb4323853f00a6025c0488379066e164caf8c5db086557be1748be4abdb00d40324d81a14e429482f9099213e0cd42b685b307a1357e6748cff19fa33d45d484e10cd21714a488d008bd745ac6998d810bd617c4af68d49086e357aaf6d4eb0cae3a443f385c50f06351c9c58d5cabd72f0c9c58bcea65f57749978a4a998b3314aaecaab093a3132a43d1b30b8a2b6a6c0d4eb1a66521c6c0955d1a91521e31286572bd61f9a699cd33290d57ae3c184550e3e17146a355e9957e4e2c55955e7815a02ac181517585d245d2aaec5c52365084e1888ab515962b04109955ca7db4fb443755e3abc628aaaf2c2e90d71578e2d18a26aa4354845b747f98ff24e1aaecc6252a163a42ab6c2852bb14556085915522a521be029886ea9bb0aa43105373965e2d742488b468ff31fe49b98ba5961e173c5884b67890211dc3104b15974a2dba347cb150d1e1fe428b8b6b0b9e2d9a3fcd56d16451a3e8bf8b3f0d1e1fe45ae4b15962a2d7c5b78b6929ee19b4ae494dcabc325b44eb54fd96ba13dc5a953eda7da3d8420194fcabbf102421955d9850e00baa89c40708654fb69f68223038a024404b82e10c5e544c1b195d900a601fca8784ef00a601fc2338433005e02e407880ceabbb0bac1778a5cabb7095c0f255138c5e0b849f682232bb2024404b833b2a25576634e8f090bd245be8b780a0aa27014c1bc8337225a12f421980b9080e544aaebd5d5139a128467055d58936124c4e8554d8c665532ae9d06f21620b448084695882a142c05b85de8d1f1a3c34a863919220ba466653878c664e1a88bc4e10e12170c88b55d18be21152ae7c5430ac54fb617091770c5e4fb4ae6cf092b970b3408f53edab9613bc170862f27da4b1c2f3554b82f6138c28e53ed812e0244170822727da32025fccc4705de2fe2a89d26b021d275ea8989d72a9634ea640cdc3040504ae095814a98c305bc1814517a55245fc9a787ef05d21e846308c8109c6145aae5c053012e320e1bc85410ac532066408c8298c3318463155c989c2138c68655278b86549aa88d3ed0405) (q (ReplayFast.packedGroup 6 0x2a0c3decd150f7a29ba3fcc1b30ff11fce3de84e315491ef6522862b04f61fca354cc95190a319463d83c90d511dc60478ee10fe21d643f290db0fce1d0439687710f7a202c174830d288a1c24499c2071b0d202e3128a6d14d6297c53285c5097d145e34086dd0a2d1fe638494448f7b1894af187f910160ba4aa6960b09ee53fc63347718c4a32e450c960527a91aa65c58c650c56172c27194f88d271f9c396921082db07b46c340ef82da2b7c0b69533011e04ac077926d264e0d1c0d98cb50d262c4c5ae8b2515ea0ba413d87bd09c24f643be872e81df03bc0b69533011e2d4c0958a2b0ee2159c1f981b3078a1aa23b8d53327ce0d1c5648a8315661384a4385ff0fe51aa69f38cb50d521eac270877117162f6c8ba8bde8ee32b6c2e287f70d661dc489d945b0e1232423f9ca6f15b60ba48ee47ab990a2f54ada8d6e8d5333445cd8ccd188e171413d86390a76173c3d54693996a32c4a4384372c1a32f2077c16d15be05b4a99808f0fe62d542b381b312664f9c0778be92c1a1aa4174869296ab05b41a3953329de4f9c49986b30f0a57a2499c9331a76138c685493389c2139468e477d823a4a6234ac4e12a4a0f942fb877c8bd74154499901c8b474214849868d212d103605480b12a01099eae48d3d09ca347a109c08517c105b65a9812b0c5e05b4109926d264e1fcc1a38373036635ac0d18e0f04ce168c21a840c8b4707240128d6b274d103669990d11569099e33d80a1237a56ea109c16d0b46195c3f387f10e5a1e0c3c987590426168cb01416d8c5e05b493693270a7e1fcc1b98d6b03460724012819f1c1e56a42e6954d05c6028432393a7090a16620b6c633174a2d4c095826708321034285816d02ce1a545aa814c881b2d4c0958ba51c1e18cc13383f3068e023c770840d0832440ca8a87e521b64ff42b18d6b034607240cf85eb0b9a40149c38be727d917aea8e8ee10fce1e0c2f486810bd657c432584352b7211648de92168bd70bfc63e440d8c66099c5d28e0f16a604ac1f98347011e103425e85ea96ab1a042f445eba1023fc4108820920623204837440d9dc21f9c3c187f92252499458d4267974a023c5a9812b0a2e340c34082671afe10342b391311ad6150c8b89517039110361a3912d28524cda109cb530256084c1f983470bd62d52109c08f16a604ac1e29381286a0d1c10985eb023a1032894c6570fca436c3f387830ff249945848b4f2c1644a2932d38b09ee2d0a90cc2e905ad202e4058b0a9feb2a0453f93c514e532fe36680a103e61ab263ec4bd059a57ea5f3cff517cd084e65f95eb18fa1c2494f80f7028e05d41098b5596924e2c5aa4c7d98fa4e2c638521196021c245715207815202cc13b51c587ae15047ae51c1866a16cc2bc83d0a34b18d456c518f85ca2dea6c0c5e52b51357e31785e6974b2e9404786dc8b4754846af85a315b12e961ef808f0266371c5a9812b174a0fcc06f85e504ee4cfc11882491b0214fcad44d81a20612f41668d80a0174b440a64133817604ca7fac64b2b713cae0f882d4965f18948b58f611e562cba5a9c67f09de13ac2788b530a2e1fce936917b264d1a3e02680728a2f577c94e85e884cf580c34793e704ce0ba45f485170d1a1fca5f4d4ef18de2fa4a468c7a9ec3546ca8e4dc7816e47125a9c08f09d613c436ec0df1b8d10365a48e7716a904ce0578276811f04ac16f869f011e13ac0c7814d02a2103493d9328811f1a7c16f8309025618bc09984ef0d122d4c10282710f5a475c11581c7038a02849708203268a50ac03983c5224e49a4201921904621b748b886cd0c0a1bb428583ff1c424994047919896a71a7c31782df09de1a24206818b030a01d43528b530d9a0c040508e0f88062e969c093068603469418082090d892d4e13691cb1c1e0282206c62f05be1a2430a8d4f174a1592099c69f05be04ac3178b5302661a24206827123ae08ac05092692856508a206cba5030a12f420685770db61b3435295e104121b14640c1a104011036306861704ea09b48e580a1224e55dc206848c974b0b7c0a681512b9a1eca099cb5305be04ac2788ba5031604cc13881c5190208aa099cba5031613c434f81332bbd1fce3f98b2e82672e945a98133027a061427884d9063e0c64a758ff506123d827fad5e113ae546c8c7955c9ec335ac96f84bd021e0a547b041a38c3a068caa84f61a016417c7fa960921152e965a9869f05be04ac7b08271038a2e94115518f8c4a06cc12e95ad28b207c4871517f82d203c40874dc3815a370a7b0cb531ad644242788b530256051c730cd6b22e235fe05595489ad700a47304d5b8c663b843f290db25461a425a9c69f05be04ac31787ad16a61a2430a85651a9e062c25e80750db61a9435695e10422083436686c504da07fa6a7c14d02a20204ae680eb24f6015c0508be1867200ba5a9cd5b031613c425e85630676183c8808b52965f2d6c9f047f3a2fe13dca7693e084cf4f9c3f98b5b24e635bc6428b5d04ce2f523f9d4eb27ce35fca778b2f0d261fcc5f04267aa1a34746b58d4f03e209ec1334f2b892651649f04be197822edc5e68be1174d35fe9a784f72a51356e0958d7f264e4a74278869f0ac6159caef8541225a09b41bc8d5b0bbd35fe095869f09e2158c2b385e90a8244b406f843306f2356e05c80572b6d) (ReplayFast.packedGroup 6 0x580258ac4f70f5d2c3e04893f6881b020403f840c961701fc04283f2855f0abc310472f84f60ba43974af18732176c9cc4a0f84ae17a24cac0cd0131263ea838bc4905f15041b191309047320c2b3480f89ba5232405c80b093a1284411480b905e128c4794753a396028236ad1d90d851aa62c686208a2f0b7c0c78e3885130ba44ca412b8fce4df4a2c40ef8c921662047c0ef02560a2404782e106de145c0e281c726fe021436a408f81de0b84047812b0c5e1aa428b81c7059a1d4c7848073023d1d4e077812b05c21aa428b81c5011e0a24a8281c70dab13bc8698471020657dc01746a9851213bc07782e1025618bc1b186a91e12353c39f83db01411aa604780ef05c20a24a82812b09de0d8c2f18375005e040c40545e38a8607142b145bba5c20cec2ca428981de0b8409585bb264e14fc0e2828904560cec97095a88677177410142898b760a2499380ef011e14c4166811f0bc50a2607785bb264e07140e3853f24da023c317833b00e60b3408f912d06f20cdc01382888b7703bc170808f025618bc16685bb09e21aa40e386a500e6047c78481c505c21b542f1c4f105c2357a2ddc08f059a03bc170812b0c5e16ec35481c7038a1a94039811f1e121a24ade85e30dab08ac10180ad27e917ae0b091708bc703bc170862f038e01cc08f8f09040a04ac10e919d0bc647142f546a582a2053407591088bd712f436a89d72b5a3d849d945bb811e0b3407782e10256136427584bd0ea606cc0e381c500e6263c2f5825d101e283c4eb86a50c6616ec7b095e51989283e84f8fe51f62429484883e3075e2a1a407c3db07b200ac884880e931f1d4c0e282e1225a570c40785eb04e610ca407c0b92b7a56da36ad05f213e41147f28fb1214e08ec0cc85b30da9202e078814e8ff302040a347bd986a33523a9c2e10d511bd605c86bb87b20282354d5cf07351a968b586f50fce451c32b94b30c6a4e24696951c8bd708ac6e182028b7728045c98ee10fce1cb43848c3f187a13dc61c4517845a08bc2b2826b0a86080a1cdc22d045e09ac10140ef873649b4077932700b2023c3178d6b0392068c01287bd161503be1cd926d264e14fc077808f00b206cc8bd81c9033e109c8b58517196a2a542488ac88a2f4dec500916b2b5218cc66285cd097f0ba4a06870888831284682439b8736109c2208adf011e16ec220c39b084e023c07784bf0a2e04ac247839b0c5e1aa433d934d0d4a1dc4a7b8a0f2b5e2c54247836306ea0b3435d81f10882150c2af82012a1e481c2f5444184f63d0407b929f22961cac39a92510fe2433c3a986530882158c0d191528ea752cc31a84df1ab11aee62b84a313711a9665184a31391145e35d84bf8736109c317808f16a603bc247839b0d4a1aa434e94690a2e12fc405841f0ff21d4c29947f985d21a7427991691012203c3968759061a09742f490051e8203dc166929f2112263c51d83c9146d1d4e174848f02ea04ecb0093b10eaa1d4c30d872d21b61fe42b147f383e2086225fd5e3097e4aa417487f1269e1d643d5c4f31e9e0c3a354cf090f7a185c7ba46a58d4a0e6c077848f025644c419d85670c1e15042a18d6b03920154715848d22021424adb46a5a2f603bc047812b12da0b342b1854304021a94a8e849b092e254a352d0271fce0834830451795e21a921cdc0ef0d520e6c077848f16a61eac047812b16a603bc1cd89d7091e145c3d5c36f1c310e6e077839b0d532b7ca7a8aca8a2f28049bd8f6125521f9c3f887410eb21aa4662439b811e03bc2478b53073638643d5439b8736023c28b439b811e03bc5a9812b0f560dd41b1848f073602043f985432a1d0e6e247814d029e118cade839b223a4f023f9ce610ac51ef634795ca8f5728046818b2f0f7a28aa077c0ef084e1eac993926d00b214fc31780ef16a604ac8bd8d6b0392068c012819f0fe619ec585c43b274d1fce784860d23e6353ca5085948f5703bc21387ab0ee253dc56f8aa7148e1fcc26f8ac08fe7524456c47ab811e1eac2ddd4ef145616ec53782e9154a2b5c56d8abf0792469a2ddc66719a22e6c6668c47195a32f40f8862b0b9e0f2426f85ba8f57023c077869d02561eac77087f10eb21fcc578cff514ea29e41e48a808f573b843f887590fce1d0431986252bc61a943d584bf8c4a2c445848b05161e12fc58146a58c4a2c5c5908b1b16462c6425fc5c3097d0c0636683010d491fce40582e92a9a4a9c18647ab85d25804aa681750f562bcc5788bb48f57504413d80f72a1248623bec27b24311aa6a08827b2c021df490c4693840e0c32077c0ef0d5249b4349932703660dbc56f94f70c4a345ca8f8a468d531a4c5a9812b0f562d543548ade8f571a4c0778adf06de1aa6a7b86a88ee319b43348c968d531894a758d17234a3a42349c0ef011e1dc49369327068e0dbc0d986670d262a0cb068d1516161aa43f987aa961753bc57a8b6b167e2c4c9e483c91b391a4e33386251dc218cc3f3872d0d262c2c5f0870915e628f451d84db1d212f863128bdb1d222f7e5d28c7309be31725edc5cb0b8a318a5d2c4db09c6316a585cee10fca436c3f3872d16160ba4384916915da13dc5754b0b96222c145708b0b0b8653ca349cee10fce18943338cb90d26581438f477181de2d4c095877106de2d561f9938128691dc604787711456))) (q (ReplayFast.packedGroup 6 0x2036454866d0c5601fc041937d242a09740d98228884b09ec21247b390c2514440688430cda191405880a90046006c41e862b04f620fc07b8107051e4844a82873510a221540c8868105c2136c89f88390cea1ecc2e48858907f02c4054807f0102051c99a8190901b514440680f7107e212405880b5015202cc459883d04f20a3c39590db0e6e2194a0b912f0b9a15bc2cb885c901b20fc42480b1016a02a405988b300fe02040a38175107a09e4432863b2bba210c187880d0eae173439d8597225e15bc42e5451a5e24832a22d21d1a651ece03f8023003600940408147286a1ecc08384670acd50d61708e1ea86717948255319a6323f8a9dcc613277150a67dc85531f894fc605980b50bbd4d9e276836f26ce3c5a3dccbe9221e1ee42f993f0a84752dc5f44d4da9aa56346a6480d85d22034b00540d86a62fa2872d0e50ab14f4e20983c6a7270094041801b00fe480440d53038f624c0c2fe8558a357171c7a74d838c6e46aca304bd580b2360c1be4b93a9922b0a3c6c5fd0519111e2238631143d111e317863129450b3e8e7878c85170a2c9e984470936128408a811301ee0b3c3188aaa888f0454089844717aa18c43168ab2888f03dc167c62d2852063c28b806b1b2d0a2e145862d12c50a2e9e9848f0c5e18c414589851316114c2238451092e26044c9940d0c6613cc4c39393131a4aa49a78b930fce1e4c4bf82cf09a50a2e145863112ad0a2e24b845328464f4c14589d90c66443c4ea428ba8464f4c215844708a6123c145939313f950a61668f34a8474f4c24780f70d0618bc342863113d6114c2238451092e124c4e989fb14124aa43f38793281a13cc9a789f509a626d408e82e90296063c4e2540d8c06182488c848ca7fb048469953458b924d129fbc18f0a650a2e29b86350ca62e4c3f3828b0f6215629fad23d26d947063608062a2330ecc7b34e5b8b82446258bc637162d390e72d8e6d1c8e390c8e08e5ea7bb058c30186091ade02f29b9c62d0c624dec3179373037634fc9ee8d64a7db18bc316863119e24f7467153e98c5e18c44354bd58c5a125407d8bd49a6f18bc69b842b0936124c4fe859f13f534de3178631085627b42cf95911a6927b669b84a113d927f6249849b13f94f4e247862f27224f4c24b849b12a625742cf939312bd4f56abf8ac2a7a7123c9c8862d2793291407d8962a727180c30383950b261824246841502e217742179392a78b177459753a9a27202f49d3c5dd0bd14e4e07b86830d0a540c05e53918c5e181c301862d0c621824556884f156616942cf8a89155e0e542c9848d02e210542ee9389885e02f266ac04319a94e0613d81f105b54dfe17290cf061a07b4a29537d8cda43da8a6c63105c245328b2c0f7253e123c8b2534583763d3a7a3cf4727b5323e00f8c8ea4e749cc78d5337872a164a873c1b321cd4cce276836f08d54ca633d8227197d1dd623b8774a5f3067c72e52d18c661724a6d529d8076030c04485cb26d94a66343822a9cc313bc7304995808e2652942d11b0672028293ccf4109ce12a4939c05708d5421e177828105a9333e0418253165d310e843857320792fde6678c4305de2fda934c3ff27a5499601c833107c64be490dc0c100cd48661298202a42f0d3c9ca52118d3212dc89f4ffb8ae615e47fd51c9804201c28e2cfc51f763f1c1ff8195065e0e7c18851a795a24fac52248b3916602f28d2c6ff0e4d0ace0f481e5056606a28c3c2df029945d68c081fca2d309043d15151866a0fdc1c4513d80660192894c01d22510b5e14082d6a26b47bc3e9512980560dea88ec23304d138be06c8e2ea22b012c89881cea1ff0354868c1630321432e0b890fe834f069c12781e2a127462402580ad00d94206aff80ce80930124083501d8ade4ae438687690b4d3fd673783891fcb004400b87da9f630ce4a974f61a93217527a9c05d05413d3e7a785ef29ad3d3ea6c86529db7032496e80669d7f18ac76d4b43872a191c29f926d264e0db493c859892e315141cb859892df2d0c4b8849312dd3a465a38b5d092a25e25a1c4a109362d0a730d0d308d5319e29c877f0f3e319c2ab4e1985ba09c4ac94e0fa22a54626f7c05904251ff631d87fc9b3b15e42b7909a8f5f18ec89e87ae9b1f51346bc8d298b8e34a26b7ce49080a12326afc1652391070602d81c0824b00d407180c7024a1b540324d5987fa4aea69ec083049e02f2699c3f7066a0e1a696c0e302aa049268fc3ad07c637ba68bc51302b2461a189c31b06261a2266ac32f073e114c1aa4cd1878203642909512995b32b43aa4ccd8192019a65ec4e30b8e530265cc4e128a132d68a8929e9963138c38f4cad8e82325e13d82d6992313bc89a4c83811e0dea63ec72d0cda09ec300871f09b25082639d0cb00cd319e38e81b303da089a62ec69f04e217a2623c36924d930f68c08202879b06541e693a89873025c9bf4c358b82569238ec5c10e392fa62e0928497cf05cc6c7403d818a00f25f0c62b28652f1689380a0976b18ac9c949138cd2244a5c9c627272119be02083a5065e154c229835883b715e48ae921b03b50c462bc87e12561085e21383d6842b0c443378215042e5392188c71f0d661d5489d94e106212dae313949e96ab18a47a94b5389be1aca59fcf2d0d112cbe06e927e962f3afc3294425884a) (q (ReplayFast.packedGroup 6 0x109c25e43918bca39b411f8dd31cd2395c6c2885d0c5a18c4311827104ba123c1c883d1084e28049f693910aa2113ca7343d187b6397c1f185b319b50e462f28e6d040a108c20e83db119e397c0a983fb07c613f2116c19d10ba1794303860304d609c410286b10ad216542c98405119e08b42118391076e0f447448f5f258a045c3e38dec87a3054c02d803907a2087c1118e751d363a4c11f8893022e3a3c992806487a318b41e8819f1c8a01541ed82cd115a3cb47948de702221efe01c8d1e87a308147498dd7022e1f1a116c22d021a4aba116ce89045a04340d3422d9d3618bc3428631045a39d411f88931d1e0cc42d98cf719ca0d4c1e846b190ba179402d826b0f7e46740f291a91d323a6c01681931cea1ac47158e8b0ada2a42358c5e51d3608fc03d8205084610741ed88cf1d1e054c2d983fb0d611efe0ce885d0bca09ac13887bf258a087444588d91c5622247b3888f1f423b0c7748f7b052a0cbc1ff87cd0af21f82444c889152123662f2885d033a1efc10e827104d64b14445805b040a10ac211841d07ae233c0a988d91ece3e846ff8f891d8600e41f183fb26b9236631688dd1ed638047c6926507c623642cf8aa491bb236402d88890ade0edc75e8ddb1d423ae408b913d047e4c9246cc6310c462abc5208ad5158a2a845358669222d1efe31786311d323a6c7388e890ade2b345488aaf08460d4c550419d90ba179431786070c0618c413587bf06ee0ecc2c9819d03ca4fec74d8e8b1ce2090c934419d8c5e18c400f819c91a7090c99648cf8c5e1a141398ec1267e01fc8f648b38c0e180c2c9862d059a3cd479c8f2d1e4a34dc2b68a0a8f7f217410283df08460fbc452821d1bae00cc3df86d124be019a441c0e9110609c431682cd115a18bc9de8e7d1166230e79682710c5a0b3442e8f351186044472788c582c6493a461c62f12ba254c2a983bb1e4122f631693ca916709c414588ad8c5a0b3470648a985163832444c8890ade15cc7bf48899d8a15b475a488384e209cc00e806d11412176444885d11063d9c7ac83a507523d7c7178db291072174138862d22f20b3444148a58c5e1a14318822d1116524a441cf251e6a0ea46d5485d91120e7430386030c5a09ac13885e511060b1479093e92206007c42e488384d6220c051810d0b69220e444839d0d0a09ac7b393e91106007c02c8203045922263168271059a22241d78f34911309c444488a18c5a0b346d5489387d60f52447c62d058a3cd2445c02d00424802444c39d04e601d2441c05327d1175e11f85d685130a244cb48798b961c7a1f8c0d307e2544a268c4371dce1342438c453073e2732433c55319c5219617595ee90c328cca4e8a7c90b305ec212483381ae01d23c8c5c30f21207e1d99130901717042e488808f67006c01281cf109508562a690ea8147028c03f8081028e1ecc40582150c9a189404280230036020c44d94351c3e041c335886705be222c45291e103e21c543cf881f1142213c44983c9059a417240fc8a5042a169445e888f0846224a40bd0d52282433a405c89b10b2136c213889c8f671ecc405842308562142405c7b3101623c426f84db11da109c479480b8f66028c10a864d004e008c00d85a50a36041c4058851087612a46418f749017109c427892f09b6246a3d9c861014601fc0408147286a03dc413880b102e207c13d914b0b921ecc4278832901708540518865104e01fc040814701ee50d425084a310e2202c4678879084609ec444914a90e3209c213842b0f66471c461486980fe0204277918690cb028c03f8081028e2184434884f0146085407b943510c921a6051821500fe02040a3943501ee21a4469827b29f624f2434c5a510d217246a84869842a21c421188658f663542430c0a300fe008c00d8081020e051a427c4ed06de2c2a41ac4e7096a3cca409c8cd118a0f2446c40a382ea085431280b1015220d40c891e90d3e0b7c051884f10a2209c409889d1032226c250886909ee22b2427c02309e2213cacd4813906a028c428881290ab1284aa3485190a223f426d88fa90a3137c2718918909f18c4054808500fe006c211868900de213a051c0b1015220d40c882df23d2021403f80230f6613c4acd9503247e028c427c0a10ea60c02409c0b1015220d40c891e9004a006c0e48839104e0b7c34f82151026243431292151085204e31785630c2a1a24277885510a2204c421884f04f6482242cc89b09be224a425c07f010636a2424c4b5276120d641a82150856212c2d28858906b0854406c64d0ff310ac04747b3911248c450e42158f660854493451b80fe1fe210ac7b3101a237449b84db0cd620d403f8081115218ac13d851b028e387ca1a80f705be220c474817b2ace0854424451b816202a4406819123d221843d9817511521ecc40688830b8a18ac49b84db0cd6251c27b851a90c31ecc4a0482586d24f423d9c7b3004e008c00d8025104a55149564825901a02a400d80b1104a064403f8081028e008c43087c1095a041a430c67f0d021032412d2f1104a23e2406d335101a220c4648427120a250446e81f1124e0f2446e88e9016602c40428083128e0c0c1749062901b109c482894123d2251c47485c3124e137c46e82e9101921760f18594909301fc04180811fa60b447eb483f806616ac90d87690d95) (ReplayFast.packedGroup 6 0x8ec5f649e982123eec02e81530d8244dc11a89e897f3090c001477587d20f522b5c1711f9a0ff42b58fc68b1b0ff42c6456b8ad616360b88fcc8ad702e41fc8fc9067e4c1a131c0cb01923edc0e98fa4835708e4134410982123e94469856a821302dc6e68dcb021206ac5058fd11f820ac40f4858d0ee9042608481631f6e031c02d81711f9a05bc7e18153016e018c364925f23de234c0f181a7033e3ef47dc826311f63efc20085e51fa1042605b80b11b9a372c01b80391f723f140cf81e503c6192415c810911f12fde1d88fce97eb38bc7e54bed9f7e4b7c7de456b816e078c055856a959b35642818a418e9e1daa505cfcb022e28020d5cfcf035628060b18fb68357045c7e08fcb1416173405b8a011f760ac40f181e9035611fc9cc4a0b87fe10047e384791f992806121815302c63edc0638003075211fc7e349e98bca3efa494c05b048615bc3ed87a3000e4702191c0a3017a43a4118825504963ef47dd8fbf033224a40ec80c90e1a1d446c985b306463f224a3c41d25351f4605189471f8627a43e88fbc928f08dc122894693d308cc11f89479f7e3f4406f84092535233e7e2832f119d074e4a381d31f81275e12b93d293530ee48e490fc928f3eec7e780d5128e3f444d48fbf099601d40368fb9073a01344eb49a993523f1c7e780d500ea15dc1ce83b51f72275ea14901c928f3eec7e780d50bca3efc4d48fc7128e01d42bb83b52852159c47649a99f9e38bc7e591791f8a0cbc1d28573046a15dc7dc81951891251e20980d50106094c1e34929814615cc2b78fc712523f424a0c157127b0aec7e1458f8b1e03647d2458f8b1e3f1c7e780bf006e0ea403386c901be47bc7df89378466081c132492f87523f3a493c0dd1f6d247e1ce80bf01ba03641db8fb71f4a3f2c08b932292373f048f18fb8923315bc7e7490d81ae02f2482c3a70a423f2a47ec157046e1e8a47dc07b047a488247cc7ff218d23ce23d8fca91e315cc7e7419b81b2066a476cfbd1f723efc11482071449234e1588fc0919f15b47e2942907423e64a3f85a68e3308fc38c47d1834e0c461558fc083ff01ec9a841d581b207541ce81f483ab075406585771f6d07567e7824307fe15e420587d10bb21c9406c825d1fea09a40a982ed1f86234c0ff8fcd0622101c19a90e903aa3f22205c57907fe48749338389002e4ac20eacfbf1f7a08ec0ea8fa5019249a41d190f91f8907562018fbf1f7a08ec0cc857903b2499c392870d0ea20ffc2e681d5010a03640258fcf0bb2102c7e1825b0fa61a3405e8fb702ce3f32205c76f0af20ffc2058fcd001e3edc8888fcb074a0e32007c0cb02b2003a205c40b11da233c7db48ed8ede444489183a51f9523a606c8db511bb028c7e7440b846606642b981d90e1a1dbc03d83ff252e102c7e480cb080e3edc2939123073a0e843fa88d987d23f12469c2350ade07fc0ec870d0ede100400781591f6e0e347e383b92abd07fe0c981990e223ef2007c56f081601ec0078fbd18ee094410281fe881708d402e87db232e064c0cc82050de63ef2001c56f0006234a191c40b0ade43a47de8199246631dc8ef82070d823ee41ea83e91f8a38ec48f8fa48007000c0078322919f054c0aa919f1f69230e17e8fc0916711ec7e583a51f9d0bf60a988b31f6e05240788fb502b63f0c18b910b015a0bf2459c15522fe3ed2456c579065e0ffc1c748a993ae575ca8d88a5894612744f448a18b92171c5a048938936128469a488f98de1254642488b956a0ba4531488999660ba4636488397ee324c1728c3090bb30b466582e519191fae3f58bf505de31023f5c2eb05d22faa23ecbf705d60ba45f6447588fa11d431047e1851257144e44289851226a23decbf90f791f3686a8c2c8d6325bc74844fd8196201a1bfc02d0356158c1bf409f84e2027c450862d04e20b3427e8e2f1e59188e4ef855181f62ec227ec8a9110618c402443d1865e3e62116c8a91e59087e749828b1c09027e138862d059a087c04f88830c6209c4aac88ad0516230a10fc85d013e00dc138820509fa03043f5921a843b01641bf419d881e0f5a0b2c62d07a1027e04f819d043a222c317863102ca229402c842306fd059642e809f033a0874445822d043e05946fa8403260d05962f28e01043a181c6ff8ddf0c5e47ac301826b0b6605942da8593233a222420e88ce82cb38040b0816502ce373c6f48dfb0d1a13346ae421f84e2220c116819d0aa20814060821f238515463168631059a44244568115118a3cb210fc09f04e2087c27ec62d059a379a10fc3df013e067410e888b0c5a09c41ed821f07c60f461668f20843f18b41668f28833b09c41c8409f813e088c10f8e7500fe08b413585e5033a217474d823f07a23a2c1ff84fc87a3088c10f8e7500fe154204fc223043e39d403f822d04d609c404e809f0bca217474d83d109fa154620285b51126392488681611d1e3a5474193431c3513f674485e51d363a64745832f1f3215b43b687651c92176474a868d1abe3a0a1e8c62f0c620fbc1bb813907760ecc7028e93022a22ca116c26b04e208b406380c11c7e4b146e943918c5a5062116c05b0c0e180c13582710bca21740ce822d1c7e395c73692c5043a00e46e9888b1c8e08fc1c88e6307a2108c1db83db0b26397c8ce83e31c850f46316863107a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c82007cfcf0146054c0e98fb7090e3f340ac800f1f861d447df82630e4e1f4a3a8c4871f9a003c7e1868d08023f3c05181530212035c99f8fbd24661c343a885d8801f10047e780a303a63edc084800f1f7e092c486472780ba3f3c05180290e4a1c849338e6b03b24ae47e481931f720cfc025802e8e0f05647db466582be24f22ebc109261516b601b820b817e019a003c2350052042492f92670416001a2c8c10f08ee1204a6e42f59f860c2417a458f9f4a098c7df824d0492091c7e88fbb1f7a15bc919870d0ede163c7e383a92245163e1318fbf04923eec1268fd1048e10567de824b1f860f4e0148109021e121c14a8fcd0d1a0f4c20a458b821202fc05182631f7e1f6c7e885b5017a3f1c20182ed066a3f2220bd1cf1a6510568b88fb485db0ea47cc41ab821234f47de86c923de1b043ad805b014602f494d825704aa3efc7e88fc304c60fec73581ab05da175a205c159226d0c4606f87da840723c47378fe5071d04a612a831103c5001e666800703ad00a62c780e1005603c47da80790406105c0148fd1049a096412982571f7e3f0c7de8fbb04c60b4402e840b1f8e121c7e692911f9204a41fc87728817080c0148fd104ae3eec20582531f7a06642c788f103b1102e10180291fa2095c7dd805d01e23ed41268fbf04c6105c05d80790b1e00ac933891f244100a610180291f7e091c1248fbd1f76102c38384150ad248ca20ac40b0e0e080c0148fbf04923eec1238fbd033210549588fc6882b080c0148fbf04923eec0788fb504963f0c1238fbd05a2121c7e68fcf0d1a15bc649440b81e23ed410180291f7e092c7e182471f7a0b441248fbb033202ec2c7802b246e07ec2d988ac805303d407980291b9a372c2058fbb082a3f1c2c8810b03cd10562058fbb04c610547d28fc101e23ed407980f50b1e00a415888c303cd105610180ad1ba9102e1318417040603c47da80790b1e102c7e68401082a3e9448c81d31f6e017413191a323de07fc7de82510fa63f0a20ac41700ba03c47da80790b1e488490e91a3235e10547e3857925924ac220ac417082a3f3c23f83b11f9510565fc8fce881727a402e8263082e080c0788fb500f2163c8d191ef235e162c7e1840b1f4a074c3e98fb68817105c02e80f11f6a01e42c79221090e3f1c20a840a8b1709447de8199256224a220bc203015a03c47da858f0046026c0ae815502b63f347db8fc31b6a074c12a8fd11f4a3eec2438fc724d210561d388f28407008c0848417017a249c20a8fd113d203c47da81550b16008c0848417017a02fc48d8fbb0b1e00a4101458b882a3f4448d89191f75080e0ff8202882b008c0848417017a10547e180f501e600ac6e68dcb200a15a42c58fc70b5a3f2421483d68b5b008c0848417017a02fc20a8fc312363eec0788fb50b1e0fdc2d68fcd0cca0554493466591663fd22d6c07902ba3d5c3eb4417882e23a47de83f5015e10547e1891b1f7603c47da858f0046101409384071f8e3f447e6857902ba07fa20bc91b01e21f3c7da84031f92101c7e684cd080a3f442cb8fbb080a3f1c2bc8aba882b03c47da80e10052105c2d691db0e4e105420786651f991c9e20b87cf01e23ed448d8fbb01ea03cc0148dcd1b961c9c2b4858b1f8e080c0ad858f005607fc48fc3f7115b4c1c7e447278bbe105a332cfc902520b4410145ad805603cc07a84170d8e03c47da815b00f2163c48d8fbb00ba1f3c332802302120fd405e88ad1f9a1c9c06e85ad1f6e4c247df48ad9b9a372c1fe8fc70b16247c95047cf8046042405f927e882f03c47da891b1f76008c0848fd1082e02fc05e8405080e100c7e38fcd1f9213343e7420384063ef23e7d15d14821f3a20bcfd101e23ed40ad891b1f76017403c858f140227a433292210e9e487420b8fc7115a448c7e2839d0d1e24bc7d2441781e23ed401580230212121c7e687cf099a3f24715841707a928062b48fd101e23ed40ad891b1f76163c01482031f7a07fc4f4c40107fe3f34494c4871f8d246e469891a8b2316242c886209187372c6e686a91fa20ffc2b480791f9e0ea4461921e923700a40f1458f925208c401481e31252163c7e882451279163e20489290462008c0148109017a080c7de823d1f8607942c7891a8d53161c35449299f7608ec7de823111d300a410142fd82be0bf41568fc2919f104c084824d11ba24323edc24d24fd1636063811700c90f2e1e58fc083ef08fc0fb456b97ea036420384871f8e074c7db81091f9e028c1d280bd0ad63efc065858d11d2095c1298fc31f763ef418585732466499c392911c8b1b3f3c06c8fc71fa245e40fa88ce8ad7101c06c81091f9e028c05e8fc7253609347dd8ffb0b2e2a420a9c109046208e44868fbe8213054c7df856b1f4a16347e781091f7602ac0b784cb1f863ee40368241032a008449481d88b1b054c7df856b1f4a1c343b788331f9e15ac7d281091f760e741dc83bd1f8e3f142b993b482a73f3c2b58fa503a63edc0848fbb02a608d406587db073a0ee47e385730b1a3fd2494c5690ae643f47e347db8ad63e9405580748ad73f3c2b580c7140115ae2b581091f76054c3ed8fc70ae60ea47fa824102de3f0a3edc7db08fe282a3edd1271f9201f40848fbb02e23f342b5815312523f444f4930f2656018c7e28fb9000e440c2b487db257e) (ReplayFast.packedGroup 6 0x15ae627817b186d140e17282ef194513a61d68d1724c2163220bc0552579105635985f50aa9104e2dc91fd05a90f4e34b87048797171c2e18d7a877f446c310438f89263aca1c5c04b00e50e2634e84e8864f1a747bc43238b8e1704689430b8c5643da182c37126c50bf62a283970b250bd6846906105a24032151c9fd13d900460088fe11fb2081c7ef428993b6277424989e484ef1a8416f832684c709c419241ff847607fa12ac43b2665080e0f8908683ab0d7c9c641ab8c3a183c15f419b84b2444a0c1d2ff04ed03460688051013213c497f92c482a70efca8741098196066a033c2890fc20bac17789aa80530b7c19440118022415c106902080230844104901e801f0fac7b2802107b500260cf919d0396553c9364007833e23e2001c00301be00247e3847f1f96003c7d28bf7001e3e947df80111f76001c37e80091f8e121c7e6847f1f963efc0078fa5000602fc06e8fb7022e056428981831f820c241858fc3055a0c12004cfbf00223eec11a80290d82473c8ef800911e2076400b838a801300a43608fbf00223eec11a800f1f4a0e9c7e588f108f600247e6402980520424087800f1f4a3efc0088fbb000602fc05480291b9a372c32581531f9a120c23d8fcb074e16b40338fb900720a8c0d288f91f89054e11a800307fa054c0ac892682a7000c05f8202802300a408488d3021d00261fe91cf000602fc0078fa500b60e3c00880dd0e0e1e8a001c1d500123f1c0a981ab1f7608d40078fa504c6016c084840500063f3c05180bd04a63ef403d8255244207fc92f85691c76440c7e24255800600247e3840502123f3c05180bd04b23f0c243815f1f99000e0d580091f8e054c7e882551f8607547dd8235001e3e94131847f090e3f2c7e6815f1f9e0ec400142a38052042408782a91f8109560048fc7080a07540078fa502120c8c7e741d580123f1c0078fa502a606ac7dd8029021237346e5810f052a121423f84871f963f3420083f91fa23f247e788dd067e47e41d882531f7a1c3c8ef86c1199a38ec0188fc52ada52c488140098012003c7d2815304c606ac7dd823511e207547e7400987ee0ff47e48fcd080e003c7d2810923f200241ce83a3120a2364219400982a606ac7dd8235001e3e9413192691fa23f3c12985731f7a48cc38691df0ede1b041c580091999093e02d931e83570a8c0a981ab0462093c7de82551f8602ec01482fd07121c8417a438980f6098c0078fa500b604243d188fd02be3edc7e685270a150bf612b8fd107fe0fec7e38fc908460f5217ac7d3071106ae151824f1f7a095c7e8815304c6003c7d28fcf03563ee440389370b661c947e4925f21f238ec7e241ab82a60a8c7e7800f1f4a093c7de823104c600a40cf81ab1bde3f141d78e3b0d920bd48f7826503e2297a17ac00f1f4a43e47e283af152506ae0cf8153001e3e94151824f1f7a095c7e88231017602cc0148fc90b6606ac71d8fc500b200bc19b8fc707522a4a151c10923f23f2417a82a31f8d0bd6084840505e90a8e08482a31f9a101c17ac8dd01790a8e7e78153001e3e9408480a3017a10247e8856d04721f5417e8fc08453081437b41539f7e054c7e741d3a7fa019a0a9c00f1f4a028c0a9856903a63eec2eb919d07963ee401b84051f8e15b41d48fd100ce103c36084171f91074e0a980a3021215bc2b98fd11f8e0934491415382a63f44051810904520a8c7dd859703a64cfc20a80bc854708a40a98fd1014600a4084929b07ea0e647e38403080e1f447e48fcd021e003c7d2833505da1dac97d807d075209240848dcd1b960a54332921f018e3edc15d82f5273d08a6051810904523eec2eb8249233a3ee41e582a30b6a3f1a1e5c00f1f4a00a4063838987963eda151c00f1f4a0ea401b83f5054508a60a98fd10146003c7d281090486074c99f80bd1f7a163c1258fc307a63f1c1ff81d483a7090c0078fa501760fd40e981d5080a3f1a0eac3a90d69074e0078fa5005204242c5876d235e3654087415381460424188400f81b23f3c114800f1fa2028c084815306223efa0a9cfbb001e3f447e780a3021249fc7e781d51f8e15cc0078fd103a63edc12982591f7a3f0c0a992328453003c7e88fcf0146042412b80d924fd075606c800f1fa2233c7df84131f9e028c0e98fb7021202f4118825704a609647dd8fbd1f860664094856903b2054e93387250fa5003e7e7800f0ad215b47e3812981b226a2007c00f22f238bc7e58153025247147dc4129801e3f1c1ff8fcf22f23f141d0832f07121db48d7812902a63eec06c810903aa3efc11492331f7908a620e933e82a7054c42d8129001e3f1c1ff8fcf22f23f141d0832f07121dbc06c805f0146074c7db810923523ef411f822912821b8413189471f7d08a68d48fbd277e4eec7df82291f72081c5134153801e3f3c2e680a30052165c0a9804b033e00bc2a2939882a717340078597025245e406c810929c6054c20e8d3c833708e491041539f9e45e4a14812901b2028c084894711d904a67e7800f1f8e45e47e283a11c5e3f2c1ff832f07121dac3a780d903a63edc2b58fcd02b2144c281868d1f8637647e0400f880a3f3c0518109001e3eec0948fbf01ae4a6a094c00f1f76066c0948fcd077215aa094cfcf0146054c0e98fb70bb204a47e145d988021a343e985d90eb6)) (q (ReplayFast.packedGroup 6 0x13dc97b46a19f0a312a14ec6a1031e00a20ffc2ef050218cc70190d528621f9c3f287f11f0e05643a087370eb21004843829d259a032c0ff4e9597f6126c4cc4277831e232413b851e9ba73a549a74c5389e2314a39cc63b0e3e1ce2432cbfb09ba2ff2281c86517e221942818c3690cb374c1728865180d3ee68c082009f6f189c8fb4c918c623242456c5370c6a18944564fb597fe136c5fe47e38a721f8a7d2c17b28613e660f88e7a9f1b4864115443f89de11b421f85eb8bd6053a7c4c34708dd3dd6a309223036603dc7ba4f81868e3de6a108ebe9eeb3e14a3588f09edb0b849804f6b834a4fea7abd17f21013d1e1a989ca99af13742728cd699b7171c2e08cda9e8b0c340f6825d24b93cf68d985f129812c0e5b58b029cb713941a9892f0bde17c4923939499f323749ed4ce78936339a662c2df2a6d31566628c5498a70b8404b8c39029e0f149ff47918b82314a327c59f15210b4e29c83c9086e0d4c27291b31cb61e44793864f05a5339e46e940499bb339c66e8cf89e730dc42354f338cda19a462945eb8bd60542794c66b21d91f6e1af87da84d7025c478826b04e613c47c2814f0832397a773c1df2b053b960ac81fe9d8b0cbc1aa4ebd84f23aee07b93529d73171c5a94eb58d3e36fa759c6a105be48d2750c69f22993a6e07d92389d2b13cc28f44d389c213dc269469385ca1a4c8674e91829645cc0a34b538cd62d4a6ecc2791bb124be2e3892e9d1f119cae14e8b8a6e54b2741c0572a79187e54a8ad10b422b5a309c61d0c26186430f85992aaa5202738c28104f62dd2121c243051e17e42ff94029cdf19cc9ec46dd8dba17a2076c63101da118c4d445438a86067c2b14d639ac607c463f4b93972628f2736c2e1044d397e04093e48d030b843404e5580ee01f47ea4e4989ce11ca723d0d308e1390e229804306b1161e025806d015a46148bc819f1c86161c88a4e439c8e424c025806d015a390c8c24e47809601b4056918522f2067c2c491149c87067c9d781ce9c5701440e746d59a5a1b5403146818d02515a70fc0832799000611a80c900023b6a70dc0c925ba38ea706d2130ca136fe3188dbe9c07435486e94169b3b55d45234d73a15236748244d499a9212546b942afaada0aba700c16f02c6380c6e34dfba50e051a031c035018e04440314df580f608cc9104d939b26178c92d4d798c2618742ca4b63ab022d8c2e28d789be7171c50e4def83661c226f6c5a10a6e485a6f4d3330c363c5a187c11d061d2fb627b8bec9bcf44fc2478d5c9bb7189c72d4dd98c6e4d4a01ec03d23fe48a26eac6252675374e4328c569b9f18942d28e5a9b970ba46e54cad89ee2172187ccad061d1ce639c829e9b9b125c54b4dcb861e4b049544d939b2644c26cad4bf14f9364e76781c70acd36162f1953a852f01e426683f9052d357e06092029abb4b2c9a04b8da31e2e3216bc2e505ad110624d84409aa301b41e149d593a617044ea4d4f94d2170453648b391663b8269ec241047a40d265accb52619217617488048fd71fac42e4d378c26182c30c861f1879347e30e86130c32187c8c085ba928f05544a348dd8b8e2372461c0dd118524a60bd8928824b055409244e9807213a21a1c3432521134626e84d08fe717143f94ccd81924c8a587c1671be527a616f8b0e919f0edc4f448af89ce22ba28fc6a1119d0bf632382fc87e3147c1f84301a3ae0c02659c0c1227915861388560990b00cc90d49718c8e25c2641c4ab1e7931de1e085fa98df10ec93c4c498c2a183499b4bc5978a3d12620c5c12b611a5631486948cbf1a5c32f445b8c4a3aea121c62908b5076e12181da97f319ec6a74bf78b8a55aa5fac5c9278d086e2e4821a97db1384a9f4a4189de50ea505c0c91ca91eb616e87ac94031374a9349fd850a53124f6c5a5287927a620287d693bb0ecc6ba49a980aa457a4a3c0c302fd1f7e10487de87db014c19c83ed06f525060b590e887a30e841e8493d820a040c9d24937866e4752497c4e306a6124c7a34929ac024b043a749278f621894271927d0b8e17d438f4923a71613dc8ab436f86de20bc898861b0a864e347699438923f1934047491b8342486248cc27125de1eb2486c4ef27a12416320940125864c9c12b918891e70b847b448f185c23db2457c4b708d909de35082df1f0209da269c437115e134c476c0f72ae523a6323839528392376272948a91b30e54323843b0919234e31293e0919f13ac9fb48c38812066a193c631064d22ce960960084c70b7434f8262915b4a2c1a3944b0fce31f43f2480780ee016c060931a8fc317042e48b228fb713b423547d78a5e1fd23eac57b0a65036e06d81908fa303a4ad1410780ae119c89681068f9f0bfc845478da06a0b4481e4773895a458a3b6c6291dc90cf621d8f1b08d6015c1bd802b067a0ce419b848d02e246b4087939b0142454a3adc6370ea3189495a47278cda0a043ee45578b9206ec3d8872d0f1a155a288c2e92a8e3b8440287f10a221c9a3a7c4a11dc11c9e3ac96008e4b18ac9ab4707a4263b8235ac4e128c9115e270862b08ad19960d585948bb344e434f80288baf041423390e0824b044409245ad8c3a0a1c142953a8b170d9c2b344a5894a162c54f458f80ae50941be458ba32212941a68a8e894b4eb48c842cf87fa144c1c382cf0949) (q (ReplayFast.packedGroup 6 0x563c15683288b472e3c8948c8f042e119419d886f05be17aa19dc27118ba0cec2d14b8f91b210ac86541b183be3b9c14c81b095f30bec17c880491b312ac46c49ad8c62188433c846c91134d1c180485da4e600ba402c41d27111ad668186b4830300740c08d508d6b2d84a60458996c2551a10bc217083a1622340c06b1b51168e17082b88b1316240f08217014604349c44589842e0e549dc864d059a19240518597057e17742178df68b0b162466d8cf6860713bc30d893d08d90ae61138e2b045509ce2d28a68842f0c0c21d8631042e193413985cd0bb62fecaa682e3059a161415c86a92236047c01080728b0b0c0c13985cd042e2fec32682cd2a9a0b8c21d8649014625c415f81ab277211fc277858484e71934166830305fa315413981df0876028c085802f09de041423880530d0217aa139c59718a20434085827286070c0c27985a3042e36545fd8633100a21744448c01135a2be45c78b9e86072fec33385a3042e0c0c2e68d950c66553417488891802353c35a8a668607168c32684bd0605312e04f8dc697f72a5c2d28ad28ccb51d452143038606168c10b864d059a199415d95fa8ccb2fec5fe8ba115f22fc2181c5a3042e19243268d79021a0b3485390a3057e100418190450ad202b43328251032241d482f901501963b9236ec5fb023d168e10b85a30dba19341668c4b08ee0ae4213864d059a0ddc25281651e461aa2625c5cd0c9225c4625954d05c60afc23f93b898972ff46258ba08b47109c36e864d059a148462882bb06ee12942d18a4717422fc46268aa698a311fc2cb46dd884e085c1bb864d059a1294848458999b6170c66c43bf98de314210bc21721960efa2c2c63108da49cc2fd811f2be90efe10b8ca3087618c424786490c9a028c086848d059a042c1cc8397077e09cc2ee85850606446cafa84ef24e50efe32482b9057616241df4273873210ec05195a9274a335c05e92730cfe326c13984ed0db9335e056866519363ce46ba4ca39972575a10bc48f084e085c637934d06f6328c17e4217842e328e2ee85db014610c46514cb98b4a32d624b8aac842f1934166821703c2028c218841f1947043405e421785fa56a42cb95ad03560e640868217084e0ddc21890e9094a416484785b3212d327624d849713011f5631984db0fa9326e33f85e8989b1394a9148899112169462649ad935a16944da4c6798de12a46284c4b9896315663784a9084e31461bd934c98972fc4a918427292903be30d848501dd30de4d4847098032dfc2d28b8897fb2ea42d28bd897f7359c2d28cf497e333a42d28d40974328242d289d8973f27ec4328c7e973b05cc05e4b8f81f6451c2cd923b0fce154c2ff935e965719b45b54b29820626a2332c649049609343324b158e123e2c9664b0383be03ba57cc4e1281127560818e4693971384a9148b389c6138468347fd8cce19a46bd479185f602f219ec64706791ce60c68a948d7f0d1c2b5c4a92699141e9118b8e842b10048cb418d831a141c2b582150d7e1ce454684a1135a274ca7885c105de128431986251c06273a39ccbff0942266235fc79119e9085639c8ee10fca436c3fe8a5f05de1afc5468b1505de3b843f38741173e1c1ca368d870366085459547fd97fe18cc5fe8fb50fab13dc3d4473989de18947998c5719f6301c67a8cff0c6e170429c91470fce1c9c21a8ba92b16136c677456b8a0e575c283856b152e3b843f290db14be0bbc5468b1515151afe1778ee10fca436c6788b1519d51a862e08c668ad7141c0c68f33180e30045fd95f317fe3b8427087e70ad60b8c5b58af91c3205d4af98ee10fde1e845ff8f4b17f915ae60395f317fe201427b8bfc8a9b0bbc52f4507831a48345268a9714be063c34f854d091e147c28385090862176489c8db50bd1153617782812b8108560f68560831b140c10a854d0d4215ac0c686bf193e26ec2508f8709ee327235fc9cb091e13bc78d80f70d7e27444c08cb50a26109235fc92923762e820c6c2150ad60a04281854d0d4213bc31b869d031a3d042548b8f01ee1afc3ea418d8d3a0a04277818d091e3d044ea87d4831b1a747c388b309e606322b5c503042a15343508c370e72313c4d6856b09424fba39ccc3709de18dc34e8739091e3d045bf80f70faa09e435fc28f09e61afc39547398d3a13bc40284f3285e06360ba818c8d43315c65186a119ea1ce43c8c4a113b11ce6a18817b13b11a8662b8f41175203dc8dd454d842a140c350854d151257544e5454d8d420bfc28182150a9a18dc3c8873919362e3c43289ba8e731ce45ce82c71e3a3c7c9ce8b2903761ff24eac4f30f5d272e14091d28e730a043128f331606126c4ea873909ca109c4e54b038c6e3ccc2138cdb19ae53023c8c63719c62e8c43289d28d4308542a68c51189a30dc3c88c55189e435427087e716062dfca179471197205d42e380f70d412c0e7998b028f231e445f8849b13592fc631b8f33298213942138c4a8a9b315c67d854d19d12ed6170809709e205322a6cba90a9a170467f454d9e6633bc31b843709ba1d6c92c854d1769219624d8e9a842b301c6008be517e208545ff8929133108566038be5042a13bc5f8869d16e23d0425480f70faa13cc65a421596e23eec13d8bfb0c6618947998bfd10ca10dc469821524b13eee2e08c029c07) (ReplayFast.packedGroup 6 0x6269c1933881db16b4003864d04ee0cf40c482c9173e03b20c4c5ad04ee0cf42d285690312169400387eb05fe335c5fd82171b2a07fc1d28bc5077f0b8419341898d3a16b42738631014609c462e91210bb610c4a428371014206246da91d702d614cc8bb87b5091e31546aa433d923e0cf42d28cd71b2a2b0c5fd849d19b10cf60038277173e193416440eda4da20bc99380a30a7e191c7a091f101da0bfc9424277923e16b44fd8277000e123c213864708763d041df83970fa109de13b833c93f709dc4fd833d8b4a335c5d090d522822fc213bc5ad1652123c27789fb084e0cf413b49fb893a128c2d289fa9997193416484a904ed2ca65948bfa991b323479e4cb994b64c145234c8d8bee11525fed32f0d2116b648f85ac97e328945678203042d2e866658d7b16ca323440bc1f1102d16b62d68bf117fa2e8465c800715b230b265cc0070b4a301c56cc63704f203ec24d923a8b5b16b465c8ee10fce1cb456c4cd99dc21f9439b8c99147d335e0038a569973193400385a50319314699c8c2c8b5b32e42d6895295b32b6451f8aad283e257261bc5db0732165a594c0070c9a06342d2821715b228fc5678a2505de07c4a098ee095b3001c52685a514ad2b163368669162103be8d480ee9543014402a815092d313bc4124889a4b649b2383ca1d09c6137c5a545ad8936128c54440d1805a03420f2cad915aa2a8455d8ac51d1a2aba068c02b00420342077c1e50492089a003c007085603ba2cdc01d06ea3144417862f014644c430d86150c1e30da22dc889014106c6081938c81a3028c92d8ecf2261001e07781b10c5e028c068800706d23c04417861b0c2a183c594938c800f06c40778423000e340c1ae80d10366028c0858d9329d60ed4a7b94c108b617cc31a8735051a2f721dac3b52a8e2bcca2c870701f62f6c4b443b58c66551c2cd8af281a306c406880ee86bb0d7455584a112ad0d76249958881a3028c2b3856306da042c7674007836203bc9368649264e0ed405185ad0c9a001c29f859524da0d7420e9327188e18bc34f842f06e20bec0c2911b005238640688d6b221237ea003c2cd023e001a2cac6490bba07842ca43b5876a161c9614cbd96b6124ca2c4ca38b86290a637c69f05c60c546ad4c518146159c2b183751d9d068e30e81a2989b0e2c347856686c30d848984c018ace0d8477e41a38346158a5cfce3d01462be662e88c304c527b612482b2926710a420c80bc81df193404781b0800f14fc324862f014647d4221800701dd246677087f10eb21f9c3a082e90e0e24cc96648b38b860f24a2f4855931624a45c447a986b6543a139c6330cce32f20d8c1b104b610ac139464f8f5225745618a69125229f2139c1b104b6108c139833b0c9e1ea44ae8ac3153e1d3c27187ef0f4214740bd8a7c8f53167cabf8a6b12be24a453f464f8c9e167cabf84a112bd193e4ae84a11585147e284864f2afe147c3d4464f95861ea42498aac8b1327b428fc59f2afe124c55745098b1e22cc56141cd805a00840e64461803a0262139c273036210ac12d433b8a3e2b4a139c0a304e606c4327427384e606c412d833b1c3244042778508867706c412d8db106762b4c54f895d1586128427185888677167cabf851f1232163c42a895e84e706c4151825b04e61794211833b1c3205d4681846113db167cabf851f0faa2aea230cad30c663b843f787a10a3a2f445cf8d3486770a8c34f833b005205d4a758b6108c124662cf88938b92289a35aca9f0b962892327caf904b5163e2cf957f09c62a8219dc2a304ce3b843f3872d0676138c2708a988a3f167c56c4509895610ec9e8958522064f02230c6252a8e43ec565433b972655fc5e8870918fd0abe01681fc85470a8c2cf82a591262572139cec904da06c4051891904b727b432789ed151d085e1398a5e8363096c0d882170c920abc218841f054a314405b82fb053a0b7c27594250bca446c0c1860708c21652157c649042e096c0d880a30c62139c21382a505f60b7c49e829d0bca179c2c983d501410a96218841f06e1096e0d882170d3e19341528423083210a42fd8371016e0bec1578ca3097a1b6c12d81cb0b1e0614278802903063d7c6de91a11d25096e17d825a855f085c152841908520dc417d864903621a7c051893d030a00a464885e50142449c2c942a5821a085ca758c4d17f60cec35a8217189a0cec0d885fb0d3e1924051863108760b7c49e810523e23d9489c87f500520cac15283011f3e0aba0d8c21703621064214810d06e31a7c05193a884b7061470c41b1842e1a7c05183710862107c62881cb0362147c2848c011d0d06c6218841f18a2028c0c480bd22724f1417c81e104b635e40d882008a3f147c29482df254931460518c5d0bba02f417d8c5098ab028c62e85cd0bba553405e82e318a3062470c437186e2314410b94eb17f60cec35ac63319461ad2628c217021a313219dc69f0675313620e869f01462014600d139274d246608688048d0f52f451d44618562380219dc33b04e20b7400f891901a6577a1b8d365171e085c34f80a30d1e11841b8835f07d20fbcab685a3039606c410082df19224e3c3a993288363151c0d845a385ba2462230cb8f08c23d042038d7f0a1511867a08b8f042e1a7c32480a31afe168c78d868708c212341cc91390fea)))) (q (q (ReplayFast.packedGroup 6 0x1f9c8cd89030fe21d643d8933103661d04170937f170633e45c0454f800218dc32887e70f622fa41a385c1102e466c39686690a9e243416b8903146e2f2c51a40198c6e19443f387b126622fa48cd85c10fca1cdc3a0872d0cd2511ca31858f0031205e0008a7d0c6e19443f387b1102e466c2e0853926622fa40d983470b3629d245ec8bd1e5e4e7253acbe9068e18dc577890d14ee33e453a4aef94ea2f2c539481794fa2184998471d83e2173c38e44a9864e12a47974717994a0f2465746af8b8a170c58c45a585022df22c7c5c121aa1f94334863704f211f4a2344c38cd200043ad86370ca21f9439b87e723361d0439687b117d24cc42618ae926b22e0a261d46300310b5e00086370ca21fc43ac87e70e821cb416b84c30a2b2bbc9ac8b888987488c07b8f41098613164b993591369130e21c8c7f0fd6456a21cc81705ca456c5ab42d789de000431b86510fce1d043d886690b822fa42c7875b068e18042b582d715da4d645c342d780024a5428a8b8c808b16945734019808a3a5c29c86690c6e09e491181b91d7e3d4c19980e700321abc38b84390986131461a8e7b05ae08fc9694aff8bf60e8c7d949038b82240a56ac5cb09ca0d346464903920614e4a118acd8366289e1a3859a9407138c3ad454f8eb613642a749fb97b62c422a7d305068e153c7bc48fd817623f23dfc0c10f7d187e2498e5a84d70b84135425b84b6187a4fac60b1a3d1f7e06087de93c3037458749db8cf22fe21b0c54106c1271e03c8e5483ab10f40ea49a58cf60e6a4d0c62b18f9175e22f85d6882b189c20a497f80b647921e6c05d0799259e02d8c72871f13841c74153809a054a47ec0b51add1a561a6869491070b746a247e3819623f23e7c3fd15991cf631594768c9f03749ee46138cda49621b7c84f06dd18064b3935912fd16969ac8b808b373db4ad38c388b1f195c3f3872d0f6219a429c8f8117d11626a668d4a8a3f0004a758d032565131e1a8834f13b511f63128539221e1124300443f868e314a1dac4b526990cee00f89a116ea502460842b989ce2d0a0ffc27721ae343a0d8c2231f1d03b651e84931471007e21f849309422672000c01f000207fc0768423083a06c462e869f1922529c0f241b1803e03b400081b10856193c19d41e786d2159a0f2d0050141007e00380ed0e0e00064e381ff000e193400f80ed085607fc00080070c9a0b1415c81e506ba07fc17085e50b9a03b4003841d03fe542c27d82270366451c3f290db17fa32e20f2c1ff0002178c00380ed0856193416282b903ce0ed40d9835d000e0bfc32682c501da11f41db81e51886169465c43b581da10ac2b39103077607941ae90990ada429a15ccba10bc618bc003853f103e184c86c943e800307fc003864d0002007e1648b9e800303b4215800127aa001ca85833b0a3e13dc2c48ab88003001c07680010c8e0e5457f400181da07fc1da82e10002191c1ca801f0a8e54e200fd21905710006076842f000e0004247801e8003193400382c503fe0b8411381a701da15a4102839d13f60bfc2639071207a0f040008fac876b0b840038395076911f617f90452116429c2b7847d110514263058612898f001c4fd87ce876b4e642cb8547034e0ae2133d49b1a0e137c697421798da139462f41ff81da10ac076821703620ed44e394f704ce53ac0ff8007030257620d8c0a309de3c041b4859b0c3606c476743b581da10ac1ae83b4887f268424d8c10876b085c4e3800703fe542c68183b52a8e451c0d9945915e61f9c2b394090f060d1c218d38b12b1085e0ff833b01da10ac0ff864f01da085c218848f0e7a2d8427781ff000e028c16f837f087e269407b85091406001c2c787e3098e2f423f1c4a109c6277a2c7cb610cce18944fa86b317a23c3c63f45098b3e14244ba84a116b1142633385090b1e35a43f18bd28b1f128427189e08a13199c312871f1a421f9c5e9874f131910c60ff80ed084610c45b093d50a120bbc140858f153e138caa3458f8c4a167c2c78a2723ba2b52218c0072a162d84333843129811426534859f14d5085e076842b03fe0a8c2118509042d30266a0849b14112fee0038c2d0b3e30c24fac6250cce12844ef8a05116627d2501cd610942280a4d2c007134a1284612859f18452fc6334959f092635c25decd43092635b25d7cc25092630525d0c615023e45e489841ff800e03b40ff870789de2d0a263cbdf1a9a4a7c398872b0f3e4944383820303e24e0460594c31cf6131c60c443f88de464c21f4b438c8e0e54255843b0fa25612218c0070862138c52a4997aa6a2ef42728bae92d725ac4cb41ff81da10ac0ff4b29965230342728c109653138c2708c0883ff271c68181fe842f53ac5b0821683ff03b45a181fe95ff1794a3e859286ff02b405580af03160c1c2ec41ff938e2d84a7580ed0396085c2478007085e007a0c0c1ff1595007e1ca86470302568c30d90d90b32007c1bf8d50938f108c07649ab95fe551a4b5c9c712d6080c4d54aff96522bf42e08afe965317142e48c28950b1f84a418cc693f7001c2d28a8514e20b9452d45ad8b8a35ea2d2c007265d133e2ee85968863001c527433d9936133c461832a84ef191c9294217800e551ca60863714b507fe2498ab481db03b448f825a831b52acaef40ed923e03b4003864d0319) (q (ReplayFast.packedGroup 6 0x30a2033c0410032059403389ef2b5a124c21589fe82cb0064250849b094601040338ce5085634e2033c019008218dc2478001087613bc2368ebd1485010600c804100ce05944ce8497133210ac00f41658082019c3348019091e00040b282551336170c2478255133613bc78d897d01ee375426f899e82cb01040338019091e00044d1843b09de3c6c235816512f9019e00c84a30082019c00f842b1d29019e0008019091e010425184ef00ce209478d8b71180e03dca088be480cf006424784ef0002010425184a100ce3c6c07b856b068e06e45bb8c2d28222faa0dcd10f0f7218cc5bd416581ee0d1c3dc406798462ffc2e08b4327a2567461240418372059403386370032000413386530fce1f943a090db008209cc9ac894e84e725b44bd94170b9a173c68789748083006403381b904ce18dc00086530fce1d043d88669008209cc2e2875b089e2fa42624273800225cc620897a808300640b281b9000227ac020898484cf06e44e4806700024aa43f3874112d506e60b281b90032000426186370ca61f9439b87e70e5a126c25441b98032126c53b816583720594033863700320004326862509de0cec32987e70fd21cb40478835084203dc911898715e62d4c4c141b982ca019c00c81b90c6e000432987e70e5a123c2778f1b01ee099c911898a84cf18dc00086530fce1d040208600837325440b2c0670032000432684a309420b1c0b284c30ff20004334848f04aa2d6c627882509b21d6a0b2c2c70032128425180670c6e00040b284e71e82209407b86530fce1cb428341658cd2000458e82730b8a13643a840418c6e194c3f3872d2446360c3f2873704f23d4c02040678c6e0064247800100ce194c3f290db087205940dc8985193a264c719941709e617342e788e9131906e6000801900ce10e40b286370ca61fc43ac87e70e821cb4170946124463dd40d9937f136226bc4dc84510b86234a020c0410ca61f9c8cd86690c4a14e474b910f03721f740738333099231120b2c6370002194c3f3872d091e1934277833b0a3a20640b282671315059600081648a3b18c491180f72762185c9ce433b8c6e194c3f387b1091e0cec4c4849d087626042358369068e2fa44c5433b8c6e194c3f3872d091e0cea21cc6370002019c32987e50e6e1f9c3968019093610e426184a989522e0a261c6370ca61f9439b828105ca0a7a254c49b2446044c64c915918e110e600c84a30c6e000403386530fca1cdc3f3872d058e25a42818b170226488c14f828116fd0ceea689222858f13bc00c84a300021934163842b0e710b1e25086370ca61f9c39687b1091e10ec78d846b01ee0d1c9118be917a1019e32682c70032000419d8439137e124c4e182ff00ce3c7478f939c887319341638637087218c49ce82ff00ce3c7a21cc4ef138612744dd8825121a52e44e2433b8c6e0064000849b08720cec61d8cb70ca60bbc8e6433b80321284251864d09de0cec3fc827286770064251864d0e7210ac19d443984f2169219dc01909de128431b848f00022e5c61f8e711d763c6a139c825193d059635f910e8033006452c801912c2059419d80010c6e19443f887590fce1d04396801914865184514869314d9059600c8a430676000431b86510fe21d643f787a10fce1cb400c864d1eea5184a0f81b304e60b2c425816504ce34e4aa58d0884e7000431b86510fce1cb419d941f003219341658ab1000218dc32887e70e5a1fc43ac8f7505c212a456e8ac7159e09cc551433b9502006600c894d067600645258a15145e292448c8a5a8677130c00084390cae1fbc3d082e10032193416581652a0a099c2a7833b02f614722a7cb290a2b108c04744c38032193416580010cae1f9c8cd87b10cd2189452b85c10a724b8c5f481b3068e1c7c2cd8a4f1796138c46e8a4d14aa294425a88bc88730064525421792ae33e44aa404580ea45dc2fd956880330064406804482cb18bc79b939c808b00040b284390032193416584c3042e193416580010089085e000821689c304140818ece82cb059400086370ca21f9c396864d059613840d98c8128c22df457181f120c113860b280190c9a130c047858b0d5e147a261c019095f193416bc1e7011d059600080190c9a0b2c0b282d7087306cc6c18a3112963e9451e41658c9a0064170950504ce0004165843909e2011400080190c9a0b2c6c9802b07b6428438b863702c910e6170808f1b2603a47ab42d7842e023a133c4ef011e079c6c983690bc6071c4ea4217a14a0eec2b3416592a228cca0d8a78808b12f485240198032205c00086370ca21f9c3a08045042e14544c5864d0596099c5e888bd095e109c5d18bbf17620ddc1a68f2302ca4e72133c17b28622e2210bc0450032205c00086370ca21fc43ac87e70e821cb4a30821705ae109c31b86691672099ca2342d7972613144e5843918d9085ea3081b30cd20b847ba937f042e53a42e194a9283e277a022c019102e000431b86510fce1d0432682cb008a145417084a917b221545e840458032205c00086370ca21fc43ac87e50e6e1f9c3968669244603dc7a082d71eea0114a7485c3289e277c69282eb22b5011664c94ae8033000431b86510fce1ec499885c1102e1d04334854f0032163c95984c319f2138402284271725163e00088170a9e006400086370ca2) (ReplayFast.packedGroup 6 0xa223adc02d27f11c8e391898318d51a9694f88ed192d138632684e122d5089611286a488a34ba49d0814a85131a7c326854b03721ad48f58271064a0a2405d8c5d033611423a9d345160d1ad60e581b88baf42b42bc90508abb189c2e481bb21c5147e1a8898c898f171c1a9833b8c4a0cec2f785ed23ed12be4ef89eb069a274a226c4c7106910f62a588dc887310f43ed4301a20202843a9830102621ed2169c66b05a5107e33488b28797040c2eb429782ba0a5a0a9c35b02a50cae21d93c085f749ec0a8428985be062c164832a842f09e413d8a48837300042ae806703720bec10b8289154e0f2ca758acb15ba138c6ea92b31bb603dc199c48f1f110a262778d250ffa52bc1e58332842f0bec0dc821705110bee0dc844d05f62b7455382dd0f5a0c9c035875b15810bee17d81b9154e2ad456e940d0f6e1e242158dcd0a3d0bee0dc855d00ce34943fe83cb051210e426f8d54851315740dc80671a4a350427284ae842f2a9c55a861f159506e6226869f04e206e48a694a7083e02820dcc6b5089a157417d863300ce19340dc8a990512085a0dcd2a90fce1fb431986670b8e06e23f6c66715562a74350c4e50d41085e10b892e8d6b113417d8067158626044ae8a9f159e12842e19546842f219410b46a18b8e52922aec55d148d0c1e056830706511576000844d0d6a4aa43f682dd0d3e09c43508a42883f0b8c95187c285f7158413882dd0aba0a7412882fb083e0592350d2a30d411d6ea5386d987921b6235ac067147d15760c7864d08a30b2471e444d88a2157422686b5000e4d1451646b5889a291a28fc4e506a6574467c444d8aba1144003844d25a2287403386b5000e4b4428f8a228d6b001c9688a1d000e4b4495487e70f6210ac50d8bcb14511136228855d0eb61ad42e4800725521f9c33386250899194600392a90ca21f9a35ac55d08a228dc00392a90fce1ec421586b514691d6e00392a90fd2199c3128ae70b8e1d6c9078aec8eb72b9c00392a90fce1ec42158ae50d6b2f2c52146518cce2daa2aec0670aba2b4a257cd4114123024257455d88a2019c5b0800725521fa40338625153e2d4c55c44518002114403386250aba2d84393866725521f9c3ad8667144628745018a148abb194439342898c9a126c144445180ce332c35a8ab5145a2b4c5538a5b148e0d4c22892250ab91ad65b0866725521f9c3d886b5102e4b4451c8a37281a290a40bca1d1426287c27294a48d6b2a7c35a8aac901b0d4c1a78ce88d6b139435a475ba5a211362268a3c8e4f28b45699345148d19465618a9f0a3f138c35a44e18c9a4dec96895e0864b0b7c1924451945a2b4ca318a46864b0b24192412b8e4e1d6a033d327123e04ac4258d930216019a095c91f12d2159c40683470002340c22886570256147a261d36f256511462288cbd102e1d421bac61b09c24e321b1c37506c6130a27dc4ef003a04142f544af81f61942226ccb1146d0b5e164811e80cf193416b806686673754a6992b280cf00641998067183e4c9c4cf8b2900022bec48140678032019c199d32709f61582033c4af264e265c4cf8d0329d618dc00086250ca6240c9a587e728b2019c65e878312f20d1c2268332932f267c31b800115e64dbc4cb8750933f267c16f8018934f2d4c59b44fb98ba102427d499f8c5e4b1c7844651a5064f5c328499d81ae08ba4cdc2111fc526663258621055a0282101ca53157a2b04510820314c9264e5288ab5143e298c1018ab092f325e4a2c938b166a170c5a8488b911629da4c6c49727151ad6319866725521d443f386b516d637ca033c9fb17b6019a4c5d171019d262663283c918f5261e01280270a9126160d28e16836301440d8472389421c8a4c0c9812af524be5318a67125e2982481d2b312061d424c1c49b1365125668e8d0b092a27924c0c4db09c62a6a4bec0df086525e6a2c85cb0b8a4e2c68949759a760d4c68e496da1362bfc84a48c38b0e230c037496b90323372470c62711c1246664787ff0a9108ee11e823b209d230eaf382be9143228446149038c6a18dc5d748e98b8e19d246ed44d1a51230e69285cb16c922f62e385c9163121562729496906b27347a389d28adf15bc2b6904c904b1c545aa91b30efe49c240cc8191a7e0d341a88d2290330d3c1a88d0a902f199c5f847f9822e405a3eecd4914211d6e69a834d1a311cde1a7835116651c9e1a783511a090c1e05583068e2f273c4ec84f713a11afe0aa92870d151abea16802b07b5141e864850720dd13162628ada842f257410b89628d3b25b45a3849912f11a4e3498963093a256a349c4a3093e2b2219ec69f0679180619588c30649153e2a78e3c8b4b16942b7857321391696820856d2095163e2b0921918b9159602b837c8a9f47a457c451da0363f6c10690348a0f16cc86644c981b201d2262caa507922afa05dc0bb2491130e767915489533e7c9d295f488a318d43198bbc889f23c47b68247187910fe34e853288734e0c6ea4415959a2fa2199c3330e4d0cee32987e70fd21ec420a43338a6a1592163d341271603dc21f42b9a2ee3ea2139c539221e2b3499842678c9a14520dcc4e30ea105964258ec126aa02f2033c5c31609010633486252885006600c804100ce269c251849b0942300c60b8c271b62139c2b582b9181e20941a38c2f2892))) (q (ReplayFast.packedGroup 6 0x1d1c30981b30616361c12e81ed1cd90c3e18780f7253e1cac39692510eaa3d146c3430f89e2025c1708f85029e05d418745ad8be2380a121c629048515e68bb86d88a8b1aec344437586ea023a28cc63b05de380a284c62b0d65140e0c784eb05be1eb455085a289f718ac8f34225a77a2a841128817039d0e0607d8e6f0701089611281ca896b1ef410187ea88c7101c5ce445f8c6a3a2ca25444f80f637221c6cdad071a425c2bc903e88534a042ec41e395420722053c5ad16c9009e0108027284e029c0f180a1268e462c05d924304b237da0f1c021005600b41e282130dda1b3c1d085d0814f0084a13811f14be0084a13802d0852078c35b86150c1a113c95586ef268e029c30286c5224e1bb428182d10b3215cc138865503e22cb2227c021284e19ec33b802b004e00b42f492190d8a29345498a97151607c41778a1b0c0a08ac8c591bd1b6a46c43da41e38cee4adc50781e288530084a1385d0882f19d4a4487508827453c94f440d84f20bacab34333836606e218dc2ef08250856174859f1b9650549a287c3269e1ae40658159047e0852181c00725a1071e00088d2838b071c0e2802e85fb0b0c32282cc854f0bbc391888f054d0ad60c087dc8567258c4a78e0d12950a9e50882ef136d09bea0783da832f2a0c53782e915bd060e898854107b5054e12b82b30d520a9c28440eb80be01f41fb9220812708d49ad409182a20534075804880e70004036c20300231924008403780b2014c1cd40118022152c03682e102a600dc0dc869f04e20164977914d00d6174201bc06d006e1934166809105c218c49ce8617023e024c4248072812300dc0488153068e004432b87e70f622fa43f787a113020cec2e383231956346c4f18d2b02f614620a9c03726c90246277958680db152c0088b61006e01b404887a90cd2054c26f868682a70cec19992b2812328dc9a28a1c80db1934008854b039606e41669026806f00dc17082df027601b432682cd0a96072c8139017082e13840bd856b172501b6326803705be0b342a582e1039604ec33d82030c62118c23389fd00da409c8528fb30ff2138201bc103020a004410186310a9619340c1846301220b3401b830313fa073c10982030ad2409c0a989f50635054e85490a107f641849d9819714864d1438c40378c9a152c10180110306118c04882cd0c620414233834701ee13bc2ee8f3713fa377461e81cf00da409c8309077214a3ecc1038233032e032401b8edb1006128c3dc894a80db041403680730152054a048c103020a18c413785dd0bb602420c1cef70022080c2a5845f056a09bc17e8027016602d40c142fd8a96117c10182b50c9a004413782cd020a0c0c081863113fa0bf4017430398921b72137c103020a18c40dc91eb0396134c3ad81cf034224f462481df0b3a09bc6338d74856b18c410181050206117c008854b0bba176c04885db0bba152c0c18545072e0f641a2418388be13bc0c1840d096a319a0c1c1050c6224f4afa8c61223502460dc91eb0396134c3ad85a3223602443c840118022186c29a832503060c0c49e848f26c60d1c15a826b0366439432b42b5891e0ad42e49314856b123c9b08be91451060e2778427161654141a382e1101653ac27d8fb6802313bc2a5843b084e260c00891490306020c585834723d63db441c41839da618c4afa8202802318c421d854b13061884214841909de021487c912723624c1c101938d0056134c2278fb90b2a164c9dc85e1054e0ad4648908d030600442d7498388463b4c21480710ba125e62ed859c9073202c19d84fb89f64d1441c4977800218cc3a849498b82189c6ed94410e2a0d1c0d9879f0b350d9e1b3808e883f137c20f492f8c5251ea3e8c3950c8e1f42244c0010ca5120e24184890349240e0628df491bb01ac4ce80749167016c02f8fae913b2c7cab08b56913741041fe904690d3001c3e1458780da161c8c182be90cb3b7c96a822a9097042c92d437586d20dd489848358a82042c017482589ee455c9a0481b86d23baa40bd5cd2ab51ff63158a3e83e707cc356472583761c923f6c7ed1556137455b47ed89b63c1a2adc6270ab51f6e1748a5e8f53290c0dd8a288e4f25541a9895689c313844a442bd88ee0af2144c4ab06d60a222fac4ef020a3a0c9c6436b820a0dac9c6455b904a17d42fb92470ab513ee44e84db113513860dd894a882f152c4304093812613ea18dc71125c20afa00dc01b004e0df458540b9816e02e42ef42898f523982101c01f0031062e39687410d49007e000801f05120b7c101818b0d3e36fc8788ed306360d94037811f062e02842019284863715ec9b14203803e0a243268db105be080c434869f06fe36fc16bc06f05ad07ce0f986cc84070414abc401f851213c416f801f012e080c270831b06321cfc92e88f121e639cc0d084171c89138600f864d0592098a269c75b1351080e144801f012e13c48c382711c3239cc92e401f803e080a192c69f21dd007e3ed84d3003e0a2427882df0c9a1a7c19283170e4d007e32687230d62007c076828117ed0c9634f864d064a09b42704727884612f47978b3e89c30614144881b1265134e5218c33268a25dc5a288651621080e16f82890fb613c421184e10a961c9c9ef87930f061d04a75854b0e4e080c4c984dd09a62dac51147db884e) (q (ReplayFast.packedGroup 6 0x47ec06c8fa9207e410c00687be82774bf409d8071097904ee82280710cc222a206cc07101d2570a038c00d015601c406c903f0276410c198813d1aea544c823832b18ee495c38b432ba08e4104222800d208a0e7c167832b202505166999040827b036409d9043073a40fc1988445001a4f440a28fdb007e0f8c1aa875d0ec6473c3658d33196641041dc8fa8827701c40558403086604ec2559044827701c4201848f07ae00b40108a4081b343e406c83bd1f520e7403880ab13ba4104233904508d2015c821800d1d563ab4699833d0ede3f6c3659173199a179c81b40d980e202ac4ee84670866102482486610b2e16940008ad680e302ac06c90450276410499e836500ae440c3738071071a3ea209dc0d9267a0364822800d07de0fa47ed904322f20cf47d440d981b20f7c2228ead08ce04f409d8dbe827b40fc63b8fa9027a404a1d2c3a520910cf61d3831d866a0fdc97a8cb281b30f7c06c9013063a411499e917907de0d941f48fa91fb6410c019833d2082440c373838da0920ec40008a94867b0e9c19a83f725ea163218ec44518ee119c7d4903f027b0e340638039001a0194361874b1d8a044a06ccdb1001a036423383e9208a410c09e9047025e3ffc26689f3139e12741e989f6827b1a7c4f040d98bf63ea404ac00d207e41241d78952801b02ac75680d9202602547d4800d208a04540b18ff30af6192c09e831d03224b5c8b188a9087623f475a87f4863b3ab406c9013001a02547d49045022a3fcc09d8eab0a5504f67568eab0156036480980951f5200340b19045022a3fcc215819125ae04f476b419b8bca40da006c0951f52412400683a9022500360cd80d9202614bc0068fdb012a3ea401980c1067a110418e88ce888341242cb85a515210cf60068fdb012a3ea401980c101b2404c20487f5063b32141ef8dea833700347ed80951f5200cc06c901301560e741db83bb2092028c20e831d0bca066c81b903d046e3b6c1028209042240d4640901a863b40fc8209049073a00347ed80951f52412c1e8876f0d96321204ace2f01b2404c04a8527208e41148bc903f07ba0ee482490411ab21d9c3a587fb0aee3fcc337901a825b1fec809409581b2404c04a87fb1fe502568bc903f01b2404c05580f702c643fc96b846f012a19fc278812d208602142019139067904b6822800d1fb60f8c22091070929025607b80d9202602ac0b192d7001a053c07885ea801b036480981391fe604b41ef809507d60fbc821903f066200347d4917722220e741dc904520820fdc66a92f30eb9003609683eb20860f7c06c901302623ffc09c8ff301c605047558ead022a4114462865508f60c4c18e9047207a40dc1fc84cd046e0324006412d8d52036480981391fe604fc0a080ab1d563ab43558fa9022a00d482288cf208204b421984030812179c821904b209240dc2b68a0a825b036480981391fe61aac7d48115208a231423d9047119e058c03f90490d7e0c4418c904b0b4a321c096903c8d7f036480981391fe61aac7d48115208a233c82083bb207e0cbc824839d08f6226c0988fff0caa058c01a807901c601fc81b80c912ce07047288231165e1692355c6a901b2404c0988139027e05044ca854f21011aa606c901302723fcc2979045022a01ac7d4465582ba1ae2269d1eb09a5120e0748e8e83fb094c0fe411388fe410206cc0d91f5238bc06c8fa90156411408991fb1fe50f76055807481b3045c822847f00c2045c822847b113641040888ff301d2031c747903f24ae00e47268dac817f03a474780610d5502ae06980d91fb63ea405580bf1abd0e361d79048857b0ea4824420b8762412205fc6c3247a0e3482580d91f52034c7ed803301be40dc05f808907ba1f7c80d82051d4640d2055c0d91f52016c0698fdb006601dc06e901301be40dc05580a91d563ab408b81110caa41147f980e908fe11ec820889b208e0564241820b0d82497c8e787e3120636b41c3903d206a40fc19682bd035e015c017448381b23ea406e9013022e41140888ff308fe03a47479256871b1aa482286b90d52411424180df206e173406c8fa900b6034c7ed80dd202610040ac922b243a0e34355c47f24ad0e3623f838d20811aa605f80df01b2034c7ed80dd2026120c81f8fa900660eb42c686a90d8648f481b80ad0fbe022481a82051d3d1aa636286c28907037c81b823901b23ea402d80d31fb600cc03b80dd202602fc7558ead0d5241041ff86ab208a0e9c2c686c10d861f8c3d1923d207a05640aa90471ffe1afc07880a91bca192c15b848311f11b1691e90370d7f0f7480d46ab81ba404c35586bb82b21ae623d90468d571aa482083ff01be40dc11c80d91f52016c0698fdb006601dc06e9013017e02ac915925f12fe018c32a8ff302163a3a354c47f090e03647d480dd2026411408b80df206e08e402d80d31fb601dc05f90470a2610040ac8c208cab404c7d48111237e3fca2a1c54321ad192670a8e130d11186e30d8c5c83db053c0f68ea88c77502c047461b91e2246c92e46178d7e1aaa2f8c62f012e17c430b90f30c2a276c89846178cee13c41708f690a2917c62f8809709e20b8428a8f690e7e0d840509307084e56f22f8c5f104e249722f8d51104a631722ecc62b10020c2c33a817504ba1cd47c293e311e116be315866d0cea) (ReplayFast.packedGroup 6 0x10c72183550aa60f7c0d8901a808f01c4821807d02ae091404d8fa9066200fc7f984530086003491092e51cd61b943b092370df20d541ef83e31fb6011c4ca820502fa311481b8013225607dc81a409b80b60eb40639195017d022635c9045208e01c4821803f1fe602ac0b9840721d240d4044903f0086114c198809b1f52016c1d680c7017e1b0c92f874b06aa0f8c7ed807f1b6a412c22781550259026e01f8ff30d724114044903f08a6411c0389043001a02ac04d904b17ce36d47ed808107c6362c097c0e31ffd026e01f8089208e05cc055840721d21ae40ba809b0a3636e204dd035047e01c482185b30b9a00fc7f99045207e114c82483ab013641041dc8c9b08e6339204dc3d10ada3d82044c08b0d72411410580c7007e3fcc01a904702e602ac20390e90d7241142c686c3247a04bc7ed80890a3a026c824412f8d861b8c360927724be031c01f8ff3006a016c0b980ab080e43a481a82e300e2410c006807f10de36d42318db9040a412c92a8231206e07dc22781f91f3a004c0aa8c8881331f4c3f18720811b030c06382b91fb501c6097813b1fb604d4809803f1fe6026481f8043011a003403883df1c5e3ea492b813c82770fac09a9013011a0f540384135807e3fcc04c903f008602347558ead026a3f6c20183eb119e1f5c820839d078241240ae904b02760f420aec5e11c6104ee7d4800d0ede1b2c0344135811a38bc7d4803f1fe6026481f8043001a04bc92b813d07be529a097c47f0119026604c808d811a46c47ed408d811a04b69438ffe811b0234809812d208e05c409a86e5025d04d637e8134811b02347d4800d208a449c82083a719661b1c3a686c30e961b048e7803f1fe643e481f8453065e4aec9da84a71c860ffc2cf845e811b02341dc813a811b41040469045007e3fcc00680ab00de013481f846f10e102368209045007e3fcc006839d21f240fc824845302ba411c6ac87670ed61b8c3a6808d094e3ffc003917e82bb2784331846f000227c2096c03f1fe600ec822800d018605642898da502fe0f7c87c86fd207e4874096413b87aa3dc401f9045263a109c37388a8825b35641ea9040820f4ff4032409b811600fc7f9803b001a04f465987c707be1b0436191cf0dc6026c81b8059007e3fcc00685e52096041c49b904105da0cb400a93750439041e825855f21f2410c08390412b52440a083c33505d9026e102805904124b9c81a409987761dd420183e900e21f5c8094071a082100c0558eab1d5a041c0388fa907823344219904701363f6c023809880e3041c82080c702761b0436391cf0dfe0034055815d207e41241e8904b0bca1aec096903723f205f4038415d880600340558339077654bc21990470a1a4de209dc0c7007e3fcc01a9041001a0af40324107a08205d401f8ff3001a041c7d48035018e04ec37e925f00ca43e492b413b82ea41040838fa9018e00fc7f980351ffe0554201800d015605fc2868433073a0eec032903f0d82497c8e781351b5a05c444d41079ffe100c01f80ab0782334421990470a52041c7ed80471d2104be01f8ff301c600348228c45025d04d605591f9080600fc7f986f10e1604d481b933f04961e3209ac155015647e4096904b026a449c820413582aa01e402f83ff021104b6006824d04b240dc0be903c8137100c2868085007e3fcc055803b025a404c29781611cbe08c409d809b02be40f4128910d206a40dc1048089208a04d4368413ba08a01dc20180850276031481b8311221a412c81e868d0f9e04ba09dc3fd00be488409ad21d1ab204be87c903e825b01dc1fe805f001a02ac0ac80c3184208c40b491f8820f00fc7f9803b00ee0ff402f850d001a057408390450a5e404c06189471b42308437d82050462476438581ef07b60abc81a4107807e3fcc071800d21f240fc06ccd592a82311205fc0390b1901c60b5903c807f3ab47558071007e3f6c055804f013200fc7ed807102863aac756838881334e7404c408ba2f23ea201fc1071ffe04dc06c9013017e3ea401f903f00ae01c47558ead011614b4822408b81020304286800d0156022c0969041074e32cc36186c7247a1bfc0bf8d1702ae411c81e8407128236e481a87df206d04b61d98875011e24da045c03301823aac75683df0116149436990470dfe345a083c0d9202602fc7d48033018200fc81f80710a1a00344a386fd0df6497c91e8cb301160e741ef81070416411206cc0bf1f5200fc81f8071025e3ffc060805b0a1a0034293852f21f2411c8229043067a0a5c2669041046220ac2028186817f00fc8bc903e807f00fc06080c3025a3ea201fc03f208a01c4286800d015611ec82391fb1f5214bc809815902fe1bf492f80bf196500fe05580d906563ffc247803f00e2143400683ad027a1efc65983df20861b1c20186ff128e404c293857b0c960d041ea848c81b301c40558eab1d5a04bc09b901323f63ea42748525208d01c600680ab02760e7406c903f026a01c41ef83eb1fb600fc09e832ba3f63ea209eccb3018237aa038c13501b240fc038800d03061c9c4ae413581b240fc05591fb1f5200e4821813b073a003409a8fdb196603041f18dea826b04f4822847b208e410c00681351ffe13344ac413d815647ec06c848f02760f0c09e8fdb1f5240fc09c901309d2121c823413d8156))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc439580430ae21e7c9288bf50fe616e42de8d87018a0f8c12283fb02b648b20a4c2dd04e206320a2cf7b07463d9a09ec4e32add04ee78b8066826b1c244a5412faafa023a096c5b31485049609283f9080242fa092d0bb07f6430a089c5c5038d041e2f2907681d7290c2e78be281b3247445188ff11aa137c30940d19312325205bc42b266a023a032cbb717c601945e640b38b961aca055cb3d0b9e2cea04ec5a51ae5026e5178a150376295a04acd9d15a502368d38e7c811713844ae4089a34e409a038c43910b901a65218001221d019620f8a4280ab10dc163404789e20b8404b81ed1ed900fe1c588dc806749b4993890500b233b2018d327120a016419b85f106f1005e1748868801b17140f882810635000e01f8277006a0034aa2862f073a0a54085811f001601940198017000e034456b8573011229140388fdd1f4e3f8c387804723be00bc360803100aa01a4641800301f62aca044c10b006a019400b80d1038a3202038c03f001a005c003800b052a152c1ce80711f561c3c38687690b5501c600b80070a960e7441f40478c9612140d24017806600fc0058295001a0e747d98017008e3f9a019c00d023e00d4032810b0c9618bc0288ecf1b0a45f40e4956d034a2d9c242886f0785005e0068fb3007e00d4032800b052a152c1ce81a10442212c7f390950066321496f92650d821b0c83b90a123be1d2c11a81d7002e0d5c1ef818280cb00fc0058295001a0e74041807f01463f9c7d98047a0c227e4642403f806a00341ce819f007e15a41ca81ff1166011c040808300fe02140518fe71f664184850909b201a03048a883f7243a0aec846815b11f5011e317803f0a7e00d40cf81ff001a047c2218888807f00d49dd91850166067c4259131006a4eec8c280b3033e467441a805100aa02dc05695db085617a434f81911bf500d62c580672a8a079c5598aa515b6170c334842b1592258c22b8a44801b00342b3836d24c50036025926280170224023800b076640fa005c089073a00fc7f980651f5200d4006800b0d8601a2005c03f1fe6022c8228453001a01947d4807120860cc40448035073a002c809874b0dc60d541f18fdb026204bc622408b81120edc023408980ca3ea404a80472206101482480a3007e3fcc0328fa9006a002c8098071208601f400680ab02c6121c23f808b078e411c330823107f2022481e815f011a0c4481b80c912fd023681e9047209656a4346853f035634041018cfa8113011c20290490146002c80980710156049c93a92551525019602383b907b9011e005901300e2410c01f8ff3001a41041fb804722f240fc717904508de114c95d87672092198437189f1188a001c0708148808f41047d482bd007e3fcc03890432082002c809800d1d563ab418e8d331fb61dbc36595ed019238b481b400b801605640389043007e3fcc0068089207e010c04e8047011a0e741e083b71f524104063806524be03aa046c047011240fc0389043007e3fcc0468fdb07c64db491e809b02250236023808901b2410404693ab24ad036623f8046811b0274005815900e2410c046944501d5026e04e80712086002c1fc815900fa017c04692e4808f022481f803f1fe64114229809b08de011c00590450a2613cc0ba8ce109d610fa04dc071208601f4044903f00160fe40ac809d01363ea401f8ff308a60cc4006839d07720b3c820409d813a00fc7f98089207e010c0389043001a03647d48125025a11fc8209257020d04b67d4903f001600fc7f9800d208a144c22983ad13a239244e64125807e3fcc044903f008601c4821800b07f200341ce80650d821b1c8e7874d1b5a41041db90450a26437a06cc03f1fe60364071812c81b3049481b80d9206a08fca1940d9824a40dc1188089207e002c0389043007e3fcc00680830bca412c122903d02de16d482080d9208a4eac7ed83e320924db472c83d0824b02ac11b8233047240f481a904b0106049a044c08922f23ea4824808b87620ea40899044811302247ff808102d2022c0389043001600fc7f9800d0156016c01a80c700ca1b048e7840b046202f420281448113002c0389043007e3fcc26681250115002e82380712086002c1fb813c808f0eac824400b8016412c044903d208e02ac09a813b008e34f40b88e1e8277411c02f813c826b032c0cd40478016412c044903d02ae01c4821807d0f461be4006817d0335002e044903d02ae1ae48228071208601f401f8ff3048a002c81f80471fb600ec06181350116016c09d413d890e410209ac6b9208a411c24383a52081011e005903f208e02ac7558ead026a0e74203886f07de011a09ac089207a09140ab86b9208a01c4821807d007e3fcc09a8fa900b600d4063813ba32a163209ac00b207e411c0558eab1d5a101c43783ef077a011e17085250865002e044903d048a055c35c904500e2410c03e803f1fe600341a3845301363ea4023800b00be410409d8fdb026a11bc1dc88ee82770f8c6c5404780e2410c03e86b9208a022481e8157048a026c7d4803f1fe6011c09a8fdb01860f8c9fa92e4826b0e748bb404780e2410c03e86b9208a022481e8157048a026c7d4803f1fe6114c1a39047008e030c0658fdb206e412409a875d239e0f4482083b90a620fc480d856708e6219a09ac07120860cc401f8ff308a6) (ReplayFast.packedGroup 6 0xc7c06d409d92d2023c049c4ad0c96020433b913e81030b842778f6880e30204038946e810301c4049890d0101024e03894c6810302c403882870c32192c21d8631271a134c0ed8081000e06e416681ab030502060ed80b1087601c49c68105050e18c430c864b09a60b8427780ad050a1874083839b01262b5c07780810139041e142810683b710ec038847f1ddd041e44182cc81c753ac56b8d1522960192058c0ad05522ed2040c07f0c9610ec01783451cc24e34207847b01c501c60568287050a1864163807100fe00bc1b18081050a1d6c44140818c320b84040820b08d23da2040c081058e0a14143807100fe00bc30c83630eb60d6c19b835f0426187432582e10c620b34277809304b6131485040938b760b3c2c94081858e0a14143807100fe00bc30c836301020d6c170864d000e0b34049943709de0d6c1af90a51afe119c4c5409380e20b1c142828700fe00bc30c83630eb6001c1ad833722ee084c14a82e1040a01cc077800b204e3ecc84d90a10126076c08390a8810318641df4071850a0a1c05880710c320b4c96d836323d20202169c28505c20e6c16381ce80e30b8421d84ed00e2213c8f5839a81630b8423280ad08ce0542040c2870c320b841b180b1059a219404042c7850a0b8401b40ad815a18648a640ad8c320b84193869f0159038e21d83d907961232056c2e101c604e408680ac81c719fc17082c7021a04c4056c19101b602b407142cf9bba089a163c10d019d0aa6143810d22e1082e154820a857b45dc4ce806e8127032411a912501250aee2a0834481c734dc11540d9814612f445480e2810b214441380a300ce06cc3a8863501b1020605180850106020417a8813214109de8a5827b14dd000e13b82b1000500a60c28028857301ac3fd80908567489499042af84f20d4c22e429786fa014c117428980ba45a2140d17f237e043c230814684e74ef4884426389b211ac3f642598c4e1ff2128c0272235093677890f684870d441c0423b81f6090a0eec70914cd056e25c86970c1a4532091ca4300024cc2084c15908020422071d0a5052a02040418085202241bc15882ad20a642c4ae9819902b608ec7fc80e309fe048c28386f124ce4fc42b481dc84774294154808320de0ac4156823b0102574c03f8ff1004600947ca8295049a4424277843b22a611ac2af8e5c849b414c81887131f4508fe0038652847318dc3f4848882db18ac18586130cea09740d9874702da089a110c4db09ee54c20a4c5e3016e052210ec5c112ed071e6f48066826b04d4abe813b12ae13744ac413592c604ec339894b026a25744b080010a723d3c0d9808b12ca18cc954910f0fce1f941a3919b038e166c39341c7827619cc4a589a1129d04ee09a895d027625542e3821d12c6071c4b2421d8d2e4cd4aa2864312b6060c4ab8965027625545f68958841755c433f870483f30ba4187413b826a257409d85c112c104ee4b2813b12a204d44a7866712960ba430985d9011504ee4a5813512ba25842e0813b0116184c4a7413b826a025c09d850312b504ee09a895d12c214e43348949026a25744b085c10c4e00044b192f1129a25944ac8519129d04d605b8965043a088409d8697026a49b410585012262257c4b085cf0c72159c0d9818303f222d424787ed12ae11541a68955047243bc16142398582252c4a884bf129d088609a926d12b62584110895e826b256c10581f9091e1fb44ab8347026a14fc4af8961043a1154110c78121b6523c27b8958843b07e44ab843712b104d6105848f03f2255c218856303661e2c39a8135129d082e96d813a83f355f409dc20b02761a4c4b481828277082c4b1894b043a1f9c396813b0002252c4b1894f056648e40d980f726ce019a09dc63512be14fc0fc813a843b451c32b8637000e2532105c51512ae256c4b2896312aa2584746895883ff108c25e41f99bde253a0c6c4df031902fe1d680be83ef137470541ef8a8e2c0a0b5c67b0cf257340f18223201605ac96781cf0be21bd20f6c04b118506c6334847c83570e744b6419f892e2b520cdc62705a505961708164831b170cab14187873a1a72054c0a906fd060e0c18a73030e1f6c54b4183831a4bc40c1418d949a2a5c2a6818792a606345468183146a061c0cd8a8909de12b421d846d0ee603dc539956704f6297a0cdc187031a2a345458a35030654ac3c592f10eb2456c5394187952e06345468a35149a09e40c387ae831b4cd40c1418789ee2a2a0c1ca35031a06cc0c18a871526170c54a80011e66066c0c3418d83062a1c54985c3152a00040c6801900ce2a3c54b85390c6605cc88787e70fca0d1c2528a351342297a0cdd1ab151e138c05b8a8c831b28d454a8183037206cc52f80012b662a5a0c3c625082d060e54a8001152e060c0478a8e83072a5451a92a90fce466c3d88633268a286c549817d8b8209ca0b9c007255105be04b850282c3173c25f41498be20522018c03118ba10242f1869f05ba05840b7928502ba4c5a0b7c5e30be2052421791e9024e31720b0cc5d0812178c2a79131059218547be900502bb09c416e8e1902823e320a4cc5d08121a7c3fa81490e223862018c54f24da14fc1648905103e532c01841579c7a098c08f84f1062501563c1879300a9031621d8288808706ec29c85c504f607c438493f31c6a)) (q (ReplayFast.packedGroup 6 0x1fa40b988ea81c7238c0a187e70e82038a0a1c821019a128487a8657000e22c2068c62711d1033642f80cd01a2211c03c807b1082218c16c82e90e821d54429915b102104de26a88ca821f091c7ad410787d63d92071c8c1279e2232068c4eb01a223cc9438e2081a301f403b807b01a23884946918d1bc1034641d9597020e043c07d80e310da02dc068410f80f201ec09b8873021e231a09bc4eb2ae215ac0a1813721f2271a087d3f3037602dc42b410780ee01ec40a881d279e1d142b88bf5016e20c2068c07700f603ec10d80e311a1033606680d1020b12c48a240d1927e229c06889391d2e04143e540d1816e033606880cd128a034406688a7124a01e403e84d50f3604163a393cf11b503360828107019a01f403c810f09aa45142568914821f45143cd8747279e12b44634107a28a123c03c807d00f639dc8a18797068e1e7c0838a431d2e22ac44f85bf24da216a083c07d00f239dc3cd87470f2a1e14a9593cf103904168a28899105212b448480fb1196038e78993ce81a324d448b9145091e12b451e8aab105a03ec71240cda28a12b444b40c5895a451204ec3750fd9024e04e80cd018a17241018007268a28f4071834701a2024a071c203000e4d142e4833b01a3136c5e740cd818a152c06680d101c6349c27181050fce2cac6494105941a43d42508bfb0cad038e039809c81a3033404e80c500e635b2066d479018a02745dc94cf069e0d1c4868ba8818b031400f80070c66199c2e48751018a007c181809d147a05cc3f3919b09b62e1452184db0e3a01cc5e440c5818a080c18180cd147a136c5ca40cd8ca2080a062c0c5000e080a062c6330ca61f9486d85c90cce1d449688a3d09b62e14058c5110a1e4c3204ec203000e1fb42e49345147a234c5e184930985024e4698bcf0cd64acc247933c810318c425e88a91e5901c617c879080df0cdca5a4065804a0b84277806f1e823d5c026c02b00ca023c02684ef05c201bc0a581850056053c04b843b271a0094894810e80df10ec04982e1005613bc02685f500de01c407b8065004a3a8419382cb0032020417f87bd21163eb41d8908c812701c401280931d420bfa049c0711d42119c170802b09de013421d85f500de019401282cb011e1ce425a90851f5a0ebc8464081826a32846808cf3180a10345d3406fa23e01bc066814c80e30134012892d01421abc2bd8bb480cb020433b8642809b00948bf402b80560094383402b809a00ac7504059a5da08ba026c2e100560c9c0ad804d121a0da425580250876565407b801917ae33245038c2b1aca10346be404d921a0da40ad802505962f842558db108760134aca80f729be10f456b82ff0f7a038c032908904f60342026c025003100ae25580251b6219e49e894df01420bfc05d860d0876186430a89ad0fa2401462e4025887601c4012802b1b6212ac486835b009a0f6c05080590c96042c05882ad0b0d01360128631013a00ac486864b08763daa015c6310876192c038809d004a00ac0498053009902b60f6811e80a7096c1c585d0809b1d6c4c2402b89de00ac318864b004a10ec0d2809d295a073a015c025009a02b4012843b0cf202741c5811f00564be4155928508e100ae012843b0cf2013404e805300560e2c01686150c960b842ce8e4124323974115847107da03ba029c053015b185432580af03ea047c158897880a74c1c085838b01dd013633c843b072e013423f846a809b10ec0128679295a02741bd912707160fbc22d4025813a01c4325843b0c62014c026802500fe261c4d28620809b014c026890d06b610ec1b580c5020602b4049864b0c6200bc08291a903520b34340811e820b10ec026836b121a0d6c0628103005e02b42558db10c9618c4083926b021a0e4c1ea810523023b047364107809a36c44868fb108760dac1ad80c5020600bc05684ab012601c43258631021a04148c0864b2b724b54736410581620284af391fa818b12ac9b540ad8c6202b4325804d00e210ec029809d22a6261c06291810ac102b602684ab00e2192c21d86150cf226b4235810313d247ec0584053809a12ac6d880710c9610ec31888d90216014c30a89ad2a86266405080ef230647ea029c04d087618c44fe80c5013a1eca026c43b015a4e34082804d00a6077c2c74053809a041404e80ad087625c4029830507de168a029c37b00a61eb2082c0ad08764e3427782e1009a01c404e8093087618c4082822f22ee014c08386771f3e23c41bd4107ab961a22082c2e1013a18c4082917707da041c9a38688820f013404e805300e210ec31886771f3e025c1bd41058876013432586311b52091c61e8da90c2a4b846c0404d815a0274038864b087618c408381d5009a454c0828548809b02b404e80930099041e056843b271a02b404e809300e2041c026c25b0099041e32586311232454a026c2e1087619e42e88471009a0af2056c2e1240a0274038864b087618c408580ad08ce015c15e80b10ffe0dec0178105a3023db2058c0ef0672383a056c56b021a042c1709205013a024c038864b087618c42778eef020a11fc15e80b101de12a48a680ad05c20af409c938504b6426c0d590951f66428480b8039018e074a077c11f235a0282058c2e1057a15ac8d884ef021a192c170843b0c6202b66d4822f048e4a1c61e814d023e) (q (ReplayFast.packedGroup 6 0x2e0088009010e056406180630d8e1bfc0bf86c3247a4db42718d17253a1b243af87030dc61b048ef93a3007616c492f800b01fa040400a801301ce03943148077125e46cc42a86bd0f1e1e7c1f181c3016604dc104825f278625fc1fe84f901f20a7c14d863d03b103e68ef81d701f102ce0ac85b123be1d2493b805b1c6e438c47d83fd09f202cc17281f10e1e03e607c8173298216ac2c141738bde18d42d5858081f3169c29e92b30c7e43aa059c23d03f60bdc48985b703b217bc150400b82b2030c03186c70dfe05fc00580cd0012021c361923d26da138c94e86e30e961b043a493a3007616c4184925f00b618ac059871522761dec0b48137021205cc07c820d047a23ec309946109f20bda07cc62b0aba438c0da80f882e7138c102928f081608c4120815b9eb6038e80380e3207503e60ad801501f20d620adc01102b603fa0b4c0110c561c543bd80b32276030c01d821104be053c146840b01f209f41f2815b86961a8a066c0110012056406180630d8e1bfc0bf86c3247a4db4271929d0dc61b049d1803b0b62016c066821104be102c0a78077125e1a5439a877b07ca0d2c0ad80fd12ce09f4146415b81f2252a0a7c0ff020203940a1c62b10ee02ca066c00b007605642d880630d861b8c91e936d253a030c36386ff02fe138c00481370bca04240ac80c300c61b1c37f86c3247a4db41ef8d170d8200ec2d8925f000a05d4066814f07fa0fe40ad81431ff9056e0ad907d07aa41fa0adc10f252611fc83d414f8022016c14488fb2066038c80041098022056406180630d8e1bfc0bf86c1082200ec2d8870b1a5a0b9c27a897e819b00449d182050e02018c361923d26da0f7c36386ff1a2e056406186c1000a016c08482410512102c1fe80cd021e050e23f9002819b41f4066907e821f03c40b4859108fe3c0a084c0630d8e1bfc68b93a3040a00140ba80f726e2042437b90388213081438082291d4a05a4078859081c70ac48bf4009810e056406180630d8e1bfc68b86c10e9249dc01d85b10612497c9d1820500b6038c71b8009021e179478681430dee04220a1c01105120ff423f8f04821f1794334866d0cce3b3411e88fb05ee07ec1fe82950326066478281eb02110026334866d24ee081478c810f1dda083411e8e9d03f600240cc8ec681c719ac36a80872746081407182110412050c0a7815b1d4606843798f5482b73b549d08e22829f3a149d08e1c82873cec73f8ea31da1038e04381590186018c36386ff02fe1b0c91e936d09c64a7401d85b10286038c2f28f3a828705640618063274600ec2d8830d0eae1cec3aa871b0cd61b5404386c3247a4a74360879d23be0c240a185f90bda19ac333829f0e1e086470380a50a09050e08481431df64e847144143840a5152084cea70bca3b1a043c01102b2030c03186c70dfe05fc361923d26da138c94e86e30d821e7401d85b124be016c2008109100e091409b86670cd61412005c1590186018c36386ff02fe4e8c01d85b10016021a09bc30d0eb20c2c03b810081c73bd4126400b840a018c361923d253a4db4271825f01c63bd477890f7048208f400586f720a9038e1188309040a3d6a043c01102b2030c03186c70dfe05fc361923d26da0f7c68b86c100764e8c02d897f081610041fe84f50daa021c84c909f214e033619f819c810f0814043847f213a40242f2928d263101f60d781ad16cd01ee05b8d8e80870044021407981ee011a03bc6291b31015602a87a68023053c0a1815b120201e43f38779002201dc487407982b603340718309026e0062008c14f0286056c48085c7019a000403c807b0f621d0400883470aaa17f416d88d680231e4c03e87b102e6053c0a1815b1202033400080e30612006477588f51bda004442d407d8286056c480807900fa10d449084df09ad05ce0a7814302b6240406680e3061200640008093126221fc30f818482b7053c06680011d2e1f143f487a50cae2fa4247834702b63bdc0d2415b819a00040a78e970f8a1e945f4834701c60c2400c87e902e61f243cc807900fa15ac0ad4143829e03340718309003200040a18e970f8a1fa43d281730cae2fa42478347267a245424d8836834b01f403d87ed1e4d050e06680e3061200640a187e7026d050e3a08142830b0094487414f819a038c1848019029e01e403d894302e61f9c3a082d911ad053e06680e306120064000814f0f8a1fa40b9823f0cae24ec31a885b0352123c066940b04aa23dc24b8914829f033407183090032053c42d807900f606140d4893b02e606943f341a9819a038c18480190a7e4c9c2ca80cd000201f403d91d104de41b20c2c0cd01c60c2400c814f10b6061449d81a90fce05ca0d4c0e300f201ec0d2c74105b223420c2c0cd0c9a18ea0a7c07d00f614ec2df85bd127617142e188850be2241a09bc1731285038e0a780cd01c6061400f88b90c6e04dc2444185819a04dc0b98862829f04dc066818500024c9c0a74185836601e403d883b27e621020adc92b1cee24520a7c6530c6a216a09bc137029d01de03e80770b8e0f9a0a7c7e723361d040a78e970285053e44f93cf11a104de3f3879300f201f409b80b70fce1d049e78a3d0f2601e403e88ab09aa226209bc8df016e04dc533414394864f3c46b40e3819a006407180b711ca03344738e970f8a) (ReplayFast.packedGroup 6 0x53c31781cb000e3a6404f814f0c62022c2238a388117001c04f862f0116126c35a862d0c623e4c21381fe829f18b431781cb0c620b2473e91a70136022c00f8aad15b228fa0a4d19d049207a40a780070291053e04f862f0c5a469c1588e7c82930ac479a413f962a4a9c25f405589ee0152096c2e909ee19d47948e0304421d1c2f9812d05a904de16f8c9109de0114356413389ca08ea092c27b0361042e6e581750215043e27b916681e718cc079410b85d21a92084c497114903d658887a90e1103be4b985c5140902260e5808881b72fac5c48c7518da26d431b941a8173088c0dc405185be0bec8c340379726041a019d493052d00be65a8f41286d0086aa2803700661a5c01083151169008634b88b500a2106401b8051005e008488d8cc480a300dc01992f1005e09b48b68275016e35fc1404037805e00cc34b80b70266371c90380f50c8a036c89f84b3095a042c01b8ecf12fa300488480512b6d00de019802f02661a5c07a8645227e12cc626802103464d243178b6680671a5c3e086970a0200cc2788036806700bc01086971c5e17a420492fd00664bc401b80ef27e202e42b391311ad63b3c028930707e502e69f8862f07d20dcc8b7810b01723b3c2c840ef805e068c317926d264e14fc43783e906e6072422d847503dd00de017803724da4c9c256917a806712b40778033006d03be97e86970bd2150c32c802f034638bc31780ef24da14fc2cc886f07d2116c23a40ef8d2e4bf416185e9005e00842048cc5260e079201bc6970bd2102405b8dc30bbd0086010917d105e0d84411402f806e183c07f86970cba0b0c17080b72a0a00ba01bd57d0be244c434b917901fe18bc28092db1eba44b445a82c3021a03bc2c8402f821615042f181c5005e00dc2b3410783ba28f2080c63902c103fe0a491e9085e178c62e8423024e102434f82dd0c5e05742a240fd8cd6374207cc56f0bad03d634b82c3116902d6170803e80fb452c2ff876c80db000c3f380070c4a1c7c46987708007000c21380b501ea001c954807d000602dc32b8ac100da525407c8cdf0b0a33fc674819b18ad03e624b8d0d1a8e20346e7406d800e01b207ac003016e001c32b92a9151e128c50440b58856000a03ec23f0c6a001c9548003016e35dc215823f0c6a001c32b92a919fa4c4c24b93451a8600945b44003847e18d400386572552000c6b684a11419000e03e864d0006023a03ec0f5004a001c32b823f0c6a4aa405a849d01f201f45b480931aed03e65478093166102d66b3809316bd01f646c839500fa043440280b50a1503d6003865725520602056c7531705026630c80ad1d010046008809881e7004410a40f18022093a073c0110799039600881c081c7004489940e180221a9a067c0110dc1033600892e48187004491040b38022468a052c011233101f60f084ce809f168455d403ba28a197a016c4992aa5008e24c8242802b06ec2ad4013802608341088eca802739d41048e78800b01f42f2801509020ff41fc802308fe08140168299001e00ec002801308ee054a009c00507fa0fe4011847f005a081414c800f0076013c2cc8012809f0ff41fc8343004500ee6f88edd04123c0a016c20520e600b4751800f13364092016d073040a416c98c820700764092011c47f20f600b401180e101e603d4078900f09023dbc00282050c421c0483282091fd2034c4378127216642ac6dd90bd0de2497c71d402d88fe41ec016800508fe41ec7b7820508ee120402790650412081c7f4902900fe01448af404f890211dc002847f1ede0292016c02d000a11fc10284770902013c0fe9064809f00847b782050412081c7f4902910de0aec0e84015800a0fe400a909f1f0641fc0598fef00fe034c02781271fee42bc9db901902c604fc0a081310a561a2419080ce809f08140598fef10de013c7b280c3205e081c14c906a818703a499e9108816708141088209205e3a8c835408782c6333a00ac3fd07f2449c00a407d88020ff427983f9010e43e403e833f08fe42dc05983af219901f603e820509e610041fe83f9010e003c7f69069041a10041fe902d21f242d486283af0166503c0e640b387ea0f5c211818280fb10041fe80050166081406190c100fa0802061c205000a12142458fb8810f021c6c440b39f2e11fc7bf40a584a645d2043c47f0249018e1d781828077014408340098222002200ac205217241f400a8feb042208248158ea320cd0056102800e80272d9c07980b90b21002e2b480010b510026061803b02b24e8c03186c30d8e48f437186ff26da4a740bf84e30012002c00a83f90d2a04040a7862b041a004a00ac01100160e740668009010e056406180630d8e1bfc0bf850d0d8648f49b684e307be4a7437193a3007616c418486c1040a201c118825f026e0424144815b20f225f420290a907524272009c00900c61b0c91e929d02b2030c36386ff02fe4db427193a3007616c43fb800b073a0334043850d07be345c37186c123be1d24002805b07ea02941fe84f907f213d434a86d501fe040475b801301ce05a409b82f7016600540ec873d0a6a25f4803810f210502ce02d93a302b200ec2d880630d821b0c371923d26da4a7406186c70dfe05fc271800900160fe434a810102d20fd41ce80cd010e14341ef897d20f100561ce897d01c5)))) (q (q (ReplayFast.packedGroup 6 0x4601c8005006600443fd8e1080230014008803280730014019857701aa059c70f84f3007a00e4008c5230782004201ec5cd05164e1a01cc07f0d0a089c318828b1e163a4c771820712f62d2407d8af6806718c400286830d0a024200dc0050c0618248db40118c5a18c425e400b800a002c1e080050c6208b4074804880170204317862d0c6210ac21381831e6a0ddc79080011031002603f867d0bd10016004842b21960012004c00900360044213800a801300240c180330021006e00d800880670ec402b401b8c6218b44544011828a00260048dbd0022060c04a801b0c5e18c41f78376803718c4317837707be00245ea8d8d00fe369c3428d9b045e00f411a82331b3e1bdc6d14009800a121c004401188f20012005c1830c5e18c41bb806080130014316863100123dcc29084bc8013060c1d48f9308f60016301860900221234008800500be002421381830c5e18c41bb800a8013017c002818300220024005c09f0135002601c80110016001402f807f0d0618bc342863106ee0fbc19b83df00361594a498033043e03646fc8e11007a0024118864f1cc500e600880050306017c03f8f0b07623c52008c0050d0618bc342862d0c620454008837707de109c98881508023001402f847f00c2060a005c0050306017c317862d0c62002c7c8847f097a033c7bb400b800a060c02f83b11f350016008805f00fe19f4217800b077617a40028f111ec63e6c0648e3b0d9247bc03f8f1100723d3411b87d304d2399418488c4800b01fc33e85e907760edc247842f073a00e40028eff1e063be419783fd02be0e1c3b3921d23b2016c06380c11c96021c09c81311d96382471382d105e1016e0af805b00fe23ec0718ecb0562069a002c05b019200141fe80a31ece3d446d6815f046e022a051c3fd01463cfc6d681211c75028e1fe80c902be08dc07840058192016c7ac8f7b1e8638ec0af823724be386c00280c28017180c304848d00fe19f42f483b3085610bc008805f0072002c7888f631f363d3406482371c761b248f782690fa60c248688e6480730ab48dc81268017017c217842b00fe19f42f480bf076610740058f3f1df2394c7a880c91c76058c05186c9032210a48f78309046209a2005c05f085e10ac03f867d0bd202fc1ce815f01ae00e40058f0b019208dc76d800501c9002e03f867d0bd210ac217805f0d061a143168631001639a478a8163010e0ad40c889111dd20a9c18489d7079e3b0a005c05f007201fc33e85e9084610ac217839d0c5a18c4051800b1c96021c4eb82b501be3b2c75282a7027203045f9400b8072057c06482371c760394364875f001618bc3168631056a0a8c27c89750b55035e1d9807f0c5a18c488c8eff1ebe395c0518163010e275c0c882b51db23ac418482a7079d02fe1d9839d00fe031c05f91191dfe3d7c0518117024e4c8c79f91350d9102fe03f84e91e163e4c0518e3b024e1b2489a8f488023017c03f867d1de63cc406b8e4f022210bc0088f2d02920ecc79085e91e6a02fc05186c9024e47bc3e98f1c8293180c304848c802310bc03f8ef300b619f41db85e91e6a3c9405183fd024e004478e411180be18bc31881830222020421383771e420e8c23f8f24810318b4040411181ae1a0c33e862d0a66020206bc05f01ae2314796811103060e9c1d880571e4904460b180dd0856064206bc07f0d0a19f434186311222035c2f440cf8746109c1bb8f6280bf370403f8da70cfa18b431881451b7a11fc6db805f07fa052425e839d085e10741dd85e91b8a36cc0518dad024e1dbc6d7823702be033c0658d97118a058c597837104ae00040888d9e829318bc318842b084e060c1bb8095812a37120a2c07f1b4e1a143168631051636440749559221236341178d9b04221ac40c381298856060a071c07f02be038c06182371d49004e03f80131bc6375c1038dde822b18b4318852f097903660c1863102124dca02bc6830d0a19f40c1809f01b2015c1458648818301fc06480c11bc504462b98ad681bf01fc7048115026903663178631076621aa06bc07f0d0a19f4300406180c202540a2409f87620eb47b3409b9ebe0ebc7c94095812a4ddc6db409587420ea46d9409180d60242046c0070591022e3b780ce80ff022c04a860b011a180c04d82bf063e043403f86830c0e19f43168631249a16641cc847f090e14cc06c913881370234045807f0c0e180c18a809b1b56035c06f85988137022c18c8315011a01fc3038603013611fc2cc409b9c9e3cb408b8134811b025415880951e6a001c04f862f0c5a072c0464095813e022c13a939304da181c03f8af1022202f2045c08b013e312c31682c50c5e072c73e88610136568404a82eb1e39022e301860b0c5a022c12582492b71022e04f8f5a810718bc31882a5012625ba03fc62f013e022c041807f014647ac74c8ee91bfe08349f88881110e21ec2e78fa08117022c06b91fb1c5e053c04581490c06182c3168609025212342038db9227256e4162822c82a7469c702414f813e0446342862d021a0b2470040dfa3f611fc116408b8292022c316809f0c5e072c1c882cd234e037c301860b220a0afc00c408b8c5a18bc04f81cb04da1a0c3428631029e022c09a91a71b3639f48b68e3f0222045c0868e051d26120c4888e89126620144b5408b813e) (q (ReplayFast.packedGroup 6 0x13c1388081053a3acc464842d083601c4164408189764512027c4eb05be0114027818f04e2114414e404f89d6047c027407f8d3e00ea023c047296901e6384929f036601e2002c00504490186002939c80bf00144f6405b800a43ca027c0052241012600285e6808f00143ff403b800a1a2201bc0fd006d00ceacc8aac805f247c011402d800a52b40e840238032060c011802d005e007c0198c2d14122b646a04033803e32d401987e70f060b7c3338633007627ac4b9819f13be13c407794c10fda063c0008a0500c226d201dc633003e32d4008941b18264ce407b803b0faa2aaa01dc01f18260b7c01987e70e8213ac0c7814b023a1eec06d402f8046007c0c1803b094600bc4d180f70002376201dc03b003e008c023938318a1011e01d802d00460624273801f15fa0b7c0c78001185201845f5403b803e00b4a1b803b185a530c4d5403b803e008c0168011286e00cc3f387e90c4a00ec07e87d5014d00ee39694610e82359c5ab8a67210e1eec7c3820f098213ea019cee10f9900b600f8ad3005a007c3268033059250dc032864d03060ddc25e9091003604aa019c0050c9a0b242648156805b0004016816f031e0b7401980f71c7202e4759829d05c6374c2478c6e8067000401692a90fce1cb40b78023003e50445f58333052100b600f80051af613ac0c7939d1c32004402880bb084e0f642bc8d248047007c51f401b8faa004600d8a79007600cc0c180470022451425687ed009e008c010805b1a5e01245e3834d04f200b202dc011228a12b401d804f00b6171c560866700be2aa451d87251441017e019803b00220f7c023869b004609c405495de80b7011c0089145095a1fb4027803b091e00cc0118183183228f4555827901f60d3422e404f809e00448a284ad13cd013e01d84e50275011e0828010807700ec54d800500660044010869b05be008c2788cc5008a047c2e8804723e60944955831700be08940f94047802200840198183009e2ae201dc0c50021008e00892f114f2006e51d801b026a008c0bd8047158206ec3978a648047006c55b8135008e06ec01d8aa9004604a201dc0110d3213ac02381bb0b922b0425b805b00761914908403b802212dc373803b183a184429b88af1dde03dc1a395650525016e02d9462808f011c55b8a2100ca04d40bd8ac1155203ec2128a6480a7127c0c14047a66a004201cc2e902d900ceaa28010803700440108ab880232b040298abf00322afc008801b06062e1455f80110036024c55e80030fce1ec40038be92336044c7cc83e1084e2a6a00dcabd0022171455f8113003602dc04787ed06ea311c1b780848037004455e801b03e22afc0038053197650545e3401b957a00442e28abf00da00e4466809d18e9004655e8abf003600cc023803918ea299c2f88ba50021011e019801b05c22afc00187e70e821cb4003805300fe1c2494f81b301ee09ac0338cbb008e13ac085407f8066006c55e8abf00061f9486d800700a62f1c5ca85f1016e372c9868bad147a144c2e185108067006c1708abd157e000c3f3919b0f62001c319805302fa2fa41a38135006601fc5d68b9517965034494818317760ed451e407f957a2afc00187e70f62001c5f483470b8214e43a0872d0fca18cc27d89a109b2042c03f4033957a2afc00187e70f62001c5f483470b8218cc8cd801b02fa199c0408c5b1796060c03683b517bd006e584805316362af455f80030fca436c0038dcb002e4c342e685cf169e00cc28985110036343c0474033957e2d2c05b8033169902065c28c5b0d4231a203fc053157e270453b8ce7194d014e0028abf00fe020c2b480810a9609c434f808721e623c42118052810f01fc0418537157e007c0038ac10c6606e419190e68107021c55f807f003e000c3f387b1000e2b043338083037206cc9988d571a2601cc3508d308107020c55f807f003e000c3f3919b0f62001c560863302fa2af2043c083157e01fc00f80030fce466c3d88007158218cc5e480731776252c6738bad02fa290a041cabf00fe020600f8ac10067000c3f387b1000e152c34393310066048a03fcab9157e2b04000807f010256cc0d981b90b16023a040cabf1582000495487e701fe199c31280b7011e1a7c45f808116a2353443c8d12810303fc55f808f0d3e22fc05b8ac115d6263c089407f957e2b040008ab901fe18cc33380b7119a31e45338b0906ea17141c78c68808f2afc0008d5325525044ad987e701ee06cc3a080471a2216242e184fa80c34aa43f38741282223b49c0405f84e2186a02dc2eb0e561cb486d87550f5638ca02bc3510305012e3f887590fce1d04b0092cd09fa571a024c021183500f600081c722ca4d9a01cc0b718e900ce5a883031aa5006e3398667043a52ea008c00111a6170c62d400b9ac2024c5ac40098aea4e5a002c009000a1a14005862f0396012c722807f00d60162005c011001618b431893c91565004e07d81348023001434186850c620ae403f8685002208bc005862f0c5a054a008c06b0009002e00280110026002c1e08f928017002c316808c80270014aaf80328023004400284c9091e006a008c005006615dc06a85cd00fe1a1427981671c3e089c00893870a4e020a008c07f0d0a0014019857701aa059c70f82270c62004401c86df002500e64bd849b1691) (ReplayFast.packedGroup 6 0x294470403b84f609e40254029809e1a7c16e804d005222a425e803f0db6060c02d801100ee006c01b8a01001500a662e80b304e21a7c20e90051c320b74028803b005205046679298816747a4138869f18ba10bc20e85dd017a049c014400180022b42044c001011101ee000807a8163000413b40ad800203aa055c00115ad029600091a6814700040cb409f80024faa04ec00112d5026e0008b62812b00043de4093800254ca048c00129dd02360008d0a811700045db408780023472042c0011735020e0008b8a810300045bc407980022f0203bc001159101ce0008ade80e300045ae406d80022c92035c00116dd01a60008c6480cf0004589404b80022fba020c00117c500f60008a6e806f0004552403180022bd2017c0011455008e0008a44803f0004541401b80022aca005c00115b5001e2d081828007322c2e28b0c8003002c003800100062ab456984930035005e08780108007001c0008ad3000e00040058003004a289400b801989b6004200bc0070002044c5674003802e001c0008a6900061f9c396929f01ee13bcac280228007002c003874f12b90006133800b0a1a000c1ae80670366000ca75800b0a1a1fb400b80010cae1f9c396870914c229c431987510b8629b2001c9690032019c0d980170c9a00bc00187e70e5a1c244218374803319344278374802f193400b8019107a0dd200cc007147d005e0038a3f002e291c005850d01da3b843f494eb0fda18943598ca3146d005e523800b0a1a1fb42f88a130226290a005c00b002e00640038acf00061fa43128427153e170c0414019816e005e00580030fce1cb40038a3d1586005c53d801f14460064533810704f606cc01e87ed1596044c0254019800e2b0c00580030fce1cb400c401f800e2b0c00580030fce1cb42f8801980ce06cc0834017800e2b0c07f8ac71596001c561800b147a000c3f3872d1446299c384811303661fb401e80668017006400b800b147a288c52a8a671596085c17782390e863cac563400b816e002a00bc019000e005c0188ac2802f02dc03b400b8046108435a4007800e019400540078406007c00187e70f06005c01b81830022147c53b800702122aac0208d0d195a3162020c003124e1f9a003c01f00061f9c3c180370306004428f8a770016005c17087410e5a1fa4003862509d63ae45d58d0d0216316201bc42b0fda001c00b803711a62ad42638aa6806f17042e380171545007e00b81b900061f9c3d88007002e06cc998801f006e171c0354037802e342200fc1b3002e001c00187e7003e0d4c3d893310e5a048c3848c62803f1ec499893031485005e01b820300061f9c8cd801f0ce614e40058017000e3d3c0d987b1144e2fa201bc0170406000c3f387410e5a00dc005401f802e080c00187e70e821cb4005801f006f01e4536401f8406000c02087e6802f080c00187e723361ec4003800b1486048c2e085390829002e00b800b003e000c3f38007006e155c5214037802e002c00f80030fce1cb407a8a42802f0044005801f00061f9c2e0872d0fd2152c31280370016007c00380030fce1ec499881b3084e06e2005c54b010a1cb4101800700061f94005801700e201a42e0866516da2c4413d804b0e1101a600b800b29d60214312871f0fda01a45708b070d42109c58240698016021431294eb0e3e1fb40428203000e000c3f2800b002e01c4a7587b10856109c0c180690e6e2fa40364071a9d618943f08b2716022b8c5918a770e3e18cc09240178126021410180070aae109c034400b802e002c21380928017005c21380730406000c3f290db0fd2001c042854b00162b845718af70cca021c0588a3c8017152c3128071002203f453388ad001501c62a585c111262a145b6887d01e62c4200bc07300e2005c00840718406001c04280930aae01a200bc54b16c2080c00187e90c4a020475c807116822c14055801680db1cb42a5862504f61c2402588a100da22b40398b6880db2284036871e80e302140388b18810b1f9c001820280e301a445e854b00e201de215802280e3001c9a28ac516021a8453b8073115a2c82034c0850c4a01c4039894b011601a45c880771731022e3128bb917ba01dea2587e9010501a603b842b0c66060c1a7806880ef2b9c4488b8117660ba4a25859f2512533c6e5934f0f8606f40db817702f210ac20085cf0ba6060c02580cd06920a0c0704071810a28dc046863300e229dc1a9806880e3199c04587570eb21fa403b800300e22dca046cbc306a61394000833a8117080c003808b11a61394574408b800e000c46987e70fca13943d890db015a225498692cd002e372c200826104be056421580b303061d946f68bcb0ba9021e312871f11a64da2042c5c70b92109c573408396a60042040c0fd134d01c614a8309003101b65a084e5169101ae00880030fd218945a9806d09ba2a6202ec34d0305014602882df04e208bc035805105be09c411392e1045e23c410283090d9a047c35686b700ba08d40ca80710c2e491492080a50fb20bca038c309062e04c4050868b07b2550c9258e6707ea029202cc679073657340a6405180b2132c33c867705be15dc194806b00a1016608f80ff00e202848d8808105be028433c8059045650ac72e85ea810319e416f831f044605ac0a640718cf20b7c18b8450809f))) (q (ReplayFast.packedGroup 6 0x6a03ac2b1003501ce155801a80cf019c032402f805e0192038c0dd01a6051a00ec01d00ae01742a840158b920052037c00d06ed002e00582fc80db002c44e406b8016222a000d467000101a66f3800080cf002c46240658dce0002031d13f0001014e320800080a31a5c000404f80163302026c00b14f9012e00588448093002c53b4047801632a2022c00b1955010600589bc807f002c661403d80162a0201dc00b14fd00de0058a18806b002c669403380162972010c48f0cb6000200fc00b0586006e97e80008033006c000801915960084aa28ad30186015c00f880f002100c67b48000803310ac0138ad3084e291c00c8134805f12c40004029a66a000200fc5c115b9006655380190037003455a40198096171c099401780020084556400b800245140058017091e003409a801b198a2a6455380fb003200cc54e401b8002006400d8017026a00bc07d8021228a123c00f8c5d0b9a00441e4803109a22b0c27b8ad2803f00040178017026a03ec01484e507be00848a2848f003d006e000802f09ca005c00d813501f600841609145091e29641578ace806702fc008402f801a00bc00c87ec805f0004006801b00422ad433380170582294413c8033000200345588021155a0f7c62e85cd00224b64252802e806700cc0a18a1e8067005c00680328053000433885f90bee005ca039144804f0084000401f96c201f200dc8b7000100660828000802f00040068a39001645142588a3d25b2291c6628a43146e004427b8018801f5514000400b80024b6400080110cf64bc400785d100a2002c36b80c90d9e21bc87c830113b5003e000869b106601d4aaf83068017000430a92f10cf2183445d800b22620e0c013867b00a201140e586ed080a0f1488d92ab197d002e0008383002219ec33c91450d1e11e437683c50f6a0284ae692ab062e01440f18cbe8003003400d80010026002a000c00101261fb49f3803b008228f439487a10176005a005d3e7007600043f6809300161ca43c48a3d00f204d48da80108017024c00087ed007602c2000c427001610ac05b801f00520294000800f013a00da011c27f01cd007e011803f007a007c3f6803b0c2606cc01a80a4803f00f401d801f007e1fb404982e1014605b201fc01b00464f9c01d803f0e6a00f43368046807f01cc00f803d27ce00ec05b80010cda143494f870901f606ec01f8047809a19d201fc27b0eb21d1cb0092cd0efa571c0658155046609948d2817e8077004401d803f01b601a201fc03f0076036c046403f807600fc06d807b010d00fe045827b241204d201dc03b00021704005403b80760d9c19291308077022c023803f007617c4059806a808f17c4059806c807f17c4059806680770d9c31d800b0ace02ac0d9810080630d4c017c3c9031a1ddc61a402d801a1fb2015c0d90f0d009602e80c3271500661e4804e801b00c4276957d004a0034017825b0c8e006421d80651da600ec16582ff012a3c7c016802a8077242c05482d6806355f4006802500ca00c400080a501ad00c60248000805f019401281cb2afa0064164802f004a55f40148088805f0064abe82cb004a025417f80d5204500ae0529022804b04bc006d57d003210ec6d8802b0956009440d836919063c040f38c4704c603dc29a81b301560244049803b001900965c7957d015600ac052957d0056000429b84ab003210ec4869595068e03dc0059473001b002c04080310082020c056800c803300640108019004a0da4047402580322434060401989de006425691608033006407b8025001600bc2b58347008d00be000801901ee00bc0058539004a026c6d8803f026a008c037805303765174a39873300c60314375811a80df489c029c07100da019c42c806a805f006401280f7005e24341a3800b008f00040528037a8e6008a017c03f0032192c012843b014a072c16680991cfe00bc2b580a3008e0adc811402f8002008c0178037027a01da01fc03f121a006416f80250bf602940e586ad00fd00fe00c80250136040c042806f02ea009409a8be1000203dc0088093001614e401f8db100ee014c07e86e9023100fe1a38001019e00fa037c02505be00642338103087602bc086926b013e01bc8b8842f24dd027e012809e815f05c400c8103010a45c48c3850b004a02bc8c9809f9b620382042c2df004a15ac086818f10de45c40a64019813e55c421d8471068e3d0400c8001147a299c0dd80de803355c40498001013e10ecac2802501c2021400c956e810b2f840208083010a02e400840e18d3e02940e5813681bf09ec71a800a813f55c4012803100ce09ec21d8471068e0004005809f1c69036e2e1800a806b00d404740bb947a264403c405589b6030c02a404f80ba07dc757818c807718ac01d8dfc8093012c01b401d817612ba007c4eb01ee063c16f814b009e145cb03800f003a036c02491bd0141036e0c784eb01ee145c0279607003a0b7c0a591bd053903663bd818c81af008c0058e3504f600f206ac0650149033e26d84df010d03361c2818281930e840c140c78932060a062c3ab0305030e24881828133183404c405985c20162060c021011d02fe26e88248177152c22640b985d2199c04584db0b5a04b2045c00b0b8a170c2e08031011617c400040b38b8a002a026c4dd0021012e1a78182807f) (q (ReplayFast.packedGroup 5 0xbc0004005800e0004005806700a601cc008800500de004c03080b50d9e0174006803318bd001617084f10056025c00280588027000400f80150bb617740098d7f02c9005600d897d00ea30da009cd7f000217742ed80370366002c00884dd05c248bc0038065091e01cc05e8071023a004c02e955722860f2450240139a4a346431180be800f01cc005805700020194247801300224e2c3c2843709ba53ac014801900fa21542e08019158e001c55140138016015c0008065091e01cc009807f0029004e03f800100ca123c005805700e6285c13d801308b9002e00c8021001201cc018800b0072005c00881f909be009200bc03b2b6a005a005c5c1001601f489d8039006a4a7c02185af002d00060008023026a004403980fb018e00046ae8a6a801b003400e403b801a566201bc00d04e50016028800d000900d6006806a80670144034402b80a2016a012c00d1531008e0068aae804300345564017801a287a005c00d109900260288009009a01cc005805300ce018c247803d009600cc13d801701ee010c7c28036802f0034024807b00521fb422e400b800200ea004c00f00520034026804900ae0004004804f008e0194247803f002200ac9c54009801a01340248057001200343f6804900e601142e0823b00810026026800d0092015c008800d0092030c3f680250f0e1dec0c689230069001e02a80108003006400080730c7200240038027026a03ec005869110121cb494f8a688017009c02682e914d1001e0068017000300340038001003201cc3158a990022107c5584007801a00640048639000201240398a6303f2566425f4001801a01cc09a800b003e03ec01080230ce61fb4000800700ae4c843db878900ee17fc22c402380e604d400c8079001e03ec00486390a6e001c02b80c725d61e1c3c0877f0f1e436c2ac857d0afe06fc066845d00461a4203ec6670a1101de02b845901021172039c029001a28e40078a3d01861fb400c8027147e015c491801080bf01f42fb85f9241500e60068a628063003455840098b9e18e42e68083001229b45218027159e014401887a9027d00c61718027159e014433382e1061e17a4551825d2396171c18680390eaa13640c540098b9a173c041801f0012290c0138acf0cce01dc12e8a6d05d22c5496680f90f521d641c182e1061e2f140188aa309b20342004ca43004e096402880730bd215a40138acf0a6e0024536825d0c7215a433382e904f64b3430287552b56017a041c5cf00790206339844b08920acc147407f801a00a43f6407b801a003c02b804880f30a5400f40778b9a006e02885e88017002c00d405f80be) (ReplayFast.packedGroup 1 0x1e009c03980090002002c032848f000e0014006802d026a03ec02f80a7000609ec17484250826559c6b1806c801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38310 : (runProg 6 (evenMask 217) (s38310,get4 s38310 0) p38310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h75 h76 h78 h84 h90 h93 h104 h107 h109 h116 h117 h118 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s38310 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,Z7332,(R u1 Z3 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4887 u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z5448,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2948 57),Z6098,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4240 u117 117),(R Z7728 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 (R u75 Z2225 75) 107),(R Z5567 u93 93),(R u107 (R u75 Z2225 75) 107),(R u107 (R u75 Z2225 75) 107)⟩,⟨(R u126 Z3203 126),(R Z6364 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4539 u117 117),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5222 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2425,(R Z5707 u127 127),Z2425,Z2425⟩,⟨Z3488,Z6504,Z3488,Z3488⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4787 u76 76) u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1764,(R (R Z5329 u90 90) u93 93),Z1764,Z1764⟩,⟨Z2636,(R (R Z5871 u117 117) u127 127),Z2636,Z2636⟩,⟨Z3707,Z6652,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3999 u76 76),(R Z7520 u116 116),(R u65 Z23 65)⟩,⟨Z1108,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1108,Z1108⟩,⟨(R u104 Z2067 104),(R (R Z5487 u109 109) u127 127),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2964 121),Z6244,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4292 u90 90),(R (R Z7757 u28 28) u116 116),(R u7 Z314 7)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5143 u20 20) u84 84),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2261,Z5596,Z2261,Z2261⟩,⟨(R u126 Z3306 126),Z6402,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z618,(R (R Z4635 u109 109) u117 117),Z618,Z618⟩,⟨Z1651,Z5242,Z1651,Z1651⟩,⟨(R u104 Z2485 104),(R Z5739 u117 117),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3545,(R Z6538 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z843 65),(R Z4806 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R Z5356 u90 90),Z1821,Z1821⟩,⟨Z2669,Z5980,Z2669,Z2669⟩,⟨Z3755,(R Z6710 u116 116),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z7590 u28 28),(R u1 Z43 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5515 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3046 121),Z6296,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4371 u93 93),Z7829,(R u7 Z335 7)⟩,⟨Z1427,(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),Z1427,Z1427⟩,⟨Z2299,Z5633,Z2299,Z2299⟩,⟨Z3351,Z6440,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z693 78),(R Z4716 u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1703 65),(R Z5267 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R Z5778 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,Z6572,Z3591,Z3591⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4830 u76 76) u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1862 104),(R Z5380 u90 90),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u62 Z2777 62),Z6018,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3801,(R Z6891 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4184 u20 20) u84 84),(R (R Z7650 u28 28) u116 116),Z141⟩,⟨Z1196,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1196,Z1196⟩,⟨Z2167,(R Z5537 u93 93),Z2167,Z2167⟩,⟨(R Z3121 u116 116),Z6328,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z387,(R (R Z4420 u93 93) u127 127),Z387,Z387⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5194 u90 90) u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 Z2360 62),Z5665,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3390,Z6472,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,(R Z5299 u117 117),Z1744,Z1744⟩,⟨(R (R Z2607 u116 116) u118 118),Z5838,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3635,Z6616,Z3635,Z3635⟩⟩,⟨⟨Z961,(R Z4854 u76 76),Z961,Z961⟩,⟨Z1929,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1929,Z1929⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6056,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,⟨Z3850,(R Z6990 u116 116),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R Z7355 u28 28),(R u1 Z7 1)⟩,⟨Z1079,(R (R Z4893 u76 76) u127 127),Z1079,Z1079⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5454,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2952 121),Z6126,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4256 u90 90),(R Z7735 u28 28),(R Z268 u14 14)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5128 u20 20) u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 (R u75 Z2234 75) 107),(R Z5572 u93 93),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6370,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u75 Z531 75),(R Z4559 u109 109),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1606,(R (R Z5227 u93 93) u109 109),Z1606,Z1606⟩,⟨(R u107 Z2434 107),(R Z5713 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3501,Z6512,Z3501,Z3501⟩⟩,⟨⟨Z794,(R (R Z4792 u76 76) u90 90),Z794,Z794⟩,⟨Z1788,(R (R Z5334 u90 90) u93 93),Z1788,Z1788⟩,⟨Z2655,Z5930,Z2655,Z2655⟩,⟨Z3713,(R Z6666 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4019 u76 76) u109 109),Z7546,(R u65 Z31 65)⟩,⟨(R Z1125 u118 118),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5495 u117 117),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6251,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4308 u90 90),(R (R Z7768 u28 28) u116 116),(R u71 Z318 71)⟩,⟨(R u75 Z1370 75),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u107 Z2269 107),Z5601,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3320,Z6408,Z3320,Z3320⟩⟩,⟨⟨Z625,(R (R Z4645 u109 109) u127 127),Z625,Z625⟩,⟨Z1656,Z5248,Z1656,Z1656⟩,⟨(R u104 Z2491 104),(R Z5748 u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3550,(R Z6546 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4812 u76 76) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,(R (R Z5362 u90 90) u127 127),Z1828,Z1828⟩,⟨(R (R Z2691 u20 20) u56 56),Z5988,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3760,(R Z6808 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4140 u20 20) u84 84),(R (R Z7595 u28 28) u116 116),(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2141,(R (R Z5520 u93 93) u127 127),Z2141,Z2141⟩,⟨(R u121 Z3059 121),Z6304,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4384 u93 93),(R Z7838 u116 116),(R u7 Z340 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5176 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2306,Z5641,Z2306,Z2306⟩,⟨Z3357,Z6448,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1715,(R Z5276 u127 127),Z1715,Z1715⟩,⟨(R Z2556 u117 117),(R Z5788 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3606,Z6586,Z3606,Z3606⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4837 u76 76) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5392 u90 90) u109 109),Z1879,Z1879⟩,⟨(R u62 Z2790 62),Z6028,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3808,Z6895,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4196,Z7672,(R Z165 u20 20)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2180,(R (R Z5543 u93 93) u109 109),Z2180,Z2180⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6342 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4464,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1557,(R Z5198 u90 90),Z1557,Z1557⟩,⟨(R u126 Z2388 126),(R Z5671 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3434,(R Z6486 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z4770 u76 76) u93 93),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1752,(R Z5306 u127 127),Z1752,Z1752⟩,⟨Z2613,(R Z5843 u117 117),Z2613,Z2613⟩,⟨Z3645,(R Z6624 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z4861 u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u104 Z1951 104),(R Z5424 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6066,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z3860,Z7016,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7393 u116 116),(R u1 Z14 1)⟩,⟨Z1088,(R (R Z4903 u76 76) u127 127),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z5466,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6154,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4269 u90 90),(R Z7744 u28 28),(R u78 Z287 78)⟩,⟨(R Z1312 u28 28),(R (R Z5133 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2253,(R Z5579 u93 93),Z2253,Z2253⟩,⟨(R Z3233 u64 64),Z6380,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z557,(R Z4576 u117 117),Z557,Z557⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5231 u93 93) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2458,(R Z5726 u109 109),Z2458,Z2458⟩,⟨Z3519,Z6522,Z3519,Z3519⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4797 u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1794,(R Z5341 u90 90),Z1794,Z1794⟩,⟨Z2659,Z5958,Z2659,Z2659⟩,⟨Z3733,Z6690,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4027 u76 76),(R Z7562 u116 116),Z35⟩,⟨Z1129,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5502 u127 127),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6264,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4319,(R Z7792 u116 116),(R u71 Z324 71)⟩,⟨(R u75 Z1375 75),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u107 Z2274 107),Z5610,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3324,Z6418,Z3324,Z3324⟩⟩,⟨⟨(R u78 Z680 78),(R Z4659 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1666 1),(R Z5257 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2500 104),(R (R Z5764 u109 109) u117 117),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3568,(R Z6558 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z859,(R (R Z4816 u76 76) u93 93),Z859,Z859⟩,⟨Z1838,(R Z5367 u90 90),Z1838,Z1838⟩,⟨Z2732,Z5996,Z2732,Z2732⟩,⟨Z3776,(R Z6844 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z7603 u116 116),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R (R Z5092 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2149,(R Z5526 u93 93),Z2149,Z2149⟩,⟨(R Z3092 u64 64),(R Z6312 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4399 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R (R Z5181 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2316,(R Z5648 u117 117),Z2316,Z2316⟩,⟨Z3375,(R Z6455 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z704 78),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1726,(R (R Z5288 u109 109) u117 117),Z1726,Z1726⟩,⟨Z2572,(R (R Z5822 u109 109) u127 127),Z2572,Z2572⟩,⟨Z3613,(R Z6594 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z915 u90 90),(R Z4842 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1894,(R Z5397 u90 90),Z1894,Z1894⟩,⟨Z2839,Z6040,Z2839,Z2839⟩,⟨Z3821,Z6900,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4208,(R Z7688 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨(R u120 Z1223 120),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2187,(R (R Z5550 u93 93) u127 127),Z2187,Z2187⟩,⟨(R u62 Z3182 62),Z6350,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4484 u109 109),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1574,(R Z5203 u90 90),Z1574,Z1574⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5687,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3445,(R Z6493 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z4777 u76 76),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1756,(R Z5315 u90 90),Z1756,Z1756⟩,⟨Z2622,(R (R Z5849 u117 117) u127 127),Z2622,Z2622⟩,⟨Z3663,Z6632,Z3663,Z3663⟩⟩,⟨⟨Z1032,(R Z4866 u76 76),Z1032,Z1032⟩,⟨(R u104 Z1965 104),Z5431,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2940 57),Z6074,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3864,(R Z7032 u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3988 u76 76) u90 90),Z7475,(R u1 Z18 1)⟩,⟨(R Z1098 u30 30),(R (R Z5060 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5481 u109 109),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2960 121),Z6236,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z296,(R (R Z4283 u90 90) u109 109),(R Z7750 u28 28),Z296⟩,⟨Z1359,(R (R Z5138 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2257,(R (R Z5586 u93 93) u127 127),Z2257,Z2257⟩,⟨(R u126 Z3302 126),(R Z6394 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z4624 u109 109),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1640,Z5236,Z1640,Z1640⟩,⟨(R Z2477 u64 64),Z5732,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3525,Z6531,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z823 1),(R Z4801 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1808 107),(R Z5347 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2663 u116 116),Z5972,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3739,Z6700,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4124 u20 20) u84 84),Z7584,(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2105 u43 43),(R Z5510 u93 93),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3029 57),Z6284,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4347,Z7819,(R u71 Z331 71)⟩,⟨(R u75 Z1381 75),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2282,(R Z5625 u109 109),Z2282,Z2282⟩,⟨Z3333,Z6426,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z689 78),Z4687,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1692 65),Z5262,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),(R Z5770 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R Z6566 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z873,(R (R (R Z4825 u76 76) u93 93) u127 127),Z873,Z873⟩,⟨(R u104 Z1851 104),(R (R Z5372 u90 90) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2741,Z6004,Z2741,Z2741⟩,⟨Z3783,Z6887,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4168 u20 20) u84 84),(R Z7644 u28 28),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2160,(R Z5532 u93 93),Z2160,Z2160⟩,⟨Z3107,Z6320,Z3107,Z3107⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4408 u93 93) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1471 u30 30),(R (R (R Z5186 u20 20) u84 84) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2348,Z5657,Z2348,Z2348⟩,⟨Z3384,Z6462,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1736,Z5293,Z1736,Z1736⟩,⟨Z2584,(R (R Z5831 u109 109) u127 127),Z2584,Z2584⟩,⟨Z3619,Z6602,Z3619,Z3619⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4848 u76 76) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5407 u90 90) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2850 u56 56),Z6048,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3830,(R Z6957 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4228,(R Z7696 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2220 107),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3198 126),Z6358,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z450,Z4516,Z450,Z450⟩,⟨Z1584,Z5210,Z1584,Z1584⟩,⟨Z2409,Z5696,Z2409,Z2409⟩,⟨Z3469,Z6498,Z3469,Z3469⟩⟩,⟨⟨Z775,(R Z4782 u76 76),Z775,Z775⟩,⟨Z1760,(R Z5325 u90 90),Z1760,Z1760⟩,⟨Z2632,(R Z5858 u117 117),Z2632,Z2632⟩,⟨Z3672,Z6644,Z3672,Z3672⟩⟩,⟨⟨Z1047,(R (R (R Z4882 u76 76) u109 109) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1992 7),Z5441,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),Z6086,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3874,(R Z7168 u116 116),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,Z7346,(R u1 Z4 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4889 u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5450 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2949 121),Z6100,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4248,Z7729,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1254 57),(R (R Z5125 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R (R Z5568 u93 93) u117 117),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 Z3205 126),Z6366,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4540 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5223 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2426 u43 43),(R Z5709 u109 109),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3489,Z6506,Z3489,Z3489⟩⟩,⟨⟨Z783,(R (R Z4788 u76 76) u90 90),Z783,Z783⟩,⟨Z1765,(R (R Z5330 u90 90) u93 93),Z1765,Z1765⟩,⟨Z2638,Z5890,Z2638,Z2638⟩,⟨Z3708,Z6658,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4004 u76 76),(R Z7522 u28 28),(R u65 Z28 65)⟩,⟨Z1114,(R (R Z5066 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5488,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z2965,Z6247,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z315 7),(R Z4296 u90 90),(R Z7763 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1366 u11 11) u28 28),(R (R (R Z5144 u20 20) u84 84) u117 117),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨Z2262,(R Z5597 u127 127),Z2262,Z2262⟩,⟨Z3317,Z6404,Z3317,Z3317⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4636 u109 109) u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1652,(R Z5243 u117 117),Z1652,Z1652⟩,⟨Z2487,Z5741,Z2487,Z2487⟩,⟨Z3546,(R Z6540 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z845 65),(R Z4807 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z5357 u90 90),Z1822,Z1822⟩,⟨Z2674,Z5982,Z2674,Z2674⟩,⟨Z3756,(R Z6712 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7591 u28 28),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5516 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6298,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4376 u93 93),Z7831,(R u7 Z336 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5172 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2300,(R Z5634 u117 117),Z2300,Z2300⟩,⟨Z3352,(R Z6442 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4719 u117 117) u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1704 65),Z5270,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R Z5782 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,Z6574,Z3593,Z3593⟩⟩,⟨⟨(R Z888 u20 20),(R Z4831 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1868 u116 116),(R (R Z5381 u90 90) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 Z2780 62),Z6020,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3803,Z6892,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7654,(R Z162 u20 20)⟩,⟨(R Z1203 u20 20),(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2171,(R (R Z5538 u93 93) u117 117),Z2171,Z2171⟩,⟨(R Z3123 u116 116),Z6334,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4443,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R Z5195 u90 90),Z1553,Z1553⟩,⟨(R u62 Z2362 62),Z5666,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3413,Z6478,Z3413,Z3413⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1746,Z5301,Z1746,Z1746⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5839 u117 117),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3641,Z6618,Z3641,Z3641⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z4855 u76 76) u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1931,(R (R Z5417 u90 90) u127 127),Z1931,Z1931⟩,⟨(R u120 Z2913 120),Z6058,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3854,(R Z6994 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R Z7358 u28 28),(R u1 Z9 1)⟩,⟨Z1080,(R Z4896 u76 76),Z1080,Z1080⟩,⟨(R u71 Z2016 71),(R Z5456 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z6128,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4260 u90 90) u93 93),(R Z7737 u28 28),(R Z269 u14 14)⟩,⟨Z1296,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1296,Z1296⟩,⟨(R u107 (R u75 Z2235 75) 107),(R (R Z5573 u93 93) u117 117),(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3229,Z6374,Z3229,Z3229⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z4560 u109 109),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1614,(R Z5228 u93 93),Z1614,Z1614⟩,⟨(R (R Z2451 u109 109) u127 127),Z5715,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3505,Z6518,Z3505,Z3505⟩⟩,⟨⟨(R u78 Z798 78),(R (R Z4793 u76 76) u90 90),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1789 u43 43),(R (R Z5338 u90 90) u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2656,Z5942,Z2656,Z2656⟩,⟨Z3715,(R Z6668 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4020 u76 76) u109 109),Z7548,(R u65 Z32 65)⟩,⟨(R Z1126 u118 118),(R (R Z5071 u20 20) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5497,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6252,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4311 u90 90) u127 127),Z7776,(R u71 Z320 71)⟩,⟨Z1372,(R (R Z5150 u20 20) u84 84),Z1372,Z1372⟩,⟨(R u107 Z2270 107),(R Z5604 u117 117),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3321,(R Z6410 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4647 u109 109) u127 127),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1658,(R Z5250 u109 109),Z1658,Z1658⟩,⟨(R u104 Z2495 104),(R (R Z5749 u117 117) u127 127),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3563,(R Z6548 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4813 u76 76) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,(R Z5363 u90 90),Z1832,Z1832⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z5990 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3762,(R Z6819 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4144 u20 20) u84 84),(R Z7596 u28 28),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),(R (R Z5089 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2143,(R Z5521 u93 93),Z2143,Z2143⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6306,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4391 u93 93) u109 109),Z7839,(R u7 Z342 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5177 u20 20) u84 84) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2308,(R Z5642 u127 127),Z2308,Z2308⟩,⟨Z3359,Z6450,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z701 78),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1717,(R Z5285 u109 109),Z1717,Z1717⟩,⟨Z2560,(R Z5817 u109 109),Z2560,Z2560⟩,⟨Z3609,Z6588,Z3609,Z3609⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4838 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1885,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1885,Z1885⟩,⟨(R u62 Z2792 62),Z6030,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3809,Z6897,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4197 u93 93),Z7674,(R Z166 u20 20)⟩,⟨(R u120 Z1212 120),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2183,(R Z5544 u93 93),Z2183,Z2183⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6344 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4467 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1560,(R (R Z5200 u90 90) u109 109),Z1560,Z1560⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5681 u109 109),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3437,(R Z6488 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),(R Z4771 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,(R Z5308 u117 117),Z1753,Z1753⟩,⟨Z2617,Z5845,Z2617,Z2617⟩,⟨Z3647,Z6626,Z3647,Z3647⟩⟩,⟨⟨(R Z969 u67 67),(R Z4862 u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u104 Z1954 104),(R Z5425 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2936 57),Z6068,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3861,Z7018,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7413 u28 28),(R u1 Z15 1)⟩,⟨Z1089,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1089,Z1089⟩,⟨(R u71 Z2022 71),Z5467,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R Z6162 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4272 u90 90),(R Z7745 u28 28),(R u78 Z290 78)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2254,(R (R Z5580 u93 93) u127 127),Z2254,Z2254⟩,⟨(R Z3234 u64 64),Z6386,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z559,Z4584,Z559,Z559⟩,⟨Z1635,(R Z5233 u93 93),Z1635,Z1635⟩,⟨Z2461,(R (R Z5728 u109 109) u117 117),Z2461,Z2461⟩,⟨Z3521,Z6524,Z3521,Z3521⟩⟩,⟨⟨Z811,(R (R (R Z4798 u76 76) u90 90) u127 127),Z811,Z811⟩,⟨(R u107 Z1796 107),(R Z5342 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2660 u116 116),Z5960,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3735,(R Z6694 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4028 u76 76),Z7567,(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2078 104),(R (R Z5505 u117 117) u127 127),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z3019 57),Z6268,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4332,Z7797,(R u71 Z325 71)⟩,⟨Z1376,(R (R Z5155 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u107 Z2276 107),Z5611,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3325,Z6420,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z682 78),(R Z4660 u117 117),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u1 Z1668 1),Z5258,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2503,(R (R Z5767 u109 109) u127 127),Z2503,Z2503⟩,⟨Z3569,(R Z6560 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z864,(R (R Z4819 u76 76) u93 93),Z864,Z864⟩,⟨(R u104 Z1845 104),(R Z5368 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2735,Z5998,Z2735,Z2735⟩,⟨Z3778,(R (R Z6846 u28 28) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4163 u20 20) u84 84),(R Z7628 u116 116),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,(R (R Z5528 u93 93) u117 117),Z2151,Z2151⟩,⟨(R (R Z3093 u28 28) u64 64),Z6314,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4400 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1464,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1464,Z1464⟩,⟨Z2318,(R (R Z5649 u117 117) u127 127),Z2318,Z2318⟩,⟨Z3376,(R Z6456 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z705,(R (R (R Z4756 u20 20) u76 76) u84 84),Z705,Z705⟩,⟨Z1729,(R Z5290 u109 109),Z1729,Z1729⟩,⟨Z2576,(R (R Z5824 u109 109) u117 117),Z2576,Z2576⟩,⟨Z3614,(R Z6596 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4843 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,(R Z5398 u90 90),Z1897,Z1897⟩,⟨Z2843,Z6042,Z2843,Z2843⟩,⟨Z3823,Z6917,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4215,(R Z7690 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u120 Z1224 120),(R (R Z5115 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2188,(R (R Z5559 u93 93) u109 109),Z2188,Z2188⟩,⟨(R u62 Z3191 62),Z6352,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4488,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1577,(R (R Z5204 u90 90) u117 117),Z1577,Z1577⟩,⟨Z2401,Z5691,Z2401,Z2401⟩,⟨Z3446,(R Z6494 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),(R Z4778 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R Z5317 u90 90),Z1757,Z1757⟩,⟨Z2623,(R Z5852 u127 127),Z2623,Z2623⟩,⟨Z3666,Z6638,Z3666,Z3666⟩⟩,⟨⟨Z1034,(R (R Z4876 u76 76) u109 109),Z1034,Z1034⟩,⟨(R Z1975 u118 118),(R Z5435 u109 109),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2941 57),Z6076,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3866,(R Z7097 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3992 u76 76),(R Z7491 u28 28),(R u65 Z20 65)⟩,⟨(R Z1101 u30 30),(R (R Z5061 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 Z2061 104),(R Z5482 u109 109),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2961 121),Z6238,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4284 u90 90) u109 109),(R (R Z7752 u28 28) u116 116),(R u7 Z304 7)⟩,⟨(R (R Z1362 u11 11) u28 28),(R (R (R Z5140 u20 20) u84 84) u109 109),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2258,Z5588,Z2258,Z2258⟩,⟨(R u126 Z3303 126),Z6398,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),(R Z4628 u109 109),(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨Z1642,(R Z5239 u109 109),Z1642,Z1642⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z5734 u117 117),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3528,Z6532,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z828 1),(R Z4802 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1814 u67 67),(R Z5350 u90 90),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2664 u116 116),Z5974,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3741,(R Z6702 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7587,(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5511 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3031 57),(R Z6288 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4356 u117 117),Z7820,(R u71 Z332 71)⟩,⟨(R u75 Z1384 75),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2285,(R Z5626 u109 109),Z2285,Z2285⟩,⟨Z3337,Z6428,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z690 78),(R Z4691 u127 127),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1694 65),Z5263,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z5772,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z6567 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z882,(R Z4826 u76 76),Z882,Z882⟩,⟨(R u104 Z1855 104),(R (R Z5374 u90 90) u109 109),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2743,Z6008,Z2743,Z2743⟩,⟨Z3789,Z6888,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4171 u20 20) u84 84),(R Z7645 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1177,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1177,Z1177⟩,⟨Z2161,(R (R Z5534 u93 93) u109 109),Z2161,Z2161⟩,⟨(R Z3118 u116 116),Z6322,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4415 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1472 u30 30),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),(R Z5659 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z6464,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,(R Z5294 u117 117),Z1740,Z1740⟩,⟨Z2585,(R (R Z5833 u109 109) u117 117),Z2585,Z2585⟩,⟨Z3620,Z6604,Z3620,Z3620⟩⟩,⟨⟨(R Z942 u20 20),(R Z4849 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5410 u90 90),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u120 Z2857 120),Z6050,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3833,(R Z6961 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4236,Z7712,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5120 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 (R u75 Z2222 75) 107),(R (R Z5564 u93 93) u109 109),(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,⟨(R u126 Z3199 126),Z6360,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z456,(R Z4524 u109 109),Z456,Z456⟩,⟨Z1585,Z5211,Z1585,Z1585⟩,⟨Z2415,(R Z5697 u127 127),Z2415,Z2415⟩,⟨Z3470,Z6499,Z3470,Z3470⟩⟩,⟨⟨Z777,(R (R Z4783 u76 76) u127 127),Z777,Z777⟩,⟨Z1761,(R (R Z5326 u90 90) u127 127),Z1761,Z1761⟩,⟨Z2633,(R (R Z5859 u117 117) u127 127),Z2633,Z2633⟩,⟨Z3675,(R Z6646 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z1049,(R Z4883 u76 76),Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z5444,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6090,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3875,(R Z7172 u116 116),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,Z7349,(R u1 Z5 1)⟩,⟨Z1076,(R (R Z4890 u76 76) u117 117),Z1076,Z1076⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5452,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2950 121),Z6114,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4251 u127 127),(R Z7733 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z5570 u93 93),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 Z3206 126),Z6367,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4548,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1604 u127 127),(R Z5224 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2427 u43 43),Z5710,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,Z6507,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z787 78),(R (R Z4789 u76 76) u90 90),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1768,(R (R (R Z5332 u90 90) u93 93) u109 109),Z1768,Z1768⟩,⟨Z2651,Z5895,Z2651,Z2651⟩,⟨Z3710,Z6660,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4008 u76 76),(R Z7524 u28 28),(R u65 Z29 65)⟩,⟨Z1119,(R (R Z5067 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u104 Z2069 104),Z5489,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6248,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4300 u90 90) u117 117),(R (R Z7764 u28 28) u116 116),(R u7 Z316 7)⟩,⟨Z1368,(R (R Z5146 u20 20) u84 84),Z1368,Z1368⟩,⟨(R Z2264 u43 43),Z5598,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3318,Z6406,Z3318,Z3318⟩⟩,⟨⟨(R Z621 u14 14),(R Z4643 u109 109),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1654,Z5245,Z1654,Z1654⟩,⟨(R u104 Z2488 104),(R Z5742 u127 127),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3547,(R Z6542 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z847 65),(R Z4808 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1826,(R (R Z5359 u90 90) u117 117),Z1826,Z1826⟩,⟨Z2680,Z5984,Z2680,Z2680⟩,⟨Z3757,Z6713,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4137 u20 20) u84 84),(R Z7593 u28 28),(R u1 Z45 1)⟩,⟨(R u7 Z1149 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R (R Z5517 u93 93) u117 117),Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z6300,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4380 u93 93),(R Z7832 u116 116),(R u7 Z337 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5173 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2302,Z5636,Z2302,Z2302⟩,⟨Z3353,Z6446,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z696 78),(R Z4731 u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1706,(R Z5273 u117 117),Z1706,Z1706⟩,⟨(R u121 Z2547 121),(R Z5784 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z6576,Z3594,Z3594⟩⟩,⟨⟨Z897,(R Z4832 u76 76),Z897,Z897⟩,⟨Z1871,(R (R Z5390 u90 90) u109 109),Z1871,Z1871⟩,⟨(R u62 Z2781 62),(R Z6022 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3805,Z6893,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4188 u20 20) u84 84) u127 127),Z7667,Z163⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2173,(R Z5540 u93 93),Z2173,Z2173⟩,⟨Z3124,Z6338,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z395 1),Z4447,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1554,(R Z5196 u90 90),Z1554,Z1554⟩,⟨(R u62 Z2365 62),(R Z5668 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3415,Z6480,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1749,(R Z5302 u127 127),Z1749,Z1749⟩,⟨(R Z2611 u118 118),Z5841,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3642,Z6620,Z3642,Z3642⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z4857 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1945 u40 40),(R Z5419 u93 93),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6060,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3858,(R Z6997 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R (R Z7360 u28 28) u116 116),(R u1 Z11 1)⟩,⟨Z1082,(R (R Z4897 u76 76) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z5457,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),(R Z6130 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z270,(R Z4263 u90 90),(R (R Z7739 u28 28) u116 116),Z270⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5131 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2236 107),(R (R Z5576 u93 93) u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3231,Z6376,Z3231,Z3231⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z4564,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5229 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z5716 u127 127),Z2454,Z2454⟩,⟨Z3506,Z6519,Z3506,Z3506⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4794 u76 76) u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1790 u43 43),(R (R (R Z5339 u90 90) u93 93) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2657,Z5954,Z2657,Z2657⟩,⟨Z3725,Z6670,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4023 u76 76),Z7551,(R u65 Z33 65)⟩,⟨(R Z1127 u118 118),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u104 Z2074 104),(R Z5498 u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6256 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4312 u90 90) u127 127),(R Z7780 u116 116),(R u71 Z321 71)⟩,⟨(R u75 Z1373 75),(R (R Z5151 u20 20) u84 84),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u107 Z2271 107),Z5606,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3322,(R Z6412 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4648 u109 109) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1659,Z5253,Z1659,Z1659⟩,⟨(R u104 Z2497 104),(R Z5761 u109 109),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3564,(R Z6554 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4814 u76 76) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R (R Z5365 u90 90) u109 109),Z1833,Z1833⟩,⟨Z2723,(R Z5992 u28 28),Z2723,Z2723⟩,⟨Z3763,(R Z6839 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4149 u20 20) u84 84),Z7598,(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R (R Z5090 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,(R Z5522 u93 93),Z2145,Z2145⟩,⟨Z3071,Z6308,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4392 u93 93) u109 109),(R Z7851 u116 116),(R u71 Z361 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5178 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2310,Z5645,Z2310,Z2310⟩,⟨Z3372,Z6451,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1723,(R Z5286 u109 109),Z1723,Z1723⟩,⟨Z2564,(R (R Z5819 u109 109) u117 117),Z2564,Z2564⟩,⟨Z3610,Z6590,Z3610,Z3610⟩⟩,⟨⟨(R Z913 u84 84),(R Z4839 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,(R (R Z5395 u90 90) u109 109),Z1888,Z1888⟩,⟨Z2825,Z6032,Z2825,Z2825⟩,⟨Z3818,Z6898,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4199 u93 93),(R Z7676 u116 116),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u120 Z1217 120),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2185,(R Z5545 u93 93),Z2185,Z2185⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6346,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4472,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1563,(R Z5201 u90 90),Z1563,Z1563⟩,⟨(R u126 Z2391 126),(R Z5682 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,Z6491,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),(R Z4772 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,(R (R Z5309 u117 117) u127 127),Z1754,Z1754⟩,⟨Z2619,(R Z5846 u127 127),Z2619,Z2619⟩,⟨Z3649,Z6628,Z3649,Z3649⟩⟩,⟨⟨Z1023,(R Z4863 u76 76),Z1023,Z1023⟩,⟨Z1957,(R Z5426 u93 93),Z1957,Z1957⟩,⟨(R u57 Z2938 57),Z6070,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3862,Z7021,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3983 u76 76),(R Z7449 u28 28),(R u1 Z16 1)⟩,⟨Z1092,(R (R Z5058 u20 20) u84 84),Z1092,Z1092⟩,⟨(R u71 Z2023 71),Z5468,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),(R Z6164 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4273 u90 90),(R (R Z7746 u28 28) u116 116),(R u78 Z291 78)⟩,⟨Z1341,(R (R Z5136 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2255,(R (R Z5582 u93 93) u117 117),Z2255,Z2255⟩,⟨(R Z3235 u64 64),Z6390,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z561,(R Z4587 u127 127),Z561,Z561⟩,⟨Z1637,(R (R Z5234 u93 93) u127 127),Z1637,Z1637⟩,⟨Z2467,(R Z5730 u109 109),Z2467,Z2467⟩,⟨Z3522,(R Z6526 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4799 u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1799 107),(R (R Z5344 u90 90) u109 109),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2661 u116 116),Z5968,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3737,(R Z6696 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4044 u76 76),(R Z7568 u28 28),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z5508 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z6272,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4340 u109 109),Z7802,(R u71 Z326 71)⟩,⟨Z1378,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1378,Z1378⟩,⟨Z2279,Z5615,Z2279,Z2279⟩,⟨Z3326,Z6422,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z683 78),Z4667,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1672 1),(R Z5260 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z5768,Z2507,Z2507⟩,⟨Z3570,(R (R Z6562 u28 28) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z869,(R (R Z4820 u76 76) u93 93),Z869,Z869⟩,⟨Z1848,(R (R Z5369 u90 90) u117 117),Z1848,Z1848⟩,⟨Z2738,Z6000,Z2738,Z2738⟩,⟨Z3780,Z6885,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4164 u20 20) u84 84),(R Z7633 u28 28),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),(R (R Z5095 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,(R Z5530 u93 93),Z2157,Z2157⟩,⟨(R (R Z3094 u28 28) u64 64),Z6316,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4404 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1469 u30 30),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2319,(R Z5652 u127 127),Z2319,Z2319⟩,⟨Z3378,Z6459,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,(R (R Z5291 u109 109) u127 127),Z1734,Z1734⟩,⟨Z2581,(R (R Z5827 u109 109) u127 127),Z2581,Z2581⟩,⟨Z3615,Z6599,Z3615,Z3615⟩⟩,⟨⟨Z917,(R (R Z4845 u76 76) u117 117),Z917,Z917⟩,⟨(R Z1919 u109 109),(R Z5401 u90 90),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2848 u56 56),Z6044,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3824,Z6926,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4216,(R Z7693 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u120 Z1228 120),(R (R Z5116 u20 20) u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2217 107),(R (R Z5560 u93 93) u109 109),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6354,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4499 u117 117),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1578,(R Z5206 u90 90),Z1578,Z1578⟩,⟨Z2403,(R Z5692 u127 127),Z2403,Z2403⟩,⟨Z3447,(R Z6495 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z758,(R Z4779 u76 76),Z758,Z758⟩,⟨Z1758,(R Z5320 u90 90),Z1758,Z1758⟩,⟨Z2626,(R Z5853 u117 117),Z2626,Z2626⟩,⟨Z3668,Z6640,Z3668,Z3668⟩⟩,⟨⟨Z1044,(R (R Z4877 u76 76) u109 109),Z1044,Z1044⟩,⟨Z1977,Z5437,Z1977,Z1977⟩,⟨(R u57 Z2942 57),Z6078,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3868,(R Z7133 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3995 u76 76) u93 93),(R Z7502 u28 28),(R u65 Z21 65)⟩,⟨Z1103,(R (R Z5062 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5483 u109 109),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2962 121),Z6239,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4288 u90 90),(R Z7753 u28 28),(R u7 Z305 7)⟩,⟨(R Z1363 u28 28),(R (R Z5141 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,(R Z5590 u109 109),Z2259,Z2259⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6399,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z599,(R Z4632 u109 109),Z599,Z599⟩,⟨Z1646,Z5240,Z1646,Z1646⟩,⟨(R (R Z2480 u40 40) u64 64),Z5736,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3530,(R Z6534 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z830 1),(R Z4803 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1818,(R Z5353 u90 90),Z1818,Z1818⟩,⟨Z2665,Z5976,Z2665,Z2665⟩,⟨Z3750,(R Z6704 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7588 u28 28),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R (R Z5513 u93 93) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6292,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4364,(R Z7821 u116 116),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u75 Z1386 75),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R Z2294 u76 76),(R Z5630 u109 109),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3339,Z6434,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z691 78),(R Z4692 u127 127),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1695 65),(R Z5264 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2530,(R Z5773 u127 127),Z2530,Z2530⟩,⟨Z3579,(R Z6568 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z883,(R Z4827 u76 76),Z883,Z883⟩,⟨(R u104 Z1857 104),(R Z5375 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2744,Z6014,Z2744,Z2744⟩,⟨Z3799,Z6889,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4172 u20 20) u84 84),(R Z7646 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1182,Z1182⟩,⟨Z2162,(R Z5535 u93 93),Z2162,Z2162⟩,⟨(R Z3119 u116 116),Z6324,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4416 u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2354 62),Z5661,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z6466,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,Z5296,Z1741,Z1741⟩,⟨Z2586,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2586,Z2586⟩,⟨Z3632,Z6608,Z3632,Z3632⟩⟩,⟨⟨Z943,(R Z4852 u76 76),Z943,Z943⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5411 u90 90) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u120 Z2858 120),Z6052,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3835,(R Z6972 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4237 u117 117),Z7714,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1244 57),(R (R Z5121 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2223 107),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3200 126),(R Z6362 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4528,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1600 u93 93),Z5216,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2417,(R Z5701 u127 127),Z2417,Z2417⟩,⟨Z3471,Z6500,Z3471,Z3471⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4784 u76 76) u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1762,(R (R Z5327 u90 90) u93 93),Z1762,Z1762⟩,⟨Z2634,(R Z5862 u127 127),Z2634,Z2634⟩,⟨Z3677,(R Z6648 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R Z1072 u117 117),(R Z4884 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5446 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z6092,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3876,Z7303,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,Z7352,(R u1 Z6 1)⟩,⟨Z1077,(R Z4892 u76 76),Z1077,Z1077⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5453 u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2951 121),Z6120,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,(R Z4252 u127 127),(R Z7734 u28 28),Z247⟩,⟨(R u121 Z1277 121),(R (R Z5127 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R (R Z5571 u93 93) u127 127),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u126 Z3209 126),Z6368,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4551 u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5225 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u107 Z2432 107),Z5711,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3500,Z6508,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z788 78),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1787 u43 43),(R (R Z5333 u90 90) u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2652,Z5910,Z2652,Z2652⟩,⟨Z3712,Z6664,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4012 u76 76),(R (R Z7529 u28 28) u116 116),(R u65 Z30 65)⟩,⟨(R Z1124 u118 118),(R (R Z5068 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5490 u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6250,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4307 u90 90),(R Z7765 u28 28),(R u7 Z317 7)⟩,⟨Z1369,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1369,Z1369⟩,⟨(R Z2266 u43 43),(R Z5600 u109 109),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3319,Z6407,Z3319,Z3319⟩⟩,⟨⟨(R Z623 u14 14),(R Z4644 u109 109),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1655,(R Z5246 u127 127),Z1655,Z1655⟩,⟨(R u104 Z2489 104),(R Z5746 u127 127),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3548,(R Z6544 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4809 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R Z5361 u90 90),Z1827,Z1827⟩,⟨(R (R Z2689 u20 20) u56 56),Z5986,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3759,(R Z6721 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4139 u20 20) u84 84),(R Z7594 u28 28),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,(R Z5519 u93 93),Z2140,Z2140⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6302,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4383 u93 93),Z7837,(R u7 Z339 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2304,(R Z5639 u117 117),Z2304,Z2304⟩,⟨Z3355,Z6447,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z699 78),(R Z4732 u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1712,Z5275,Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z6580,Z3596,Z3596⟩⟩,⟨⟨Z909,(R (R Z4834 u76 76) u117 117),Z909,Z909⟩,⟨Z1873,(R (R Z5391 u90 90) u109 109),Z1873,Z1873⟩,⟨(R u62 Z2789 62),(R Z6024 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3806,Z6894,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4192 u90 90),Z7669,(R Z164 u20 20)⟩,⟨(R Z1206 u56 56),(R (R (R Z5108 u20 20) u84 84) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2177,(R (R Z5541 u93 93) u127 127),Z2177,Z2177⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6340,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4455 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1555,(R Z5197 u90 90),Z1555,Z1555⟩,⟨(R u126 Z2386 126),Z5670,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3417,Z6484,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4768 u76 76) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1750,Z5305,Z1750,Z1750⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z5842 u127 127),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3644,(R Z6622 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z4860 u76 76) u109 109),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1949,(R (R Z5423 u93 93) u109 109),Z1949,Z1949⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6062 u28 28),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,⟨Z3859,(R (R Z6999 u28 28) u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,Z7377,(R u1 Z13 1)⟩,⟨Z1083,(R (R (R Z4900 u76 76) u117 117) u127 127),Z1083,Z1083⟩,⟨(R u71 Z2019 71),(R Z5460 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6148,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4268 u90 90),(R Z7742 u28 28),(R Z271 u14 14)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5132 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2242,(R (R Z5577 u93 93) u117 117),Z2242,Z2242⟩,⟨(R Z3232 u64 64),Z6378,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R Z4575 u117 117),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5230 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2455,(R Z5725 u109 109),Z2455,Z2455⟩,⟨Z3517,Z6520,Z3517,Z3517⟩⟩,⟨⟨(R u78 Z800 78),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1791 u43 43),(R Z5340 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2658,Z5956,Z2658,Z2658⟩,⟨Z3729,Z6672,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4024 u76 76),Z7553,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1128 u118 118),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5499 u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6260,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4316 u93 93),Z7783,(R u71 Z322 71)⟩,⟨Z1374,(R (R Z5152 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u107 Z2273 107),(R Z5609 u109 109),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3323,Z6416,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z679 78),Z4652,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1663 1),Z5256,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2498 104),(R Z5762 u109 109),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3566,(R Z6556 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4815 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,(R Z5366 u90 90),Z1834,Z1834⟩,⟨Z2729,Z5994,Z2729,Z2729⟩,⟨Z3765,(R Z6841 u28 28),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4152 u20 20) u84 84),Z7601,(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R (R Z5091 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2147,(R Z5525 u93 93),Z2147,Z2147⟩,⟨Z3079,(R Z6310 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u71 Z362 71),(R Z4396 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1459,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1459,Z1459⟩,⟨Z2313,(R Z5646 u127 127),Z2313,Z2313⟩,⟨Z3373,Z6452,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1724,(R Z5287 u109 109),Z1724,Z1724⟩,⟨Z2570,(R Z5821 u109 109),Z2570,Z2570⟩,⟨Z3611,Z6592,Z3611,Z3611⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4841 u76 76) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1893,Z1893⟩,⟨Z2836,Z6038,Z2836,Z2836⟩,⟨Z3820,(R Z6899 u116 116),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4200 u93 93),(R Z7683 u116 116),(R (R Z189 u67 67) u76 76)⟩,⟨Z1222,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1222,Z1222⟩,⟨Z2186,(R Z5549 u93 93),Z2186,Z2186⟩,⟨(R u62 Z3181 62),Z6348,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4473,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1566,(R Z5202 u90 90),Z1566,Z1566⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z5686 u109 109) u127 127),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3443,Z6492,Z3443,Z3443⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4774 u76 76),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1755,(R Z5312 u127 127),Z1755,Z1755⟩,⟨Z2620,(R Z5848 u117 117),Z2620,Z2620⟩,⟨Z3651,Z6630,Z3651,Z3651⟩⟩,⟨⟨Z1025,(R (R Z4864 u76 76) u117 117),Z1025,Z1025⟩,⟨(R u104 Z1963 104),(R Z5429 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2939 57),Z6072,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3863,Z7023,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3984 u76 76),(R (R Z7451 u28 28) u116 116),(R u1 Z17 1)⟩,⟨Z1095,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1095,Z1095⟩,⟨(R u104 Z2057 104),(R Z5469 u117 117),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2959 121),Z6168,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4275 u90 90),(R Z7747 u28 28),(R u78 Z293 78)⟩,⟨Z1352,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1352,Z1352⟩,⟨Z2256,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2256,Z2256⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6392,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z564,(R Z4623 u109 109),Z564,Z564⟩,⟨Z1638,Z5235,Z1638,Z1638⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z5731 u109 109) u127 127),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3524,(R Z6528 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R Z4800 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1805 107),(R Z5345 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2662 u116 116),Z5970,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3738,Z6698,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4047 u76 76) u127 127),(R Z7578 u28 28),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z5509 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z6280,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4344,Z7814,(R u71 Z330 71)⟩,⟨(R u75 Z1379 75),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2280,(R Z5616 u127 127),Z2280,Z2280⟩,⟨Z3328,Z6424,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z684 78),Z4668,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1689 65),Z5261,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z5769,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R (R Z6564 u28 28) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z871,(R (R Z4824 u76 76) u93 93),Z871,Z871⟩,⟨(R u104 Z1849 104),(R Z5371 u90 90),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2740,Z6002,Z2740,Z2740⟩,⟨Z3782,Z6886,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4167 u20 20) u84 84),(R Z7641 u116 116),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R (R Z5096 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,(R (R Z5531 u93 93) u127 127),Z2159,Z2159⟩,⟨(R (R Z3097 u28 28) u64 64),Z6318,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4407 u93 93) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1470 u30 30),(R (R Z5185 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2320,(R Z5655 u109 109),Z2320,Z2320⟩,⟨Z3382,Z6460,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z5292,Z1735,Z1735⟩,⟨Z2582,(R (R Z5828 u109 109) u117 117),Z2582,Z2582⟩,⟨Z3616,Z6600,Z3616,Z3616⟩⟩,⟨⟨(R Z938 u20 20),(R Z4847 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1920 u117 117),(R Z5406 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2849 u56 56),Z6046,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3825,Z6934,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4224 u109 109),(R (R Z7695 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5117 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 (R u75 Z2219 75) 107),(R (R Z5561 u93 93) u109 109),(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,⟨(R u126 Z3195 126),Z6356,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z440,(R Z4511 u127 127),Z440,Z440⟩,⟨Z1579,(R (R Z5207 u90 90) u127 127),Z1579,Z1579⟩,⟨Z2404,(R Z5694 u117 117),Z2404,Z2404⟩,⟨Z3449,(R Z6496 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z764,(R (R Z4780 u76 76) u117 117),Z764,Z764⟩,⟨Z1759,(R Z5321 u90 90),Z1759,Z1759⟩,⟨Z2631,(R Z5856 u127 127),Z2631,Z2631⟩,⟨Z3671,Z6642,Z3671,Z3671⟩⟩,⟨⟨Z1046,(R (R Z4881 u76 76) u109 109),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z5438,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),Z6080,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3873,Z7159,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3996 u76 76) u93 93),(R Z7510 u116 116),(R u65 Z22 65)⟩,⟨Z1105,(R (R Z5063 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5484 u109 109) u117 117),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2963 121),Z6240,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4291 u90 90),(R Z7755 u28 28),(R u7 Z306 7)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5142 u20 20) u84 84),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2260,Z5591,Z2260,Z2260⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6400,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z615,(R (R Z4633 u109 109) u117 117),Z615,Z615⟩,⟨Z1649,Z5241,Z1649,Z1649⟩,⟨(R u104 Z2482 104),(R Z5737 u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3531,(R Z6536 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4805 u76 76) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R (R Z5355 u90 90) u109 109),Z1820,Z1820⟩,⟨Z2668,Z5978,Z2668,Z2668⟩,⟨Z3754,Z6708,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4132 u20 20) u84 84),(R Z7589 u28 28),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z5514 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3043 u43 43),Z6294,(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨Z334,(R Z4369 u93 93),Z7822,Z334⟩,⟨Z1389,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1389,Z1389⟩,⟨Z2297,(R (R Z5631 u109 109) u127 127),Z2297,Z2297⟩,⟨Z3341,Z6436,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z692 78),(R Z4715 u117 117),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1698 65),Z5266,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z5777,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z6570,Z3589,Z3589⟩⟩,⟨⟨Z884,(R Z4828 u76 76),Z884,Z884⟩,⟨Z1859,(R Z5376 u90 90),Z1859,Z1859⟩,⟨Z2745,Z6016,Z2745,Z2745⟩,⟨Z3800,Z6890,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4183 u20 20) u84 84),(R Z7648 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1184,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1184,Z1184⟩,⟨Z2166,(R Z5536 u93 93),Z2166,Z2166⟩,⟨Z3120,Z6326,Z3120,Z3120⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4419 u93 93) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 Z2356 62),(R Z5662 u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,Z6468,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R Z5297 u127 127),Z1743,Z1743⟩,⟨Z2596,(R (R Z5837 u109 109) u127 127),Z2596,Z2596⟩,⟨Z3633,Z6614,Z3633,Z3633⟩⟩,⟨⟨Z958,(R Z4853 u76 76),Z958,Z958⟩,⟨Z1924,(R (R Z5413 u90 90) u117 117),Z1924,Z1924⟩,⟨(R (R Z2877 u117 117) u127 127),Z6054,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3837,(R Z6980 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4239 u117 117),Z7719,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1245 57),(R (R Z5122 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 (R u75 Z2224 75) 107),(R Z5566 u93 93),(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,⟨(R u126 Z3202 126),(R Z6363 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4536,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5218 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2423 u43 43),(R (R Z5704 u117 117) u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3472,Z6502,Z3472,Z3472⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4785 u76 76) u90 90) u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1763,(R (R Z5328 u90 90) u93 93),Z1763,Z1763⟩,⟨Z2635,(R Z5864 u117 117),Z2635,Z2635⟩,⟨Z3703,Z6650,Z3703,Z3703⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z4885 u76 76) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z5447,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z6094 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3877,(R Z7322 u28 28),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38310 ok38310)
