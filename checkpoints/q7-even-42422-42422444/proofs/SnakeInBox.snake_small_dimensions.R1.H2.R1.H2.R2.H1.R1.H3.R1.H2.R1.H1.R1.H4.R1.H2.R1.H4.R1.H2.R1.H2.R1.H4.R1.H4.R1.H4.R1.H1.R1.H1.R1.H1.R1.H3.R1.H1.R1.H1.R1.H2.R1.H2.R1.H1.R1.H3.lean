import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s27632 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567328481320) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 7822284264148849655836) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300426) (lf 1026940568519524410) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129856929895) (lf 7969759133148945661972) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000833945388945089052676) (lf 117656804573242) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3020251173) (lf 116556286296104) (lf 3020251173) (lf 3020251173)) (node (lf 46734814781461) (lf 16443179016) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577847519) (lf 765699902281170976) (lf 16577847519) (lf 16577847519))) (node (node (lf 12013756563) (lf 85769020735512) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 100062672109620) (lf 3557072917) (lf 3557072917)) (node (lf 123159866687700) (lf 972859988789870600) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162411) (lf 93463857643562) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 1026943867054456856) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624206496) (lf 8053932084) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709890961569) (lf 972888576092618760) (lf 123709890961569) (lf 123709890961569)) (lf 3441009))) (node (node (node (lf 1204363) (lf 94561892663307) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 8486457122796149047324) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062970472097464516) (lf 918839885153534016) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792661942320) (lf 909808493958610964) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647179) (lf 954875280248963148) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 1026915279751774252) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406036) (lf 16443179078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 7969741127546529169444) (lf 3178761) (lf 3178761))) (node (node (lf 116558232961156) (lf 94565113888792) (lf 116558232961156) (lf 116558232961156)) (node (lf 100617327796375) (lf 963875879145439284) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867162) (lf 972865486348091400) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277119) (lf 909831590682116158) (lf 3277119) (lf 3277119))) (node (node (lf 990879889489035404) (lf 85769960357916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5167947781) (lf 8855355989767643299894) (lf 5167947781) (lf 5167947781)) (node (lf 1876069) (lf 828750301761896460) (lf 1876069) (lf 1876069)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 116553870114827) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 94561490010152) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714443) (lf 8486484170782192386124) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 765694404723032086) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 1035945571099918422) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 1026915279751823404) (lf 16040452263) (lf 16040452263)) (node (lf 135804653084887) (lf 792710503452475400) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178773) (lf 90165322760228) (lf 3178773) (lf 3178773))) (node (node (lf 963870385950048390) (lf 100063611633688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3959775259) (lf 963886874261880884) (lf 3959775259) (lf 3959775259)) (node (lf 53332690034775) (lf 101166478606344) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391829) (lf 882809985938522174) (lf 3391829) (lf 3391829))) (node (node (lf 14966579355) (lf 864776894657495068) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839556) (lf 1080963973644107830) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 56631493189671) (lf 972878683977744396) (lf 56631493189671) (lf 56631493189671)) (lf 9060171800))) (node (node (node (lf 1677860873) (lf 131950455947316) (lf 1677860873) (lf 1677860873)) (node (lf 26940786647049) (lf 8053489704) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933443) (lf 1008923972329013334) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 972859988790345750) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879587985) (lf 125353654681700) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 963864885371519020) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 855765297221763080) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293467) (lf 882796791127900198) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 105561169854488) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 119853881704500) (lf 12953575607) (lf 12953575607)) (node (lf 14967070879) (lf 130854232637448) (lf 14967070879) (lf 14967070879)) (node (lf 3375461) (lf 118753162035270) (lf 3375461) (lf 3375461))) (node (node (lf 87046201075363972785569808) (lf 8486322014807327686684) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5973352457) (lf 1035940071326974010) (lf 5973352457) (lf 5973352457)) (node (lf 16108011748) (lf 7453178241490100633620) (lf 16108011748) (lf 16108011748)) (lf 85764591550475)))) (node (node (node (node (lf 286731) (lf 9328558120) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 864776897476165660) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 1035951066443415610) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143398363182) (lf 101165002440724) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95118293082253) (lf 119856096297018) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 1026943867054456872) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544182333624451366932) (lf 134704670638088) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16510730430) (lf 909828290536620064) (lf 16510730430) (lf 16510730430))) (node (node (lf 29139004497941) (lf 3489988632) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307581975) (lf 112155286782004) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 882790193923571720) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 101166881570864) (lf 3178801) (lf 3178801))) (node (node (lf 88521223397525) (lf 1080989262411497496) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570617411) (lf 954863182198292534) (lf 5570617411) (lf 5570617411)) (node (lf 123709958062240) (lf 999917870841004040) (lf 123709958062240) (lf 123709958062240)) (lf 3391859))) (node (node (node (lf 1597587) (lf 94567060553772) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 963856089278496796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854107422429315212) (lf 963875880487796800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194289) (lf 693636810684973078) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187979) (lf 1026932874287022156) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 94566053478444) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 134703328395332) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 792723699068698660) (lf 3293449) (lf 3293449))) (node (node (lf 30238247673875) (lf 105557411659800) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925142) (lf 105560230330420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 101166075904008) (lf 15101305051) (lf 15101305051)) (node (lf 3227975) (lf 107764488208452) (lf 3227975) (lf 3227975))) (node (node (lf 6375612447) (lf 7084324429206577840156) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 8855392018564662329398) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603336999258325028) (lf 828752500785184780) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 9060024331))) (node (node (node (lf 13221666949) (lf 119852807651339) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 1008900880973791272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583965263) (lf 8486529206778466173004) (lf 7583965263) (lf 7583965263)) (node (lf 2023603) (lf 909828289865531414) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 1026940570868416602) (lf 1140957193) (lf 1140957193)) (node (lf 26941055115281) (lf 94566053527596) (lf 26941055115281) (lf 26941055115281)) (node (lf 1108007568621101266) (lf 76970511663112) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3293461) (lf 999889283538616356) (lf 3293461) (lf 3293461))) (node (node (lf 13745439023113) (lf 117653516009496) (lf 13745439023113) (lf 13745439023113)) (node (lf 483381) (lf 116555346772020) (lf 483381) (lf 483381)) (node (lf 123710025195735) (lf 101166881308680) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359063) (lf 909834881834991684) (lf 3359063) (lf 3359063))) (node (node (lf 1318945) (lf 981870486713958428) (lf 1318945) (lf 1318945)) (node (lf 6912860231) (lf 963875879145439290) (lf 6912860231) (lf 6912860231)) (node (lf 13208400242012121219110) (lf 882782498147827724) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 105557411430411))) (node (node (node (lf 1138699) (lf 100059450884107) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 119852807700520) (lf 1400875) (lf 1400875)) (node (lf 5839151123) (lf 8486511200076538052698) (lf 5839151123) (lf 5839151123)) (node (lf 2023607) (lf 720660608143589402) (lf 2023607) (lf 2023607))) (node (node (lf 3422724115) (lf 9329115242) (lf 3422724115) (lf 3422724115)) (node (lf 864788446912544912) (lf 8486511174787770613804) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288981) (lf 81369229328392) (lf 6510288981) (lf 6510288981)) (node (lf 3277089) (lf 91264834388006) (lf 3277089) (lf 3277089))) (node (node (lf 120407194837147) (lf 112158239719448) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 1035951066443415604) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 107756837699592) (lf 1843297) (lf 1843297)) (node (lf 3506533) (lf 999910174259544138) (lf 3506533) (lf 3506533))) (node (node (lf 106113677893777) (lf 864776894657544220) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663051) (lf 963886874261880890) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 720657308937617428) (lf 61030076604459) (lf 61030076604459)) (lf 85765396856843)))) (node (node (node (node (lf 1106053) (lf 117656804573224) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 8043699236229295472668) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104516) (lf 125351439925306) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911055) (lf 855765298430066708) (lf 16040911055) (lf 16040911055))) (node (node (lf 112710479093893) (lf 7114014731) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 819749693805723692) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530389) (lf 134702523662358) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162371) (lf 882793492593016864) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122309) (lf 125351036780568) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512780695877238806) (lf 123151745237044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558295504352788506) (lf 738678302235164680) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 882802288686039088) (lf 3391797) (lf 3391797))) (node (node (lf 88521223348365) (lf 819740897712603164) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 1035927976698921014) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 7453151215494289850380) (lf 7181475939) (lf 7181475939)) (lf 3408249))) (node (node (node (lf 1409359877) (lf 3892740107) (lf 1409359877) (lf 1409359877)) (node (lf 94569074278532) (lf 8855419025868775440412) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 8855473088855513284672) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 720658409120333846) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 963886877550231636) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 8412535047308448284716) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 134704670638160) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 101166076182564) (lf 3244301) (lf 3244301))) (node (node (lf 84022336846697872777953286) (lf 123151745187864) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12886417590) (lf 963882476215304244) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 972867685371379720) (lf 15101305045) (lf 15101305045)) (node (lf 3490121) (lf 118759604551750) (lf 3490121) (lf 3490121))) (node (node (lf 6375596055) (lf 8043555121041219354652) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 8486466144289054965814) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497681061) (lf 747674509326467084) (lf 130307497681061) (lf 130307497681061)) (lf 117656804573195))) (node (node (node (lf 73735) (lf 125351036878859) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 105557411659816) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192781) (lf 8412679184486756958292) (lf 62128917192781) (lf 62128917192781)) (node (lf 1108019663920054450) (lf 855766397270605846) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214731785) (lf 1026943869671735392) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446953) (lf 8855301941074556616748) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553951382) (lf 1071933684510195720) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277079) (lf 792724799251415078) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 126450682773528) (lf 48929945346057) (lf 48929945346057)) (node (lf 532525) (lf 1026938369496236084) (lf 532525) (lf 532525)) (node (lf 15101321431) (lf 972874282441244680) (lf 15101321431) (lf 15101321431)) (node (lf 3318163) (lf 1071964470836248644) (lf 3318163) (lf 3318163))) (node (node (lf 35736342732825) (lf 85769020932124) (lf 35736342732825) (lf 35736342732825)) (node (lf 5973270597) (lf 105560230330426) (lf 5973270597) (lf 5973270597)) (node (lf 15504007335) (lf 972854491232206860) (lf 15504007335) (lf 15504007335)) (lf 119855827861528))) (node (node (node (lf 614411) (lf 1080963975187660854) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 8053538856) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 1026943867457142880) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161176) (lf 882790194729222170) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570224147) (lf 774704900767711256) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 864791188308672564) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 720658405899026440) (lf 5973385241) (lf 5973385241)) (node (lf 3309861) (lf 972868784883367974) (lf 3309861) (lf 3309861))) (node (node (lf 981871590655615114) (lf 1035944469373550616) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362477601) (lf 1035953265466703924) (lf 4362477601) (lf 4362477601)) (node (lf 53332287299617) (lf 999906875724562440) (lf 53332287299617) (lf 53332287299617)) (lf 3359083)) (node (node (lf 864779649745649808) (lf 981870486714007580) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829040083011) (lf 116555346772026) (lf 58829040083011) (lf 58829040083011)) (node (lf 1630361895557480490) (lf 6125057704176870785044) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 864776894657298443)))) (node (node (node (node (lf 1597573) (lf 9329115176) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 8855355975473992138780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886871749) (lf 8053932090) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317723713616) (lf 81369229738004) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7526974222789667537028) (lf 963875882433953856) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907620) (lf 954857684640104492) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237781) (lf 134702523744288) (lf 121510599237781) (lf 121510599237781)) (node (lf 3350935) (lf 972865486348484640) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 954857684640038936) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091735) (lf 131948912001076) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 882793492458504200) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408183) (lf 999895880608301104) (lf 3408183) (lf 3408183))) (node (node (lf 720662262378037388) (lf 954848888546983964) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 8855301946572114755638) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 828747003226963980) (lf 15369789603) (lf 15369789603)) (lf 3506553))) (node (node (node (lf 4630618117) (lf 112159246352436) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 1008892086491807772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 8043744298613848326220) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 738672807629848598) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 1080980467862077524) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 954857684640153644) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 720652908340805640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 999900283352629284) (lf 3244303) (lf 3244303))) (node (node (lf 118209782145171) (lf 131948911951896) (lf 118209782145171) (lf 118209782145171)) (node (lf 12886417590) (lf 1035940071326974004) (lf 12886417590) (lf 12886417590)) (node (lf 14832803997) (lf 91264163037192) (lf 14832803997) (lf 14832803997)) (node (lf 3457357) (lf 1071967774337515594) (lf 3457357) (lf 3457357))) (node (node (lf 12819112095) (lf 8855211860285916020764) (lf 12819112095) (lf 12819112095)) (node (lf 954875284410613892) (lf 1008906380142968886) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369543845) (lf 7969786150348663422988) (lf 15369543845) (lf 15369543845)) (lf 9060024344))) (node (node (node (lf 1237127) (lf 7113965575) (lf 1237127) (lf 1237127)) (node (lf 1035927981531652230) (lf 119852807651368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 101553901350691461298487312) (lf 1026937271326900308) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147495) (lf 82468741365782) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 123154362990688) (lf 5436088337) (lf 5436088337)) (node (lf 91882494649641645491191824) (lf 8265096202707324796972) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 738671705165299720) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490073) (lf 909828290939273254) (lf 3490073) (lf 3490073))) (node (node (lf 10330573015638421454868) (lf 963875879145439256) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 368669) (lf 117655797940276) (lf 368669) (lf 368669)) (node (lf 122610245099727) (lf 111063023042568) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440993) (lf 1071964470836330564) (lf 3440993) (lf 3440993))) (node (node (lf 53330676293657) (lf 7527091322972686172188) (lf 53330676293657) (lf 53330676293657)) (node (lf 5973270537) (lf 963882476215304250) (lf 5973270537) (lf 5973270537)) (node (lf 1108016365720846502) (lf 675621313334919188) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 126452897726488))) (node (node (node (lf 1663115) (lf 112159246352442) (lf 1663115) (lf 1663115)) (node (lf 95668988559498) (lf 105561169854504) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569923) (lf 8855473108646722584676) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 738678304516898848) (lf 2007277) (lf 2007277))) (node (node (lf 14161191059) (lf 864776894657298456) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 981884780365135924) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 101165136265224) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309863) (lf 972878685991010346) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 1026938369496236056) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 126450951569460) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401054597152) (lf 118753161953288) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3285391)) (node (node (lf 1008911880453079184) (lf 85769020981276) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 120410416455883) (lf 1026938369496236090) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 7969732111551181389844) (lf 15906676941) (lf 15906676941)) (lf 1008892087498440732))))) (node (node (node (node (node (lf 155653) (lf 3489988615) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 7896071240443822080028) (lf 3422871587) (lf 3422871587)) (node (lf 981896882577490058) (lf 1080983764853276730) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856929871) (lf 792714902975676436) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81000834017446539126980612) (lf 117657073008698) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 1008923970718318632) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 134703328296968) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577716415) (lf 792721500045443104) (lf 16577716415) (lf 16577716415))) (node (node (lf 14161240211) (lf 1080949679992307736) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 1080963973643681844) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14564376788) (lf 999881586956746760) (lf 14564376788) (lf 14564376788)) (node (lf 3195179) (lf 972870983906541610) (lf 3195179) (lf 3195179))) (node (node (lf 2214830101) (lf 123152416636952) (lf 2214830101) (lf 2214830101)) (node (lf 106115221553312) (lf 131949449314356) (lf 106115221553312) (lf 106115221553312)) (node (lf 123709958095064) (lf 118753162035208) (lf 123709958095064) (lf 123709958095064)) (lf 3457393))) (node (node (node (lf 1335435) (lf 94567328596012) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 8855392004271011168284) (lf 55528894308389) (lf 55528894308389)) (node (lf 990904631520952460) (lf 8265096213702441074752) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 202317723467824) (lf 972858889278717972) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 385055) (lf 963882479503720524) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 1035922479140732972) (lf 3288719399) (lf 3288719399)) (node (lf 9002984002601856041108) (lf 16443179088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211529) (lf 765702101304426532) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 94566053412888) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322647) (lf 981890277923356724) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253801626) (lf 747687700647411720) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309887) (lf 972881985465417790) (lf 3309887) (lf 3309887))) (node (node (lf 2214846491) (lf 774704901304713244) (lf 2214846491) (lf 2214846491)) (node (lf 6778691653) (lf 918834387595395126) (lf 6778691653) (lf 6778691653)) (node (lf 195719848542276) (lf 720652910891106316) (lf 195719848542276) (lf 195719848542276)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 117656804573236) (lf 11074117765) (lf 11074117765)) (node (lf 56628003266595) (lf 94561892663336) (lf 56628003266595) (lf 56628003266595)) (node (lf 16040845519) (lf 981896876067078220) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 792716002487304214) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 1080981567373705302) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 1035922479140782124) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881943) (lf 101164465094664) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195157) (lf 972867685371658276) (lf 3195157) (lf 3195157))) (node (node (lf 963870386419851398) (lf 105557411708952) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638576050203) (lf 1008922871206674484) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 882798990016725000) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424597) (lf 104458973921342) (lf 3424597) (lf 3424597))) (node (node (lf 12819095703) (lf 918820090991247388) (lf 12819095703) (lf 12819095703)) (node (lf 5839052867) (lf 1080963974181027894) (lf 5839052867) (lf 5839052867)) (node (lf 61029808136231) (lf 1071957875780075532) (lf 61029808136231) (lf 61029808136231)) (lf 9328607256))) (node (node (node (lf 2751602697) (lf 9060679732) (lf 2751602697) (lf 2751602697)) (node (lf 1333091880732508196) (lf 105557411708968) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5704933395) (lf 8855464093750886432854) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 828750302701420570) (lf 7986667575) (lf 7986667575))) (node (node (lf 96767761850508) (lf 126452897874022) (lf 96767761850508) (lf 96767761850508)) (node (lf 132504104607917) (lf 963864886311043116) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901719) (lf 882786895388639240) (lf 8120901719) (lf 8120901719)) (node (lf 3178785) (lf 7453367402570055188518) (lf 3178785) (lf 3178785))) (node (node (lf 50031738724379) (lf 1008918473160097816) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575599) (lf 1080983764853276724) (lf 12953575599) (lf 12953575599)) (node (lf 14967038159) (lf 882809985133166600) (lf 14967038159) (lf 14967038159)) (node (lf 3391845) (lf 122052099571782) (lf 3391845) (lf 3391845))) (node (node (lf 106113677910173) (lf 819740901202378780) (lf 106113677910173) (lf 106113677910173)) (node (lf 1477229061658427460) (lf 112157300195386) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1884388) (lf 693635711844433940) (lf 1884388) (lf 1884388)) (lf 774704907143184412)))) (node (node (node (node (lf 286739) (lf 9328607272) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 8855301932278463594524) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 123152416636986) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 101165002522644) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479126669) (lf 125351036928011) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125925) (lf 123153356161064) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531270608053633044) (lf 134699570216972) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16510599358) (lf 101165807829024) (lf 16510599358) (lf 16510599358))) (node (node (lf 46731190542357) (lf 3892641816) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 116553870164020) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 84667093172232) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 972878686393663536) (lf 3211569) (lf 3211569))) (node (node (lf 88521223397517) (lf 8053932056) (lf 88521223397517) (lf 88521223397517)) (node (lf 6644359235) (lf 981884780365168694) (lf 6644359235) (lf 6644359235)) (node (lf 123709823844512) (lf 1071975465952673800) (lf 123709823844512) (lf 123709823844512)) (lf 3424627))) (node (node (node (lf 1597603) (lf 1080958477629521964) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 8855401011470265925660) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1062970472097415308) (lf 8855419045659984740416) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177905) (lf 693636811356061718) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187975) (lf 1026932874555457612) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 819749694074175532) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 1103500669115629636) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326217) (lf 792723699739787300) (lf 3326217) (lf 3326217))) (node (node (lf 30238650343447) (lf 112155286732824) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 1080969471201902644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 882795691481792520) (lf 14832853205) (lf 14832853205)) (node (lf 3342663) (lf 972885284000301124) (lf 3342663) (lf 3342663))) (node (node (lf 2080595991) (lf 7527046286976412385308) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 954863184614424630) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848296484) (lf 738667310071709708) (lf 195719848296484) (lf 195719848296484)) (lf 100064618266635))) (node (node (node (lf 13221798021) (lf 119856096297012) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952419553286) (lf 94566053412904) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6510223437) (lf 1026932873280389196) (lf 6510223437) (lf 6510223437)) (node (lf 1859795) (lf 101165136740374) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 1080983766396960858) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672361) (lf 7822284272944942678060) (lf 62125695672361) (lf 62125695672361)) (node (lf 999917878962176150) (lf 909804095508938760) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3162391) (lf 7969759143044550311974) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 119852807700504) (lf 48929945346069) (lf 48929945346069)) (node (lf 483373) (lf 1080980466318344244) (lf 483373) (lf 483373)) (node (lf 123710025195727) (lf 882802288551657480) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391835) (lf 107757508804676) (lf 3391835) (lf 3391835))) (node (node (lf 35736342749213) (lf 1008892084880834588) (lf 35736342749213) (lf 35736342749213)) (node (lf 6912925767) (lf 981890277923356730) (lf 6912925767) (lf 6912925767)) (node (lf 13208400238163494748198) (lf 76971183226892) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 112159246352408))) (node (node (node (lf 106507) (lf 100064886734902) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 123151745237032) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430150867) (lf 1008926170412744794) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 101165405175834) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 131950456012912) (lf 5570207763) (lf 5570207763)) (node (lf 1080961229026328720) (lf 1008900882584829996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769429) (lf 972858889278226440) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178789) (lf 972868784883286054) (lf 3178789) (lf 3178789))) (node (node (lf 120407060603027) (lf 963886874261880856) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144030826654) (lf 123152416636980) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018385) (lf 909834881834975240) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359079) (lf 999917870841004112) (lf 3359079) (lf 3359079))) (node (node (lf 123705863938193) (lf 918820090991296540) (lf 123705863938193) (lf 123705863938193)) (node (lf 50033081294923) (lf 1008922871206674490) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545429098570) (lf 7453205263087864905748) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85771235524636)))) (node (node (node (node (lf 1138821) (lf 123154362794024) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 8265060165114212745244) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104460) (lf 1080989262411497530) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040911023) (lf 882786895523250196) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835717) (lf 9329000506) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 94561892728876) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330785989) (lf 1103489670912180246) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195139) (lf 882793493264105504) (lf 3195139) (lf 3195139))) (node (node (lf 83417800140907063963435012) (lf 94561490010136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015777091763) (lf 125351036928052) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287405265141786) (lf 747685501624123400) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3473717) (lf 882802289357127728) (lf 3473717) (lf 3473717))) (node (node (lf 121506840682645) (lf 85765799608348) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161633475) (lf 100062672142390) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 666609716033650700) (lf 7181492323) (lf 7181492323)) (lf 3424633))) (node (node (node (lf 2483101701) (lf 9328607284) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642914) (lf 981870488727535644) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449747535) (lf 1080969471202246720) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 7969714098252183502870) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 1008922873824018516) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 819749698234925100) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 666609712007053320) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 909828290805055524) (lf 3293453) (lf 3293453))) (node (node (lf 84023517438318590189256710) (lf 125351036878872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12886417590) (lf 981896874993221684) (lf 12886417590) (lf 12886417590)) (node (lf 15101305037) (lf 792724797103849480) (lf 15101305037) (lf 15101305037)) (node (lf 3244363) (lf 122058139484230) (lf 3244363) (lf 3244363))) (node (node (lf 6375858207) (lf 8264916049926136627228) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 963870383869182006) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 7969759128750899150860) (lf 125909316706469) (lf 125909316706469)) (lf 123154362793995))) (node (node (node (lf 188423) (lf 125353654517812) (lf 188423) (lf 188423)) (node (lf 819750800901554310) (lf 112155286732840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7584096337) (lf 963886876543598676) (lf 7584096337) (lf 7584096337)) (node (lf 2007269) (lf 882787995034877974) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 1035951068658057312) (lf 3288473609) (lf 3288473609)) (node (lf 62125695639569) (lf 864785694508711980) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777753) (lf 675621309442588680) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 7969786164642314584102) (lf 3293463) (lf 3293463))) (node (node (lf 18143619751945) (lf 7114014744) (lf 18143619751945) (lf 18143619751945)) (node (lf 532509) (lf 1035945568885194804) (lf 532509) (lf 532509)) (node (lf 123710025162911) (lf 104465953177608) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342687) (lf 909834882237677636) (lf 3342687) (lf 3342687))) (node (node (lf 53328528777241) (lf 1080949679992504348) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294601) (lf 1080969471201902650) (lf 4765294601) (lf 4765294601)) (node (lf 16577847527) (lf 828744804740546580) (lf 16577847527) (lf 16577847527)) (lf 123154362794008))) (node (node (node (lf 1155211) (lf 100064887242806) (lf 1155211) (lf 1155211)) (node (lf 783720904639398026) (lf 918839882200645672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698602707) (lf 8855464099248444571744) (lf 14698602707) (lf 14698602707)) (node (lf 25233924214) (lf 84667764621338) (lf 25233924214) (lf 25233924214))) (node (node (lf 10134659219) (lf 85765396856856) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 918834384642424884) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 738672804676943880) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162407) (lf 999890383050244134) (lf 3162407) (lf 3162407))) (node (node (lf 981870491076804746) (lf 1080980466318344216) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1441187619047604256) (lf 125351439925300) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457315920) (lf 1071964470836232200) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391851)) (node (node (lf 1008894837821505680) (lf 1008892084880883740) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979623499) (lf 1080980466318344250) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177957) (lf 6493992585651732906004) (lf 16175177957) (lf 16175177957)) (lf 918820094950866972)))) (node (node (node (node (lf 1204359) (lf 94561490010123) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 918820093944234012) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 131949449314362) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713584) (lf 972858889278636052) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7527046280383705464964) (lf 1008911878707740736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 963864884029063212) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 134700912394272) (lf 119311307415701) (lf 119311307415701)) (node (lf 3482023) (lf 828753601907441700) (lf 3482023) (lf 3482023))) (node (node (lf 85771907383428) (lf 963864884028997656) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 8053538868) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 87965628104712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424567) (lf 909823887121399856) (lf 3424567) (lf 3424567))) (node (node (lf 990879889489084564) (lf 981870486713860124) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5167947843) (lf 7822338321638029361206) (lf 5167947843) (lf 5167947843)) (node (lf 15504007363) (lf 693631313126834188) (lf 15504007363) (lf 15504007363)) (lf 3539321))) (node (node (node (lf 2483200005) (lf 112155286732811) (lf 2483200005) (lf 2483200005)) (node (lf 125355869642884) (lf 8855473069064303984668) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989319) (lf 8412679180088710447180) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 828753600967917590) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433735) (lf 116557293224020) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 963864884029112364) (lf 12819226795) (lf 12819226795)) (node (lf 103367511405016791359471638) (lf 738667307118723080) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260687) (lf 855774093852000292) (lf 3260687) (lf 3260687))) (node (node (lf 118209782210711) (lf 8053489688) (lf 118209782210711) (lf 118209782210711)) (node (lf 1573049) (lf 112157300195380) (lf 1573049) (lf 1573049)) (node (lf 14832738461) (lf 91264834125832) (lf 14832738461) (lf 14832738461)) (node (lf 3178833) (lf 118759604551760) (lf 3178833) (lf 3178833))) (node (node (lf 14966595743) (lf 774704905868115996) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878448541828) (lf 8486529194683838267446) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307497435301) (lf 882806691430170636) (lf 130307497435301) (lf 130307497435301)) (lf 94567060045848))) (node (node (node (lf 1368199) (lf 9060565044) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 123151745187880) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 981902374564741206) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 972859988790263830) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436219409) (lf 123154631426144) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 954857687056285740) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603545) (lf 747678904554258440) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195163) (lf 101166210482214) (lf 3195163) (lf 3195163))) (node (node (lf 10330573011789929414664) (lf 1008911876090232856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 1008926169741606964) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 12348686344) (lf 14967070935) (lf 14967070935)) (node (lf 3473761) (lf 111056043720774) (lf 3473761) (lf 3473761))) (node (node (lf 87045020344130017658339344) (lf 7822239228152575868956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5973352517) (lf 981896874993221690) (lf 5973352517) (lf 5973352517)) (node (lf 16175128805) (lf 7969669061156398088212) (lf 16175128805) (lf 16175128805)) (lf 9060565016))) (node (node (node (lf 1155085) (lf 112159514787898) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 112158239719464) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 134700106678280) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 738678305187987488) (lf 2007261) (lf 2007261))) (node (node (lf 10403111059) (lf 963856087935844376) (lf 10403111059) (lf 10403111059)) (node (lf 100067571941522) (lf 1008906378532012084) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120901657) (lf 882787994900283400) (lf 8120901657) (lf 8120901657)) (node (lf 3326247) (lf 1071957877793341482) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236557) (lf 117654858416152) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 1080990361923141684) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212121) (lf 122052099489800) (lf 123710025212121) (lf 123710025212121)) (lf 3309935)) (node (node (lf 1008911880453062800) (lf 1080949679992553500) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120410282221763) (lf 117654858416186) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 6494001592850987663380) (lf 15906676909) (lf 15906676909)) (lf 1080949681536499740))))) (node (node (node (node (node (lf 286725) (lf 9060122664) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 8265006121918684200988) (lf 6644097059) (lf 6644097059)) (node (lf 981897982089117834) (lf 119854821228602) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856929839) (lf 792714903646765076) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 86321394720901) (lf 119855827861562) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055082509) (lf 117655797940264) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 16442245128) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16040845503) (lf 882806692772347936) (lf 16040845503) (lf 16040845503))) (node (node (lf 7748434236364146507923) (lf 85769960259608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 100063611633716) (lf 1499191) (lf 1499191)) (node (lf 15034163414) (lf 720660604922314760) (lf 15034163414) (lf 15034163414)) (node (lf 3309867) (lf 101166881488944) (lf 3309867) (lf 3309867))) (node (node (lf 2214830093) (lf 1080987063388209176) (lf 2214830093) (lf 2214830093)) (node (lf 4765294659) (lf 864791188308705334) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764448) (lf 122052099571720) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3482023))) (node (node (node (lf 1597579) (lf 918828891043889196) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 954848890963263516) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062962225558880396) (lf 8855392024062220468288) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194349) (lf 999880487445594132) (lf 16175194349) (lf 16175194349))) (node (node (lf 647199) (lf 981896878281670732) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 94565113954348) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 134704671424600) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 7969759141945038684196) (lf 3227913) (lf 3227913))) (node (node (lf 116558702747780) (lf 100059182432280) (lf 116558702747780) (lf 116558702747780)) (node (lf 7010591510958326464662) (lf 1008911876090232884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 765702099425329160) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3350935) (lf 107764488126532) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 6715389547731715719196) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 7896161326730020814902) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542244) (lf 7453205258689818394636) (lf 195719848542244) (lf 195719848542244)) (lf 9059893259))) (node (node (node (lf 13221601413) (lf 117653515960331) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137507) (lf 864785690750451752) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465229) (lf 8412724216084984234060) (lf 5436465229) (lf 5436465229)) (node (lf 2023651) (lf 792716003158392854) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 117656804851798) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 94565114003500) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 855760899175186440) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227925) (lf 909817290051633188) (lf 3227925) (lf 3227925))) (node (node (lf 7896026205551422750854) (lf 112155286781976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834533905444192282) (lf 1026937269984591924) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 105784551419033653416149022) (lf 93463186325512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473749) (lf 972881979022819390) (lf 3473749) (lf 3473749))) (node (node (lf 14966579351) (lf 954848888547082268) (lf 14966579351) (lf 14966579351)) (node (lf 6912794691) (lf 918839882200645690) (lf 6912794691) (lf 6912794691)) (node (lf 65427854647335) (lf 855760899712466956) (lf 65427854647335) (lf 65427854647335)) (lf 105557411430407))) (node (node (node (lf 2751668233) (lf 8053489675) (lf 2751668233) (lf 2751668233)) (node (lf 1333091880732508168) (lf 116553870164008) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6107619411) (lf 117655798104150) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 720660607472500762) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 126453166309478) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 8486484153190006341676) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973401625) (lf 81368558239752) (lf 5973401625) (lf 5973401625)) (node (lf 3211553) (lf 882796791798988838) (lf 3211553) (lf 3211553))) (node (node (lf 85231410240267290920763402) (lf 1026932871938015256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575583) (lf 119854821228596) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 104458302767112) (lf 14967038111) (lf 14967038111)) (node (lf 3424613) (lf 130849266335814) (lf 3424613) (lf 3424613))) (node (node (lf 123705863954589) (lf 8855256896282189807644) (lf 123705863954589) (lf 123705863954589)) (node (lf 1477229061658427400) (lf 1080976068271767610) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 1966310) (lf 828750302298767380) (lf 1966310) (lf 1966310)) (lf 85765396856839)))) (node (node (node (node (lf 548883) (lf 112159246352424) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 864776898415689756) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 123153356161082) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 972878684514615316) (lf 16175194319) (lf 16175194319))) (node (node (lf 112711552868493) (lf 125353654517818) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 125352379449384) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522401300) (lf 1103489670777962516) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 15973728446) (lf 972878685319921696) (lf 15973728446) (lf 15973728446))) (node (node (lf 46732801155093) (lf 105557411561496) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578662) (lf 117653516009524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 84667764260872) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244337) (lf 1071957878195994672) (lf 3244337) (lf 3244337))) (node (node (lf 86322065875085) (lf 774704900767809564) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1008906378532044854) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 828743704692031500) (lf 1859683) (lf 1859683)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 100059182432267) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 963856090218020892) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 981890279936835648) (lf 5436465227) (lf 5436465227)) (node (lf 132507124990128) (lf 828750302432985110) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302673) (lf 1080976069815566412) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 7896026213243641315372) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 16442327110) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 7969786163542802956324) (lf 3178765) (lf 3178765))) (node (node (lf 47830836387863) (lf 116553870114840) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 105561169854516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 90164651393032) (lf 14832853197) (lf 14832853197)) (node (lf 3408201) (lf 111063023042630) (lf 3408201) (lf 3408201))) (node (node (lf 4228112411) (lf 7822194192156302082076) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 8265105215404137693238) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789637) (lf 7969732107153134878732) (lf 15369789637) (lf 15369789637)) (lf 9328607239))) (node (node (node (lf 882795696851353733) (lf 123154362794036) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 88859811120685952352403462) (lf 100059182432296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7583965261) (lf 1080976068808933452) (lf 7583965261) (lf 7583965261)) (node (lf 1859763) (lf 972878684648833046) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 119856096542810) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 8412580083304722071596) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108004270019068054) (lf 76971182751752) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211543) (lf 828759099599880230) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768329) (lf 123151745237016) (lf 18143619768329) (lf 18143619768329)) (node (lf 483357) (lf 116556286296116) (lf 483357) (lf 483357)) (node (lf 15101321435) (lf 96761721257992) (lf 15101321435) (lf 15101321435)) (node (lf 3440987) (lf 972885277557702724) (lf 3440987) (lf 3440987))) (node (node (lf 53328528793629) (lf 1026906483658752028) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217821735768159698950) (lf 1026926274868150330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012120989734) (lf 972854491232124940) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 116557292929048))) (node (node (node (lf 221195) (lf 1008906381149601846) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 7114014760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 8855464095949909688410) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 972878684917268506) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 131950724448368) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 1026915281094344748) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287332377) (lf 999880487445102600) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195173) (lf 999890383050162214) (lf 3195173) (lf 3195173))) (node (node (lf 711654513434574986) (lf 1008922871206674456) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581121) (lf 1080987063388209204) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 107757508788232) (lf 53332690018337) (lf 53332690018337)) (lf 3424615)) (node (node (lf 123708011454621) (lf 954848888547131420) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829174317131) (lf 1026937269984591930) (lf 58829174317131) (lf 58829174317131)) (node (lf 1630363545429098538) (lf 720657309608706068) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85765799510027)))) (node (node (node (node (lf 1204357) (lf 126452897726504) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 8486421093999130017820) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920055308) (lf 125352379449402) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1080995317645164718) (lf 882786896194338836) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552966797) (lf 9060679738) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 864785690750517292) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 134700241305622) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 87966299504672) (lf 3227907) (lf 3227907))) (node (node (lf 83418980732527781374738436) (lf 94561892663320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 126450682773556) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350227) (lf 792721498568917000) (lf 122610379350227) (lf 122610379350227)) (node (lf 3506485) (lf 96762392526896) (lf 3506485) (lf 3506485))) (node (node (lf 121506840682637) (lf 864776894657396764) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 1080963973643714614) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 675616914617319436) (lf 15504023779) (lf 15504023779)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 105557411659787) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 1008892085552283676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 105561170198592) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 828752501456273430) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 1026937272333533268) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 864785690750566444) (lf 12819243183) (lf 12819243183)) (node (lf 65426780905495) (lf 675616911396012040) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 101166076264484) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546408279848181766) (lf 126450682724376) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12886417590) (lf 1008918473160097844) (lf 12886417590) (lf 12886417590)) (node (lf 15101304989) (lf 101166210138120) (lf 15101304989) (lf 15101304989)) (node (lf 3375437) (lf 130854232637510) (lf 3375437) (lf 3375437))) (node (node (lf 10805829787) (lf 8486276978811053899804) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 8855419040162426601526) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 828759097855049740) (lf 15906676933) (lf 15906676933)) (lf 126452897726475))) (node (node (node (lf 319495) (lf 126452897726516) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 116553870114856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510223377) (lf 8412724220483030745172) (lf 6510223377) (lf 6510223377)) (node (lf 2007253) (lf 882787995705966614) (lf 2007253) (lf 2007253))) (node (node (lf 5435957257) (lf 123154362876000) (lf 5435957257) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 918828890037256236) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348821) (lf 693635708220506120) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 882806693175001126) (lf 3326231) (lf 3326231))) (node (node (lf 48929945329673) (lf 131948912001048) (lf 48929945329673) (lf 48929945329673)) (node (lf 434221) (lf 117654858416180) (lf 434221) (lf 434221)) (node (lf 15101321423) (lf 107764488110088) (lf 15101321423) (lf 15101321423)) (node (lf 3375457) (lf 972885277557784644) (lf 3375457) (lf 3375457))) (node (node (lf 53328528777233) (lf 85769960456220) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973352519) (lf 105561169854522) (lf 5973352519) (lf 5973352519)) (node (lf 16040911015) (lf 7231799298206673846292) (lf 16040911015) (lf 16040911015)) (lf 123154631229464))) (node (node (node (lf 1269899) (lf 105557411708939) (lf 1269899) (lf 1269899)) (node (lf 95669055742090) (lf 1008911876090232872) (lf 95669055742090) (lf 95669055742090)) (node (lf 14430134467) (lf 1035951067651424352) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161176) (lf 6125057710773940551712) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403094675) (lf 819740897712504856) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 954863182198259764) (lf 3959873587) (lf 3959873587)) (node (lf 8120967257) (lf 747680004065902600) (lf 8120967257) (lf 8120967257)) (node (lf 3211559) (lf 7969786166841337839658) (lf 3211559) (lf 3211559))) (node (node (lf 981871590588432522) (lf 116556286296088) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389105) (lf 1080989262411497524) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457315872) (lf 111055641034760) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3441003)) (node (node (lf 1008911880453079196) (lf 1026906483658801180) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 58829979639883) (lf 116556286296122) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177933) (lf 738671707447132180) (lf 16175177933) (lf 16175177933)) (lf 954848891969896476)))) (node (node (node (node (lf 1335431) (lf 94567328546860) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 7896161312436369653788) (lf 29139809902627) (lf 29139809902627)) (node (lf 121509793800333) (lf 7822338327135587500096) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792661942320) (lf 999880487445512212) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7527046286980976582794) (lf 1080969472745799744) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062944631225090188) (lf 981879282806980652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 134702523777060) (lf 121510330671253) (lf 121510330671253)) (node (lf 3514795) (lf 747687702794911780) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 1008900880973791256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 918839882200645684) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 909815090625380360) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522871) (lf 972874282441506864) (lf 3522871) (lf 3522871))) (node (node (lf 990879889489084556) (lf 1008892084880736284) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5704884293) (lf 7896125297933001785398) (lf 5704884293) (lf 5704884293)) (node (lf 15504007331) (lf 7453178237092054122508) (lf 15504007331) (lf 15504007331)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 112159514787892) (lf 4630683653) (lf 4630683653)) (node (lf 30239321546787) (lf 1080949679992946716) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449862223) (lf 963882478497087564) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 747680006213517334) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 981902375571374166) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 981879282807029804) (lf 16040452267) (lf 16040452267)) (node (lf 122610110882003) (lf 747674506507681800) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293455) (lf 882795691616272420) (lf 3293455) (lf 3293455))) (node (node (lf 819742003734659206) (lf 954863182198259736) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341787) (lf 1080976068271767604) (lf 4228341787) (lf 4228341787)) (node (lf 8265136760400524181660) (lf 972868784883023880) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3342673) (lf 1071978769453793374) (lf 3342673) (lf 3342673))) (node (node (lf 10671579287) (lf 819740897712701468) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 8855464076158700388406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074083391570215076) (lf 909828289194442764) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 9060122648))) (node (node (node (lf 1677795333) (lf 7113965579) (lf 1677795333) (lf 1677795333)) (node (lf 22542605918217) (lf 7113965608) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 8412724221582542372950) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 999881586957139990) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 1080989263955099748) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 8265105209906579554348) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288983) (lf 792714901499052040) (lf 6510288983) (lf 6510288983)) (node (lf 3244315) (lf 972878685722574886) (lf 3244315) (lf 3244315))) (node (node (lf 10330573015638421454856) (lf 105560230330392) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 35738356244535) (lf 1026940568519524404) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245099679) (lf 118759604551688) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490145) (lf 972888576092618822) (lf 3490145) (lf 3490145))) (node (node (lf 87046200935750735069642768) (lf 8043600157037493141532) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436383241) (lf 1008918473160097850) (lf 5436383241) (lf 5436383241)) (node (lf 16108011748) (lf 828747003763834900) (lf 16108011748) (lf 16108011748)) (lf 131950455947288))) (node (node (node (lf 42334217805837) (lf 116553870163979) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 963886874261880872) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043744303020015894674) (lf 134700240912392) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1941725) (lf 747685503771656224) (lf 1941725) (lf 1941725))) (node (node (lf 12013723795) (lf 1008892084880637976) (lf 12013723795) (lf 12013723795)) (node (lf 3557187621) (lf 1026920777309929524) (lf 3557187621) (lf 3557187621)) (node (lf 123709622509781) (lf 82468069883912) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408169) (lf 882798990151155754) (lf 3408169) (lf 3408169))) (node (node (lf 15944730714125) (lf 117655797940248) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272048) (lf 126451891093556) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025212065) (lf 130849266253832) (lf 123710025212065) (lf 123710025212065)) (lf 3342703)) (node (node (lf 2617548835) (lf 85769960505372) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 1080981565829988410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 747678906701889556) (lf 15906480301) (lf 15906480301)) (lf 1080949681804935196))))) (node (node (node (node (node (lf 155659) (lf 3489988619) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 8412580074508629049372) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1026943867054456890) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 7969786154746709934100) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95117487743109) (lf 119852807700491) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 119854821228584) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522515988) (lf 16442327048) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16510730462) (lf 101165807747104) (lf 16510730462) (lf 16510730462))) (node (node (lf 1220629) (lf 94560953106456) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 105557411708980) (lf 30239992635415) (lf 30239992635415)) (node (lf 15034163412) (lf 101165404733448) (lf 15034163412) (lf 15034163412)) (node (lf 3326251) (lf 909828291610361904) (lf 3326251) (lf 3326251))) (node (node (lf 1946329101) (lf 123153356161048) (lf 1946329101) (lf 1946329101)) (node (lf 5033746499) (lf 918834384642457654) (lf 5033746499) (lf 5033746499)) (node (lf 123709958095008) (lf 130849266335752) (lf 123709958095008) (lf 123709958095008)) (lf 3359091))) (node (node (node (lf 1335443) (lf 963864887317676076) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 8265105201110486532124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1062970472097464460) (lf 954868682172563520) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192107185) (lf 1071938082557263892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81605370723245044590002182) (lf 1008918475777507404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1080958476085526572) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834291348) (lf 134703328313412) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260681) (lf 828759099465662500) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 3892740120) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1026926274868150324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999919527894007962) (lf 792723697592205320) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440961) (lf 909834889216999492) (lf 3440961) (lf 3440961))) (node (node (lf 4228128799) (lf 774704901707366428) (lf 4228128799) (lf 4228128799)) (node (lf 46734412128261) (lf 8265096208204882935862) (lf 46734412128261) (lf 46734412128261)) (node (lf 1603336999258325028) (lf 720652911562194956) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85770966892555))) (node (node (node (lf 11074183301) (lf 119855827861556) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 963864884028997672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6510223439) (lf 1008918474770874444) (lf 6510223439) (lf 6510223439)) (node (lf 2023635) (lf 101165136658454) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 117657073287254) (lf 1187857) (lf 1187857)) (node (lf 62125695688745) (lf 1080958476085575724) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631447) (lf 882782497342062600) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277077) (lf 972867685371740196) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768341) (lf 116553870163992) (lf 18143619768341) (lf 18143619768341)) (node (lf 532539) (lf 1035944469373550644) (lf 532539) (lf 532539)) (node (lf 12913153249393488019486) (lf 93463857414152) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490133) (lf 972881979022901310) (lf 3490133) (lf 3490133))) (node (node (lf 8191210140627843104918) (lf 963856087936040988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5839118407) (lf 954868679756480570) (lf 5839118407) (lf 5839118407)) (node (lf 13208400242012121219142) (lf 882782497476739084) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 105562176487448))) (node (node (node (lf 79790579942186610048679940) (lf 9329115188) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1333091880732491784) (lf 117653516009512) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5839151171) (lf 8412724223781565628506) (lf 5839151171) (lf 5839151171)) (node (lf 2023639) (lf 7453205266386399789082) (lf 2023639) (lf 2023639))) (node (node (lf 1812111379) (lf 131950455947370) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 8412724198492798189612) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882073) (lf 909808493555515400) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244321) (lf 909818389160575014) (lf 3244321) (lf 3244321))) (node (node (lf 85232590831888008332066826) (lf 1080976068271767576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 1026943867054456884) (lf 12819292335) (lf 12819292335)) (node (lf 8265145767599913156766) (lf 972881979022753800) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3457381) (lf 999917870841004102) (lf 3457381) (lf 3457381))) (node (node (lf 123708011454623) (lf 819740902141902876) (lf 123708011454623) (lf 123708011454623)) (node (lf 1477229061658411016) (lf 112158239719482) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1966308) (lf 7231844334202947633172) (lf 1966308) (lf 1966308)) (lf 85770967089180)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 7822338307344378200092) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 1035953265466703930) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 855765297758978068) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293049477) (lf 126453166161978) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 8053932072) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 134700107087892) (lf 119311307530437) (lf 119311307530437)) (node (lf 135255903944894) (lf 855771894828744736) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 46732801187861) (lf 123151745089560) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 119852807700532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 972862187813158920) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309873) (lf 855780690921766960) (lf 3309873) (lf 3309873))) (node (node (lf 121506572230797) (lf 85765396955164) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 1026920777309962294) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 666609715362562060) (lf 6913040483) (lf 6913040483)) (lf 3375481))) (node (node (node (lf 872488965) (lf 100064886702132) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 8486484144393913319452) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 1008911877701107776) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 720658408449245206) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 112159515148364) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 8264961094718503436332) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 134704670638150) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 882806693040783396) (lf 3195149) (lf 3195149))) (node (node (lf 47832447000599) (lf 117653515960344) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 954875276826345524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 90165322481672) (lf 14832853149) (lf 14832853149)) (node (lf 3457353) (lf 12348686406) (lf 3457353) (lf 3457353))) (node (node (lf 4228112407) (lf 7895981168451274506268) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 8412679167994082541622) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789605) (lf 747674508655378444) (lf 15369789605) (lf 15369789605)) (lf 112159246352395))) (node (node (node (lf 1105927) (lf 123154631229492) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 3892740136) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448785) (lf 8265105231896812109908) (lf 5436448785) (lf 5436448785)) (node (lf 1728691) (lf 1071957876451164182) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1026943869403299936) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672337) (lf 864785693569187884) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568621101206) (lf 972854491231649800) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3227927) (lf 792724798580326438) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233367) (lf 125351036928024) (lf 48930482233367) (lf 48930482233367)) (node (lf 532533) (lf 1008923970718318644) (lf 532533) (lf 532533)) (node (lf 123710025195679) (lf 96762392346632) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473755) (lf 999906875724578884) (lf 3473755) (lf 3473755))) (node (node (lf 53328528793625) (lf 1035913683047710748) (lf 53328528793625) (lf 53328528793625)) (node (lf 5436399685) (lf 1035933474257109050) (lf 5436399685) (lf 5436399685)) (node (lf 16040911075) (lf 7969903243938975268876) (lf 16040911075) (lf 16040911075)) (lf 117656804573208))) (node (node (node (lf 352267) (lf 1035927978913873974) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 131948912001064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 8486529217773582450784) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 882790194058133530) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 85764591550488) (lf 3422740499) (lf 3422740499)) (node (lf 1080969475564880016) (lf 100059450884148) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8120901717) (lf 1071938082556772360) (lf 8120901717) (lf 8120901717)) (node (lf 3227941) (lf 909818389563260966) (lf 3227941) (lf 3227941))) (node (node (lf 8043492070650799079562) (lf 1026937269984591896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 123153356161076) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 972885277557686280) (lf 53332689952801) (lf 53332689952801)) (lf 3457383)) (node (node (lf 123708011454609) (lf 963856087936090140) (lf 123708011454609) (lf 123708011454609)) (node (lf 50032947060803) (lf 1035944469373550650) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545428901930) (lf 7969714097152671875092) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85771235573788)))) (node (node (node (node (lf 1335429) (lf 9060679720) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 918820093004709916) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849541) (lf 126451891093562) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 909808493555925012) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 8053538827) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 918828887084269612) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 134700509741082) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 972865486348402720) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 864785690750451736) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 7114014772) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350219) (lf 101165807435784) (lf 122610379350219) (lf 122610379350219)) (node (lf 3359031) (lf 972874282441424944) (lf 3359031) (lf 3359031))) (node (node (lf 121506572181645) (lf 918820090991149084) (lf 121506572181645) (lf 121506572181645)) (node (lf 1017928978064244931) (lf 100063611666486) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15369789635) (lf 675616915288408076) (lf 15369789635) (lf 15369789635)) (lf 3473785))) (node (node (node (lf 2483134469) (lf 105562444922932) (lf 2483134469) (lf 2483134469)) (node (lf 125355399856260) (lf 8855446047466539712540) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 954875279242330188) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 738672806958759958) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 1035944471588290644) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 918828887084318764) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 693631310173929480) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 972878685588357156) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279781031942) (lf 7113965592) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515702) (lf 1026932871938015284) (lf 1515702) (lf 1515702)) (node (lf 14832804045) (lf 882796790993436680) (lf 14832804045) (lf 14832804045)) (node (lf 3391821) (lf 111063023091786) (lf 3391821) (lf 3391821))) (node (node (lf 10805829783) (lf 774704904928591900) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276964839618) (lf 8855446061760190873654) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676901) (lf 792710504929165324) (lf 15906676901) (lf 15906676901)) (lf 85770966892568))) (node (node (node (lf 581639) (lf 126453166161972) (lf 581639) (lf 581639)) (node (lf 1035927981061849222) (lf 117653515960360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583965201) (lf 1008922872817385556) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 909809593067552790) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 1080987064931844192) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 7896161321232462676012) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973401685) (lf 720657306387382280) (lf 5973401685) (lf 5973401685)) (node (lf 3424537) (lf 101166210400294) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233353) (lf 8053538840) (lf 48930482233353) (lf 48930482233353)) (node (lf 434205) (lf 1080981565829988404) (lf 434205) (lf 434205)) (node (lf 15101321375) (lf 12348604424) (lf 15101321375) (lf 15101321375)) (node (lf 3408225) (lf 999906875724660804) (lf 3408225) (lf 3408225))) (node (node (lf 53330676293661) (lf 819740897981153308) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436399625) (lf 954875276826345530) (lf 5436399625) (lf 5436399625)) (node (lf 16577781927) (lf 675621312663830548) (lf 16577781927) (lf 16577781927)) (lf 125353386082328))) (node (node (node (lf 1400971) (lf 105562444922938) (lf 1400971) (lf 1400971)) (node (lf 94569476931722) (lf 1026926274868150312) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134419) (lf 1080987063925211232) (lf 14430134419) (lf 14430134419)) (node (lf 25233924184) (lf 828752502127362080) (lf 25233924184) (lf 25233924184))) (node (node (lf 12013707411) (lf 85765799510040) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 963870381587218484) (lf 12282388643) (lf 12282388643)) (node (lf 6510288921) (lf 792716001010696200) (lf 6510288921) (lf 6510288921)) (node (lf 3227943) (lf 101166478917674) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 1008923970718318616) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 125352379449396) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738332016672) (lf 5369282568) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3457387)) (node (node (lf 8265006124671624773776) (lf 1035913683047759900) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 99739700883462732043010058) (lf 1008923970718318650) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177901) (lf 738671708118220820) (lf 16175177901) (lf 16175177901)) (lf 963856091224653852)))) (node (node (node (node (lf 1597575) (lf 819749699241558060) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 8043735265026314502172) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886822541) (lf 8855355995265201438784) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792661942320) (lf 1071938082557181972) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7527046286980775231620) (lf 1080969473014235200) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 1008900880973856812) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406084) (lf 134701315047462) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3547567) (lf 747687703466000420) (lf 3547567) (lf 3547567))) (node (node (lf 116558702747794) (lf 1026915279751708696) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015642841239) (lf 954868679756480564) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867210) (lf 87966299193352) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391803) (lf 104465953243198) (lf 3391803) (lf 3391803))) (node (node (lf 990878240020267148) (lf 1080949679992406044) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6778626117) (lf 8412634131997808754742) (lf 6778626117) (lf 6778626117)) (node (lf 1035953273856082082) (lf 693631313797922828) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 116557292929076) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 85769960898588) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966972619) (lf 8412697194487219961932) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 747680006884605974) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 1008923973335646294) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 1008900880973905964) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748119) (lf 765688905285599240) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326223) (lf 882795692287361060) (lf 3326223) (lf 3326223))) (node (node (lf 963857191810515078) (lf 963870381587218456) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959840795) (lf 112158239719476) (lf 3959840795) (lf 3959840795)) (node (lf 1826911) (lf 1071947978161569800) (lf 1826911) (lf 1826911)) (node (lf 3375445) (lf 882809985267433534) (lf 3375445) (lf 3375445))) (node (node (lf 12819095707) (lf 85765799706652) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 8855473083357955145782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 101164465651724) (lf 1892455) (lf 1892455)) (lf 9328558104))) (node (node (node (lf 2751537157) (lf 9329000500) (lf 2751537157) (lf 2751537157)) (node (lf 26940786663433) (lf 131948911951912) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107603027) (lf 1008923971389489238) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 909809593470238742) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 125353386246244) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607919) (lf 8486466138791496826924) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769431) (lf 101165002031112) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 855775193363628070) (lf 3277083) (lf 3277083))) (node (node (lf 10330573015638421438472) (lf 1080969471201902616) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11732417495893667069982) (lf 1035947767908483124) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070927) (lf 122058139484168) (lf 14967070927) (lf 14967070927)) (node (lf 3514795) (lf 999910174259494982) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919787536) (lf 8264961085922410414108) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973254153) (lf 1026932871938015290) (lf 5973254153) (lf 5973254153)) (node (lf 16108011748) (lf 693635711173345300) (lf 16108011748) (lf 16108011748)) (lf 9060679704))) (node (node (node (lf 80999653353768227677749252) (lf 116557561364538) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1008922871206674472) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 134701180551176) (lf 1744981) (lf 1744981)) (node (lf 16376496348) (lf 747685504442744864) (lf 16376496348) (lf 16376496348))) (node (node (lf 14161207443) (lf 1035913683047514136) (lf 14161207443) (lf 14161207443)) (node (lf 3557187605) (lf 1035927976698888244) (lf 3557187605) (lf 3557187605)) (node (lf 123159866687700) (lf 82468740972552) (lf 123159866687700) (lf 123159866687700)) (node (lf 3457321) (lf 882798990822244394) (lf 3457321) (lf 3457321))) (node (node (lf 1946378261) (lf 119854821228568) (lf 1946378261) (lf 1946378261)) (node (lf 106115624272032) (lf 131948912394292) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025179297) (lf 111056043720712) (lf 123710025179297) (lf 123710025179297)) (lf 3408241)) (node (node (lf 2885984291) (lf 7527136358968959959068) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 117655797940282) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 747678907372978196) (lf 1957999) (lf 1957999)) (lf 85770967646236))))))
set_option maxRecDepth 524288 in
private def p27632 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dae3d187708ea71e8c3b547258e4a1df23a8c7250ea51cf6392873c8de31d443bd46ed8ea21bc2374c7790dd11a4e3cf86928d2b1e7c376463b8f0e18ea007c695001d1a4e349800e8d231a44007500d81a201448065055857609e27eac0551fa93fc607680531fe1407602d901c84e301dc1384f9b808e3e6a1fec07907f9027e039809e813701cc04d425380b6094a1ffc07907fd100e03c840284af016c12b425580b6095212cc05b04b109e603b827884e701dc139427580ee09d213bc07704ed128632a84a0827b016409e414380b2050a0a2c059028902660398098812f01cc04b409d80e602720a0c059028104fe02c813e8b7b194c2de44a78caa129a251c6550945127e32a849e894b1954252416f80ea05ba0b6c07502d905ce03a8172a05301dc81450358dce076a380c70104dd403681a80669fcb06dc02c8fe49ef7034c8064deb846a36962fc867e9b2303740398099012e3dec0f947058bfa0a62381c70302f605e46c847039b4a05f46f546b384de1c0c382879f0ea21c2c35982d500fe0db482a4ffb9ff61c0a35ac5b90775029e05384310ade1ad43ce86e30e76077c1668458a0c706ec2bf81f28e471d4439150619e0e097c6ac505f9db20c24724505d81ca051c098505b84463e0282bc2070582016c82b4f8380ee3e0a053c0db0862029a35dc6bb014d4116007904500fd41660079045a08a1ac2801d003010540e615b90388d8f1de436350578baa095282ac17703e1414e1bd81f88497092c0534fd585523f52200c0790801414617280c4a09f03840f94ff7814e3fdc099504d89fa0ee2825c0df2095101603c8404a097016c15980c4a09306b40369048800b0c24002504981da0c248075047805e020a7eecfdd014d1afe35f80a6a08b1e3434a50258936141a811c051029a04ca7ffc14d20493fd635a80a69faf3f5c12447898f421e2431d46f9a0461be27f1c05104ba00cc033400580a23fd43a886f9048e002c0028fe29feb014435486d31ffd092e7fa824a8e431de439046dd8d9e1b727f5c00f014e3fac3494fed80ee3fb2821c209053541063148f8ca07f03cc7ec503d87020cea395c7250e5540ee1ba90398c520bba801d003014d1ade35b80a6a06f0dec19d501f80ee407a81ad01103b540ce35286b0a06311942a0850ea05f117c242426d80de09b2813d027162d40b61a58b16a0570d245625029856209e2813c34716512f461a4834f17a11c7e3d0871ea04b014406881a503b604c436786e6a0471d44359502181be0a3c17449f9869227e2805c07301be0a3c80547278f261c9a34cc6990e79407e10782b904f1407615982528dff1e1437f4fcd88be13cc7e6469d8d3a1d1a80dcfa30ae9406619b837e8e971e843a550178aea3e8c33a47938f2a1e4a35ec6bd014d1d063d087409f330d2453647018e023e6416a501583da0e027e8c0dd1fa1404e1a489a69fb301640e18fd88def1e3437b50118dce1a963c686a4a01b015412f900ca01f014c0538ff7026d403601880668d5f1e7c3574fdf8c763f7c3b0500b8086025a800c06f00aa0804800826f0dea40263cf87029feb3fd437b500783da0e0a802c0a70102400e35a879d0d591a6605386990d7d1ae635c80a68e531e343945001840209227ffc067000604c27fec07f05aa1abc7fdc79f0e153fe67fb80a68e1f1c3c05346cf8f1a1b3a7fbc6cf1feb1e3435c470f8d761b4409846978d2e1c3a7e8c07303223f42365c79d0d953fce029803301a205347e9c067014e3f4c35046df8ef21b7a7f8c1ab02611bce3ce86f28db71e7c36d4fef85360a7c03b82bb1fdb082413c4feb8f3e1ada7f4c0d71fcd3f767ee86bc9fcf076c0538fd30dc505c603a81709fcb03cc09e4fe38262019c7f0c6cb0f3a1a82361c79f0d853f7e3d18786847701dc11d4f9580f23e527eec2471fb71a5c37c47738f421dca7ecc31902793f5e37c80a70d2e1af211dc2bb04e908ce119801704753f5610082468e130b5405387091fa71e7435a4fd18082025a3c1c49b02411a6e34d87829f9f0064015823082eb01d40ba471d8c161a2234fc4f508a63e9a109c69f0e39084610882130ca13eae29d8faa9f9b121c7e5c7470cea1a7634e87989f93074c2ba4fc7811610aa7e2c6590ce13f0e3c887118f421c4232fc65f079612da7e0c743090d1c5e3d187169f7f15cc3a087a10ead3ef622f84869f7714b433f4fb9825e0c3a3c5c78b0c751d0e3ca87428db31a7436c4fb781c20ba27dac1ed0b151d263d187489f670e047d8c2e705be03127d7c6250cfd3eb601380290b3d3eae0f4808b03393ea633184e1025e12e2138c2bb04e13e9e3388fa58ae63e8e3c987950eb13e8626b8f9f88ba12127cec01500520ee27cdc0f702353e663ce87089f2f02c406081f28da31de4368420d816e02f4016420b841608343284f95887e10127c9c533084d3e460dd856683f706dc0f941f583f602b40fa4f8f8bfa19fa7c6c0e106f60bba267c6650bb9132e267864709953e2e0dd81f30afa19fa7c4c5fd1f0f19047c2c53b0cfd3e0e15e82748bdf0fcc2f74f818ce616947bfc7910ec71e843b14f7d8c823dee2fe8f798a6619fa7bbc3f30a213dd627a86769ee7197433a4a0b94160d1c1a989fa9417282c1a68bd29ee311bc238802c9edf15047b6c4650a19311e2268453188d) (q (ReplayFast.packedGroup 6 0x19467c43ed90661f0c3d680730042004c097812b110619ac328846b08e621fc0908889021a36341f983f519be0324017879c84c738ec1318d3502921bf43888302847b392476c8d591e4241840a6907e80d31f0c3d6886b10460cdc89e80b500f201cc034807700460a742fe85fb04a6202c43d8893111a08f41118832847b3acc74d8da91c6a34a41f883ed047e08f40958129019200bc7f55157820e0c0a411d15f22ae208a8b9d147111145c63a484b88e3b199438e516f889a18628b6c07900ea14bc291516b85f619428afc34b22bd45a62ff868ca2cf1d1c242516580e6008400980750242067a8b1c5f30cfd458629d84269bbb37946ee817b1b19454e2949152a2bf0d2440e515d80e6004c03b8023046e0a728adc07300ee0a6c14b85fb227d4506039807705c645028acc67d05354546039807522a1455e1aa88328de314c427e90e08c1318241f7c6f10d790fae1f583ef1fd545562c885a4a2a701e403a854d0a45454629a81ed0339453e1f985eaa29b0fcc286514b89da3ef28a3c07900ea14ac8a34fb98cc63ee28a4c3f30be136460398021002601d46c88198a28f11b429251458cfa0672187c013004608c2093c127061d173e2e78650a28701cc0098077004619fc855829ca28317dc14d513f8026008c11b479b80f201d4239855b0a4d084e32e830f0cea084c3cd482f869220ba89ec021016604f289dc877069e20ca6cfc18102f2367a30fc2c50c3d44e605a80a905d544de15c820f04a944d6159912ea26718bc31a84b6842f085410b8650a26301bc15086bca25f081c12a469180aa07f4348443988720e1c2e183cca25b01c421b875e83670aac0d986b88adb15b42b88d84a25709740fe8226a25306fc0b6512781c206e406251258a66106433f512381c244860dd80c49e573cac1ee8f3aa23f06e415a837906d544761bd83771e1d446e7bf8672a233016426548a9873a0e8c45450c3a18617b2822c61b1a7f1a6c3cb4cd180a601c42f48cd11afa34fc67780cd006a09fc1c3820101ca411288bc0470241445603b82bb0189444e15f8252a22304040ba510f8d261a8a7fbc0531fed44362dc8236a217166c3368650a2130b842fe808d05353fee15082d51ff609b2883c1bd01f605127fcc1a51ff204d2882c1bf05760daa881c2932203037c04d50ff8a7602540d050fd93da0d4c5e350fb8b1e169287cc45d09aa121a87bc5310cfd43d6298849ea1e711cc290412581ea05b208fc125002a047a1e0c46d093d0ede1db8019078143c6022841b071a0ee2877c52b08da1282876c7410ec6168c31a8484a1d7194c33f50e988da1292873c3af0949439633784d0a1c711ac25150e188d6128286fc3af0b7943760f6837e8e6b1dac39a50db8eae15ca7e0cfc10e9943663298da4a1af16642cb802ca1ab13ac24283990855434e236851ea0a30b7482850d18c1e03120f2c1eb03ca0312867c2c30c2943361718380a1971ce43a750c985c618b2863c07100d6104a85ec07100de42f2862c67121871e4c3ba441388a2104a860c1c9070142fe818874d0f2619d285ec5910be142ee2208614a173117c28840098d72002412450b780e6037406250b5802a08c2859c53b1f560314039819ca16314b429246e583b61b9403f50af808a0262856c047046d42ae3298236a15314d40d050a78a5214cc0b780150131429603a85550a9a031400d816e8ab31564851c4730a3d42860de80fb02d9427e2fe8428a13b199c344509b837a04f284cc1af061204c284bc4730a52152428f509582da05c4081851e9ed3160433f4f5f9ebe10c421d8f5a9ebf3da42178f5ea127189c17650918a6e423e32a867ea11b01cc0cf508b8a7219fa82fc5510b053c8682f8f20a11311ac24f47778eee1d3428650878c1a1a1a842c2b501c20de4174508388be1432840c2b70d1141fe1bc8e88a0fb199c2a8868aa0f7071409e5079856e18a417550778bea19fa83ac343035a0592839c5f7053941c60ee80810dcb1abc372432386460c7c3285011a0220772837c20b046d41b62db867e9ffb3ff433f506b82661b2c36046dd82661b740b3505da0ba0daa834c01d0461419e13d809a8d67034c150806f04fe00bc35950658a6e19fa82ec2c30d0d0cc61828330a093199c34350478b720ef2811c36d0665400e0d1817900624032800c1950cfd0e3e1c8838f0ca13ff60218295083e026a7fac6670aa21a1a7f9c75d0ae53f5e151825b0f3d364609087a38a7206723cfc0cd006e0a143cf47a1873a1212196c04103223642192c3250c920cb2053c0db014d1c0615087008f3f01ac7fe479d80d6400a3cac0551fad092e02a824a8f1b06947f9478b855641223c3c1a520b91e160d290228efb01ac823477b855240023bcc0470461019e028806682cb01b40b2424780aa091a041c06b010509be037826e82cf01b40b3407f80d601fa1e6c0570799093602a824c84930154124413780a604da099c053026504d602981348263014c09843f780e20fda040c06b01011dde3ca878a8edb1e543b6471b8f2a1c6a36bc7950dad1d963ca87648e6f1e8439b400f8f1a003a377c78d0ddd1b163c686c48ebf1e747fa46918f3a1a423aec75f0eb91d1e3af87468e631d7c39847718f0a1dda3b7c7850edd1ce63c287388e5f1e1439747678f0a1d9a31dc7a30c75) (ReplayFast.packedGroup 6 0x16842dc8ec304ba00cc7f181fd0d421a8c36586950f0a04d41148007061209ec3c68f45055209c478147fb8ff6209627a84f70fbd1fee1fb8d7900b634e402c8cfd088e115405c80ab0a0a12a43fd8d1b03e607e41bb8d65035e0c24155878b1a16062c0c48cc919ca01ac072900e8ff70fdc02c8cfd034a35e428284a90a0e016c69c8447089611543fd882519ca03940a39195055a0a8c6be86291a9920966bc8c850932218441c867f0bee0d5441248618bea20ae642867e8ff70fdc6bc850700b233f42258453115a460429b814703a633943fd849b10c21ccc1aa882a8e6717f404a842a87ef114c1ea83d7079e0fdc47586770f221e643a0875d0e6622e47d0848d090a15d422f88cb1906051c3ee4c83918601642ad8d0291c716fc2f2473388a60fdc225873311591ed61bb81f88e6714dc32a8da50bcd182680d867687ef0f3c1eb83d5088e112c22a8453017a02e400d87b51ade35c447183f70ace12a430481751a11182602c8cfb00b634dc027806d03561e2c6b186851ae60ab42e1860887ef320c6b8846d0a56141425483f70a4a19fc21cc0bd003e465a1fbc5091906016c69b851b1ad60e1c1fb87330e5210e47d78d7291c70f3c1eb83d50a0e35ba3dad19d0a0e1ed2437c0b900363e140b747b5803e00448ce83bd0b72176c1eb83d5088e11542298f671a62016c69e80591a021a047ee868522ea1ed4471886f0cee069480d4fdd80b634f40fe80591a02013c6b38689035e0c2415586291aa2096c3d48fdca33b466c1ea80bd017219548ce8f672342467c2b3486f80b634f40278d8b22ea0ab4304468180b634f402c8d010cd21a04332868322ea21bc6b351a18cce44f28cfc52b0cfd46768cd8497211d341665b8cd7196605ec66a4cb7996e32e40be8d04996f06040bc8cb6a337007c00885f50b6a0eea8ccc0b9015607e443851978bea0ffa3d7c06b00e21ebc661841b1ab146563d28ff6a327462c6ab412b825621b2473c5f511cd464622e865ea31f0b8c1c1518d87ba394a7f5c7d32302112c2fa87ca9c5b38b41eb83dd1c2538b667283cf19c521c602c8e2c8257114c4384129825604a47f5518b87ae0f747925189803e00442da83bc90df0c2443751878bf619fa8c2c10d09193d9e6c483d71ecd460e02c83d71cb6053474b51818fa6114c3ee4fdf85e63f7a8bfc05b1a7245f674e82611d9d45ee02d83d507c234e2768c05b1a763a7c1308ed0a2f313a426b88bea2ef096c12e8d50a2eb362c2e18d789fbf163c87d86611fbd457e8af84e509ee22fa8afc7d309ba1f3a89ec05908d6133288ad1150fa613a43e6511589e213dc459480f900a0434407481587962052716cde51c5a337c02c90ab828e33e2716c0591a2e37966f2814d02a6374a6f2cde5029238b283fc01b00220482832c1491c95418624c867e9f87004400e85f9047317f411c47558eaa3ea2790c14d02a6376276cc74109193b5633f883f8a7214ec1dc47bd8f7a0d243e047e78fce20fa753c52f0cfd39260328d169a8f1f641e587ce984b356c60fc3d31e512f0612f825d1d4d2efe12f87b8976b355c12e8eb09753355c12f8f049743004400e82368eab1d243aa4ad18bea41923cac2a30f29282e325864f0431227e29781a0913b030405881f88f43106c1c683fc8ef719a434445198a3205d2392c21104a51c1e13d827f04e6351a37dc05303621af236ec3950ca1181e02483ba87df063409242cf8a5a0fe42ac42c9835603b40bc81470db909be02b85c300e217a4100826f0f2a09243bd86fb059e1c94303426f859209bc38390090e4a1adc169860685930b2c16483ef0c0d1d0e32e8ad10aa21d0c3d08bd30ffb0d3c58c47a190162e523a1cad120fa19741a687430a6a27941b08a0a8e870d341a387fd06922b442a88ff520fa196432e874316560b0c4058365177e21c43088e488e870d1c568907d0cba1d0c5d08361183d1d0e32e8ad120fa0d1c6198ba90cb218c4317889d0eea1d0c27787a08ffb227c8a887fc97532ea41b08c24913b3fd42ff8551176a2274405914f17813926299836b018a07bc2c34e3b833a42a471ac0f502e93636220839507fd30ce2a884fd0b0530c60f2882e98571dc42f54ad18cb62b425ccc7710e9d2b465fe834916ad22765da907d1fea0b0c2ff889d1862227c5cc861106d203146198bd30bd617b41f983e904d6307c5688533011a17f42134bb59fea17fc83e8bb506c230ac84b8d8d18652ed67fa85ff176a425c5e08d8d87d217aa41fc7b70f9a043c3de47e7907e1f9c08687f4907f042c084883e911f1e443b185a2911b1994343488988d619bc328487f8942129c23783ba90d718dc1814857874620ce2c885a2905f14d42c3480b8cd20d843454809873e168a3d6c7ad0ece169431786370ce63f0c18147ad8e261e5c18186330ce51d960dc91148dfb0e8c87645e1833a066c020809a87eb18042c985ea87e317f404a829a87db011404f423d87da08f403443ed87da20bc03443ed80d20fb41a4885687db0cdc41180b50046094c039807704820fb42fd829d0b7234d476a83d31dad0fb641191410bc1098e3b28780847b0d24404406980d2086c3e1886b104609ec19b913d016a01e40398021002601dc0118253101642ac11e82fb106608dc17985fb11260a6c1628263047e0904447859507da))) (q (q (ReplayFast.packedGroup 6 0x37fc1c4c25d1025053e00683d307b20f5c2bb8059029e3894711857f1bda0344790805b1bfe382c02c8dd9009e1f3c3d287df079612c425a83c70ce21e3c07780f1055a0aac71386851c21053e71286f10952323402d8059003e00442a48dd91bfe3854711845523120ee42bf8df710de37b46f180d11e4203b47f18fe10f0900360068ced0aee46a40a742038fa613ec46c414f895231ec67584bd0982053c378857b234d053e02d8cdb00b2334c66f804f0f6623646748e2d085e080c1c4830719de053c2df838b19ba016c66d88130bc6096c2dc8cd8871718a42f2414f8f66053c4694389817202ac06c80db19ae414c66e420380b2334c05c80ab035e069467087b519ad053e66f820500b6336c02c8cd318f6013c183838919de0bc42e7400d99da15dc006915f0a0a33aa006c05b19b601646698cdf017a013c8d68cd7034a053c6748e2d085e0f3c06c800d079612c425a8203040a03c4035807100da32cc6738cd50a361e82102c05b19b602ec05582ad05560a8c6778ce120763372078c1a50d761af43748fdb01e1080e02d8cdb03fa08140778cd90ec21e3c2dc85a70ce2237a078c1a5049a0c14097833906da077a077c205040618ea006c05b19b60164669804f0f622314183838b05560c2435c900f0e52003407780f1079a17142e091b08717209467743898d721ca41e6800d07160e24807830b23610c1e2e182ad0d721ca41e6800d07160e24807830b060e46c633891af8c761e3a0a7c14f095e1f3a8d6c57f235733ac8d4c3d519d1469e67488611c5920963428ce08f7b0e642c685ad0b46233a2bbc569000e1ef467485690f7a001c6bb8825000e1ef42bb86d6a0db1ca41e646d78036004400e8c871a5e360c88b849920da08da35bc6770fbd15de3de80070d6e20942bb87590f261b5c0af8f750fbd467602d8d3d204a34da8c1c64b0c8a133235bc7bd0d6d411e33b83e70e631cc43cc46b7800e1adc6c184f509d2137445d91a111891ade0038d85190e134c8128d6d0a0e0e1401f84990d6e02846a78ff98f4e19fa402c5e70bca16542de47a7817602ac31585e70bf60baa050c05919fe069402d8d3b03fa096c06b80a102511ade035806d0f4a333468681d3031a1e9a094c2a3009e1adc35e87950d263f6c2e285c101de03c4123863b02521e3c33887de8143016c69d82a300b233fc05c804f003602841e48435049235fc37a869301da343428d81748f7b001c02d80591ff2411c8c190250f7a46741e991a71dca201472a51a7a04a02e4055805b1d263b948c081f306f606441b681771e263f5c6e4519d817602e4055805b233a469c7748e9504ba3e348c081f303223c541b681771b960a8c3cf51a78a0e126432a85051ec63a5426091810cfe0ddc3128688a33b016c02c8ee91cb2201612e814d0f711ef682391830a0e126432a8007003a1ef41e98ec120da42b23ded047230640940038ebf208e460c7fc85070caa14142698007003a42b42d78573066e1d5c444871105e20c0c3de80651009460e003918307b23e948ce51a580b63bc4151825d00b2398405c80ab029a3a640f981f902ee06441b6879f1ba146768c183d907a6411c003805b003a3d548ce91a38b7242b28cec817232f3b1c12e8ef0a30720940038f60a27b19ac89e5047800e411c70c50e78a6e4382823c00707a60f6470a90e7208e2e846fb504780b6411c6ff5181817245d605581f8a1cf016c6ff85b91bee411e12e88171f4b3e9433b4c8d803e004432a8653077a32327fcc0071c16001c7fc80071e76001c1ec8f2e9ff3141c24d8feb983e3cba22ac01f0022411a003c3f708aa355c1f0918b1e62001c8128e089f7712a427f400787ee11546ab80591c8e052408383e11e62001c2824e658b722e826cdc5b9051e08d2681c41f0cfd23ae4758e6502fa368a475c18102f2366a430d1890cfd115643084550ff60f741f083f7017a02e402c85051ece396c70d8567029243bc3ef87cf0f9a19dc34e8fa090c311543fd83dd07c20fdc2258453017202ac43081f3032614146578f4d0cfe22b446e805b1dd6007c00883bb0b723b0c12e880c90c311543fd83e107ee112c05e80b90a0a32bc7b391830ace1f2c7f58fba88ab1fec1ee83e107ee111c225845508a60164254886111d6340c8c190251ca63d160a68e909a0702e4055805b00b2007c00881f303f206240c98377115a340c32a867f11ba0eec7298ee1191f3cfc3c58e6e915b194c33f85f90be622b2475c8610ff60f741f083f708a602e405580591e8a3c0c0f98c8f0292325472d8e530a0e123c4754c8f87ee1fec430805907c23d1478180b9015607cc1ee84531c5a38746478e1b097a141c475c8eb0a723f762da867e9e8b054c0a68dd69e07016471781491bd123ae32a80b90156007c00881f30a721294473c67f077623762fa88e711d623742c8888f0ced340e00f80110a0e0ef47a648618ff6218400348b98f521d7a003c4a907ba0f841fb84470896115422987df0f9619dc3c887970f321d8c3b7875d0aea22e43eb8c830a0e001c7a64c8388d614dc87348b98fba320c3ec860b1171320e32c858f0b96169c465c25d0f7122e602d866b0bb216342d148618ff60f741f0844b0fbe1f2c7f586770f221d04083848d21221f3209ac30905563fe2003c0591cb6069402d8eeb003a) (ReplayFast.packedGroup 6 0xfc00688a7079235e44128d7707b635a400e91a31a5a22d402c8cfd190a35dc05d804f003e00442c5907f0cfe466c2da8f8d07761b5c6a68407224a107c2fe80db054635d4664842d006e1c1e14288270f390f2645380bb00b60164027801f002200743838c891a0234f46c183cf1ade22d48d18d3103fa162c83f867f233616d47c683bb0dae3544203841f0bfa036c151825b199e00dc14283c9104f1eec09688268e0f229c02c83d507a233fc6b684af116a321c05d801f002200742c5907f0cfe466c2da8f8d07761b5c6a7841f0bfa209c3838ccc916b007c008849d115314cc1dc48a79aae35741ea8d5a91431a5438548998bee19fa44ac2a303fa0a141e4c79d01060f2435886f70491221612d8794910302ec00e827b04e6220465d827d197d220613f82851a4921e64618899059a209a36bd13d0bb90e2e00f80110caa194c1de418d84fe1e72050c0a1001a0e2c0c68d85079e0dbc6b8461d817602ac177418d801a00fc050838b0afe15ec0c683cf0c3a016c1b78d368c3b21e430e842f0156016400886d719f634640d288391a8609bc2f385f90bf616dc04d8d2b006e331a137c2a904dd21e602c861d0dae33ec68c81a501b2211e217804f1072350c03782a90ebe1ab442385e704df189421c862b1ae635ac1378d4a908f02f4055801f002217e42fd85b701360ffc6958cc71ad60a0c2058082907302ec00e82730fe717ec390c5f70bcd1b5e24d918887d7006c00883ea8c3b006c008908f02410fae32a8120831b00fc2bd80a1190e19fc0c683a18bf215da0c6c0a1001a00fc83f849b1ada12442bd83a10036004408d86d707d6146c0c68d7f081a33321f5c0bd003e0ffc29243a18142003401f907f093635b42bf8d1f017a007c1fe8d7f0c3a1b5c05e801f07fa35fc038805919fe069402d8d3b0156013c008839f07421034666818d2206026c6868d4f052a17ec07682a301ae34bc46481fd07d51b5e41c834910f1187605d80b90156004485280991a1a33340bd840d0fe5170645488a1073e22d22bbc5f50bcd0e2e2e0857709a60e2c32d86710f1e1d2425b8465108e0d2444245c1814200fc6bd855110860d244404577814200fc2a68d7a8717218c1a488948143134c01f800d00b202841ee83d320fe13f47b18e590afe3a540a687df0f9e196c338878f0e9212dc232854d0fa1028600680a106de462c79440a1801a00fc2bb838b0afe17042bd80a109a641fc32a84fd09361f3c33f87df0cb61e94068805b00b2013c36b8f4b1caa3b941e583c7096219c43cb878f0d3603bc07882ad05463d6430e86250fb91b5e32d83d70ce21e443c787630e9244cc2d187d70b6e02ec0558011003a17e42f985fb0f961f7404d87bb04e611346e48eff05063afa2e0c36f0981169e74583d71d0d130674883d71d250e2e1c583d706de3d5a1c5cf4f06df126c83f4203803e00441de90d90771028600d80110f06016405083d71e9e394c2bf8f4481433d5c72a857f029a3a4a01fc5770b8215dc46c84c111a6080c26986590ce21e6436c85a70f66003402d90250fa6056c0af836f079e34ec1e783c50b861b5c01f8d871b0a0e2c0508d4e86df069446c88d30cb219c43cb872f07921ecc027919d1ae20f9c2e180d91ae60e2c6a582a30d761c8415181a50d0a358c184836f06bd1306101800d204a1302426cd55079e356a260c577001a080c2e08507093213046b6884d11ae11344538e110bcd213600e85db119e204c8568d2b04462132260c203001a141433585770b4e170426988d900b60f3c26088d71a7619dc3cb869b0bce165440985d90bfe1b5c12d86208983141c24c86550bb6233c1cf9077114d125612e8eb48407169c2bb88d900b6130410183d707b233bc70e88d3227a22fc32d86710f221e5c3b1869b0f7a19942ec85ff0c16186446b42038982169c2bb88d9001a01641018d891a02389c24a8e1d11a644f445f84b1096a1a0433883990caa016c3c887970ec61cbc3de83e70bb2194430582f111ae23543c4844d0b22229c1d788ce9c3b0f2c8d088be8983169c2bb88d9116613bc70e84c11c4f35bc1e78d82898315dc46c88b309de0e6426086769c3b15dc46c88b309de169c1eb8cef19ab016c22a8cd499df0f4c46fc3d71ea9169e2bb88d911be169c45984ef0a0e33b666b8d788b4f169c0068ced0932195446f85771ad233bc467839f114e41dc2f34cef893233bc46b8d77089a229c708c5f90036004400e880504621ccc08d4cef893219548b14ced99da080c6bc4ced91be080c66bcf4d07ba3d8246fc577001a007466b849b104a080c46f4ce1817202ac0f981f902ee06441b68fd71b99335e46c801d116613bc81288df104933568cb8812840715dc1014c8d86123d0a46fcd790713468c1c48466904b016c775917b1dd1119e76183e11d810036233800d19ca169e2bb85c088cf00346728e1907c2386c1ee80d51c5a387402c8dd70afe37a40a6814f19ca01646eb8e1d1c3615fc6f4814d00b637f43ef84670aa2140a260ced90f21119e3d2804f0de20ebc3e787d70cb619c43c8878f0ec61d2489984b70b4e119c234803303fa443c7f1414f99ca38b402d8dfd003e00441dd85b9119637d2006c00d0aee053c26046bd84be204a260c3d307ae130470a45c18fa6019440944c1898239946fb44c180b6)) (q (ReplayFast.packedGroup 6 0x17742fc85fb07fe1854244c27301363d6c7b28f010932372a122c14f005e00fc00680591e4a384c6538e5303623d2c06a84310912091474885810cfe1a6402d8ee10f4e3c4412f82a30bd2151c47182488d33016c770801d040207f477e8ebd05170a2c3bc45e980b63b84151804f0dee3f6c35c913100d63bf46e3828d1fa1151e02d8ee1017602e40558011003a18ac2fa85f70c4a10e4788827301363d447a48efd1b8e080424cc5e90d6509167a584311c260164729853f0392053412284a90a0612642c344899e9610c406a80591ca614142548489098215bc0a687d28913016c77080591ca602e405581f903e60ddc0c48c8e88af1e5c33b42458f9e06c4269856909fa1f7c3e686770f221d04244846308be04cc11ac5450ea21b520a7c3d707a600bc0068059029e08d43e784b31ca908d601783d307ae016472a8065029e1c1c006414f87ae0f4c0178e15001a14fc01f8059029e141c101c4910cce13420a7c03f09fa41fa053c5db1a8e019440a8810805f00fc008801f005e0eec2da83b9092e12aa02ec4d10cde0cda017c03f003600443c1814f19d200fc00680a7029e080c11a84b3036214cc21d838b09a6016c7fc802f1b26106c6ff8e051c4201c41c3805c805f0e2c21d84070a6608d40d88ff9005e381211ac0591bb1080e0a7800d014e10ec1c5803f00b233a46ec81b10406364c102c41d1a050176151825f01a6013c00186b900ba1ca409483cd0016091480742038716101c0178e050f4e19fc24b8506805f0324017805b1bfe013c008801d04be0a8c44a879d1bee09ec2dc8234829f0034053843b040600fc02c83d719a612cc0a783af040a15a428342058d3a081402c8cd30362101c02784570a8e033c659841d1159151e34c845888af115c2a3469d80d601c4659841b19cd151e102805919a606c402786bf06df1d442a3414f814e0f5c01f800d00b2334c259801f00220ef40a786b5092e0e2c46a88d709fa230a0a7c03f003e00441de84970732134c22988dd211d029e101838b073200fc269800d003e00441b78e19014e15a4229844b0a0e125c45688e6814f339439880591bae06c421880d500b637f4027801f0022029c34e86b90d7e1bdc39e814f0776101c22c86b58c2e179a0a7c5b91bea09740fe878d048e37a41828309066a0ddc70740a799ca01646eb86b51bd205340a780591bae33940a687310362035402d8dfd0a7e013c203852d014e363c20d8e170a3e44b423686a108aa3f8c6fa40a780b2375c672814d0e6206c421880d5009e01ac01786bf0d761e7439e86e9014e11640ef8e030c2e0db430e46b58a12339439880591bae06c421880d5071614fc02787b10d721afc37b87510a8a12a428185050a62123c28f912519ca01646eb805b1bfa007c008814f0d6a01940978df503fa091a3d8c0ab002201ac038806d1b1e385c6ef818b08360262398c05b1bfa0a8c15582ad1c06383c70f86fb86ea18a430e469d817a01ac0388d8f0f42385a1b7c36f007d15ae02c864b0c8a13421f5c73107c5080e01f82030936337c70483d71c15080e1f5820289570e2c33f43eb807e125c25583eb20fe3822255c49720fe337a1f5c01f002200fc24b83b90a76006c1eb81231c150e26327864909a1064e32d867481431a74242403f87d6003429f9119003a229c2b58193014200fc41284ab1ec23a5c1ee856f07123d32255c05922f20f7c1f08f4b1cb2127425688b0814314fc2b58193223202848bc83d907aa12ac1e888b1093a35b2050c53f2232016c02c801d01420f4c1eb8f551de239848d184b31d8e09744084193817202ac0c981f28ad7006c00885350a6204721f5c00d0a7e446402d8059003a0fac36b88a7190e15ac21d88bf1aa2360c6808d3d01b60a8c1e784b31ade1ec48d186fb1a623f6c0fe825b048e0c246b38583017202ac3da80a0917f14fc88c858322bd15ae29f911900b235dc6bc8cfd0ad612b42c188be990f14fc88c80591956209465f83e11cb23c542568c86997f209429f8059003a3d8478b8e5b07ba10c412f82a31e9a468c233858319c23a5c2b787b30f1932ae29f911900b6016400e83d307b20f5c7aa8ef11cc23c748d18cab1d8e160c8d24cab8876013c0d884b30f62000e069825f05461d7c7fb86a10006019a643c25f102122d6644867e87d70fac453c8a7116a386c1f08e18916b0f641eb8e22914f46ac67247078966204236bc8a70adb15b41ec83d71e7515b679883e11e5d0fae1f58ff8879332b41ee8ca6814314fc88c80591a42360c680856f096622fa01fc53f2232016468d8d790ada33f425688be801b02ec006803f01420f2438383d707a60f6441388b50dae3d5479d858b1f1a23568cd867e916b22d47aa46d787921c1c00680a10dad209e1c58caa8daf0f641e983d700b60164027801f002200747788cb11eaa398478e867f2346034c12f919b0b6a462476383bb0dae00cc20385fd083e3744142882711291c1e006803f01420f2402c801d104a1c1c1ef83e11e9639648d18151119f232c7604707904a02ec02c804f003e004400e8f311cb63d8465783dd01aa3d3445a91a30b163b0c019907f0cfe466c2da8f8d07761b5c78b8407224a17f420f82a31eba373421687068efb2324069805b1d3a36bc01982850efa40cc03348c9858a097c8bf43c98142) (ReplayFast.packedGroup 6 0x4464a8e530e4720fc7fc46bf82a6034401881a51ffe076c80683090dce097479f86c51d76045423f84548d6b12ac002805d001a016c02c8f2f1dd2396407286b506da0dd46468ffe8d6b1ad473980bb01560ba417785f7195a02e400d867f0a5e05d235ac05b1dd2054c08380bb02c2066481088ce8957001402e800d02a61eda0e5c1a501ca054c06880310d421a8c35386cb0d861ba43c2811503ba12a423f856909fd001600680b9003605dc0bc800502da39ca002c00d030205dc02e815301a202ac02d8059009e00441ee86b5000a325471e8d951ca6026404b841d083609ec7fc8e571c861afc038842d1ef6097c35086a90ebe1a5c0e582d4800b006c0bb80b9001a01741ee86b502de0604055805b002200144128daf1dc2026420f805b0e46327c33f4005834a003405c8177003601741ee86b502de0f840c0815301a212ac6e38c8b1b9a1c8c7fc8db70d7e097c00291291b891c8e00f80110a5a1b4e24b83b88957017425580ab0022026404b85fd0172006c0b7852d08360f2433f44ab8156004404c80970bfa02e400d816f0a5a12ac21046bf80360a8c15591291e1d1ad60bc81770156004464b88eb1cde081404c44ad85521fe2241c05d001a054c79782a90fa5111e8198f7a86bf23248bf828984ba3aa209bc01120d101760068d5700ba04dc68d82891aee15a402c8cfd034a03940a381330d9e1b9c64280b90156004406c81dd02ee06040bc8cc91a16026404b90a71f1d0a2602c8cfd001a355c02e81371a360694072814702661b3c3738d7701b20aa40ee817703020a2466442a98ade001a144c0d900b233f40d280e5028e04cc36986970da2016c69c80ab009e004404b82a91a8a0a241438453089235343d982a30d750aa606c805919fa0694072814702661b3c373805b1a7202e400d806f05523fdc22381dd02da05e468542898156004404b827b00b634e412682871a5a353412d82a301ae0b5a0c6c1810319093605580110512025a100c06f04021a4a0c6c0cb010104de02c8cfd01ca06348c0836d00b233f41bb8d65035e016c69c837b1a9a0a8c18481370da61c8c1af418d831a35e412681ed0675093602d8d3900b233f405c80ab0036418c0f88d7b06f60ddc6a68d651aee036c218878b02da342a0c6c0b90156007c008818d08fe13a42418d69077212b435a824d0a6607ca35ac05919fa052c26980b900361ad43e787d31a16132c2a4816e895b063423f801f0022120c6b483b90a7609368c4882a831b016467e814b020e06341268cc9190a02ac00884ad0132025c2fe867f083a35dc1ed8d688d6b016467e814b1a3605e43db44ad80b233f40a584d3020e1f343e7853921c1093602c8cfd01ca093468581ab20d610e2126c0b9003605d20c6c4d300b243bc45884cb0a9222cc27a88ba80bb003402c8cfd1aae01746bb824d1af212b41ed8d7b031a35a221cc03502fa04520c6c2810b16016c69c805919fa321408380bb017202ac008801d0cfe1de48c485b51a9a128443f82a31efa449420f818d04e635d466481af035635146b28d0b04fe1a14852882902ee3342140c01f002214c4454418d9aee321408380bb009e004400e858b0cfe1de48c485b51a9a128443f80db1efa101c892841f04e635d46648d45085a00d40c6424d9aee0174006805919fa355c6428281025e051c0968d1b0b0215fc6bd867f0fe610c402d8d39017602ac21c824d05460aac1568d4d223a424c6be424d8d6a016c69c80bb009e007435c86f7049a1afa35ac0bb003a01bc35f4439817602ac00880cf01b633246a6809b0bea0dec176424d84020aa412685bf0bca17cc2f1428180ba12a428185311aee321433f82810f9611343ee919b087235a42048d7485031f7c32d80bb003a17e42fe87d70f761f6c13985911a8a0a047c046b38a6641da2f4c18120e10cb632584a4829f137427188d880bb12a48af85051af100fe29b802f88d61292006c14f005e003439440399a32347c1e78d1a801b003429f8059029e00bc312803f0072141c282849100b90a2e66683cf198d09be6a583cf1a9d00e60a7802f001a02ec05c8059009e007414586b50e6217a4359826f1ad2346c67e8ce50cfe06c46bb832d0862332401c80cf081e1de46a682a30f3a09ec13f86bf84e63512137c6b30bd202e402c843b0d7e338c67d8d19036219fc6b6832d198e033c4238839006e350c695826f0b6e179a35fc3cf08761acc2f48569017602e402786250d3a347c0d884b30cfe0cb466687791a9e0dbe1b786be8ef318ac7c646bf80d60a8c06686be8e63053c0178729909a355a383d1291a0d1ad6017814f0d6600340e4853f0b0d1ace00d80110a6214d408e86248d3b016467d8699879e33fa312ce2d19d117a600d80110caa048463d44999a7e1862145c14f005e016c122cd39040734dc1e78d3a829f016c0a7824507ba3ba4101824507ba053c017803f1c320f241454489829a4044033428b803600448308120840709141ee814f003a3864101820103fa3c041458ec0840700fc12283dd029e003429f80bd00b2007c3d38e591e2a080c0d880d304be122424c87a90bce16fc3ca85f9086e0ffc7af42038cfa14fc02c85870a0e080c2824547850a020a244c0bb017202ac008801d0bea17dc31284390911126605e80bb017202ac00f8011003a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f0c213400b836212cc0994007800a0f5c60f400580ba002c002918b1e5d001600680590016391c02e814900b63b5c008801d1e5e035400286a11fc6443475840058016017400680591c8e05240728005005e3cbc06a80070afe3ccc0d8843100c2160465080831e0a0de4052867e8107016c76b804f04be0a8c45c400780ba002c00680591c8e052479780d500b63b5c02780071e6606c421880831e0a12ac1518f7b11721a82041c00b00ba003402c8e4702920394002802f1e5e03540038f33036210c40308ca1017202ac1bc80a503ee05dc0418133095213fc24b867e81070174005800d0062016472381491e5e0354072805b1dae1b3436886c30d4e04547f1847f08aa3ac2030c0591c8e016c76b804f064a3c7c15583090f561c3a003c00b000a0164723802f1e5e134c02d8ed70a7e001c46c806101060d6c184832510d9020e78281c91e3e0de444d83730e4e19da030c05d00163cbc29f800700b61af476b402f80ba15b4005c00500ba40dc005802f1e2e0f8478a402f801600bc1c5800d00ba00c4030814901ca020c4128f7b0d461b0c10280978156007c0088099077205dc30e408380c205240698031104a097c7bd86a10d461b2c35786951cca119c0418dcb07c23732041c1fd003e00440418285080e08a42d083ba81070074041854704f609fc09b82711d45018602c8e5b07c23962005c02f0716003402e8005206e00c402c8e6506be025c0a480611cb2390c71b80e91ca2069c6ca81670016062c0738e28834f016402d81491c7a00c4055804f00d60a140d381770212418c8958e5d0dde10c40d941a783fa0a8c3cf807f06da1ac437b8331048d002e02c805b1c7a0a8c1c58e590156013c00881670316002c71486e10dbe01b40d686970d76112421682d71cae09ec20d809a82cf02e4055801103e602642c08d028017016402d8e3d054602f405d804f003a05dc0c58e2900da06b483a81671c8214243d082731cae09ec146842d0e120db400540e980b2016c71e8e651c6e07f4151838b017202ac00f801106ee03a40f8830502ee091c37a86af00fe365400585b5029f107c1dd407f850a01fa04bc05d001a001481b802f1cca0d7c0188059012e035403386a10d96053c5df8e4301ca426488e8f0f230203a42bf83051e3206c4098414f9cca40dc018805b00b238f476780e500b2016c71e80d50f4a013c1af80670d421b2c0a78edf054a06bc3af8445085a1f2c3be841b1dcd053e02c805b1c7a0ddc0749181060a15fc09881b11dd904de02c8e371d76039484c40e986ee0cd204bc05d000a40dc02d8ee9177e3c52017c00500ba003408380b90156025c074850703e6141429c802e81d3017400280970792160433f805d001a00140748149026e07b43db834d0f8104de002805d001a025c2c080e902921f7c07284d30062041c05c80ab03e205dc3e386770f1e04dc3a487cd022a129437886c108b61f3c365865b096e06c41988130826f19dc3c88763026e0d443dd41378bf61f5c42b87da81d301648c68e58814b02ec055801f0022466c17685fd0bf60eea04bccd707c20f7c7a5400b9ed24602002c05d001a016c0028e7d00163a0c0528097052603a41478e7904ba02ac0088099193619fc40685351026112c74a40e9812e0a4c64d867f083a03a204bcc9b017602ac0088097013614ec33f862b05d5029602c8e2f01ca016c73e81071e0600c4027801f0022368c03580c9014a053c358807f010209ec20381371cf23f8c0fe86a30d261b0c1cd81151d2211fc1dc414f814a368c06480591c5e039402d8e7d020e3c0c01886a50d8a3f8c08a8e7908fe1154074ce9107ba3a52052c0b9003605dc074400b801a001402e80b90036002c0bb80a501d305b447540a5801a0174002800b02ee041c781805b1cfa3dec35486970546097c06980ab0022025c13d835305a9002e02c8e2f01ca041c781805b1cfa3dec35086cb21323a3c35186950d8600c408a847f1d2a016c73e825f003e004400e83dd098211541de8e790b4207f4114827b04fa09c47404005801a0174018805b00b203440a980050906053c05180a5034a069c71e8e591c860f741f082a91ef6097c72986a10d461a9c35586f30d861a54374873d03c2072c23f8115001603a412382130fbd072e02c805b1c7a007c008845507720ef471b84070b4207f422c82cd0451053e02e800d02a60344018805b00b21ad47748e591e2a03947bd825f0d42122436585690f0a053c0e58f608d6b0174006815301a200c402d805907ba0aa40ee86e70d4a1b14033835f0d7e3dec71e86b51dc11afe02c8f111c861ad622a80e50c3b11fc08a44ab80b62ea476b4483800a0174068800d0062041c055805b00b212ac35a82a90c3a328476b8e470906462c0d284890a6a42a47fe8bb48c3b1ad4154805d07ba12ac002800d02a603440278731034a18741ba81dd0dce1b3c1988786855315a4154461d8956017435a83dd0e46003439880e5000a054c0688031020e02ec35f836d0c3a11fc29c811503421b0436390210d961a9c84c8fe31d751876006805d000a1ad41ee84ab0e461cc407286bf06da06940a980d1020e02ec055804f003e004430e82e90bee18a487f83b907923cfc7a8867f05560c2421985350e1e0aa43d9472380b6007c0088c9f0e463b82398c059003e) (ReplayFast.packedGroup 6 0x69406880e51ef6097c15186a10d4a1b2c379878507960f1c004405d87a60f5c04b803101ca016c02784c11cfe01746d3806b0192399473d81fd00ce3f8c1e1910e80bb01747328e7a80bb016c73f803104ba07f4681805c80cf07f412e806b01923f8c35086cb0de61a4409983c501460922001c00507ae000400680e50006125c01780671f761e12033c01f00220ee420380d10062016c36686d10d5e1a9c0c680671b62097422a8daa800700141eb83d30002134c00680b90036000c29d852d0a6e05bc27f8e7109520b240bc87ff0fea028633b845f0141000e000800507a60f5c02d8ee5034a0344006803101ca02f4027801f000614bc29c83fd09fe3d4c2548071086a0e1c3c28ff70d9a1b54349872b04860f32001c001000e00141e983d700b63b940d280d109a60034055804f002202646e4806b03021fe43ff86770f321d742b9843b096604d400183071e823c4c37d8f58814b09747554097871632a2041c2c500b6097c76884551dc9020623e865080c302ec095400180c2001400083d707b20f4c7aa8281104e003400380bb0b1602040958f1c8103016c7788149177d01860308001001a05243ef4061800200141eb83d307b201647aa8061099614fc8d08fa519a90186002800107ae0f641e98f5500b63bc40068107017a02e403084b3096a3dac33885670f3243bc3ae84551d8e09742b9881280c3003400081490f9d0006002800d020e00041ea83d11ada02048af801f002201848d083b881030004006814b0fbe0014000800d029612bc08384ef0f9e1bc43e64061a1ce4452000c061000234840028d83079e0aa46b787d30502162a000c061000e00140068d83079e10bc6b7808301020a04052812d01aa039402781310e1e1b34035807100021b0c6678d810836025a096cc890176036c6a8812b8ef219fa06ac0811b0602e400d81b103563d9c687854d02e9029600680611b06001402d8d3d0612359c04083cf1ade0a042c185510d021a140838d47116a17648c4864b0941020605c800d000e039403080051b0610bc04091748107016c69e80bb05460ab46a890411b15020602d8d3d009e0dec1bb8d511ace0a8c06d8309035e1e943874061800a389c00681471a42322402d8d3d000e041c05c80ab003e00446c1806103e607e41bb8d6706123b5402d80590cfa46248cd84a10256191c327832e80c300340838007028e3484644805b1a7a016400f8011003a0a04030837b06ee35446b3867f061246242da84a10776191c3278f7d083e0cbc6f58881103d01861408005001a041c00381471a42360c217805b1a7a02ec05c80ab009e007c00881f102ee22d43bc9189233616d46a884a121c20eec15180db1f12101c20f8879199e04b403580352009001e006800700c202040a4814b1ab90206030800500b233e41ec8e4c80c30034003800500b2018467c83d720c901860068107000e21c400281490e52018425484b31abe15fc2824061800e00340a48c81020e01848cc828100c719fc8cd85b50bcd018602d8007001a052469a8d5b010634a40fe8061003e0044052808107720eec24b85b500c50296003800d0292041c4388c81050207b433f810723121bc43fb810910850206003800d0292101c3d780e5020e21c400280b90156013c0f981770a76018c20f8419198635640678081070e4162041c011003e16e41dd8455092e007411c8063800e00340a48c810cfd0186003800d029232040558035007a00ec6618d551a5200bc7fe4007800a003402c8011003a001c67c80e51ab60f3c2178d55010606c425980a51a92018401a803b1986366c6944061826e0354003800d00b233e40728d5b000a0f3c6aa80830966018c36686c300c2016c69a8c81009e069c8c484551a5207f434983871ab206b620b867e834f016467c80e5020e02e4055847f022a05dc0f981678de21f3a09bc0070dae356c00283cf1aaa320400f801101d30ee41dd84971fb9035603186cd0d86001c0028d5b079e3554006805919f2039403580010f5e330c2038096814b016467c805b1a6a0a8c06d91948107018400380051ab60f3c6aa86d709a6016c69a80591abe15fc1fb808310da0c9434286831ac20cac2e1864d0bb2234a041c8d91abe016467c805b1a6a0c241858d530ce21e4434286830ec635842e188d30f7a1762031c061000e00146ad83cf1aaa1b5c269800d00b233e4072805b1a6a42646a9800b1abe15fc1fb88d90d0a1a0c6b085c311a6176432687bd06561d9c4368797061619c2030c0071ab60014217800d00b233e407280bb017202ac0278d170f4a069406c82a90fa601843678787026612cc6af80630d761ba40ee817702f24294683406380b634d411f87b880c3016467c81a500b634d4027801b0dce1ae40ee82ab02ee05e43838d52800f001c03187b880bb02ac00f80110776026c04b85a104f61b243768228805f007c008841d0da5001e00283d700b6001c7f58edb1fc6399475a40078d46001c017800d000a0f5c02c8e4b01ca1b0c35780310172007c00d801100c20ee404b847f1b7e045421c817700b9018605c801b080e106c6df808102ee05f402ec16d1cd500be006800507ae016472580e500b63b6c36b86a30d861a84018804f003e004479b8071070e1a441008eb51dee11542dc847f092e0eec08a8177049a)) (q (ReplayFast.packedGroup 6 0x41c01883d7001238c47908001000a01641eb80030716002c7fc8e448017000402c800507ae016c5df8e3e8013016402d8e3f05020e2c00f80111cca38e412e81fd00c2391406982a30cfe466c2da83bb0bba101c20f85bf1b2e092437c85468007016434e83d307ae3952000c0050002007400d83d307ae000c00484c10afe3d5c0d8800a8013000c000800500360f4c1eb801d012e016c772800d0292013c0d2800900163c4c7ab87a70af619fa001c001000a006c1eb801d001a052426981070a0a141c35b846b0f3212943ae800301dd019e29b84a4801715a4006801b029200141e9800109a60394083843b0966002c0b386d50f9a1d443ef80a10a89006e0068107000a000400e8083028e029400d8059007215fc03386410c7a1342033c005003a00040068083028e029401c857f00ce35c4053c3cf1b09019e0068001003a020c0538147014a00e42c0867f000a10ec0d8800d0106051c00e803900ce001c00080a5020e006c37884a90ad202ec027877904de02f41b7828a817b02ac008809b0bf60a342fb82950b8217746b68d431a5616fc06d806f01e1029e0a380a500721604053401b8a06195429884a508da00e42bf801b079e35c425980a7117a0f3c05e80ab003e004445183fd1ad6102c285828b1a1203260c58098803715fc05e80b9003e006c6c28d6d096622f405388a307fa35fc285840d1a1a0a2c0c5816e814f0e8433f40a58a0a041c05c80ab0a0e11ac252853903e600e2041c01d0002003404185050a0e041c05c80ab0036004423584a50a7214dc29581f30f6e05bc04c8cb681071f7c2b487a5003a00042698005001a041c02d80830f9e351c28184b3096a14c425286710c8e192c3cb85d90d3617fc30587dd0c32186c1e780671ae203242bf8d188107007400084d3001a039400281070de21f3433b87910e82020c1e7842f205e12a42b487d10a9235c40d882350015020e00084d30cee1e5c39783e7001a041c37887cd073a1f2c1d187d700c717e402ec6531ef1007600084d3001a0e6400e805d028e1f7c8238001000e003402e8147003a134c02c80630fa6141428386b7091e1e643ae8573066e14fc872406380ba003400081470fbe00742698005020e15a403186f102ce12d433887970d361ee4140838b010623542f340838b72029c3ee8623058a097c768406380ba03440068001000e051c0d280e50a0612a409986cf0dce077c1b6833a80bb000400e839909a6003402d801f0022018c04180d50fbe01741de84550a0616542ed866b0bb21ee43ee86770bfe1e5c397869b07ce188412f82611ce90176000800d003a020c06a839909a601741f3872f0f2e1ada02ec001092e0034002801d0106035402e408380c6001c000801d09a600140068e65022a052404180a501de3e8c35b40a58292041c02d857f02ce12cc77988cb1d91020e1cc80bb003e00441de85db0f723e3404180a51da1045600380011cca018c00e839909a6001405d805b07ce34ec697872f0f2e04542bf8d85096604a4335856b0bb2410433b8d4f04b6205a094c677118904561c58e651a5e016c69d80b90156007c0088507230207cc24b867f1ff20db40bb85b51a9e3f5c1dd841f1999018e000838b022a04a40318507092e19fc8cd85b50bb9018e00084d3003a0e64006814907ce1cbc3cb805b1a760014083857f1b0a12cc03186f1118223142e2867080c70004269801d073200340a483e70e5e1e5c02d8d3b000a018c2e2867111760434431412980020e2c00e84d3000a003408387df1a8e1f6425486590ce21e643ae80ef0502059c4304115800200741cc84d3000a003406a87df0fb2196433887970f321cbc3ae83e701de0a0402e40ef89a615e43e940d58292347a031c8b7021a215201ac7410eae15e200ec001000a003400f8011003a051c15487d3006a0eec82687cb1a8e11342ed87dc806b003400e8147055203640d28407006a018a064c1470546032201ac0350bd1018e000800d003a051c15480d9034a039403183af0a0612a409986cf0dce07740bb87e680c7003400e81470002001c3ef82a90fa60a043d280d9000a10bc1eb838b0732134c0728107003e00441de87d708fe059c1e583c3096a12c433887910f1e1d8c03180ef007604a406a86910d82060c08a40d580b60352094c281034a0e2c02d80f11a0632f2078c1fd110903be02d804f1a463fe40778d27054603c2031c21b0b550076002842f07ae0e2c000800d000e041c0968063003a32e40178ff90a0a141c68a80db0262101c20d8c831a3a01c41c3812917423442094c00507ae016c68980db0002001c21784d3001a039401d81fd04b61a442f381290e76185c0d887fb08b104c602d8d13054602ac00f80110776026c2d085b904f6344401d81fd04b608a437586ef0de61c3412382d5060a408a00ec38b017202ac00f8011230207cc074837706f60e2c02d8011003a14ec33f919b083e10642fc85fd197a33046628ccb1bd6177406d82a3035e0c240388cbb0b7e096c12540638502018a096c001025a125c031c38b00c504b61c59189003e01ec0968011035a0ee2096d189003e00441dc8f930a0d04ae35683870d2103567fc8d32819303640d280e5009e03241b881de819708c42de40c98dce1b8c367875f078e04ca051c0cb0dc9019e02d82028013) (ReplayFast.packedGroup 6 0x1c1e22186888e03194c8b146fb871a0ffa37cc541085a3dba37bc1e907011bd622d849e8a23058428846f388be0ef2376c5f91f091bae7ab8f6307a636122a3c34f0a8d1b9e1aa8ae48dcb0d5457446e1844a088c52446ab8d562cb236fc66d0b3a194236ec2250446292a0afc06502bd1b4e32586470da51b5622585728da7093c2ec46d19efe19c2365c66b0ca11b2610f8a888d8f14ac23686c38096011c25240cb8be6032a360c5f30802100c22090c901951afe2fb90c88d7b446c419461d8c3a2a922f4c85722ce1da228cc5e90a31171611282231489146628c85c48bd30d3c1ab85e88d6f14ec7e3445588aa19c235ac10d090d1ab61a786ac8d630e9487646af84423e02356c35515a51aae1a88aa88d532c8c1a88a9c8d4f0d3c61746a58a66160a351ca9906b22712350c13d09a112c625887688d3b0d644de469786a22c722e3c3cb09c6171c33a46958ea61e3a2e3c7970ede171a349c58f0cb23e02348c2f30cc218ea340c0bf03e118861a789cc8c3f0d54566461d86a22ca22f4c355135117164d183511381170632c86728b7f15ac4e2439387261b722dac4d909d63172065c02b0032032a2b6c359152d14661a985188ad70d544d64549869e0d54565454786aa2b3a2a2c6470a4114661ac8a9481970e541c680ca896f0ee42de44b580860262258c747091912be4e18353163912b6334868a8957088c4ca4489874a3e7a241c45f000511fe23f835706921fb223fc7e9069a20c2233c4e30ce11166333865088ab1e443a58f6e871719ac2ec438787160e1a223c4f509f62602222c4530af110e6060813c886b0d3c218c34917a510be0f681a6885b1d2c86d43bd89d60ef433b442796220d1c592441b86922fd220cc34917a9105e1a783fd86922f2a1fbc2f306050f3623a802c879304347e643c7867632721e2c65d0ce50f0e014801902410ef629d87910e824352001c5930cb2000a1d0c7470ed106f632c90c507e903ee0de80fb02dd0e6e31c848687170d5c1a78a0c870f27541a98b2c86e70d5c51140f181e21dd21b7c7910ced0d7e3b9877f0c3109c6229861881d7164407541dd83ba09c2198c4770ca10c2e1ab8a06860f3cac6ae42d782163f32166c019046d0b26220862c855b3f2c24642ab868e2c4a154c34918310a96170829e852b0a541a4834f178d0a565858347163d0a4e05f81f8851b15e4145cfa30ced08061d18fa0835b08040d64289845e16f2140c1b5018909ce7f6829e836707840d9427193a20d4c594426f83b223ca126c34917fd092e58c834d13a5092605780ad04f2009c0b64247869223da121c239047f0d5c1a489f284732c4411ac34d1395084e101820586920d5c4f64203938a0d34585420186ae27e20f0c34f06ae0d244f441dd869e0d5c50441cb96260d344e641b3835606c61a98347137d06b658b834d13a106ae4e0834d160d069e29a8e3a831b01bc38041678caa22220a7c2b5224d04de0a99002826b14ec399413181f6426a035c1c100d5002e2e8800a825b10041ff846d071a1292095c443057a0312094c4510ae5045634683810bfe187a078c7930ce503be0f6882e81d7088c2d240e98b222022073c5ff01ab0d843bd40d18566096205ec027002a08da05dc20704ad02e63118d3f0ced02ae1bd801a814b199c239855b099102862ad90f2812f0d241a389288107011c091407fa1fa0d1c1a68a0080d7040c28c406188da148202dc59d005900c65bb802f8692305200fd17d04be0a2200ec0fb1fb1006e07081f103f20ba417780118a6a2262006c0f3062a04f2005c6450c7e192c10882b304a9002634a86f4800f136c27084e718ad001632c858f111e19ca001d1af0ce5000602c80050002000c00383d907ae3982003c0591a020f5467f400380b200040038005017202ac02d801f00220024006800b18fa33d4678918103e6000c1b6837b02ee33dc2838e65092e33cc33f8fd70b6a053c65a400b803e00441e9800b003603a4001401b87a60f5c00e80610035007605c80ab00b214ec0f98e3080370f4c00583d700b202e4055805b000638fc7188d971cca46040f98ff91c720db40bb8fd71c89003602c8001000a003402d801d00620f4c1eb81530016006c203802f00d638fc6cb8ff9031a111c722406b801619f4296886f0a6e101c02d8059000638fc6cb8e2b082e1154035818d01ce397c0958e38805f006c03f802f000501fe1e980618016340c001401b87a6002c0a980d107ae00c402c80ab00b6007c00880031c7e0ee41dd84970b4216e47fc8e391c8a09740fe8fe30d461abc34a801b0452419c6cb401d839200240008005001a041c02c801f0022007465a818100c2000c67f83b9095a125c0d04061801a000402c801d196a06040e48009020e013c2568cfe809f14ec0d0401d8002016463e8009000a000c67f802f05523fe467b801d00b2016c67a801f00220eec2dc8cf304b6204a00ec00100b231f40028003005e340a00dc18100fd002e02c838b19250026000800900b20014001800b1cca33ca005c0590002002467f800500060e2c140800d1ff233dc06d842f00b633d42698107009e00ec0fe825b0f72205c3d4800b10221bc4407400b85460f2c1e1865b0f2a092433886f50f1e1e6434987490db203ac0ae81a909710026002800100060a0402c8007001a))) (q (q (ReplayFast.packedGroup 6 0x1dc464f85a486bf0d7c2f54cc19f2a132265fc55b11b932f60da816c900301dc03982971001018629580608b9b09042e6472d8e821cb2234c361066d0c2676e83091e4503960728469097132ee3cc8fc499730bd418648099012064a65bc669066d32d627a901b1f8932ae2759016995311cc2ad84d0994f34fc3394c9f8fda086c1348298993719341974c97842e09e221bc53f086d22fe04a88be8fb714b43ed4c338bf2437a0d8c34f036122a629788a8878314ac1e044258a6230ca211c4250cfa108a64ac2e105b60312628c52918a104760248f9d0239324e7ce88c4991f1d8c2d54c8d8cca184c3444c8b80920ee2643c17908123a62642c5570b0d320e0f78c5a98fb18348684c7b87f2147a63acc5b0d121a2c1bf837d18bb0adc8914c5b86ca0d8c0624c5786c61a2415b901498a707bc1c04c518a9a161a627ce0d1aba05247264c3d853e0a7416d8278854b0224152442980e601e42144c2780ea01e42924c1f827213324bbc4c512ed1f5627a84fb0fa930660f690a8852702bc1494c15836a05d2602c1a1033a03d488b42858b320a121cbc475072d1eee33787ba97d72d0c8178b5a85bb0a7414f82dd04f12f561a48ba897a70d1c5494aeb89ea296a39ec73d15d512de6f28d172156337a198c66b06610a162f984b685070a1477a8db905063ab2142cbd304fa0a146d94bd39b5a09fc7524bcb86922f22174c0a9016a0ba2454c16b115109d61588274978f032c1ff4bc1818602c41744bbf837e05d25dac027216920fe62d883f18c92ea627a84ef17d526a61aa89a8896f005c01584b697432d941a48c04965b2cb46f78ceb029a376a5ccc2e3053d2cb65968d0102a638ca596c1470292348221bc4371ebd0f36171829920aa0e020a2c34b153d04de12e813681ff17fc35f405980b2070c07f83cd02892ba60008f7095cb11ac2824ad788960e7420a4ad3857e0952567c5f31597194c7534a899a9e3c4c1e98f148b4f169c68b420d8a5e11ec0b5820d0f5e1492106c52f117214841ff816b0419298e0b4852094932a2c2258a7a948b19b4262865094130d2c53848cb919634a45e08e9a8e6313d439849f996860d245f549cd865603fc32849c59e163adc13e8ef892ef19bc19844c585ee25da25fc4c5097e19424d4c349157d237623988b890f321e43c148cb91ba232a4bbc2f9005925ae1608254925b2f9c1a48b3e9247076448dc44b0af1239e76e8eb70f1709746ae47838f161e0c27b8c5691c73cec79883d71ab92376130825b1a692366337847705f2194246bc5391ee200b408b84a091ab23541a3834f149d235644a8a508f1b1e341a7878691a7193c19348cf89d62e223c6c78d184e13a4617478d89de1e32465cecd17823522464c2fb071d23160248120883310641a783471635106620c8b2c918704ec87240f781ee03e432848c1800200b245fc53b213d22f619d8326917705d40cc48b98a5e147a45bc347163122d607a819c910b112c44248b39516090463a48b181120672456c1e5018a02240d348a988f61482453c3491835228e58c83471655226e1a48a70912b0d24531488f84822bba444c44b167922161ce84e91ea9220629a867e90c70224170829a90c3218c278886090ff13ec496487989de13ec48c487189de13ec4b5486f89c613ec48d486d89de138c56b486398a613944ba486189ae25f242ace5519f60f5c729484d899a41ec26445f184d20fa42f848478b06162c2aa81e4908716442f5483f87e630f241cc12f1c9920ae00981210e5120a62aa868c904f26042738c5c904b43042ba481f89be13e44bc481789be314221cc7c1087120567d883828b3719ac328805b8b36016a409c35514911bd61cc86f4902313e426f891a901f08843fd46af8b221aba22bc4570b49203626f84eb15ad20268b8878e8e9f137c3a744578ece115a3ffc5630d0d1fe63fc86768ff719c43fccf7f22a91fde3078fb10feb1bdc06240918122013a3f9c16103351fb62c885ec8fcf088448447df8b26198430087dd848217223edc55f07f2148a3eccb990bd51f5e015847c8c3f0fcc208461d8c3e2c9a2a3c5470c3917a61d285e88fa71134208474f8cb642fa078c65901e20fd2317c74d0e9e1e4c3b886730c5e17b23e8c0c3057a1f323e7c2d101711f3684e85670d191d563aa85728f97114c0328d828f8f199434447c1887e10023dec39910091eee23a86508f7311443dbc2cb01711ed61ce844b09d23efc81747b388ca15047d447b187e60fd23d7c43f07fd1eae1ce8fa08f53197457f47a78bfe1a1a3d2c10d22951ce639c84848f4306a405147398e721d123cfc45f1eed1e7600b802b07711e2e27887828d5b430c33946ab8d5a1aaa2a4c5490f151e56179865d06191e3627a8c228f172a641a88b1e8f0f1e145b784e916991e1627a84ef16851e0e4c384e912e9001e3c184e909ea25d40038c528f071e1427787828f0b313c2718c568f07135c630442da062150421646978d2e2a5a3bec65d0cb62bda3bcc44d09311dd6599854116611da6282849e8ea31d4449884e7169d1d4627c84df125d1cf649184e115c51cee2218f908e6711ac22c41f9815202cc0fc8d908e6313ec27189768e5702c42b3472980ea4232393c59904311c8e06180b105d510e6200843909a11c3e0cd819f01ba07e237cc3f30df1) (ReplayFast.packedGroup 6 0x409a24cc2d716fe321c2698deb0bfe12647b94def893219c26f5cc8709a61a347fa888d16f23f143c78717126e37865aa835b1f720bd458b4c87990e160a41cc4e71071377e2988b490a5214cc2008b811b6e11045bc8ff51f8a13645aa42d785ae409a643c53503590b5e0d680ef1bc20b5c316885b10be155c2aa8fb11bdd0b5e64382d709a62e0429f854d0aa2182c5b08b5516f211946ef878f0e92197a643cb810a7e14c429a85330a5215ec2be8b4913a22cec5b0845f0aa22d5426c8ddf0f221d043a58f9f10963db4643850e85af0b5c2a88b5485af217c42d858b03762e0432d8deb1692153463e8b6103d624dc16b89d09bdf41442a34deb8a6219546f2c67f1bc317dc6ee4ddf8aa2064c5aa4ddda05a2a926e1c10f091909fe77d8dc304fe3c326edd0950a4515762ae8a6290e3138c4384dd38a6e127a365c5950d950ca6194832b057e08421c8cb470d15003623590e1093e01241dd80290722132426681c5027a00340b34dd1869e244a564c34915911db63c0876d0fb9373626f87fa9b97137c0c94dc9846608dc2fb90429b8f3c6c762825b1ddd29be1a48a6e9413282452548a7914e2e0a313c6270cfd371662d82d518f936e62ea8cc69b6f19942aa8db38c221a1a5a3c37f06fa2284344497182da05cc0e0851e8d0302bc34048ff91fe25c4085810f126925c64b88109168d36be215852d080a108a6d6c6650d1536ae82e868a9b470674020819a9b3b011c021819e80a3014412f82a31fa507de05480b303ed06d62fb8d0c82df03d40da816e9b3703746ccc0410131365e228861890d70e5420145a58ec61c4443585a49b2b0e942d143b18762019a6c9c631090d363e2fe829e9b170d8483e4d898052006408d4a239446042c08689d29447288c0848b4a9b0f01e421f91209b0b07cc070837c989f392c70581491ab505560e081748297313c0a58dd302aa33e20a5c1510296337a6c0c2e306f935fe2fd85bc8913136424447698a721da26bec63d0cfd2abe557835515f535e61a58b109aeb037c021809b1f0a402a35cc0d70d7135ce3c18e0c8423084412a46b9854e1ae2369c2f70da61b7a219c2b718fa0314177844310150abe21982af0d7135be15b86149967070434545d38ba6363a09fc1c5027d006e0dc801a8ba7364c1eb8cb284db0d2413645cf8ba6173a6b5c0890341359e63e862c91bf359c46f8d6e9acf0f3c1e98d828f071e0c4b6c4ef09f613d44b64d6589e613e462a4d61956a2c1e1a58351160d338e6718ddc935b0d2455b4919923235844d6810d13453586084810b1531246648c88f1021e244a531c52f14c52ad61a7835506922ad204bc09712860d3c4934a759ac229d26b1c555210d35861718d6105c60f5c19d8ca09ac30cec65141238092048a53ac2e31a3923fe47f8a21021a273a477ca7511dd354e22f8fc10a1929d653a81d903a6265253aca7503a22672477c90f121a075c4774101820205b253bca510b8a29da41bc347069220da6a8c46b0d951fae2fb915c8fc702d4054807300ee0bbc14d47038e060d5c3f147038e061faa6a7c3490fdd352622885789097117426c8486907b17e46a4481d88be042c243470386b220720c0c84b0fd620f442f83f300f201cc03a87031a9e399c0c08d9c8f4701cc03a87a29a9f01e403980750e0637823f1c3550fc5352629b83af0851351e039807720e520ae2978021228e20aa6a2c53f10151f661f987d90a19350e8ad82309a7f17f47c24d3780fa1052677c237052d23ae4758cee9a6711cc2934d2f805600a417d46d18a721c02196c537075e0cb4619454b8da220ca1fcc3f90a96147a695c5fb21d50a262fd83b5051134a614e8d2781be0262692c55b2091347e3298d1e9a470fa442148f5924a24f408788f49a43194c2f34ae7a282208a370ca5b16ce088454f46c98dc21b245734d1f851e08ca68ec33b19011fd664a87f48b0b07b42c24d1b8ac6421a512ca25021a27523eec6610fb91ab62c986010d59327e3008c9f07e93466044829e9a2b0b143b84d138caa422a4e6c655064e0cac0e189cd02ce04fa129c6510bb208441294d1187e6100c7a9431d9a5e0f647604253857e0c741294d0f8bf60a7a65cc9310692253262ec537075e127a4bbc977005922862218c5c85ab199c2b2868a84fb090465c405380a2014c02b8cfc844f034c15081ff006609f413082d51142089a686c655233d342e32d85411f4d34265608a930446290a681c85709de1b42680c6f10a6213f467dc049093d33a6232914c99c733ec6718ce881f303d407c852099ff14e42524cfb830233a2469c64711a533de30a84430d1533d615e827899e7316c3454cf18c7212ea677cd8f1bd205ec6ef4ce99b4205e46cc4ce382fa398a670ca8d14c208945254cd7843e08845bb4ca7994e188a558ccd715fa087c5584cd7844608845484cd5976a046a18dc25904aa0c6c1084cd381ee046a668c531211d2b1e1a48ac6919307fc13e8ffa857300ac01488c8841f083c15c82528e1f1c3c0db819a92b325640ec81d711f525664ac81d31405002e00591350b79333e21e84330ae5015602980550621332e2fb8298999314a42a6852081e703cc0a04cc785820962662c1c30285330e1628622814314ac0504133861a0c440d78132993f102430c43eb87d619c23b8c5910ece)) (q (ReplayFast.packedGroup 6 0x1862643c2611a7922c60f488b0937326e41ab8aa698bb0aec46f4b998896114c5f244498c06112430c4b818a72129a3cac2410f292b661b482d4901b371462d909c8dc3203456e84d915b11b262758a9885031b24370417d850205f40bd8dec8503174c0bc8da681b701d414040cf819e36fc06d8db4819f03340678f0896ff0d2455c4b7987e6354a4bbc531094d1eee3dd89769507196c6e6402d8ca211ec23c802c85db13642758a82824703841bc82ec8107020c09185bc96e71d046c94b6b883a42ba356c6590d5927460218236895f12bc1a789d096c30d341a489d4928311041ff412b80ee04aa080c1bf020124fe09f832e927b0d5c1aa90129207288c481810f127122864fe834b1375136e45084db1282136449f44db89b613cc5d948a1927a2e942738baa8e5b1a24450868a89630e942588d9487c7135c7d0872d07c52d56334854d0d152d261b38c8c820731743258c3281f705cc07d810309a12d1e1538ccf0e11057e27b815e967711443114b2983720b5258bc5951afd2c062c987dc95a306e46d54aa580e60a5a52ec64d0c9604e40824a2595de275c0878b8883fb07fc0fe8eca93ff11ac87a497592ea28940858109169925d64ba8905021e24ea4fdc2ef052d27461ab89fe92e3363428f40a188e6156c05086672142134246fc6490c86193c64b424b84960d241ab89fa90c325c4292485f90be2c341a689c690bf0d5c1a489ee90bb0d245f3485b8caa2b4242cc6551aa10836013820c8cc302fc33047d184f635821fcc52907f11d7e039904a8e3f0b8c66546fd8bee2e62379c52b21a51b8e0c88d9a82df06240b746df8cce346a362c46b1a010f362fb83cc85bb17dc16e45c78cb6171a106c015041919861b187d08a8721c443043df85ee1b7a1edc0dd215d032606e80c887a30a3c6ba437186e2237c1ec83d507a235b21b8cced06e20f7c1ed8d7686e33d2c1f08d6886bb464c7974345857e0962145c4f905163f22146c371051903960729026859f1d142ff82c98d36365a0edc5f71a2505661ae817e8227198c1e5858f0482172a072cb81059e0354580811316aa196c0ac8b6b09be0b245bf836d10b221740728b3b08a219c43cb878f0f321a6c38b875d1b2e188c2b98579199e0a9c06b853f0a861d7c34686e31bc22c5c1a681da81cb0b3c1648b7f02b22dac0898b5509be196c229869f1a1614fc5b080e50d0d0b3e0898b550cb605645b584df05922dfc2ff84531bdd05862d085de81cb18f4072411382262e04330893713a21bf4335816116c237740ac8b6b0bfa025468986f3169105865c0893713a2198429d885b10be11cc167855b0a422c5c679868b101605841ad8b011ee60bd43c8871f068a1b146ee46fd8dfa2972412c1e907051bf65c08b791f8a1e3c38b86fd17022de47e287990eba19bc0ac8b6b0592202c06a83610a7e33dc15b88248dfb2e045bc865910b6217c58086670dfa1a2c19b8b468cc32cec5528b8084fb198413e4aa582b22dac1648b7f08a219dc3cb87990d361d742b9853f05922dfc0ac8b6b0cce1a1c2ff8d96926f05dc0d646fd86b609f458b46c584d24422287c60b01a9104680d8192859306b46ee85f705c6216c42f850f16c214bc33f86410c7a104429f88b9059233cc34382a510c6197e1048cf4882305646ee8b81036a2d240bb841116aa0db401e8b6a8b9b157c843450f88222d540ac8ddd0bee0db45b58541170205dc0ac8b6b007a344c5a444119bba17dc2088b491a2606b2208cb81022610445b986fd06dd12e61b0837c8823044c20887911f8a176c5bc44118226104425c8b3a88231d0439b815916d6112c1ce8411082a123481783e9030e2d8465f89d0897337742fb811309722d2437e8b730ca63e140d644b98caa14dc6f2411382b22dac27b893681cb14b455240d98482099201ec45d0cb613ac33a8cab0f221e3c3cc87410e921d744258f9f097203942b9803d034a051c08980d90d8a40d210cc24f0431142e232865e8843198c1e585cc82b305645c0417f85ea3ee20acc1ad02b214fc2a68b610aa22d54232865b1bba19cc3c8874b0a1e05840bf8b490a6215542ab885b10be409c64a81ed070206740448c5a82ff2ca459d81590a9a2d842a88b5508ca196c29f84d90cea1e443a0874b1f7a12242878b7302fe194c4e885350a1619fc0f68420965305642a88b550cb62ca432a865316922dcc26c86750f221d041004b298a662a9633f85fd1bb91fce2fe8d128b0b411433945478a6a3ed2285c45f1f7a143c25dc1070fe5126603283e6884319f433c8547084217ec59d86b116e510867c78546875f14d42c242d799860e0a0acc2d716fe321c26981590a6214d429985290b022d244e88b3b16c224dc0858fbd0e821e446ef844d16c227445a48937023e042c7128e211bda142c0e88de3165203ec4058dd9160204bc5aa907d037e05c20accb81190e134c16b8b7f0932161c0ac8b5520fa3fd421282c31692113459d84211b6e0ebc5bc87471975108642d885f190630c40ee43af88820b3c5b0902f07320e8c21085f916e5056664384990b0e24dc32d84a90392134c16b8b7f0a0611343388b3b0f221e3c3cc87630e921b64552880b160204bc0ac815d020e0f5c1ee84bb08b618d403385a3075e2dca552cb2906a22a942fe8d1303b9126624c8b011016) (ReplayFast.packedGroup 6 0x3442028c0d300a138b60ec84449b4f1644419915501d2340c1cc821b0be22cba45fc347124d17c66d385f1117d09be1a9826f139523e647c8353068e23da47cc8f9069a250a6f9c4ef128e139c5f445258c8e37ca21fc52507fe0304092843e8203193c0808cc8877f01241df4cf18c2231d2662c4f509f632e260cc12f19e23ee2568cad10d152f361a5835516312c2e84e856318b522d60f68535116a30624afc95f15332a641a58b0a92bf0d545bf47fd92be0d3c49c451187321442218c7fd08622caa3fec3470ff9209e7168bcd06922c9a40fc81f104d05a6056816898631534618428f851e44025d6c143198a06dc1bf4ba79cde38cc4d14ba5974a2eb45d34ba589d6137c5d24e33869626fa2b5c3570ad5389e087884a89b313ac26c8b4e9c430d5c73289a493cb0d5c4f24defa0fa433c7fa4baf96da13ac5a54a078cb619745d746219c42188450341c38c9619343228105038a070c3454d658aca41225e7c349069e2f3a5ddc65d0cb22eea5e9cc010a822fe25d6c4d917592ec62fb8e330e3d205e36f880d015a07a440a45b58b6a205a560c6851bdd2ad632c8bb09557117c8a6498d9c4e26341aa898e92df35944b746a18d420d2c1a48a908d432aac1aa8aee8abb157423986a095432b04589834b15411f4655a87d117a62a522a7c1e70a9d2fde5fb84e7129939be1ac8e67869a2a4a732c3550d392ec632d865d176125c629489709cc738cc14c49718c8a25c2730ce3f1c81397e06e829a88270fcc2094e5d8a4a43ba72dc5fd212104062a681009caf0cdc86e4ac7958e39525cacb0306922e52080c1010d153956553834b1631386632a8e189ca70ae41dc4e43a05e2d8a4dcc9b91c860d644e94a51821e174a4caca5106ae26525bcc10d16f12b061a48355158125c6325854d12e23632728c555018929f689b8a7c98a732546294e4d8086011c0d04e4786ce183c3bd4a7f875a29fa722c55b2145390e1aa89b89c832a8c1a58b149c7f0d541a48ac29c7b2cf407283f316c52b1e1aa8ac6873719d43c887410e220e6c1814e3b817e02b41754a6f94de297a71bc0af215d29f671b825485db0bb453e4a7f8b2a0ed453f454f8a9e161a71ccb21068e2c3271bc2b305312f2e5e58b20983f19bc60f4e33896a0a6a6a8c5f30ca63542718c3b51bc938be6ae8e0d02a63a3265bc66906d232da716c347069e2c4a4b7c98109d625ba715c5290cfd34ce00a809a90c311ac268443f80c210fc292416983c614bc0b485e08abb11cc2ae452588da14ac43080f50a49071e09d81c6948738ac1a483551485237646e90a11a6538ae527834b148138a605681749c4f0d341ac8a4298ab1954236865094ff19545748a44902f205c62a4a7d94fa137c53f4bd197a20392190c64f064213424e8c29913a20a6a67dc1390235128667d84a09c4b202c22180d49c47184c30880c49c430d4c1ab8b268b371314328447588ea166a1ddc08f0775387e0838cfe93ff13f44ff4e1d89a6151a70dc0950a760672288c53b0a211dde23287768823137c20847ed8a0a43ba135c26b0fd91dae67b86888ec31d843b587ec9c3311ac2cd4e15836e050a709c0b1018207c2708c563018936f629c90ef094211c40cf4b8180d62e026ddc3790e59102e7088dbd081610246dd4dbd9e4e103c6de4e119b7e3cdc2068f2897032e043454e0f9046316a701c5570c2a1a326d9cbbf02ea32de2ab868a98af454404580ef0aaa155c0628c5b18ae32dc86e4d778cce158c6d9419f9aee067a39dc68b0e761a226ffc38108d311a41c14dfd977e0b540ba4dfb977e0e025c0c6f3177d2b962528ae517010ebe2f483af070215542ab8df786c622b2146c28d0c4537d615c83ba8e1f04c43874df38c9617626f7c5571052314c63e4ded8abe1a32414c2e71051203636f880c9053374c63e8828908f14d4423412b81be0272000c0010255036e00080da98eb000463a402d800200b23ddc0010f751cb6000872c872300041c84d878002361a02dc00100b5166e000859a9bd700047d9480d80022032219c0010865359e0008d668feb00043fa4a45800229126f2c00121ad33ce0008cf2992b000464a4c5b8002316a641c001190531f60008c7c91af000446b44c580021312456c00111591fde00087f6902b000440a476580021d926f0c0012245053e000814e9bbf00048284ddd800242da0f2c00103c9376600090b29ba700047d840c580020312208c5410821211e00088469b1f0b9c31648a98a9a03ba350c8a90d4117a62948d8e89e711742f4436f89e60dba6e6c2231fbd371669f863d14ea36d666583f11b57082415dc27919ea0aec3444511812a22fc0cf83e90a21369e2fe80950539345634d8d150c35366e7f6829a904b00041c8836518ea32544124d95869203926c9c53f111930c60008665111a36dc34582c318611f5e88886508d63009c3eb436f8d620dba6c7c54d0b0536362a686869aef30540d04d758752374a00dc37900351de63bc86709adb0f4c7724d698a521c023d3c1291b2e14fc3d34d0b89be342a2b7ce771d7215bc75a4d5f9a2e357c2b78d5a99bb37ec66e825d1be535861658ca69aa70f4c74a4d518a7a19fa69ec52b21d1346e2fd8d129a031964300858499db137c2084ccb812a363a184c3091c99330e24d88c4997714c42c14cab8c02))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c6eb47c999b2096c66d449f893e19f42de47c58be616642de478b8f8a261422689628d331e2c69a44f790aa13dc34c8cfc8f8b112c229896689cb1cc4272478b9dae0f5c76d40a79ae2029c6bd476da03a444c1c047538ea645dc698825f1d591d4e7698c871d411cfe6988ec707ae3b0a37ac3b706e11b662dc837089c7138c74545198a3234ec1ea8d388a330f641f08ee8848b146412246b9815e02fc0f945198a320f741eb8ee08a3335b477443cf9a960f3c6a644f787ba0f4c72c435d86ba146461244e589ca13dc26e897c89cb261c2728c608c6b17e484844b389663cd230eca7b07e62a1a2d1c7530e7d163e2258c4c8a33462c1e78d548a2301cc03c842289c70f74742424f849e273226cc35b22d21f72265c18508290cae569832a8947113425143e3873a0f8a258c76d1b2d12be2c784b089470e741e583e2889337942628166886b1a54339440f88e22e02204cbd90a822f721fec4fb09c625e21fbc6691b190f96885805b14890f0e204840f1b9d0e1627a891b1f463dd21a8c5bd0c96128a1a1c63509150c1e22687ce858f11446cb8d490252188c66782a703523fa2156c1070a210aae03b80730539099e02c84ca84cb0d245e241e187fa2c8a0d8c5fb159506ae6a38ddf1a3203120bccbdf17f230045e98ce882bb192467a8c5d0d11056e50e83cb1441050626c8b4109be2d0a09bc5910b461bd431d400f801e1ae2098c8fd09be23ea097c4f5126101fe04b84fb00fe2f42079c53b0e0101fe03f80f3069e0d1c57740f380fe2bc41a48b8480ff01fc13288f880ff01fc0d58265025e04c432e86710f2e1a6c19c82ab05a20d4c30d85ff069e3fd4079413184ca01fc097865d0ce21e3c38b8353069e10944df412f867207d415581b11c9101fe13285190356099409b807f0cba19c43cc86d90f1e1c5c156812f0bf6197433887910e220ce44ca811f02620d5c58f810b00ca337a098ca0104ce2702097c339132a050403281e1187604bc0ad815d19f205e40988d0682832704179806503c2280c0978fb919f204c40a08d071a820d0c4f442ad83ea1974338878f0e2e1e5c34d876f0e5e0ce44ca87df095e0bcc1ab80550fe20c1c50284a90892019413884531a2e188c1f383e5039e1ae41c2906c851b165442c4265826e099415682c7051a0b4e1a88dd0851b194c2fd828d0f9e22042298cb8851b17ec329865d0ce21e5c34d8881121e114c14642c784ca0b1c48b835512510b1e09b86530bf6220413287c90f8a243415681770cba19c43cc875d0f2e1a6c4ad84530c46186416382d30c0615e47d381a91fcd0ab6132807f0ff909963e88265026e09be32984aa84cf197408682ad07ee0e6410d880484cb09bc1e1843500fe22dc32e86710f321d743cb86ff06721874168850700ca09943c582668c3b38b452d4435878609bc03f8b2b06722c9428384531e750f0e1a7843504de04dc3e8865d0ce21e5c3b788950fbe18743298339179e165433585071a7e3cec1e18e0d021a308c2258c1c8787194c1e180f71916445c6bf461d867214040328d5c886b01fc21a44ab8bf62202137c7d11a3604da0d5c07f086104de2f3807f826e06ac03f41e189fa35720d5c1ab067207841a7854b09560d3c13783530cba19c43cb876f01e618742ed89ce8c3b164c3ee85ff1fe903ce28180f3138d078632e86710f221d040f089c11252152c58f881d1ad22c8a2a5c5f319a112be0fa89c1164a24a40e98e48835707d42f9865d0ce21e5c3b783390bb606ac08f85071c1a3a3447f88ef0b2609043ee8edd0bfe034431641ab8cba19c43cc875d03560d3c42d835311e60d4c257892313950c1e0fa850501e6256474642ab869e09be1a9898e835707840d541b1869e09ba09bc07f026e057e29a870082b3046408b8de4826f1f4403f83390da204dc0ac85f30ca6176c1a387010a0e371475b828505ba095c0cb90011dba3574717825d121504de03f86d1067204dc0acc50702b104de2f986530bb61c042838dc51d6e0a1416e8257032e40040c78edd1aba383474681371cd905662dc8306828717dc05782e511be0a6203fc07f02860aac1a7814280ff05640af865d0ce21e443b1885700fd057e32e86710f22216c70841598fa2050c0ac834f0cba18720acc1590cba19c43c8876310660e640a1877308d627fc1a78cff0fa2041c2a581b1101e057c074892a82bf1e6436c81d902bd203e0748b34836303a45294159828605640d844ab86a623ca0acc1430cba19c43c7871709560d3c71c81590c3b19c43c887630ee6369a0acc8bf02b22a4c4078a4e8957076c3e841438c3a197433887910ec6050c8aa81ab06ae12aa30ec8270cba19c43c887630c3a1dcc2c891551066086c1cc85f10cba1644539905b01d22c72539c0e914e5187630e91550b8b171453b82211529288e615874492e73eb422c49039206288c4b94e658c02365a708c76301d212ba3fdc45318890c2e2b28e1082870c2c59341418282050c01380bf04f11a063408ddc8a971fec2c8854b04360e642f84e338112031261fc3550e1103ce41c814301e606dc7174c3b96420d5c501495992b2289a4dfc9c7138223cc0ac89be92cb259461d87b3187d30c68a98c308a9f14a42a743218c920c82080c6490201048e15a8122841b00a41064d11853e40a414e45098a12) (q (ReplayFast.packedGroup 6 0x2cca107ce2b135d074e57d8b0315e62bfc07287d715f10616710812b8d3a2a42093c18514b503661ad812680bf0f6c371835080a306cc06c80510e3e083c09582e305ad01460288a0500be074c27a835713bd074e02f8051140a074c27a843a83a7017c06c8051140a13d40e9449988a212620e9c65d0ce61e4439b85fb0af2074a02fc05f0cee1e5c39780d90bf620141da8625041e0e64028812b0f2a0f9c1ab8a1887cf114c1f380b904c2097c74f479580a2017c502843b86ae284a02fc6770f221cdc06c85fb036620141cc8051025628141b68795087619dc3cc875d0f2e1cbc3c8873704f6017a21dcbb7089a10ea3cac0d90bf620141cc8051025606cc13d836d0f2a0e1633b87990eba1e5c39787910e6e017e1c2844b0daa0f9c20a81a900be01941ab80a28f2b281406c80510bf619dc3c881d30cba1cdc3ca82c5089a329a3cac7bd089a074e1ab8a3680a328140288af3137a2bec1c281d312491c0e2fd8b03087710ec05c4051940a04ac0d980d90cba19cc3c8873700a21c0c4e685fb140215e62268499994e10ee16287bc80a304ac0d980d90e0601421f5c44b1a1501463ca865d0ce61e643ae87970d361cbc502812b01b217ec0d9836d100a0e6402889d313861fa43f2885509320b1a028c0d90bf620141da8625041e0e643ca865d0ce61e643ae87970e5e04ac4788b3d1076114c34f83eb0af20f9c0d4843b03a6017c05c805104c23a7a478c0d90f2a1974265c5fb100a0e6433987910e6e0e1422584ca8f7b0a7c03d87bd08291e5650282388e071c7c171820f05af0cdc465412b82560b5c37fc34913250b5e1ab812a830b0d5c4ce412b940a036413d81b306da194c5758a5b1006201c4c78a4d14a619dc32e844b0f321d7448d81cd03aa04ac52f871f036a29646858a5708d6199c48b412b8cee1e643ae844b01722d1c3bc40d9940a271409580d90f2a28140c28a4b134a06cc17385f308961c0c1ab8d0d101a24320c2ca05025603640d982d7148904ae1aa80d98f2a04ac502898d01b22a7c4d18a91152e112c1c289b50bb62a8c0688241030a36c206cc69d140a1e544c686770f2e1bfc16289b50bb60d644e780d900ca23c24daca3914c91e5650289c514e61e544d2c9bf13551e565318a73036626345438a4b0cee1e3c38b85db070a07241ab8381134a26d41ad8794950f399c4d14a7386aa2e9a531c98d140a298c53989c5148b0d544dc8a4508a60cdc79d4a73938a2992534c4f5153d299633b879713721a6c51384530c463b1c1308d8294c728144c681b314720d5416bca4b1372134c33b87990eba1e5c34d84530af2072419b82d694972814522c357136528e626986770f321d744dc8a2708a615e43db89a303a623c2513cb6d153e2cd422687b6943b32144144a0d9d6e35741308f0a940b194c49e85fb21ed24f649e8ba68d47362421f456b8ad61a8a501c4ef1695280627a8b6c93f713ec478c9fb06ae0d5447849fb92260d6447949cd89ea2cd24e2c4f5138327044d98355139527061ac8357153d26fe1ac8357152d06364e28ef91d6e3c2c0ff818c935f40bc6e18a589337266c8178998932b18946cc80af04f1261e61e8e3704f126162de89838be617924bfca6514d225f6277902e92f314a429048098cb62022400c0730ea60a0c40048d38cd2131e46984c7065d038e31480e2927f19a449f84ac92e701dc03980a9016a27ea4b3c669017e0da43b549638042009423e473d90221cf24b0c75313191cae056872a899325fc1f9896884cf099c264495b934229ec03e8a4a92b3374c3138dec923b007c69c825b1a99038e0718c7c8ec31d848aa490d936626c468589ae91fb308461a83f3185923e66068bf509aa2ffa2f7c8f90bde23f434a8ac30f722f8247ecac50f722f8a2f7c5ef18111576333855b0ab922fe1858cf286831d2c3b983410f3d1d5e3ab877f0f4d17be34a8c0a851f010c14741ab8bee06aa1a0c3410bdd0b2632e83c5117e1e5c55f82c9156d13065c58b87098223f45c945658aca2fba3ebc593121915965f88bf30d2a2e22035c56500d61f5a48bc2170575243e1b18c8c921b18041f9845106bd23e65c98b8d170e39945c848ef91f22fda26cc59309b209f234ac3c50d2a1f7a098c13109f223ba47ec3f3037923ee2a0803c91f313e426f894891df139c51348cf87e615043bb4811902224742738adc85db0bb45458a8509aa2a0245fc2cb0b0922de1b2816c912b02fc06083651c05216e62f84e713051f3e1bb8f910d150f3e54487cf079d071e062830b06d2071a3fdc44d0ff52166220868690ab114c2268a12909b0c2c268447788ee25ca40ecf8304761a22407c5070f062cb2263c477098e3f6434547fd82e206fc65944098ac2298a1c7c40917b502061c7808086cf2d5465b854d07ee14a41b390bb1bb513064678b8c83a3074426081d9147113064b081d1141900e601c84c107ba354a271c4e312091fc6269908909c9026e0cf8e290135189669482988c3b187462c839d0746312a30ec39f074630da0e8c1d303a230ba271c98703ae258223ac4e31a2d10e62f985bc80b719ac02d85d887a721340148cc0866310e4014840282931874547414789ee052401c81470c49054e1988475118105260a4815307a51f3e1ee83d71e210f4e6f383d31bd1054e0a9814d1baa) (ReplayFast.packedGroup 6 0x38fc55e8483157106be06b812b86aa40aa06bc0510ca604ac29c91870256035c32e81af039e28044e6844d1ac229a20e7c0d7025606bc0e78a97166a2cf422987b6839f197406b812b035e039456386950ce21e643ae87970d36289c3dc87a70cca264a0d7c0510a7201fc0f6833721ba401c15a85e505d6037c45a819d030f22a43328db28257039406b80510cba04ac13781b10f0a19c43c88741030e2cf45978b330d2a40bc59c8399162d061e33887910e821cdc2fd880501e20e6424c8e43169506162fd88050f3a0e6461e807b03aa10542258b6c8257039406b865d0256395434a8e410cca015c099867308a21e5c3cc8ca70d361d7416586c90f4d04ae072805100fe197470e86710f221d2c3a0805103da14d4454812b02672a5c1a58b08825704ac0938a9882572a741a58b0e824f1e7c25d8fbc81af014436885f300a201fc329828501ae1bf4088d0010799035e028815f0f0e176c028815f0be6194c753865d0ce21e443cb878f0f321d043b787170eba035c2de858d0c8a03c472087dd0bfe1a24343835b0a7e09f436a8b0881e32d0c59a839d17d5035e32e86710f321d743c787170f2e1dbc3c887410e6e03941cc835117d6390436a844b0a7e187c26c8b0e80af35e454f405181ae014402b8285024e03c42ed81b302222662078c35701e104461718110824f014402b856a81e3035c0288057050a06cc52a81270ad5015e078805100ae035c2ed828504ae06cc09582e306ae0b5c4c8412b81e2015c71040f180ae035c5268051050a06cc093812a80af19740d9805101ae0a1407880570f0a19c43c88737174e1bf403d812714a62b5c52d412785c6176c088c25705ad015e07880d700ae270c4c785db139e197407284ef0ce21e443cb87410ede2c042ff839d1f423fd44e3405781e2197406b85f30ca613bc33887910e82015c529839d041d015e0d980d701e20144277865d0ce21e443a087970ede1e3c38b873701ca176c0888b010bfe1afc58085ff1fea015c54b87ab1535044659c839d11fe123202bc5f30482164c58085cb0bfe015c7fa8111073216f432286891ac6363c70741119f3e12142468b31108a18e4231810b1a6e0c441868133089e06bc36782ae81e30144078865d01ae176c142825703660db427786710f221e6439b87410eba0d5c0938997133a0e742259185091a246c36a841506aa04443d0412786da049c1aa8357136626ac1ce8604824f0b8c283875281e313bc0d9805101ae1974338879106ae1d042ed828504ae17cc3298e2b01e20b8c16b8997073a266a078c35508760e744d540d781ae23c402880d701e20dcc5a540f18cba014406b80f1167a280c338839d0f221d04481848c81e3035c078835713a60bcc32e86530ce61e444dc87410bf638ac518845f0f1216346bf839909de1212078c65d01e20d5c06b89b916da132c59e40f18cba035c0d9836d147a28dc4e9899f0ce613ac17987970f1e0d544dc876f0e2e03c451d82411602000c18685ff08ba0d6c84e8a2a81e3274c50c8a370b2a35fc1cc838481af014406b8127030a073c1ab8af301ca0d5c3f486530bf638ac57c845f07e6061c0788afe839f278c4de89d91c42194c2fd8e2b13ba117c1f9818701e227820c3c5951afe0e6427787390fa5049e06b8051024e061641d8af4824f049c06b835715f6061457984eb0cee1e4439b84510e05049e06b89d913be13ac2288677030a02e43c885fb058a1cdc3de40d7830e0d5c02880d70cba049a06bc1870cba19cc3c8835701ae1e5c3b787410ca6073c4cb8a1706aa1f7c4d58a150bf616547158d7f14220e644be41cf830e19741a4835506ae180c4d340d78cba061c06b835700a2049e50786030b7d035e0c3865d0ce60d5c3cb869b0ede1cbc06b89971426285c1aa84eb0fbe26ac50a85fb0b2a16f41cc869f04e20f9c29f85ff0bae1a1a06bc1870cba19cc1ab82f30f1e1c5c02a87990eba1e5c34d81b306da15b43f0812709d6365c59d8d4902520b1c21e82a701ae073c61f456d830e19741ab805103660db41aa856d0732180c4d988790c0b0d541c246038ce61e4439b890c8adb1974339835506ae1e643ae87970d361dbc0d9836d0ada16546bf84ef13820e741c2456d8ada28d44db84eb1afe19143d3456d8fbe07361a489f6830f197433987970d3606cc1b680e5131a268c0e68695030e270c4e589cf08a2365c2758fa7088b17fc6c9418781ca06cc1b6865d0ce626344d181cd0d2a19cc02883590f0e264c2ca8187073235fc1ce856c830f1e643ae87910e821cdc2468183030e07542228b3483ab113420a41cd81ca1e643ae87970d36200c403898f024e294c1ac84eb1b2e2cec6a486030c0a07540e6870893472634072865d0ce61e443a08737134626bc4e1839d134926be1ac834d100a17ec54949a3931a039432e86730f221d0439b83991346270c4d2c44d09de1de47d0861f0bfe271c69289c893470e64339805106b21e443a0865313462a5c2fd84ef1c560d424d1c67306b21e441a68737121a2a4a4c9c6730f221cdc59c890d15452636028865d0ce61e4439b8b2f0ad624362fd857891e32794581483b86ae276a3f4c359152110ee2b5835706aa38ac21d47e5924e0d3447947d786ae0d244eb4795937a0d34577469d931e0d34527443ba05e26c21a8cb2f205e))) (q (q (ReplayFast.packedGroup 6 0x168453e8507067635744738eb71dba00cc15d81fd1df208a40048fd4842f04e4194420f806e1f420acc5e502be01aa09fc347163904161f9877681af01044ca406b806e06ca00fc3cb003e2474696405f8c96056467f4037801e00dc269805f0a8e1e0c3ea87310a721fc487081170309017e0078e2501aa00dc269820f020a1e0c02f8d6f0b2a01ac1708d7f215e035a035ce2501aa35bc2ca880b0cd244e471d881d027e049c2b38a7f08d6127a02fc00f006e0d84107878309a601ac2fd829f00be0e02082c20f001e0d8401b84d300d6176c2f9871f219a1bf402f8104841f003c01b86531b1601ac2fd90f70a8508362358c1f030b0ed41d68448827f397487783c1071a10fa035c9fb006f003c3298037030a0d8433480d5056e01ac3688d1b19ee0bac89c8e3b0b2a027c06f8391024e074c53f846d186203343b4406b801e00dc06a880b0a7e0adc0c28653041e01ac2fd82e305c220143ce8f9d192630f40399001061604fc33b880f0f3232e43c58ff280d7003c0c2803701aa0adc329820f101619a41b0821719ee0bac2ca81e901be0834395806b11b245140cc88c510090836283820d113e23141b842178c520352107c53503da362c281858a83ff14e400a8119033d074e29c837b033a068408b8174839f34cc217412b825603920d4c1ed0a6a17820c2c037001e06142ca893d05c235fc85781a901af17ec14e85951afe19b43298c3d01ae085a0d4c93d0bf606142ca8d7f006e0b84857829d05b61e7413c408381ee020a0c2c037127a0b8c2f24037801e194c01b8595030a06a42fd82991afe422c0d7c66d0f3a407c67a85d88353061401b800f06c2389448783810dee078c41180c4830f141c1b84185801e00dc33685950ca624f42fd8299053e35fc8ad90af008a06141d684c518aa1ccc40590f70e5506163ce898682e31a8c69e412785ee0862088c1530c9e134204fc2771f061b4a01bc09f006e1b442f2409f801e027c2fd8299053e0d8406a880b1c4a0e0415e80fb8376377204fc00f097217940078037013e3894405866906c2391c2f986531a1a0e043e7846b0636258407d84c31936261207dc4970e01027e2a58037806e027c2fd829f0bf6194c2f28285022103663cb869b01b22b1a04fc09f006e003c28385e50be60a1413b8e4706c2202c12a86f7070206ec4008d66806f027c01b85e50bf603ec14c41058bca03ee14283cd01a71ae413c40378bca027c283836d0c2e0a1413b803707da0dc2066c55b101500de08f85a1050624642e98df91c02381c01b81ff0542033416c870d0e161bbc804826d0455027e04f815f0bc9027e4c181050b7a166404f829919ea18b42f2409f824e041400785bd0b3209dc08f8185002a027c069864514ba05c42a980fa830b04142f2800f0b7a19342cc8e4706c2362c12a893e820b17940af85f30f3a04144c38298820b0fb408e81050f3a09dc06941278ca638aa069c36d0a06034a082cd8b001d034e14189191c0e33ac6fc8e0101a6098411383491191035e249867e80ab1c042f2405186c219a41c8400f80a2003c68d8054814b191c207400f801e014403f80a501ae01540d88b95020a074c1a484c1172104162fd86530cca2c5c3ce82b9187a023c1dc40d7814a014403f86530be60a147538055039e1c7a052c0510ca614d48c380558d42003e028865300aa17ec84580a500a201fc02a80d7001e17ec32e81050c2e201433987910e821cdc30b839912fe0d240c28a52820b17ec329867f14de1bf414281950799036606c834906aa26a471f8ac51cca2ada06cc0e500ae04cc7328e4081af014432984ab00a9029609380559486003e02880d7001e01540528d1b09ea26a2052c00f00a201540d780d71a36197433887990eba1e5c34d8355158e0d2455b8abf0bde0b24222812880ab014403f800f035e07b419b837f200e0ad46898d1b05d6179406f88b5030e4512007c0d700a2194c05285fb001e22045ea400f814a06bc06b81051afe165400783490ac9003e32e86710f22035c17980a5020a35fc2c687890b2a194c2fd820f00a20364440845f054e003c62186951881003e23184610cba0bcc338878f0e2e01543cc875d0f2e1a6c3c887410e6e1c4413883a709020c0c10e8d491676365c09490c70352333c00742a798d61a546344271891a0c0419b8eae820b036405285fb01ae197433887910e6e06bc08283490af22f5a082c05100fe0e6406c820f014a17ec152865d0ce21e443a08f9f205e041461c8c43114a199c34a8c41121e35dc45f41058cba19c43c880d9014a17ec39b81af0af10366028807f014a17ec32980d7041e1974338878f0e2e1e443a081af05e619fc15383991afe192c32686450b32165415d8c3d047a0a640c7819704e20b6c08280d90ed50a9e1a4827d980640bc5f942718bf616646f2808f1879083e052812783620142052c0d7014a049c1a4835513522ae4275820e824f06bc56340a5814a014403f80d706aa07b429a8e1d0cba19c43c887410e9640ac5bf89ad024e07561a48abc814b035c1aa81d5035e035c563820f09a60294370420f8cba40ac34a86710f2e1e6434d875d135a26a471f86650f4d075602888a900fd06be02886d100a20a140d7815f00fe1c7c0d881cf8cc209e20d7c65300a217cc75385db01ae06bc17983550692) (ReplayFast.packedGroup 6 0xeb633486530b5a0eb221ec5410fb1017e718805e809b01346f2443b84aa1ac4108441f87560ecc26243ad876a123c1d6859a882b18ac2ef440f94f20d4c4d043f993420d3453843ed95b6043c4dd4225844a241c111891282c7058c5b243e78726100a1e8ce250ace202a1e6c4f123090f065b08b1b06ae27f21dcc3af15520d2c58d43af86aa2b221d3cddd05350d463538b6e8603311c2c78c76844b08943f3412f89f604ba177c36116a90b36185880a854b139c59042718b42171211dc07700e60a6a0ffc08f03fd088603a807700e6451414e42038a66309c1fc80c4831b01dc5524161819e01fa095c2ef11ad048e333846b109903d62af8c7a819f080c2d0827101ea033c2f3809505c61bf40da83f1041207fc11b41058b4a088c7cc40cf84e2080c06781ed18ae03bc6288557085d033e4118105019e048c3338dbb03f9048e07a8271040619544118105019e048c29d90770b42133a091c3010cee1e443b9868b0d120e442ff84430f9e1fb423681890256348c85840cf840604140f481e301ea195441185a106c6316c067866706160b3443040cf840604140f480f50caa09c44118c5b047614ec83b812306ee0d8c689836d060219dc3c8876302c219940908221019e108c1cc85ab1066141410d8a0d03190886101853b0322107c28284a682c303d432a820304e214ec83b81608243361c42c4105a032080c07a82710b420d8c1b28105024235dc6628e0f1bb219dc0458791009e1dcc08b8dfd197e34941f485ff108604aa090c6550a7641dc2ee410584e2080c07a8655060214ec83b86770f1e1c5c1b1835b0b420cdc1c182eb0116013c08b82a51486088c558822112262a4c0bf8a9a81eb080c13881050a7617f46be91431b6a36ec29d85fd012a43fc0ce80f50241041610182710a76168408281e303d245941a88d7d1b76359c2f342cd827a03f41664105820a08a20d3c55f0c222232082c5a1046640640d3820304e214ec1ba83510cfe326464e8281020a022c7d586b7009e03d446241058a7619fc1ba83631c1e0bac36f8ca30ae204121a8c2710b4215da166cd7708ed04866028121002e34420d3c20304e214ec0f681a7040603bc2a685550aae10bc0458e0f1cad069e04a819d01de07040d381ed0a7602540ce85fd0a363e4a152c5390cee1fe43c880e50ec616942d58107073234f40cf41cf839e0b6c152402b80560b32138c2710b42179a0e7c1ed22a20eba00ed03f003a066a0d4c1a9039e05d2138c2030b4203ec102913f05c607f41b282710cca178a138c5f705c6359c6d58862840b08cc07d420384e2080c29b86551f1e24f2101c203035a1f5c1d38204840706b41a88203074f19746814373866e36021a8c7d70f2909c61b9835104e10e161a489ea86e708741a8c35106ae0d441a6831104360dcc7c0859101c90dce32e8aee86a30c4410d83730fae19741a84373937a1974188821b06a319cc3c8876304ed035e06b8d1086370e94245431181f606ca186c2470fc90c0640883550ea10856277887e80af26a402b415d842a0572093c59d024d0bbe2378d7485b3198c60c42d78cca33c2165c0a918a50b262038508858f0b8c5d842a5a2a2211a00dc2b500350a8668f83d085070cdc412421984320672115c6670ffd08660d080f5177d03ee07d822a820b140465240fb81f604141b08e251c8e086486681e30355086607d81051c4a03541b088230fee078c3148380820b03ec08285f705c6450415281fd06ca359a082c0fb020a17fc305821905062ad43508a430ce60a843cb80e51c821dbc58042838c1608f416341058506003c07d810504320b2416b8355069226a45628d0905950b5e3be80e50b221a84099805714861abc5498a9b153a0bd446742c990460b1e19b8816820b003c07d810506ca208c16386650b9a0b22165ca8315750b1e00780fb04320b1c1508a42858f04141b28823058e157c164cc5b1ba607a411442c79486349455a80e50d42390433986af0f2e1e3c549876f0e2e13620b4c5450d0d041641181fd0e3a1a2484e868d0c7a195c29f81691542290c15080e50b221abc5498a91152e2a6c54e82f5020905a60b4852f12b10a0e07d915105060d8406a8e25196e1fda141c0fb0506454456080ee85074544141836503da03bc2aa833710290af66378c791b2e3122136c69b04a3301c6098d9717bd03ee07d822a839709440e540fb927a1bf413683611016389472380fb219909b613682af0d3909b649e871f04d20af413682230d7e17fc3b081ac84db09b415ec00f127a0b8c0e585f7057217fc30580e50ee21e5c33985c10f510ae635f893c855f0d5c37f42a782c62c62150c2230d2638fa141c68d0aaa155c6e981fc84ef0e7c2d5427186920d5c4f5424786ae091a136c00f04a30d241ab89f4849f216c26f84f912f508ae00785e684530cdc1c14227869a273a10ec9c3069a2c22074c0e901c908660078aa0841f13d436a41fd866e0df20d7c259057e0df20accd2f072500de03a80790a45003e00780370012083c2ca8d7f0bb625cc0ac8289075a131433685950676093c53f4159801216541078d7f0bf6176c01b800f0f3a19b46888045035e189414c808905de40e412885d880d70d246f94033836206ca004c5e5001e05640358037041e076c3c181db050a09ec2f98669060a)) (q (ReplayFast.packedGroup 6 0xae619b880b067508c64ba8e08836f194c2dc85af097e0d7418a8336823b24141ab893a821f28fc51983f3143502d6264898a803f155c05a801f0be615546ef862d18fa1a141658653023a02d605a81b70d5502d600f810f001617cc1c086850c59007e2a88ae70bb6004c011805d016a0ba4118801e823b00440d940b5802601dc02e85f30ca6004433f811d0c49007e05a802304aa003c47288c7003e206208ec5b9023906de02e800f0b721c0408ec57b06e1043e2aa85571ba501762f9805c80fb032c7ca401b821e2c12005c5f30ca63de415c833b0ca604742dc87010a6a14a42988581093217cc2be807d0c5a176c00582b901c2384c0f8811f003610040db840b02960c9403f896885731c042c0857d00fa14d415c411d89ae40dc26b865308ee006c070811d02be07c40dd868c823b13e40f685f30ca619fc0318cd10b020f5408e89751c1a382c1f08cde89f3135c1bc86530be607b407085bd0c8a18a47c5868e89af17cc31684778be6194c33f85810afa01f2210c20307962a12112c6530d95087e112821e86b307bc0f3890f1b6e03121a0c10b02122bd2177c33709e1083e0728b19041e2d2c1778b6308be179c3298bcd04962a9c25d85fb167a38f44408b6d175e19dc3c8874b068214347b785ff0a7e41245ab42ef8bce2b1c2fd86531d4e092a153c52d21b1083e125820f16ea14e432a9187158d083e17780cf054e2db41ac8b3d127213e433b87990eba351410742ef86b22cf41538b6d165624e427c86770f321d7449142d98d7a0392153c2a709f624e2153c2ef06b20a9c5b18b030e8610944b8854d16ae24e433887970f1e1dbc38b874908420d6c7dc82d905e20f2c62a866516f510863468dad0bfe2dec2108a5e85df228c15382ef16c50a9e1ac847713a610945ab8465054e1d343c98676854f2cf407282a71eed11de21881ed084a2d5c1ac8b3d01ca19dc3c8874b19d214fc41743598496195469f8e54827b0d6449c40fd827a03f423b43599276025c28487bf10160354560850909ae0394498850f126a164c06a85ff101614fc1b08e470f7e171c49782cd0dee23cc65a835903924334489450989ae24ec0b089330bb6142449a892512120cdc12081af0d31142603f893a89af135c492893b02c224cc2ed890901a20cdc49a84f184821a6226bc62901aa025a21ac91308130d2c49342d385a624a21f7c2d11211013e391804e874f196421a85c884130b8c2fb83611c4a202c3348e47219a06ec10483a6843f247c499821f12210f56299853506210b060f280918a9a3634161868a805b14ec25d802d1f0e10a407a8409058202440f480c5121e177a160cf87081214ec07a84291ba61adc6b34091805a14ec09a8f8701ea37fc29d84291afa1adc027c2eb18b64202016c4bb0a7619e42fe85f509e2191c325864f103a08cc1608e3b0e4644e46dd804f141600b46d183ef0121013e3238dbb05661d7c02783d4858337fc26b85fd097617d427888a90466191c23684730a7607a40f191650a02001c3a985090d12388c160450986c2316c0d38344809f013c1f7c3ef0a3a108a12cc2590cca1c92278c4f11f56022c211851b101617f425d8aa1019e0ee2278c53b01ea10246138c5b0bea031464684bb0bbd135e2fe8a428583331c160836119ed12ce5859048835306a449e40d98cb203643394385870a270a1f6c5070a722b92030c061023d0f563ed8dd8876f3fbc1be43439996197c1f8431d89ae4642156c53b1a55080e1018c1684b716a43a383428413407c723815d1c4a202c15d881d065e071410490cd1bba1bf2101c34916f906fe79e84b31c9d015602a85e280fb160c29a86a500fa0c4465d81be80fb32ec352807d037f0dc42dc83b6821f279c0878baa80fb01f43528cbb0de901f63528cbb050a176c4b585830a6a19f42c4862906e20f6c08e829f063a06fc1018a6113aa2aa43a9891d00fa0f541ec8ccc8407080c54089a112b62942101c31d0ea6247410f851907aa0fb412d8e04837f29ec59f821f15a9064e2a685fd0a66190431e85211b1a1a2c0df82c3040602341248c5101c20a6a0b9c45f03261e443a0874b10960ab47cf409b813605ca21ec4650879137e5e180cf177913662838d7289a337ac0f480c48983130467044cb9c9a08c2260c4c119ae1b7455444c1951a335c57644bb8ca61bb225cd0011f1512d687d825b0c350c7639f831d07c20f5469641f783f207da255cdb7196e2d2406244a7845e08b4460449f92160d244844395913629821c6c49f071a0e5425387c10a2e1c02253c5f30b7a129c11684ad0d1a110467a8629080206c42f984ab06660d72255c43f2199127e24f83fe894f3f3c5e3849f8f5e1104346449981ba12d2138c27114ee2c9c10f8acc891f012c0228d10891b0cec1ae445589be1152131c39f22de098c2d5448b972e0d24582448395660d5458240ad815e02b41b544818d62082a237c57f197a25e2196c0d11b7218b20becd0502fa0f5c4754009865a0022233c65b08cd118e222844e82fb05f4734817d1b3e378a227c5fb1a21013602685bc814f029c37543ab8ca60eac1d985ad089d11866c2837e889f13143dd43dd86f210fa10bc66f098a085c46043b58bf608bc1da8804814f029c1eb83dd1e9d11162fd8599045a16f2221c64b05122ba221fce5f1cc5) (ReplayFast.packedGroup 6 0x1d2c014894b0fe625144a98ce91a8a025a0afc9490cb6251c6f9845d0cea1e443a08e27091223dc4a28355122a02542fe8173077a252c01480ac828b4154197412f8446127a081c103001d04b632d845481eb14b407a4125841e2e0a088c66b022101de03b88008243193c469410181e2001207fc8b3177103c61a480ac800b015c21380f116da2dbc52d800515f6033c19b8b670bb62da41208100800b2dbc213812101fe00145b340ff81e22db4213805701fe015c21380f116da2dbc6958125001e1bf431a841d030d04964988b6f024213ec5b486590ce21e443b985b9030e04845b4805701e22db40da863516b62cd40728593229d048621380f10a1e2db2080cd81068a1a62078c0e516de04845b380f100ae109c08085fd01aa015427d85ff0cee34543cb412181e2109c0928b6f109e04b440580d506c21e5c2ff869b0486186c1628120824b2dbc0788125084d03c65b78afb078a1e443cb87410d3605a44fc8787025e2cd4078916f073a17fc692815e825f015c0a2812f16cd05a60a28b6700ae17ec689824282bf27e45a781411f3d051621380cf16dd04be1568238825b331433b412596d203542ff880b06c2194c0568659028a17ec8c3820916da1614162824307021bdc80081bb00024562002cb69015a08d434980050732040409a85a1050104065b78b350b42213c1b080d51016090c07d8055043608cc3498b6902420dbc148810082431bdc1c081bb1c45040668989f8800b00145b740f987da07d2064c9f9162225345d4810d0cee015c11f87910e822dcc8c2839b0732086c09a80fa815b03244fc80ad181a2ea433b87910e822c441ab89f300ae0ab45ee839d079a2532064c2430a7202b4329918700ad02b64a68c0d09f6301c0568b110cee1e443b18741019214dc53582230b561eb411f8399020e2b92064c9f907460f32056cc0d17ba2c44603839f198a19dc3c887630b56088c53540918a6e34aa030c0d1035d00a6014854d019201840ad807e80c300a40648386805330c462891530a9a14a4014806103d6062466485230c8e024409082c080c314a42a6802901f203240308ad10bd2191c23740618a9a00a465b812500c100a601491530cd202b4160810116aa032409790a1197a009c096412f8a520fdc66486411f5e0d9a096c33b065502b601483f7088204bc2f490970a0500a6064818b00fe057c2a68529040600a40dc81691b1a02b4323863d0a3e0dac06182bf066a1a6435985c30df604b430e8f2482d300a40dc80c902d902b60dc80c900fe15347fa8d8d0c8e18f46649107220a02b488f836b01860cd40f88169002206fc13f8ae28053062c8a9854d0a521a2c34686470c7a1834307851f1992079465e802920ee0ffa0c5c15f0bb905b6161836a82d3062c340415f8a5234ac064807f0d5503260648c51027b07b449e40c98a9a14a4695813d1152057c0c9851f02d20304220816d18a21a34013801501920de482a80bd052d05a64548169032714a40c98f8e82d314a42a6813d02be147c1ff80290a9e05b20afc64708f622dc345413d8a9a14a4664852302d211e47be8940825f157c22086f2817730cc007405580ba24cc09e801f825e24ac00f89390016176c49889351276003c32c805508963e9c29f8097101602ec0af401f803e24ea0afc90905de249209ec7e5055a10d202ac05509ea24cc0058930825f24cc02ec93b00ab025c0b0805d126a16843df84091226243c1b0880b1c4a1f9402a87f51256078c0e08e1a823b033c04b405d927601742e087970d361e443b980e50b2219647c0821b05b20b4c09e8d010d5a327c16282690e0a24aa02ec93b0cb203942c881611f02170410d87910f2e1d8c3b9869b01aa17fc1d385ed04d2249c13589130e3e242425a893880ab24cc203893b019e03ec06a821b046617fc10482631271007e3f2892b00aa1e5c34d916f0bfe007a02ac4670cee24bc10a8425025d007e495844d0ca6188c1f7892901ca180449a86650d0e035429f89250cba10d434f85fb110224c2005c6530be638ac0af81ad02be017402a854b0bb6007c005811d069a0d5c0db8b150f22170210ec0230026350a0dbc74104260874587839d0711056e40581b2823b017402a800f0b7206dc2a585db02be056c15484ef064a28544f0839d0cba3f2c08e43258bb6015402e800f02be152c0db85b902b60aa403f86c10176164c192898f1392270c4de83f3073a0904771432580aa057c02e865909de19c41a489f10f221d043c7845f205e1a441ce89d88553017402a800f0b72007c405848c82b7283c5108a1f02b619642c983f31fea17fc1b885eb09a6431208ec97d145d019615480e480ab017449685db040606dc1e5805518ca24dc03240558bb6080c0db83cb064a0194516853500a901962a5801f00ba002c36f8401105e26840878975023e04740328ce6864b176c1018593036e0f2c2a5832506ae2d945a68b5907e6117c1ce8ff5090a17fc5114325803e002c1924389a05e0c96269858885970cdc189903c8573176c82b828512d506de00f800b0b12152c28186670a96140c0db801f0712017432983e7001620bc08f82b9001e25d470b8ce51bd2375c0a680b4857316e415c835c8463129c49e41b7836e152c00f800b105e047a0dbc54b0a06007c02e85f30ca622040db800f0462)))) (q (q (q (ReplayFast.packedGroup 6 0x17ec144803f05f204442f2800d0fc6112411a8d0d00b5003606b85fb1a26003202dc7c10802110402d400d81ae03e43268289007e003417c8171023604c416d82e1059a06041ab8d4e82630b2c1c1411181ae03e44ff802281af00fc0dd82f701ae086c11b811109a604c407c89ff001a05cc1898143867643342f340d781f20bdc2358143094a1c8406b417582f6043a0a1c0f913fe0c4400682f70cfa34440a1828701be05cc19d82c70bcd05ce23a80cb231e179a0a1c67d05ee05744e8403f81f2003417c82f70c9a11ac29b85fd085206bc01f88c102360e5c70d83fb02e903e607c82f705f205cc03988c1030a00ac1d485e70286076c04c41bb83b6179a0b9c1730bce0bdc2fd85b91a2105ce17b82dd0b720bdc16e80f9046d04c60e587f9035903e600682f7035e01240258045091e19f40d08172801b04c417b800d035e0444362864d051217dc24781bb05ba011c07c82e3038106ee0208087011e03e435c88df058d06be23585fd01260ec40238d108263003432682890bcd044623584a10cfa14e424790e31f36035a006c2f90cde396c0d7811109fa27fc2988185001a1b5a088c131052604c40e685f7035e227423586550376044202dc2f90642016a088c2f70c9a19bc343868b0c2a0c8c08841bb839a17ec17b88df026206bc44e81bb1bba378467741cd8262344c0fa41319cb60bdc09881cd1a261ae446f82370c4907362fb81310bcd070617b866f08d6195468989d10d72325a098c1af1cb60be432685fb1a3606142de849902620dec35c8206826319342fd81af05f206142de8e5b1a36126417b8655076e03841718f8b026204442f241af816606bc0e085fb1a36413c11d41c1835e07dc8a085e6835f009472d86f113fe14c4695860682eb0be40aa88c302e905ce18883c0826304ec18f831508c103c618881f50676032c34c8e851cee345c7448da104ba103453d40e394f226840eb8a8a81970744271407d81e2109a011c07d0dbe19a404286fb0046156c46e8ca88047021403e802315b2391c36f85b9019634ac0d5853d075a0832065c07d004602142dc800f02be17cc32980cb0c5a16b446c818505721f441b086f7118a25d40b98394819701f401180850dbe057c56c86690ca604c406f85ad11b206146a888c51175021603e80e3071a08d401180850196194c2d788d90461038e1b0848c810b19a436f802302be2b640d781f1004619a410a8ca90dbe01f40658401046a2b640af81af0b5e038c04281c10399038e2f980230c5a2b640af80e303d212320d7c5f30dbe377c2228089035d085601186df1c8e2b6410a835c846b165c1cb42158632134419d40cb80fa032c00783610831032e33485f30b7a193472385db019612b419784c306e1032e12a912f0f8901f6011815f00fa022c046893c80fb12ec0118ad90dbe19a432980cb1bbe18a413a86891a4a1a1c03e8423076616e42d6841f0f76116439384bd062e1b5a065c6df019616e4687893c819717cc72386690ca636bc21183930196081e46f829a83e3374c3e84023804602a42f9865303e20d8406a880b228212ec83c8f8b070107c60118079897606ca011c79b03e2391c01185db04aa02a403c80d5228241e4187800f11b6233447488af10320fcc2258dc683e320dc89d41eb86920c0c4af81cf821a032206ece251016194c64a85fb05360e0406e84b8839b194c46c8669098a23043288207098d07061b087d0837f033c4b741b983c60e020dbc195070506be15d829a8327223c58a418b91ea0d044ed810d137905a611183a506061c4c38a876704b5015602a83490191053e1ab81cc826f11940b44131829e1cb2081c5f705c6463c1db90910dc5017602e887109a604c41fe8cd10a62040c69585bb21ea25dc23880470236151c3e84131903e1d441aa83570e7a346c098405d80ba093c26980e506aa0d5c1a7813709ce2b8451481cf185104de4908901039e257202ec137069e0d1c02e84e7161904de438818b0e6204dc32d885f10e21cc40c581370cb6134c0e78bca826f396c298859109a619cc7c087910f1e086c3b1813706220bf40e782a500b9062e0c5835510dd062e27d805c83131604695418798fa031434482b50c5905ce66e87c904c2097c6f8416d892a356a0b4c4e10ea904be8aa80e481db117c3da839d09d214fc24282cf0d0d03264ab80ed019204bc4a741658a6a417a0afc6df15b2391c062412f80aa1f0c1aa8097048e245406780d506c2389416a87f5093e184c111869312a103264ab805501921e4c1aa8247122a346c0978ba90ced032602a80c90976091a064c055019204bc05640c98ad2255c4a280c90f021d64076866700aa1f0c1aa8097048e245468d83371752205c3d38954823b0b4459d40c980aa03244aa8355122a082404b40c992ae1e040768055023a25141aa8097048e245406a8d8b1a3617fc6cb80c8823b12ec18640ed80aa03b44a7811d025f0d54123826f122904764ab80ad01da253c4a480551b9604744a3835711ee1e443a084bb0f56251208ec0ed129e01541aa82471a362452076c957129201540af811d015a23bc28280ed019e0d3c4a140ed9292372c3c8815f01da252c8778107025e1692076c3050a821d3c20884651012068c7f880ed0d9a1b6c1ab8164823b196c02a811d0ce60d5448a830d0f22) (ReplayFast.packedGroup 6 0x2f0c00d8bab08a243e426a8034810f0b142978665010e09040a786650a5e19a41138192810f14bc295852d005229bc17683c10cee1e5c34d82af000a2cec529407180de199433480610d320dfc1be80e10c7a01c404380a10cfe14b404e8d81099d027604e823301f6080c260824112b636a2050c665082a0df204dc2df0c4e1a34049c55f1bc1021e332863d082a3a9a038c6690916033c57e8349171d01be332866906fa0dfc11e806f03ce20a42ef806f0cca19a41bf81ed00c201c4101808713ce0d345cb408789e20fe2038c06f06fa1994334823d06fe079c4148e1500c2021c0c4807100ba0c22043c0e105d60adc346805d0afe238a038c1ed031234ac29884db023e062c706406f80de01c41be853f0d1a0dfc070907880e301bc0498a090cca19a4030869901260dfc0e4806f00e2021c120848281270dfc0e486650cd201bc0388ced06fe0724332866900c201bc038808701261a641208aae812719a4332837f039201bc0388ced000a0dfc332866900de07240388ced1025021e3328203010e015c2088b5e810f199410186e508221b9a038c06100e22b7c1aa8b5280e31a640388a4706aa295a038c241155a0d5457b406f9b0201b633285e480bf243c0d380c4809b05641ff404783da14d4323864f07ce011c0528da2808f11c40f685350a8e124404d819a8083011c0268040808f0d3c020404392da0a3422340418082011c339804100be010c036807100de18c432e8093105a212406a880b0bfe14fc04380e48127010432e834910d20d2402180410c62017c036807100de221c44880d5101617fc29f80878c5e144a02fc041010e017c32e882d069221a2043c041008e010c066806980ba19da02fc0470ce60102023c0690f22017c02340698f22021c049834900d1024e41083551061021e23f85fb0e9601b40388d130362021c1a4887d2172221a043c06d00e2210485c884880bf1dcc85e805e80d30d2c40d405f9b2a2242026c3471061011e445834910a1010e43a8349106901064328349112d00fe26990e109c900762968f8e80330b8c2fb8d66802b01fc20c40138032028400a800d003201fc72d8425003a004c01080a90166046c0f9802583020d24034401d801a11ac333801500fe396c00c8655003a17ec19b8391122e0f74065838305c212cc16b85e4803b005472d801906221954333846b041608dc00a800d00fe396c00c83110cce11ac32a80430d8619f448b808705350066006801500fe396c07d800d002a01fc68d81db1cb61574689829100321e8c00e401982c2109422386770f321d7403f81c903d2078c00c88d1123622aa00cc161084a111c33b87970d3601fc3338655096617fc71182bd01fa0094679853f196a31cc3fd8618802b003400a855d002a076c29c84250cce003423580190672010444e804706020cc401f835d009a3f9424d8e4b1ab6054479d404d8a721c3c62740478bfa02548b0813507521012020c01503b6006429c84250cce003423580410602199c19883391d1600fc79b88fd03b20d42020c00d08d617f404a916121fe04d424d83d28033006400a85391a560104043801d8a720e041c1801d0caa14e47c78d2b0cce0034235838103fe37d467f8117009a22c40128c5a8083003433380150caa14e4695801903d2078c2598e2301fa0a0c012c0c30245006600a81db0a72109432a8025228e2334474872911da34ac7c78607188e2384457839f05910056006846b0cce0e1c72d80a10662017c00b801505f637f432a8917084a006419b80cb060239ac79b8e0b021e024c05a401988b2199c48b80190026005c0238041089e0a5c2cf82e10b9e12ca02fc00d066e0e1c72d84250cce00342358655122e02843fe83310196017c06985fb1bea0d7202fc3010706349c7358f3700be05d46df40d39652413c21f40cb8bee0b8c21f918e8127042404940ab8bee1b7c6ef829e8127058c58d405f86023a2a02dd043053d013660a8dfa809720642788872801b013410d8009001a19bc235865502ce082c02d86c50096011c361804321c633fc33e805f0bce0b8c7f789d101a6433202fc4d30b1a0e1c22b862080b711ac32a80090cde41bc026c0090e42032c006846b0caa442c026800900be0a7414c80871cb6016c1dd8cfe810f0b8c2f3405f8556032c00681670ba211ac32a83df0012035c70c805f05624154337832f064e04ec055814280bf003402686f10cde0a7c022808f0126021c1889055065e07ec1c0805e81af19bc09c8144819700242f1404d809a17dc00485e680bf032c01c404d809a19bc235865520c21332026c04d023204e41558009001a11ac32a83e50bc5013667d80170099016e1888386809b01046884009801a059c02685fb0556016c09c81850b2e1124362805f00123f6409d85991a22021c0f9833b219a201202dc00d02ce460c02d84971a55016e006846b044a059c02685fb00121664337833b14fa20140a2871e809b00342d78166801300340b385970b3211ac11285fb0cde195419481391a5614c429b85390a5621ac02d8217030a129c1da8a7d0012010408180f0801300340b3859908d608942cb86550cde0ca409c8d2b0a62016c10b83b5094e061429c813b0bf60024026808703e6463c065847480b717ec15585b306b900fe72280b51e6d003632680f901ae)) (q (ReplayFast.packedGroup 6 0xfac5e4408197b60e3c5f0850b17b101e6005801d0046012c03f806900fa1e3c3a485b9010a01142ed81b30da206c427f808100f22ce2040c08103b606ca040c4ff00f22cbc3ba831d166101e644282948097007420c402380460116156805a8047176c00e800b001e011401180790da206c414280c9000e13fc3348e4704aa1d4c17290390ef6194c1b886d70b5a3e741898080804701140058022808b007419985fb0bb60cb400785db003a002c2fd80450d3203fc046881900961b4414f80c905ca40e46b280aa8097002c00785db0d3203fc025808d8d32080c1208ba3089605b2025c00f003a103a022c04b001e176c00e800b0d3203fc02286d10e023e748788195032e14bc06d907b0ade357c12e8a4902923cda022c04507b6349c46580e30b4d012e00e800f070e118c2ed800f0406111412b801d0872165c199804b0c8a19342fd8653159e0224380808f07ce063c0cb88c1038631f434381870ac602fa03cc311003a0e1a02dc01d0365005e7318cf5002e026402d401d81660dcc00e914105c6002c2fd80790196004c406808d01e6030c37b408da282032c40680130016194c44c82e30bf614f4884808d00b6415405440cb801602cc19b85050dad030e0618862803b194c00e81b1036a0d8c05980c3066e032a061d0551fda0a12059c20900ed0106374804080ef0344005802300ee02cc33486530fa2202c1e883710b5a194428a870080ef1b642f980b30016008c05d80070c9e193432985db0cd2391c1088077018610e420f800f0fa20324173875280ef0c3c03b8ae705d1030e72380c51ace38945e040b38cd2002c01185db0176001c723865301660da43bd84ad0c5215840e2843b065e1b64326800b0ea610e420f800f0185034605d800b00461402064ca81150a29ec524842107c5030e5428a8b0842292426e8f60817f080c05f8eb31e5a3ce46ac84210b86098434c80d11e0d02fe101883f02920f2c7588d5704ba098434c80d11e0902ee2f98d13127901e605f80c306c6183c3e6406b9f9e2ed423e403d807a01e403580c9097601e401e80690f221d041a480f117ae02ec5ec40f1807a01a43c88711001e086c1a480790e8203f418180f90bb603c207cc34902062fa432d80f882070d240e740fd807a01a43c8834900f21d0431c86330bb603c417f848701f30a54073877881e32fcc3d58bfc819301e401e80690f221d041a48df30426217c05dc45d0d6a032203cc0f1127a00f41a480f1017601e429b85310a5602b42ed8b9906ae217c68589f0817701a43c8874b107a220c449917310f61fbc67483530a7e202c43b40798b2a02ec116821b007a01a43c8871108861654329866d14fe01e432840f18b2a02ec04fc5b71a2501e632782f122ae129201ec0690f2e1a6c03c80d50a1e17fc1078619007a114c002403d8a1e01a43cb869b01aa17fc107861b058a0d8401e85311a56024e80a893c80f3027c03c8595007a02ec03487970d362c1c049800501f203c40d940f9952e2a5408e8a4081e308b40fc8a7f08861da2049cb0700f201740d9826f152e2a541838a40807b176c1078093000a001c03487990eba00f4405853f08a615ca01ec0790bb600f2070c13f161100f61078093000a19b40708b31165e2c241a68347007a351458e40e1800a050403487990eba1e5c34d87a6814700143d38132813f176c107409380c6002c10780690f2e1a6c04987c70bfe186c16284ad0a7e039401487910e96003c04f81b3070208741ac409f84de40542a486a915561a5a049c361036609bc3e8406980d2024c2128093001a3dd402b40938cee024c3c685510cee134c0b2815a8127362c4b68676807719f42ca85bd0cca194c049803b013e1a2434380d506ea028c24982528147020c7ce907b01b5027e332867d0b2a024c01d800f0ffa027c070808301450386332867d0b2a024c2de849d014705f4450409f8b2a19f42de865301e234442e784930f39024e1bc80e10e5a1a241559078807719942ca867d1866020c299809f00760dd4344861101260cda04fc6650b2a19f461980830ffa05f2041c6530105024e33e85db100a14cc2ca8c330cca1ff43298093013e38ec89c812707560f42049c67d0cca243c14e82ab05c2071c049403b8cca1ff41b685070f0613647368e8d127a370475b8e2f0076068c13d80a281e303c432486430c9e179448b871e81e317ec155864d1afe1924321864f01e20d84028880b05f20bdc53f8315122e0154462829901ba36ec2ab880e81e305742fd864f0c86243c12c80f10c220aac324829905c20cdc63a40f18c9a19242ec404180821aea06dc4b700a9035e282800d0a0d034e2f1800b0bc902d62298888815f0e9411181690c6e18e42d483a1063502a61048372814b44fc11040a1888a415204ec1130b46080204dc1ab0112366a049cc970d6209e2043c0af016222b2038c35503a901be2968da480c319a419b801a806b157c2b08dd280371994334823d0c7a191c1bf837d01c201bc038801b05be026c296838d01261a34293860d01b5006e038806f0cca19a4030869906fe0df431e801b1a5619fc2fc83b90b6e03ea00dc029058a072433486650cae14b4295852f010e006c5d286750f221e5c3a0869b049600d45128349000a2cec579403582022cec5ce90f91735006e07f8bb31746) (ReplayFast.packedGroup 6 0x194c01580dd055616e4288402b8cd2245c80f81208007000400184bb1279007e4b383d0800700fc411801f0002003c0018653005a00cc298893d03da3934023820b005500ce00f802d006602c406081a88067208c000801f0016003c0018653005a00dc64180331bde120449e8535099500ce00f8823006e320c0198551105e24f2019c0010b2a00fc00780030ca600b401940378002007c005803f001e000c329802d0d1241f401b8595006500fe000801f001638941b080d51b1600f401bcd6f0125007e49e802d0002003c001830f1f9e2ed400f8361101602cc028853f02aa006402285390e76367422440198002003c88b8019039237fc1478198803f000400785af003d00ce5da8032803f0004007809f066e00b4000800f176a0c3c10d80030ca6007c40b8033890201ac8b5402b8ca6344c29c8ae90b7616c425280f722d5007e4b686770f221e5c3cc869b0eba007c051820e803f1c440f582f30d4100664b686090201000e49e802b0002007c007800300161994329802d0a6a220472688950032440c0778683202900ae09e8002803f00040318003927a199c000801f017619a4332802d06da05dc25d86a11cc2015c4af800301ca04cc015834b161a23ec587402b953a2a6c1f9812c800701c41a482f306aa117c0018ac4803f19947308001127a12ec06c4001806e00040f18365007d006e0ac8402800300cc0678001154100660ce8e35034100060248033019e00dc016801f009a07240f4804b00321f3400d868b0e7614fc00080130c122344015872d07e100ae0028c67188a26046388b7913f1006e00f8033009a006c0fe4019806e00cc024801f009a012c0f481c9019e00b405b802b003218f433386650cee34fc3c8878f0f321dcc3a4875d009e319c6398c4518e21ec4637404f809e137c4c48c6d0f66318a027cd4912ca2e7a00dc66706f6006a026c01f007f00cc80c402b8e0e1a2a00fc02b06ee00cc88f803703d20d8c1ad801f0eca316c6ee915915ce00fc8b2401f806e00cc024802b00960ddc88f81e903920d6c067802d016e006433b87990eba00fc027801f04560d0c1a48005041e352459b401f9c2a14046528d3f06922bf45a88839003d00fe01b80330092012c33b87990eba1e3c38b80cf005a14e400987f3007e14140e48dbd02de040402a8e6d0aea2f4c1a4833f15fa3ee45a8404b80ba004c0df403f806e012401980cf005a01ec0c8804b0f2219dc01f81be80971cdc0268349015a304c6008c1108262f7a015c0490066033c01b802d014a012c058802b00f6025400c805f1aee08ac5dd85ff0ce61e443cb87370d3601341a4825080bf281c02e86750f221cdc3a5804d069202b40bc8c10809b0134002404f971e2c4c6008bed129e19741e4404d96ba083c0728413166d00ae01b83630066033c01682190a7614e40268199009e0dd407d802b077e100c2058bdf06922cda027c67d04e64562026c037005a086429d8bbf017a03ea025cc951bfd01260198037005a45440f68049009603bc2aa8c951bee0e02025c3651cad012601b9151005a0814024804b06c610bc077808b1ca1012e01b80331cad01260f6853522a20d940dc8a1d1c75011606a83611b220e0471d843301be074a01acc9505c200d201bc033006d00d62ab8cf28067178c28785e6805b00b40248033036a24f2019c0490066156c29f8045005200d410480cf140e16d408090170392433434286be809301142f34037819e072a01ac93d005b20ac01985610abe01140168c951bfe07a401a402d805a00dc0f484690ded00de0168045105600cc2b0855f006b316c062805f03fa391c2ef402d905600cc2ad802d210a01846dd402d84ea20ac0198035008a081401682330a5e157c01b866901aa013c6b780df1f56049c0d0816b00922314661812a806f01140374033809601e4022880b019e00dc323863d0cae199c332805d0ce21e440e587730a5e22e444c83e9069200ca01bc04b00f200dc40580cf008a1a2c34385ff039614bc040916d009902062ff8029034e11042ac860d177601743388797069209b2026c52f019e01140148c5b03d202246b58107069202b45c78bdf0cba0bcc33987910f2e1c4434d83031b2e086c37e8c12806f14b47c780370099012e03c880b019e0114429804b0a5a3e3c026c6410c7a03d4290868b0d0e316c170910906860922025c80b019e011457e865d005200140e5804d168a13ac338808100962d42040c7910e822d143d58b36809b039403c880b019e011432a81b50de6004c10783e900ba06f45b88665034e013203cc045101601be0678aa0808b194c03780450b6e3a9a022c0450052141c022811f00de086c0148653054e01e40408085127a0074706833700d219a440587910f3214fc28a85af0e221d74328810100aa0bc42b9828b0606092c22889c2810b01140428903003a24f2042c04501020a9c01486770f321d740468357030600146a48084811b011404086770f2e1a6c153802910aa3cec30c80e7066d021600f89c302162cba040c02912d901e6695893c80df194c037800e808b011431a800e809703342ae40458d8e14ac69585b70b72344c66a8d3c8067304c60783f51821005600e801480470074025807f004601e41a4800b00fa16e4042805d008a176c01980690f1e1d24040834f082e))) (q (q (ReplayFast.packedGroup 6 0x960008be68033000460d401780022fd2008c00114e1003e0008a60801b0004032400b80320ffa004c46d00350006004800100161b4400840098016003c0098009006600060008827002e058403487910ec600340128027062100960b080690f221d8c00b8277001a086c07d800b005a003c29c802b0e52124410d818d058a01cc0b0864f005e17dc323800d08da0094235805d00d21e5c34d87910ec6005c5e888330786188c218402b805a002c10d800f005e17dc236816100d21e443b9801b002e16840158bd10b22452413481ff0bbe049c574402f9a26002a016c009005e00b403487910ec6005c074822311a900be03487910ec616ac1cc800b22aa00b409785a51c3e0772016c00d01f6005c03487910ec6009e10d8276802f005c06780690f221d8c00680fb043645540134017801a005a015c00d01f5009e6ca8be2801b00ac0b080690f22003c013800d06922fec009802d17e20e8c647400d80560d5c0b080690f221dcc2c8800f0ec6455410d8833073217c442b8027005e27b400689ee805f0d2401540278056058403487910ee61d8c0078035004e16444199155069e0e6410d85f1069200044f44027805605840348791020a058403487910e820804013802b020e0d245f8802d005e34f201ac3570055009e0158349005605840348791004e041c2d28223001e002c0068a67006e009c0838161005601a43c885910b4a006c3c7865b08ca00d201bc02b02c201a43c88027020e00b42d2402782c201a43c8802b0ec6009c11180370056009c111800b00ce29b42c8802b04460584007800d14ce116c015816100d21e3c32d803585fa18ea013c00f02c201a43c8802b0016009c3b18034804f14dc2fe80950072067c21580270732344410d8c8e8073025429b87630bfa041c2d2842b073220cc0164037873220cc5364035a2aa06b2017c399191d00b61118a6c805700040b080690f221d8c097821b0ee60394007859110660e642f881b28053147c00d40238a6a34ac29a80230bcd006600c8158804b00641f3402380322262010c0190cfd007e00c8d3e8037007c00d81e0803f0d1c1a78b0e803700045d040199a42006c33c862d0c16006200dc021003e006c32986550bce29d41198c7f098221b42818c88803f194c13d823304f600843298655003e31fa010c0210036195465683d90a0632c2010c01b0caa0f5c1f08503195d006e00d80190ca618fc1c586290bcd006e010801b0032175406a4021866e328c65083d71901006e00d802114ea3482010c3330ca619541198c9d003f002c260401b8c7a190c00d82b5056622f200dcd2114ea3edc32982330cf60cec68e83c7193209c410f814d02ae07646488ca50502130c2c340198ca6178a00ac0b500090046004805b00ed002e00a800900021f4400580010f1a00442fb8e47001600040fc801902be1b7c56c82e5013500660088dc50046002c28086f4802f03841a782648023002c000807d11aa025c21880d70f95002e004800b002a14d40078d2b002200a465b808709561772008c53522c9002e00a8009001e391c65b80031ac6002c29a81ab00221fac53a81e5018a39340448dc8802b00040d9400f80021f42001c66900060026000807e8007000c5a68009024a0ee4007802316ed003e53086690cca080c3338b59013a2c12004c6650c2e1792001c0030012106c42e86650406199c251824c80070ee400182ad0781002645380030cd200541d74003805e000c44d866504063734004845d08350026333824c800719a42454001801e005c00c8001000634ac004853104de16542fd866501060f54117822d00c6194c016801b003e00940a9401f8002005c2ca86650ca6006c32880031a5600241ea890f1fda018c6db802d080214c411780191ca608b43b6826f0bf6020c2b4836d12c6149401a83811cc6016434280c700a6051c27b80a7048a0f3c01c81a5086e0a8c02081de8037000c0008d2b00120f5400b8db70cca006411682fb004200d40984019800200246c5803c802f034c004400f80060004004826f00c634ac2fd857d03de202c0078ff520fa447c00b400f8002000c0048d2b0afa202c19b826f0a62047c2c08bad02960c32004c0190012000400185a1003e00ac007822d045e006c269805d006e008411e82fb008500de17083630616099a00dc0370002194c00f802b0006007400785fb05420dd400c8009005a19dc3c887410076083c1258349097609f400d8be50732102a01dc02b058a040422980b8806f0004329801f0056000c00e800f0bf60a84117837906ea0b1400c802d0122346c00987fd00ba19dc3cb869b0496090c59d838519c616bc669400f8002000c00e802b0bf62014000800f0976000c1708d2b003a00b45b5803b0bc900ae00f8001000634ac2fd802b001e1c1414f841d014100ae00482290002000c116801f003234ac1bb802b036e0aec8ac402b803e000c000822d0bf60d941b1905505363e5c6ee401f801207f400f800305c20b6c00c868b000200242fd830b066e0aac2dc835c803f0064004802d0e76406200cc0010006007403640098002000c00e802d001200f400f40098002000c015800f045a19a415d880b0a7e0d84695802d00120b5429e80dd00ea008400c402b8002000c00e802b006700f42f2402b86c20b5400080030bf6) (ReplayFast.packedGroup 4 0xd2409281290a7e0034014880b0095005e02a875b0d361d6438d8005002200741a48125001a365c00e8125008200442ff801701aa0d6c0bf802a80331d2c002854119d2003200bc5ff0c02015c3444005807e005c0118004802f0d24008c03f004600b4012801d003200340568451007a004402180590b2618043a2875b00aa00ec00b8013006a0124270800906be04a41f4853f005100ee08684ed0f4a12bc00d8d2b00010046012803d015a00ec0098017003a00640168011009a000408180ae809b199469580ed003500ee332800d004a00f400e8019015a114401680350076000400880eb0ec601343ab403b806a02b46958d1b003600ec37c40598d3632ac021405187e60142009c013007d015e33280428043006c010405380e638ca028c39d2106432c30f4023804600f2014c0510051012e025800b8cca1a1c01486110015006e297801a80a314ac00d404f88e6006a022c01d00890136270805480970fa41fa8042809302b401a843d0049011e2ad801a80630d24017401d807e0104171801d0bee18b430585e28003000401840458002229a021c001040501060008418807f00041dc403d80020f0201dc00111f100e60008b60806f0004433403580022ffa019c00116b100be0008b3e805b000458d402b80022c12013c0011699)) (q (ReplayFast.packedGroup 3 0xd847a340018bf60004279800c8007011401f8011002e00441a4800d0082004c405802b209217fc004803d004e00740028569002a00dc01780030086164c258800e8007010400480030d160d8c1b290490bfe35dc64a8053001600640008d0f1a563fb48ac4019874a0062005c80b009e006c005401987e6187c39a884280270024013801d000a15a400a802f0a7e011c028800c801300440098009002f0d240194009802200e4008803100121dfc38c801700aa00441a4800509c201042b48011003a049400a8d490252072429f880b00560bd47dc835b0229002600b8005008214e402a84e1002200743b980190012) (ReplayFast.packedGroup 1 0x3d0002007c01f4001802200e401f8005000612a400485690082004400e8055000e14041a4802f002a009c00080210a8210b409b833d0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27632 : (runProg 6 (evenMask 217) (s27632,get4 s27632 0) p27632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h68 h76 h84 h90 h93 h99 h100 h104 h116 h117 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27632 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4124 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),Z4981,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u117 117),(R Z5560 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2826,Z7114,Z2826,Z2826⟩⟩,⟨⟨Z269,(R Z4386 u93 93),Z269,Z269⟩,⟨(R u30 Z1081 30),(R (R Z5155 u84 84) u124 124),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2145,(R (R Z5990 u28 28) u68 68),Z2145,Z2145⟩,⟨(R u127 Z3254 127),(R Z7427 u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4747 u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1305 30),(R (R Z5323 u90 90) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6760 u68 68),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3517,(R (R Z7668 u99 99) u104 104),Z3517,Z3517⟩⟩,⟨⟨Z663,(R Z4883 u76 76),Z663,Z663⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5413 u90 90) u117 117) u124 124),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2493,(R Z6870 u68 68),Z2493,Z2493⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4199 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,Z5016,Z877,Z877⟩,⟨(R Z1971 u104 104),(R Z5606 u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7158 u104 104),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z4514,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R Z5202 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2185,(R (R Z6542 u28 28) u99 99),Z2185,Z2185⟩,⟨Z3351,Z7497,Z3351,Z3351⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4780 u76 76) u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1381,(R Z5343 u90 90),Z1381,Z1381⟩,⟨(R Z2344 u125 125),(R Z6789 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3610,(R Z7735 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4919 u84 84) u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1725 36),Z5461,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2560,(R Z6936 u28 28),Z2560,Z2560⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4275 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R (R Z5057 u84 84) u90 90),Z926,Z926⟩,⟨(R u71 Z2019 71),Z5727,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R Z7231 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4602,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5229 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2221,(R Z6720 u68 68),Z2221,Z2221⟩,⟨Z3412,(R (R Z7547 u99 99) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4811 u76 76) u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u30 Z1455 30),(R Z5373 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2402,(R (R Z6819 u28 28) u68 68),Z2402,Z2402⟩,⟨Z3708,(R Z7771 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z746 71),(R Z4939 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u100 100),(R Z5503 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2629,(R Z6997 u28 28),Z2629,Z2629⟩,(R (R Z3994 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4302 u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z982,(R (R (R Z5086 u84 84) u90 90) u124 124),Z982,Z982⟩,⟨(R u57 Z2091 57),(R Z5800 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),(R Z7283 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4688 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R Z5281 u117 117),Z1222,Z1222⟩,⟨Z2249,(R Z6739 u68 68),Z2249,Z2249⟩,⟨Z3447,(R Z7605 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z599,(R (R Z4836 u76 76) u124 124),Z599,Z599⟩,⟨(R u127 Z1586 127),(R (R Z5393 u90 90) u117 117),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2443 127),(R (R Z6847 u28 28) u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3775,(R (R Z7823 u99 99) u104 104),Z3775,Z3775⟩⟩,⟨⟨Z784,Z4961,Z784,Z784⟩,⟨(R u36 Z1836 36),(R Z5537 u93 93),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7062,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4128 u84 84) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4987 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,(R Z5567 u93 93),Z1925,Z1925⟩,⟨(R Z2850 u63 63),(R (R Z7130 u28 28) u99 99),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z287,(R Z4392 u93 93),Z287,Z287⟩,⟨Z1108,(R Z5172 u84 84),Z1108,Z1108⟩,⟨(R Z2160 u58 58),(R Z6014 u68 68),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7447 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z452,(R (R (R Z4752 u76 76) u84 84) u90 90),Z452,Z452⟩,⟨Z1358,(R (R Z5329 u90 90) u93 93),Z1358,Z1358⟩,⟨Z2295,(R Z6771 u68 68),Z2295,Z2295⟩,⟨Z3545,(R (R Z7692 u28 28) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z679,(R Z4891 u76 76),Z679,Z679⟩,⟨(R u1 Z1674 1),(R Z5421 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6878 u68 68),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4238 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,(R Z5025 u117 117),Z887,Z887⟩,⟨Z1975,(R Z5621 u117 117),Z1975,Z1975⟩,⟨(R u116 Z2911 116),(R Z7181 u99 99),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4530,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R Z5206 u90 90) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,(R Z6610 u104 104),Z2189,Z2189⟩,⟨Z3357,(R Z7515 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z496,(R (R Z4786 u76 76) u90 90),Z496,Z496⟩,⟨Z1390,(R (R Z5348 u90 90) u117 117),Z1390,Z1390⟩,⟨(R u126 Z2377 126),(R (R Z6796 u28 28) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3645,(R (R Z7743 u28 28) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z714 7),Z4924,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,Z5470,Z1743,Z1743⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6949 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4283 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,(R Z5066 u84 84),Z940,Z940⟩,⟨(R u36 Z2036 36),Z5738,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2957 121),(R Z7251 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4626,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1194,(R (R Z5233 u93 93) u124 124),Z1194,Z1194⟩,⟨(R Z2236 u99 99),(R (R Z6724 u68 68) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3418,(R Z7558 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z548,(R (R Z4817 u76 76) u93 93),Z548,Z548⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5378 u90 90) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2428,(R (R Z6829 u28 28) u68 68),Z2428,Z2428⟩,⟨Z3716,(R Z7797 u99 99),Z3716,Z3716⟩⟩,⟨⟨Z758,(R Z4944 u90 90),Z758,Z758⟩,⟨(R u36 Z1771 36),(R Z5512 u93 93),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2635 u52 52),(R Z7011 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4315 u93 93),Z194,Z194⟩,⟨Z1023,(R (R Z5107 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u57 Z2099 57),Z5818,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7302 u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4716 u117 117) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1229 u84 84),Z5293,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u36 Z2253 36),(R (R Z6743 u68 68) u104 104),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3472,(R (R Z7613 u99 99) u104 104),Z3472,Z3472⟩⟩,⟨⟨Z629,(R (R Z4857 u76 76) u124 124),Z629,Z629⟩,⟨(R u127 Z1598 127),(R Z5398 u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2454,(R (R Z6856 u68 68) u99 99),Z2454,Z2454⟩,⟨Z3782,(R Z7834 u104 104),Z3782,Z3782⟩⟩,⟨⟨Z798,(R Z4966 u93 93),Z798,Z798⟩,⟨Z1871,(R Z5542 u93 93),Z1871,Z1871⟩,⟨Z2735,(R Z7075 u99 99),Z2735,Z2735⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4154 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z5004,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5573 u93 93) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2868 127),(R Z7140 u104 104),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z291,(R (R Z4407 u93 93) u117 117),Z291,Z291⟩,⟨Z1115,(R Z5193 u90 90),Z1115,Z1115⟩,⟨Z2166,(R Z6194 u28 28),Z2166,Z2166⟩,⟨Z3317,(R Z7461 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z460,(R (R Z4762 u76 76) u84 84),Z460,Z460⟩,⟨(R Z1365 u28 28),(R (R Z5333 u90 90) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6779 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,(R Z7705 u99 99),Z3564,Z3564⟩⟩,⟨⟨Z689,(R Z4906 u84 84),Z689,Z689⟩,⟨(R u65 Z1695 65),(R Z5426 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z6895,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4259 u90 90) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5033,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z5644,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z7197 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4554,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z5216,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,(R Z6674 u104 104),Z2204,Z2204⟩,⟨Z3375,(R (R Z7524 u28 28) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z514,(R (R Z4792 u76 76) u90 90),Z514,Z514⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5364 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z6802 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3658,(R (R Z7750 u28 28) u99 99),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z723 7),Z4929,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z5476,Z1756,Z1756⟩,⟨Z2593,(R Z6966 u104 104),Z2593,Z2593⟩,Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,(R (R Z5075 u84 84) u90 90),Z961,Z961⟩,⟨Z2044,Z5755,Z2044,Z2044⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7258 u99 99),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4652,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1200,Z5244,Z1200,Z1200⟩,⟨(R Z2241 u99 99),(R Z6730 u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3427,(R Z7583 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z555,(R (R Z4821 u76 76) u93 93),Z555,Z555⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5384 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u127 Z2433 127),(R Z6835 u68 68),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3756,(R Z7802 u99 99),Z3756,Z3756⟩⟩,⟨⟨Z770,(R (R Z4948 u90 90) u117 117),Z770,Z770⟩,⟨(R u36 Z1820 36),(R (R Z5517 u93 93) u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u116 Z2643 116),(R Z7027 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4358,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u93 93),(R (R (R Z5113 u84 84) u93 93) u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2119 121),(R Z5839 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7372 u104 104),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4734 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,(R Z5314 u90 90),Z1235,Z1235⟩,⟨(R u36 Z2257 36),(R Z6749 u68 68),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3495,(R Z7623 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z649 u93 93),(R Z4863 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u30 Z1620 30),(R Z5403 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2472,(R Z6860 u68 68),Z2472,Z2472⟩,Z3801⟩,⟨⟨(R Z805 u76 76),(R Z4971 u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1877,(R (R Z5547 u93 93) u117 117),Z1877,Z1877⟩,⟨(R (R Z2744 u54 54) u61 61),Z7082,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4184 u84 84) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z5009,Z859,Z859⟩,⟨Z1956,(R (R (R Z5582 u93 93) u117 117) u124 124),Z1956,Z1956⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7153 u99 99) u104 104),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z295,Z4434,Z295,Z295⟩,⟨(R Z1124 u94 94),(R Z5198 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2175,(R Z6310 u28 28),Z2175,Z2175⟩,⟨Z3328,(R Z7479 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z484,(R Z4774 u76 76),Z484,Z484⟩,⟨Z1373,(R (R Z5337 u90 90) u93 93),Z1373,Z1373⟩,⟨Z2334,(R Z6785 u68 68),Z2334,Z2334⟩,⟨Z3574,(R Z7715 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R Z699 u94 94),(R Z4911 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1712,Z5440,Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R Z6922 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4270 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z915 u90 90),(R Z5040 u124 124),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1993 7),Z5717,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z7210 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4578,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5225 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R Z6716 u68 68),Z2212,Z2212⟩,⟨Z3385,(R Z7528 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z535,(R (R Z4796 u76 76) u90 90),Z535,Z535⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5368 u90 90),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u126 Z2393 126),(R (R Z6811 u68 68) u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3675,(R Z7758 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z739 71),Z4934,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1760 u100 100),(R Z5492 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2602 116),Z6988,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4297 u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5080 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2054,(R Z5777 u124 124),Z2054,Z2054⟩,⟨(R u57 Z3020 57),(R (R Z7273 u99 99) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4666 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1206,Z5270,Z1206,Z1206⟩,⟨Z2245,(R Z6734 u68 68),Z2245,Z2245⟩,⟨Z3437,(R Z7591 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z569 u28 28),(R Z4829 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5388 u90 90) u124 124),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2438,(R (R Z6842 u28 28) u68 68),Z2438,Z2438⟩,⟨Z3760,(R Z7811 u104 104),Z3760,Z3760⟩⟩,⟨⟨Z777,Z4955,Z777,Z777⟩,⟨(R u36 Z1827 36),(R Z5533 u93 93),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2665 u99 99),(R Z7048 u104 104),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4378 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5125 u84 84) u124 124),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2126 121),Z5854,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R Z7404 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4738 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5319 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,(R (R Z6754 u28 28) u68 68),Z2261,Z2261⟩,⟨Z3505,(R Z7648 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z653,(R Z4870 u76 76),Z653,Z653⟩,⟨Z1640,(R (R Z5408 u90 90) u117 117),Z1640,Z1640⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6865 u68 68) u99 99),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3823⟩,⟨⟨(R Z809 u76 76),(R (R Z4975 u93 93) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1899,(R Z5553 u93 93),Z1899,Z1899⟩,⟨(R u126 Z2815 126),Z7091,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4125 u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),Z4982,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1922 u117 117),(R Z5563 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2828,(R Z7121 u99 99),Z2828,Z2828⟩⟩,⟨⟨Z270,(R Z4388 u93 93),Z270,Z270⟩,⟨Z1082,(R Z5158 u84 84),Z1082,Z1082⟩,⟨Z2151,(R Z5998 u68 68),Z2151,Z2151⟩,⟨(R u127 Z3256 127),(R Z7437 u99 99),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4748 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5324 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z6761 u68 68),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3519,(R Z7669 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4885 u76 76) u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5415 u90 90) u124 124),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z6874 u68 68) u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4200 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,Z5018,Z879,Z879⟩,⟨(R Z1972 u104 104),Z5610,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7163 u104 104),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4518,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R Z5203 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2186,(R (R Z6550 u28 28) u104 104),Z2186,Z2186⟩,⟨Z3352,(R Z7505 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4782 u76 76) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1386,(R Z5344 u90 90),Z1386,Z1386⟩,⟨(R Z2345 u125 125),(R Z6793 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3611,(R Z7737 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z707 7),(R Z4921 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1726 36),(R Z5462 u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6939 u99 99),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4278 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z930,(R (R Z5059 u84 84) u93 93),Z930,Z930⟩,⟨(R u71 Z2023 71),(R Z5728 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R Z7241 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4610,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5230 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2222,(R (R Z6721 u28 28) u68 68),Z2222,Z2222⟩,⟨Z3413,(R Z7548 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4813 u76 76) u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1461,(R Z5375 u90 90),Z1461,Z1461⟩,⟨Z2408,(R Z6821 u68 68),Z2408,Z2408⟩,⟨Z3710,(R (R Z7777 u99 99) u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z748 71),(R Z4941 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1767 36),(R Z5506 u124 124),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2632,(R Z7000 u28 28),Z2632,Z2632⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4306 u90 90) u124 124),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5102 u84 84) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2093 57),Z5804,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3034 57),(R Z7297 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4702 u124 124),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1223,(R Z5283 u124 124),Z1223,Z1223⟩,⟨(R u36 Z2250 36),(R Z6740 u68 68),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3469,Z7606,Z3469,Z3469⟩⟩,⟨⟨Z609,(R Z4852 u76 76),Z609,Z609⟩,⟨(R u127 Z1588 127),(R Z5394 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2444 127),(R Z6848 u68 68),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3776,(R (R Z7824 u99 99) u104 104),Z3776,Z3776⟩⟩,⟨⟨Z787,(R Z4962 u117 117),Z787,Z787⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R Z5538 u93 93) u117 117),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R Z7063 u104 104),(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4136 u84 84) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4988,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,(R (R Z5568 u93 93) u117 117),Z1928,Z1928⟩,⟨(R u127 Z2856 127),(R (R Z7132 u28 28) u104 104),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z288,(R Z4399 u93 93),Z288,Z288⟩,⟨Z1109,(R (R Z5176 u84 84) u124 124),Z1109,Z1109⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6074 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7448 u28 28) u104 104),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z453,(R (R (R Z4754 u76 76) u84 84) u93 93),Z453,Z453⟩,⟨Z1361,(R (R Z5330 u90 90) u93 93),Z1361,Z1361⟩,⟨Z2310,(R (R Z6772 u68 68) u99 99),Z2310,Z2310⟩,⟨Z3546,(R Z7693 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z680,(R (R (R Z4899 u76 76) u117 117) u124 124),Z680,Z680⟩,⟨(R u1 Z1675 1),(R Z5423 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6880 u68 68),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4242,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z5026,Z889,Z889⟩,⟨(R Z1976 u104 104),Z5629,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u116 Z2917 116),(R Z7183 u104 104),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4532,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5208 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,Z6614,Z2194,Z2194⟩,⟨Z3359,(R Z7517 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z499,(R (R Z4788 u76 76) u90 90),Z499,Z499⟩,⟨Z1391,(R Z5349 u90 90),Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R Z6798 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3651,(R Z7744 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z716 7),Z4926,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R Z5471 u124 124),Z1744,Z1744⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6954 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4284 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z942,(R (R Z5071 u84 84) u124 124),Z942,Z942⟩,⟨(R u36 Z2041 36),(R Z5741 u124 124),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2961 121),(R (R Z7252 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4638,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1195,Z5237,Z1195,Z1195⟩,⟨(R Z2237 u99 99),(R Z6725 u68 68),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3422,Z7574,Z3422,Z3422⟩⟩,⟨⟨Z550,(R (R Z4818 u76 76) u93 93),Z550,Z550⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5379 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2429,(R Z6831 u68 68),Z2429,Z2429⟩,⟨Z3735,(R (R Z7798 u99 99) u104 104),Z3735,Z3735⟩⟩,⟨⟨Z761,(R Z4945 u90 90),Z761,Z761⟩,⟨(R u36 Z1773 36),(R Z5513 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2637 u52 52),(R (R Z7017 u99 99) u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4316 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R (R Z5108 u84 84) u93 93),Z1032,Z1032⟩,⟨(R u121 Z2112 121),(R Z5819 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R (R Z7357 u28 28) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4722 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1231 u84 84),(R Z5296 u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2254,(R Z6744 u68 68),Z2254,Z2254⟩,⟨Z3488,(R Z7614 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z632,(R Z4859 u76 76),Z632,Z632⟩,⟨(R Z1600 u93 93),(R (R Z5399 u90 90) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2459,(R Z6857 u68 68),Z2459,Z2459⟩,⟨Z3784,(R Z7843 u104 104),Z3784,Z3784⟩⟩,⟨⟨Z799,(R Z4968 u93 93),Z799,Z799⟩,⟨Z1873,(R Z5544 u93 93),Z1873,Z1873⟩,⟨(R (R Z2740 u54 54) u61 61),Z7076,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4162 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z5005,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5574 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2869 127),(R Z7145 u99 99),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z292,(R (R Z4408 u93 93) u117 117),Z292,Z292⟩,⟨Z1118,(R (R Z5194 u90 90) u93 93),Z1118,Z1118⟩,⟨Z2167,Z6202,Z2167,Z2167⟩,⟨Z3319,(R Z7463 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z461,(R (R Z4768 u76 76) u90 90),Z461,Z461⟩,⟨Z1368,(R (R Z5334 u90 90) u93 93),Z1368,Z1368⟩,⟨(R Z2321 u61 61),(R Z6780 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3568,(R Z7707 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z691,(R (R Z4907 u84 84) u93 93),Z691,Z691⟩,⟨(R u65 Z1703 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R Z6896 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4260 u90 90) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5034 u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z5647 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z7198,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4562,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5220 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z6713 u68 68),Z2207,Z2207⟩,⟨Z3378,(R Z7525 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z515,(R (R Z4793 u76 76) u90 90),Z515,Z515⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5365 u90 90),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u126 Z2388 126),(R Z6807 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3665,(R (R Z7751 u28 28) u99 99),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z725 7),Z4930,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z5479 u124 124),Z1757,Z1757⟩,⟨Z2596,Z6978,Z2596,Z2596⟩,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4292 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5077 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z2047 36),(R Z5759 u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7265 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4654,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1201,(R Z5245 u124 124),Z1201,Z1201⟩,⟨Z2242,(R Z6731 u68 68),Z2242,Z2242⟩,⟨Z3428,Z7584,Z3428,Z3428⟩⟩,⟨⟨Z557,(R (R (R Z4822 u76 76) u93 93) u117 117),Z557,Z557⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5385 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2434,(R (R Z6839 u28 28) u68 68),Z2434,Z2434⟩,⟨Z3757,(R Z7803 u104 104),Z3757,Z3757⟩⟩,⟨⟨Z771,(R Z4949 u90 90),Z771,Z771⟩,⟨(R u36 Z1822 36),(R Z5518 u93 93),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u116 Z2644 116),(R Z7043 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4364 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5116 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2121 121),Z5840,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7378 u99 99) u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4735 u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z5316 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,(R Z6750 u68 68),Z2258,Z2258⟩,⟨Z3498,(R Z7624 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z650 u93 93),(R Z4865 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5404 u90 90) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6862 u68 68),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3803⟩,⟨⟨(R Z806 u76 76),(R Z4972 u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1879,(R Z5548 u93 93),Z1879,Z1879⟩,⟨(R u126 Z2809 126),Z7084,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4191 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z5010 u124 124),Z864,Z864⟩,⟨Z1957,(R (R Z5584 u93 93) u124 124),Z1957,Z1957⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7154 u99 99),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z296,Z4442,Z296,Z296⟩,⟨(R Z1126 u94 94),(R Z5199 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,(R Z6322 u99 99),Z2177,Z2177⟩,⟨Z3335,(R Z7491 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4775 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1376,(R (R (R Z5338 u90 90) u93 93) u124 124),Z1376,Z1376⟩,⟨Z2336,(R (R Z6786 u68 68) u99 99),Z2336,Z2336⟩,⟨Z3575,(R Z7718 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R Z701 u94 94),(R Z4913 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1713 36),Z5454,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u121 Z2547 121),(R Z6925 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4271 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5048,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z5719,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7217 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4582 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5226 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2213,(R Z6717 u68 68),Z2213,Z2213⟩,⟨Z3386,(R Z7532 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z538,(R (R (R Z4797 u76 76) u90 90) u124 124),Z538,Z538⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5369 u90 90) u117 117),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u126 Z2394 126),(R (R Z6813 u68 68) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3689,(R (R Z7759 u28 28) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z740 71),(R Z4935 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1761 u100 100),Z5494,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2605,(R Z6993 u28 28),Z2605,Z2605⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4298 u90 90) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R (R Z5081 u84 84) u90 90),Z971,Z971⟩,⟨Z2083,(R Z5794 u124 124),Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z7274 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4668 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,(R Z5275 u124 124),Z1210,Z1210⟩,⟨Z2246,(R Z6735 u68 68),Z2246,Z2246⟩,⟨Z3443,(R (R Z7592 u28 28) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R Z570 u28 28),(R Z4831 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1553,(R Z5390 u90 90),Z1553,Z1553⟩,⟨(R u127 Z2439 127),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3761,(R (R Z7818 u99 99) u104 104),Z3761,Z3761⟩⟩,⟨⟨Z779,Z4956,Z779,Z779⟩,⟨(R u36 Z1829 36),(R Z5534 u93 93),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u116 Z2693 116),Z7049,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R Z4034 u76 76) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4380 u93 93),Z247,Z247⟩,⟨Z1076,(R (R Z5146 u84 84) u124 124),Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R Z5958 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R Z7406 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4742 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5320 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u36 Z2262 36),(R Z6756 u68 68),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3506,(R Z7651 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z654,(R (R Z4872 u76 76) u117 117),Z654,Z654⟩,⟨Z1649,(R Z5409 u90 90),Z1649,Z1649⟩,⟨Z2481,(R (R Z6866 u68 68) u99 99),Z2481,Z2481⟩,Z3824⟩,⟨⟨(R Z810 u76 76),(R Z4976 u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1902,(R (R Z5555 u93 93) u117 117),Z1902,Z1902⟩,⟨(R u126 Z2816 126),Z7096,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4126 u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),Z4984,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1923 u117 117),(R (R Z5564 u93 93) u124 124),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2829,(R Z7123 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z284,(R Z4390 u93 93),Z284,Z284⟩,⟨Z1088,(R (R Z5163 u84 84) u124 124),Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6002 u68 68) u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u127 Z3257 127),(R Z7445 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z436,(R (R Z4749 u76 76) u124 124),Z436,Z436⟩,⟨Z1341,(R (R Z5325 u90 90) u124 124),Z1341,Z1341⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z6764 u68 68),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3524,(R (R Z7690 u28 28) u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u30 Z666 30),(R Z4886 u76 76),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u1 Z1663 1),(R Z5418 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u128 128),(R (R Z6875 u68 68) u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4210,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R Z5019 u124 124),Z882,Z882⟩,⟨(R Z1973 u104 104),Z5614,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u116 Z2905 116),(R Z7164 u104 104),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4524,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,(R Z6554 u28 28),Z2187,Z2187⟩,⟨Z3353,Z7508,Z3353,Z3353⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4784 u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1388,(R Z5345 u90 90),Z1388,Z1388⟩,⟨(R Z2346 u125 125),(R Z6794 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3613,(R (R Z7741 u28 28) u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),Z4922,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z5464,Z1729,Z1729⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6940,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4279 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,(R Z5060 u84 84),Z932,Z932⟩,⟨(R u36 Z2031 36),Z5732,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u121 Z2955 121),(R Z7243 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4614 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R (R Z5231 u93 93) u117 117),Z1182,Z1182⟩,⟨Z2225,(R Z6722 u68 68),Z2225,Z2225⟩,⟨Z3415,(R Z7552 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z545,(R (R Z4815 u76 76) u93 93),Z545,Z545⟩,⟨(R Z1473 u61 61),(R Z5376 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2423,(R (R Z6822 u68 68) u99 99),Z2423,Z2423⟩,⟨Z3712,(R Z7778 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z749 71),(R Z4942 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1768 36),(R Z5510 u93 93),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2633,(R Z7002 u99 99),Z2633,Z2633⟩,(R Z3997 u76 76)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4307 u90 90) u124 124),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5105 u84 84) u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),(R (R Z5812 u117 117) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7300 u99 99),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4704 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,Z5287,Z1224,Z1224⟩,⟨(R u36 Z2251 36),(R (R Z6741 u68 68) u99 99),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3470,(R Z7607 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z620,(R Z4853 u76 76),Z620,Z620⟩,⟨(R u127 Z1589 127),(R (R Z5395 u90 90) u124 124),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2446 127),(R (R Z6849 u68 68) u99 99),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3778,(R (R Z7826 u99 99) u104 104),Z3778,Z3778⟩⟩,⟨⟨Z788,Z4963,Z788,Z788⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z5539 u93 93),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124),(R Z7072 u28 28),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124)⟩,(R Z4057 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4146 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z4989 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R (R Z5570 u93 93) u124 124),Z1931,Z1931⟩,⟨(R u127 Z2859 127),(R Z7133 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z289,(R Z4400 u93 93),Z289,Z289⟩,⟨Z1112,(R (R Z5181 u84 84) u124 124),Z1112,Z1112⟩,⟨(R (R Z2162 u46 46) u58 58),Z6138,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7449 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z456,(R (R Z4755 u76 76) u84 84),Z456,Z456⟩,⟨(R Z1363 u28 28),(R (R Z5331 u90 90) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6774 u68 68) u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3547,(R Z7696 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z683,(R Z4904 u84 84),Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5424 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z6891 u28 28),Z2507,Z2507⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4255 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,(R Z5027 u124 124),Z897,Z897⟩,⟨(R u7 Z1981 7),(R Z5630 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7192 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4542,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z5213,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,(R (R Z6634 u99 99) u104 104),Z2196,Z2196⟩,⟨Z3372,Z7518,Z3372,Z3372⟩⟩,⟨⟨Z500,(R (R Z4789 u76 76) u90 90),Z500,Z500⟩,⟨Z1392,(R (R Z5350 u90 90) u124 124),Z1392,Z1392⟩,⟨(R u126 Z2382 126),(R (R Z6799 u68 68) u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3653,(R (R Z7748 u28 28) u99 99),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z719 7),Z4927,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z5474,Z1746,Z1746⟩,⟨(R u116 Z2589 116),Z6955,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z3918 u93 93)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4286 u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z943,(R (R Z5073 u84 84) u90 90),Z943,Z943⟩,⟨(R u36 Z2042 36),(R Z5750 u124 124),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2962 121),(R Z7253 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4644 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,Z5241,Z1197,Z1197⟩,⟨(R Z2239 u99 99),(R (R Z6726 u68 68) u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3424,(R Z7578 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z551,(R (R Z4819 u76 76) u93 93),Z551,Z551⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5380 u90 90) u124 124),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u127 Z2430 127),(R (R Z6832 u68 68) u99 99),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3737,(R Z7799 u99 99),Z3737,Z3737⟩⟩,⟨⟨Z762,(R Z4946 u90 90),Z762,Z762⟩,⟨Z1791,(R Z5515 u93 93),Z1791,Z1791⟩,⟨(R Z2638 u52 52),(R Z7018 u99 99),(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4342,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1044,Z1044⟩,⟨(R u121 Z2115 121),Z5825,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z7358 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4724 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,(R Z5301 u124 124),Z1232,Z1232⟩,⟨Z2255,(R Z6745 u68 68),Z2255,Z2255⟩,⟨Z3489,(R Z7615 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R Z646 u93 93),(R Z4861 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1606,(R Z5400 u90 90),Z1606,Z1606⟩,⟨Z2461,(R (R Z6858 u68 68) u104 104),Z2461,Z2461⟩,Z3787⟩,⟨⟨Z800,(R Z4969 u93 93),Z800,Z800⟩,⟨Z1874,(R Z5545 u93 93),Z1874,Z1874⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7077 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4170 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z5007,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5575 u93 93) u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2874 u117 117),(R Z7147 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z293,(R (R Z4414 u93 93) u124 124),Z293,Z293⟩,⟨Z1121,(R Z5195 u90 90),Z1121,Z1121⟩,⟨Z2171,(R Z6206 u99 99),Z2171,Z2171⟩,⟨Z3321,(R (R Z7469 u99 99) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z462,(R (R Z4770 u76 76) u93 93),Z462,Z462⟩,⟨Z1370,(R (R Z5335 u90 90) u93 93),Z1370,Z1370⟩,⟨Z2322,(R Z6782 u68 68),Z2322,Z2322⟩,⟨Z3569,(R (R Z7713 u99 99) u104 104),Z3569,Z3569⟩⟩,⟨⟨Z693,(R Z4908 u84 84),Z693,Z693⟩,⟨(R u65 Z1704 65),(R Z5428 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z6910 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4263 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R Z5038 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5648 u117 117) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z7205 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4566,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z5222 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2209,(R Z6714 u68 68),Z2209,Z2209⟩,⟨Z3382,(R (R Z7526 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z518,(R (R Z4794 u76 76) u90 90),Z518,Z518⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5366 u90 90),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u126 Z2390 126),(R (R Z6808 u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3671,(R (R Z7753 u28 28) u99 99),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z733 71),Z4932,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,Z5485,Z1758,Z1758⟩,⟨(R u116 Z2598 116),(R Z6982 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5078 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z2048 36),Z5768,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7267 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4658 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1203,(R Z5266 u124 124),Z1203,Z1203⟩,⟨Z2243,(R Z6732 u68 68),Z2243,Z2243⟩,⟨Z3430,(R Z7589 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z561,(R (R Z4823 u76 76) u93 93),Z561,Z561⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5386 u90 90) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u127 Z2435 127),(R (R Z6840 u28 28) u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3758,(R Z7808 u104 104),Z3758,Z3758⟩⟩,⟨⟨Z773,(R (R Z4950 u90 90) u124 124),Z773,Z773⟩,⟨(R u36 Z1823 36),(R (R Z5519 u93 93) u124 124),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u116 Z2646 116),Z7045,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4371 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5120 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2123 121),(R Z5845 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7398,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4736 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5317 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2259 36),(R Z6751 u68 68),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3500,Z7639,Z3500,Z3500⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4866 u76 76) u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1637,(R Z5405 u90 90),Z1637,Z1637⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6863 u68 68) u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3805⟩,⟨⟨(R Z807 u76 76),(R Z4973 u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1885,(R (R Z5549 u93 93) u124 124),Z1885,Z1885⟩,⟨(R u126 Z2812 126),(R Z7088 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4192 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z5012,Z866,Z866⟩,⟨Z1968,Z5598,Z1968,Z1968⟩,⟨(R (R Z2901 u52 52) u54 54),(R Z7155 u99 99),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨Z297,Z4458,Z297,Z297⟩,⟨(R Z1127 u94 94),(R Z5200 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2180,(R Z6362 u28 28),Z2180,Z2180⟩,⟨Z3337,(R Z7494 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R Z488 u76 76),(R Z4777 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1378,(R Z5341 u90 90),Z1378,Z1378⟩,⟨Z2339,(R Z6787 u68 68),Z2339,Z2339⟩,⟨Z3579,(R Z7723 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R Z702 u94 94),(R Z4914 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1723 36),Z5455,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2548 121),Z6926,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4272 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z919,(R Z5051 u117 117),Z919,Z919⟩,⟨(R u7 Z1997 7),(R Z5723 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),(R Z7220 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4590,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5227 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2216,(R Z6718 u68 68),Z2216,Z2216⟩,⟨Z3388,(R Z7539 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R Z540 u76 76),(R Z4803 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u30 Z1450 30),(R Z5370 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2396,(R Z6814 u68 68),Z2396,Z2396⟩,⟨Z3696,(R Z7767 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z742 71),(R Z4937 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),Z5496,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2611,(R Z6995 u28 28),Z2611,Z2611⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4299 u90 90) u117 117),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z973,(R (R (R Z5084 u84 84) u90 90) u117 117),Z973,Z973⟩,⟨(R u57 Z2086 57),Z5796,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R Z7275 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4682,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,Z5278,Z1212,Z1212⟩,⟨(R u36 Z2247 36),(R Z6737 u68 68),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3445,(R Z7593 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4834 u76 76) u117 117),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1554,(R Z5391 u90 90),Z1554,Z1554⟩,⟨Z2440,(R (R Z6844 u28 28) u68 68),Z2440,Z2440⟩,⟨Z3762,(R Z7819 u99 99),Z3762,Z3762⟩⟩,⟨⟨Z780,Z4958,Z780,Z780⟩,⟨(R u36 Z1831 36),(R Z5535 u93 93),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),(R Z7058 u28 28),(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨Z267,(R Z4383 u93 93),Z267,Z267⟩,⟨Z1077,(R Z5148 u84 84),Z1077,Z1077⟩,⟨Z2131,(R Z5962 u68 68),Z2131,Z2131⟩,⟨(R u126 Z3207 126),(R Z7416 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4744 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1293 30),(R Z5321 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2269,(R (R Z6757 u68 68) u99 99),Z2269,Z2269⟩,⟨Z3509,(R Z7660 u99 99),Z3509,Z3509⟩⟩,⟨⟨Z657,(R (R Z4874 u76 76) u124 124),Z657,Z657⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5410 u90 90) u124 124),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2484,(R (R Z6868 u68 68) u99 99),Z2484,Z2484⟩,Z3825⟩,⟨⟨(R u1 Z814 1),(R (R Z4977 u93 93) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R Z5556 u93 93),Z1919,Z1919⟩,⟨(R u126 Z2818 126),(R Z7100 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4127 u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4985,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z5566 u93 93),Z1924,Z1924⟩,⟨Z2848,Z7124,Z2848,Z2848⟩⟩,⟨⟨Z285,(R Z4391 u93 93),Z285,Z285⟩,⟨Z1105,(R (R Z5170 u84 84) u124 124),Z1105,Z1105⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6010 u68 68) u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7446 u28 28) u99 99),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4751 u76 76) u84 84),Z440,Z440⟩,⟨Z1355,(R (R Z5327 u90 90) u93 93),Z1355,Z1355⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z6769 u28 28) u68 68),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3525,(R Z7691 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4887 u76 76) u124 124),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u1 Z1672 1),(R Z5420 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z6877 u68 68) u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4218,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z885,Z5022,Z885,Z885⟩,⟨(R Z1974 u104 104),(R Z5615 u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2908,(R Z7166 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z317 7),Z4526,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5205 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2188,(R Z6602 u99 99),Z2188,Z2188⟩,⟨Z3355,(R Z7512 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z493,(R (R (R Z4785 u76 76) u90 90) u93 93),Z493,Z493⟩,⟨Z1389,(R Z5346 u90 90),Z1389,Z1389⟩,⟨(R Z2347 u125 125),(R Z6795 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3616,(R Z7742 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z713 7),(R Z4923 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1730,Z5466,Z1730,Z1730⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6941 u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4282 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z938,(R Z5064 u84 84),Z938,Z938⟩,⟨(R u36 Z2035 36),(R Z5736 u124 124),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2956 121),(R (R Z7250 u28 28) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R Z4616 u124 124),Z334,Z334⟩,⟨Z1189,(R Z5232 u93 93),Z1189,Z1189⟩,⟨Z2228,(R Z6723 u68 68),Z2228,Z2228⟩,⟨Z3417,(R Z7557 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z547,(R (R Z4816 u76 76) u93 93),Z547,Z547⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5377 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2426 u63 63),(R (R Z6824 u68 68) u104 104),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3713,(R Z7787 u104 104),Z3713,Z3713⟩⟩,⟨⟨Z754,(R Z4943 u90 90),Z754,Z754⟩,⟨(R u36 Z1770 36),(R Z5511 u93 93),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2634 u52 52),(R Z7009 u99 99),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R Z4308 u90 90) u124 124),Z162,Z162⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5106 u84 84) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2097 57),Z5817,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7301,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4710 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1228,Z5292,Z1228,Z1228⟩,⟨Z2252,(R Z6742 u68 68),Z2252,Z2252⟩,⟨Z3471,(R Z7612 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z621,(R Z4856 u76 76),Z621,Z621⟩,⟨(R u127 Z1597 127),(R Z5397 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2449,(R Z6852 u68 68),Z2449,Z2449⟩,⟨Z3780,(R Z7827 u99 99),Z3780,Z3780⟩⟩,⟨⟨Z794,(R Z4964 u124 124),Z794,Z794⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z5540 u93 93) u124 124),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124),Z7074,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124)⟩,(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4150 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5002,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,(R Z5572 u93 93),Z1937,Z1937⟩,⟨(R u127 Z2860 127),(R Z7138 u99 99),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z290,(R Z4404 u93 93),Z290,Z290⟩,⟨Z1114,(R (R (R Z5188 u84 84) u117 117) u124 124),Z1114,Z1114⟩,⟨Z2164,(R Z6142 u99 99),Z2164,Z2164⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7454 u99 99),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z459,(R (R Z4761 u76 76) u84 84),Z459,Z459⟩,⟨(R Z1364 u28 28),(R (R Z5332 u90 90) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6775 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3550,(R Z7698 u99 99),Z3550,Z3550⟩⟩,⟨⟨Z687,(R (R Z4905 u84 84) u90 90),Z687,Z687⟩,⟨(R u65 Z1694 65),(R Z5425 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R Z6894 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4256 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,Z5031,Z909,Z909⟩,⟨(R u7 Z1984 7),(R Z5636 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R Z7195 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4548 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5215,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R Z6638 u99 99),Z2198,Z2198⟩,⟨Z3373,(R Z7523 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z503,(R (R Z4790 u76 76) u90 90),Z503,Z503⟩,⟨Z1393,(R Z5363 u90 90),Z1393,Z1393⟩,⟨(R u126 Z2384 126),(R (R Z6801 u68 68) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3656,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z722 7),Z4928,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z5475,Z1755,Z1755⟩,⟨(R u116 Z2590 116),(R Z6964 u99 99),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3931⟩⟩,⟨⟨⟨Z88,(R Z4288 u90 90),Z88,Z88⟩,⟨Z958,(R (R (R Z5074 u84 84) u90 90) u93 93),Z958,Z958⟩,⟨(R u36 Z2043 36),Z5754,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u121 Z2963 121),(R Z7256 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4650,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1198,(R Z5243 u117 117),Z1198,Z1198⟩,⟨(R Z2240 u99 99),(R Z6727 u68 68),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3425,(R Z7581 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z553,(R (R Z4820 u76 76) u93 93),Z553,Z553⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5383 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2431,(R (R Z6834 u68 68) u104 104),Z2431,Z2431⟩,⟨Z3738,(R Z7800 u99 99),Z3738,Z3738⟩⟩,⟨⟨Z765,(R Z4947 u90 90),Z765,Z765⟩,⟨(R u36 Z1819 36),(R Z5516 u93 93),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 Z2640 116),Z7023,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4350,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R (R Z5112 u84 84) u93 93),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z5838,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),(R Z7370 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4733 u76 76) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1233 u84 84),(R (R Z5313 u90 90) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u36 Z2256 36),(R Z6747 u68 68),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3491,(R Z7618 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z647,(R Z4862 u76 76),Z647,Z647⟩,⟨Z1614,(R (R Z5401 u90 90) u124 124),Z1614,Z1614⟩,⟨Z2463,(R Z6859 u68 68),Z2463,Z2463⟩,Z3789⟩,⟨⟨Z804,(R Z4970 u93 93),Z804,Z804⟩,⟨Z1876,(R Z5546 u93 93),Z1876,Z1876⟩,⟨(R (R Z2743 u54 54) u61 61),Z7078,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4182 u84 84) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5008 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1955,(R (R Z5579 u93 93) u124 124),Z1955,Z1955⟩,⟨Z2878,(R Z7152 u99 99),Z2878,Z2878⟩⟩,⟨⟨Z294,(R (R Z4415 u93 93) u124 124),Z294,Z294⟩,⟨(R Z1123 u94 94),(R Z5197 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,(R Z6266 u99 99),Z2173,Z2173⟩,⟨Z3326,(R Z7470 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z473,(R Z4771 u76 76),Z473,Z473⟩,⟨Z1372,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1372,Z1372⟩,⟨Z2323,(R (R Z6783 u28 28) u68 68),Z2323,Z2323⟩,⟨Z3572,(R Z7714 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z696,(R Z4910 u84 84),Z696,Z696⟩,⟨(R Z1706 u99 99),(R (R Z5429 u93 93) u124 124),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2541 121),(R Z6912 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4264 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5039,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z5715 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z7208 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4570,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5224 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,(R Z6715 u68 68),Z2210,Z2210⟩,⟨Z3384,(R Z7527 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z519,(R (R (R Z4795 u76 76) u90 90) u117 117),Z519,Z519⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5367 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u126 Z2391 126),(R Z6810 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3672,(R (R Z7754 u28 28) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z736 71),(R Z4933 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1759 u100 100),Z5491,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2599 116),(R Z6985 u99 99),(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4296 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5079 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z2049 36),(R Z5772 u124 124),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3018,(R Z7272 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),Z4662,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1205,Z5268,Z1205,Z1205⟩,⟨(R u36 Z2244 36),(R Z6733 u68 68),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3434,(R (R Z7590 u28 28) u99 99),Z3434,Z3434⟩⟩,⟨⟨Z564,(R (R (R Z4824 u76 76) u93 93) u124 124),Z564,Z564⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5387 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u127 Z2437 127),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3759,(R Z7809 u104 104),Z3759,Z3759⟩⟩,⟨⟨Z774,(R Z4952 u93 93),Z774,Z774⟩,⟨(R u36 Z1825 36),(R Z5532 u93 93),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u116 Z2648 116),(R Z7046 u99 99),(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4372 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5121 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),(R Z5850 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7401 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4737 u76 76) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5318 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2260 36),(R Z6753 u68 68),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3501,(R (R Z7647 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z652,(R Z4869 u76 76),Z652,Z652⟩,⟨Z1638,(R (R Z5406 u90 90) u124 124),Z1638,Z1638⟩,⟨(R Z2479 u64 64),(R (R (R Z6864 u68 68) u99 99) u104 104),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3806⟩,⟨⟨Z808,(R Z4974 u93 93),Z808,Z808⟩,⟨Z1893,(R Z5552 u93 93),Z1893,Z1893⟩,⟨(R u126 Z2813 126),(R Z7090 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4194,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z5013,Z875,Z875⟩,⟨Z1969,Z5605,Z1969,Z1969⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7157 u99 99),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z298,Z4460,Z298,Z298⟩,⟨(R Z1128 u94 94),(R Z5201 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2183,(R Z6422 u99 99),Z2183,Z2183⟩,⟨Z3339,(R Z7496 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4778 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1379,(R Z5342 u90 90),Z1379,Z1379⟩,⟨(R Z2342 u125 125),(R (R Z6788 u68 68) u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3591,(R (R Z7734 u28 28) u99 99),Z3591,Z3591⟩⟩,⟨⟨(R Z703 u94 94),(R Z4918 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1724 36),Z5458,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2556 u117 117),(R Z6927 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4274 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,(R (R Z5052 u117 117) u124 124),Z922,Z922⟩,⟨(R u71 Z2018 71),Z5726,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),(R Z7222 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4594,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R Z5228 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2219,(R Z6719 u68 68),Z2219,Z2219⟩,⟨Z3390,(R Z7541 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z541 u76 76),(R Z4804 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u30 Z1453 30),(R (R Z5371 u90 90) u124 124),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2401,(R Z6817 u68 68),Z2401,Z2401⟩,⟨Z3707,(R Z7769 u99 99),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4938 u90 90) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z5500,Z1763,Z1763⟩,⟨Z2613,(R (R Z6996 u28 28) u104 104),Z2613,Z2613⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4300 u90 90) u117 117),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z976,(R (R Z5085 u84 84) u90 90),Z976,Z976⟩,⟨(R u57 Z2089 57),(R Z5798 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R Z7278 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4686 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1217,Z5280,Z1217,Z1217⟩,⟨Z2248,(R (R Z6738 u28 28) u68 68),Z2248,Z2248⟩,⟨Z3446,(R Z7598 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R Z572 u28 28),(R Z4835 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1578 u63 63),(R Z5392 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2441 127),(R (R Z6845 u28 28) u68 68),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3763,(R Z7820 u99 99),Z3763,Z3763⟩⟩,⟨⟨Z783,Z4959,Z783,Z783⟩,⟨(R u36 Z1833 36),(R Z5536 u93 93),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u124 124),(R Z7061 u99 99),(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R u116 (R Z2714 u84 84) 116) u124 124)⟩,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨Z268,(R Z4384 u93 93),Z268,Z268⟩,⟨Z1079,(R Z5150 u84 84),Z1079,Z1079⟩,⟨Z2136,(R Z5974 u68 68),Z2136,Z2136⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7418 u104 104),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4746 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1294 30),(R Z5322 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z6759 u68 68) u104 104),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3512,(R Z7662 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4881 u76 76) u124 124),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5412 u90 90) u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2487,(R (R Z6869 u68 68) u104 104),Z2487,Z2487⟩,Z3827⟩,⟨⟨(R u1 Z817 1),Z4980,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u117 117),(R (R Z5557 u93 93) u124 124),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,(R Z7102 u104 104),Z2825,Z2825⟩,(R Z4114 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27632 ok27632)
