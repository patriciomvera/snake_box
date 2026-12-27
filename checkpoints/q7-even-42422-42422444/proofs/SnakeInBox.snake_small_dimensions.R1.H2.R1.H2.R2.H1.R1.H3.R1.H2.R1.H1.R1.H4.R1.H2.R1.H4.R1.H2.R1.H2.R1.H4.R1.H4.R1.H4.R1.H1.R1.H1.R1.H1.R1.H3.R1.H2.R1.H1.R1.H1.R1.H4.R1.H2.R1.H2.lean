import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s31638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125355869110283) (lf 7969903258232626429990) (lf 57349)) (node (lf 1368103) (lf 7114276888) (lf 1368103) (lf 1368103)) (node (lf 14295916739) (lf 117660629942358) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 6051198663690790535176) (lf 2039929) (lf 2039929))) (node (node (lf 221195) (lf 1008918473160097803) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 963886878959517780) (lf 12819226791) (lf 12819226791)) (node (lf 15101272277) (lf 1080976069211586636) (lf 15101272277) (lf 15101272277)) (node (lf 3211553) (lf 7969903241739952013320) (lf 3211553) (lf 3211553))) (node (node (lf 14161191059) (lf 1035951068658057312) (lf 14161191059) (lf 14161191059)) (node (lf 5033746499) (lf 131954281644144) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1117010363788755030) (lf 15369789635) (lf 15369789635)) (node (lf 3440987) (lf 7305649324896429572116) (lf 3440987) (lf 3440987))) (node (node (lf 990879889489084556) (lf 11543167000) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99740291233317385788735498) (lf 963882476215304246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929839) (lf 1103475376589717516) (lf 62129856929839) (lf 62129856929839)) (node (lf 3624075271) (lf 882806692369694746) (lf 3624075271) (lf 3624075271)))) (node (node (node (lf 1204359) (lf 12886040630) (lf 8191327243009885143088) (lf 1204359)) (node (lf 3288637449) (lf 1080990361923141656) (lf 3288637449) (lf 3288637449)) (node (lf 121510599237781) (lf 1080989267780304996) (lf 121510599237781) (lf 121510599237781)) (node (lf 1720444884563640382) (lf 7305586267904576503816) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7526974222789667537028) (lf 1008922873824018516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080961229026328720) (lf 117658214187094) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14832738461) (lf 116556688998484) (lf 14832738461) (lf 14832738461)) (node (lf 3473717) (lf 7453151215494289850380) (lf 3473717) (lf 3473717))) (node (node (lf 954848892909928580) (lf 1080989264223535204) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042021381) (lf 116559776137300) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 131948912394330) (lf 1892455) (lf 1892455)) (node (lf 3539301) (lf 909828289731313684) (lf 3539301) (lf 3539301))) (node (node (lf 12819112095) (lf 117653515976728) (lf 12819112095) (lf 12819112095)) (node (lf 130305886871749) (lf 117653784674358) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317645164718) (lf 1103473178908606496) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 123151744958475) (lf 8191327234213792120864) (lf 123151744958475) (lf 123151744958475)))) (node (node (node (lf 2483134469) (lf 136348502523958) (lf 130854232637544) (lf 2483134469)) (node (lf 97318390292621) (lf 125355869569124) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151126) (lf 8486457149184428113996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 7305649318299359805448) (lf 3211529) (lf 3211529))) (node (node (lf 1695883) (lf 117653784674315) (lf 1695883) (lf 1695883)) (node (lf 16644571321) (lf 1080989265364385892) (lf 16644571321) (lf 16644571321)) (node (lf 1008928926440472734) (lf 1080980466318524500) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342661) (lf 747674510937079820) (lf 3342661) (lf 3342661))) (node (node (lf 117658348609670) (lf 126452897923174) (lf 117658348609670) (lf 117658348609670)) (node (lf 125908377247941) (lf 131952938975322) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 1117015860944126048) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408241) (lf 6493974572352735019030) (lf 3408241) (lf 3408241))) (node (node (lf 123708011454623) (lf 131954281152536) (lf 123708011454623) (lf 123708011454623)) (node (lf 1695947) (lf 1080987063388209206) (lf 1695947) (lf 1695947)) (node (lf 811059) (lf 1103512761596231716) (lf 811059) (lf 811059)) (node (lf 9060728856) (lf 882806693040783396) (lf 9060728856) (lf 9060728856)))) (node (node (node (lf 73735) (lf 12885770247) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 10470015030) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348761) (lf 112157300310092) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195157) (lf 7305703361494888349704) (lf 3195157) (lf 3195157))) (node (node (lf 10805715085) (lf 125353654517850) (lf 10805715085) (lf 10805715085)) (node (lf 11732696719070564040734) (lf 117659287601206) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305049) (lf 9150593984532266614870) (lf 15101305049) (lf 15101305049)) (node (lf 3391829) (lf 6493929535256949604372) (lf 3391829) (lf 3391829))) (node (node (lf 10671595675) (lf 136347898544139) (lf 10671595675) (lf 10671595675)) (node (lf 1630405) (lf 136350985551978) (lf 1630405) (lf 1630405)) (node (lf 1630363545429098570) (lf 126452293779558) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3187075) (lf 8191102048734865047574) (lf 3187075) (lf 3187075))) (node (node (lf 15235063971) (lf 1026937269984591896) (lf 15235063971) (lf 15235063971)) (node (lf 1843405) (lf 954875284074168396) (lf 1843405) (lf 1843405)) (node (lf 2007253) (lf 1103500669115629636) (lf 2007253) (lf 2007253)) (node (lf 131951865454704) (lf 7305703377987562766374) (lf 131951865454704) (lf 131951865454704))))) (node (node (node (node (lf 286731) (lf 11543830634) (lf 8781623047872106397734) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1026943867054456856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963886882651390098) (lf 123158187999322) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 206716307046488) (lf 7010429355525432049672) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1269899) (lf 1035940073810214988) (lf 1269899) (lf 1269899)) (node (lf 7583703087) (lf 1035944472997576788) (lf 7583703087) (lf 7583703087)) (node (lf 1117015867454570708) (lf 8412679184486756958292) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260711) (lf 1071931485487693832) (lf 3260711) (lf 3260711))) (node (node (lf 14161240211) (lf 123152416636939) (lf 14161240211) (lf 14161240211)) (node (lf 15235326147) (lf 963882481986748492) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1080987063388209242) (lf 1876069) (lf 1876069)) (node (lf 3277151) (lf 6494001592850987663380) (lf 3277151) (lf 3277151))) (node (node (lf 2214846491) (lf 117659287601176) (lf 2214846491) (lf 2214846491)) (node (lf 112163810721930) (lf 1080976068271767606) (lf 112163810721930) (lf 112163810721930)) (node (lf 69826438324327) (lf 1103490769752735756) (lf 69826438324327) (lf 69826438324327)) (node (lf 12886007832) (lf 7969732118148251156512) (lf 12886007832) (lf 12886007832)))) (node (node (node (lf 1335435) (lf 116557561364534) (lf 972881985465417790) (lf 1335435)) (node (lf 1333122667527847972) (lf 136347495776280) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 9003002018649834406036) (lf 1080990367291932774) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195139) (lf 828747002958528520) (lf 3195139) (lf 3195139))) (node (node (lf 385041) (lf 1026937272601968724) (lf 385041) (lf 385041)) (node (lf 450611) (lf 10469851226) (lf 450611) (lf 450611)) (node (lf 69825498701915) (lf 8855446078252865290324) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408183) (lf 8781316788803793485836) (lf 3408183) (lf 3408183))) (node (node (lf 116558702747780) (lf 125352782102539) (lf 116558702747780) (lf 116558702747780)) (node (lf 11953940565910645915652) (lf 117659287634006) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 56631493189671) (lf 131949851967578) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457383) (lf 1071957876316946452) (lf 3457383) (lf 3457383))) (node (node (lf 14966579355) (lf 126450682740760) (lf 14966579355) (lf 14966579355)) (node (lf 13758931085) (lf 1117010363385823286) (lf 13758931085) (lf 13758931085)) (node (lf 202317723713640) (lf 1103490771094913056) (lf 202317723713640) (lf 202317723713640)) (node (lf 126452897726488) (lf 828753601907441700) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 4630814725) (lf 8456159243) (lf 8191327255104513048646) (lf 4630814725)) (node (lf 130303739125901) (lf 136350985846904) (lf 130303739125901) (lf 130303739125901)) (node (lf 122609976533143) (lf 954875279644983372) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 8781388844198808289288) (lf 3178765) (lf 3178765))) (node (node (lf 1433759) (lf 1035945568885194763) (lf 1433759) (lf 1433759)) (node (lf 12819194011) (lf 1080990364876013670) (lf 12819194011) (lf 12819194011)) (node (lf 122609909481630) (lf 1080980467258097748) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260743) (lf 101164465848332) (lf 3260743) (lf 3260743))) (node (node (lf 18143619768329) (lf 131948912394251) (lf 18143619768329) (lf 18143619768329)) (node (lf 12027664488512300269574) (lf 1035951071141085280) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274597) (lf 1117015861346893920) (lf 7047274597) (lf 7047274597)) (node (lf 3359091) (lf 8191075027137100775446) (lf 3359091) (lf 3359091))) (node (node (lf 123708011454609) (lf 963882476215304216) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893198023) (lf 1117018059967332406) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 1103490771497566246) (lf 2007267) (lf 2007267)) (node (lf 12886179851) (lf 1071957877390688292) (lf 12886179851) (lf 12886179851)))) (node (node (node (lf 1122439) (lf 131954281152523) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 123158188490848) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865689) (lf 8855446073854818779212) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 792708308187611144) (lf 3211543) (lf 3211543))) (node (node (lf 11879456905) (lf 7114276875) (lf 11879456905) (lf 11879456905)) (node (lf 106115691389105) (lf 11543593014) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764448) (lf 8855464093750886432854) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3539285) (lf 8191029990041315360788) (lf 3539285) (lf 3539285))) (node (node (lf 88521223397525) (lf 12886179864) (lf 88521223397525) (lf 88521223397525)) (node (lf 14564253833) (lf 112163071557686) (lf 14564253833) (lf 14564253833)) (node (lf 13355938164155175485482) (lf 1117024657037197418) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3383707) (lf 855785094336987158) (lf 3383707) (lf 3383707))) (node (node (lf 12013887651) (lf 1117009263874179096) (lf 12013887651) (lf 12013887651)) (node (lf 1974497) (lf 116561118183508) (lf 1974497) (lf 1974497)) (node (lf 8121147479) (lf 134703731245130) (lf 8121147479) (lf 8121147479)) (node (lf 11543830582) (lf 8781442903887011250214) (lf 11543830582) (lf 11543830582))))) (node (node (node (node (lf 548899) (lf 131952939196528) (lf 7969903260431649685546) (lf 548899)) (node (lf 126455515504774) (lf 1117015860944044056) (lf 126455515504774) (lf 126455515504774)) (node (lf 48933972254741) (lf 131954281152602) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 666607518621007880) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1206973497100812292) (lf 1080976070084001868) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 132503030849709) (lf 116558702559316) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275482) (lf 9150548947436481200212) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522857) (lf 6051198665889813790732) (lf 3522857) (lf 3522857))) (node (node (lf 5704425491) (lf 1117015860944044043) (lf 5704425491) (lf 5704425491)) (node (lf 14161633475) (lf 1080976072298594380) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 125351439925338) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440993) (lf 8191102047635353419796) (lf 3440993) (lf 3440993))) (node (node (lf 2080595991) (lf 126455380754456) (lf 2080595991) (lf 2080595991)) (node (lf 182524098199620) (lf 116554273030198) (lf 182524098199620) (lf 182524098199620)) (node (lf 110620845065368920025317422) (lf 1103512759985618956) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 116557292929048) (lf 7969741125347505913888) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 1597603) (lf 123151745204235) (lf 999906881764573252) (lf 1597603)) (node (lf 10994736874783047434250) (lf 136347898544152) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 136352327729258) (lf 1761367) (lf 1761367)) (node (lf 3326211) (lf 828750301493461000) (lf 3326211) (lf 3326211))) (node (node (lf 81605370723245044590002182) (lf 116555346771979) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 303125) (lf 1026943870812586080) (lf 303125) (lf 303125)) (node (lf 69825498701855) (lf 1026937270387376212) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244351) (lf 7453178237092054122508) (lf 3244351) (lf 3244351))) (node (node (lf 47832447000599) (lf 126450951569419) (lf 47832447000599) (lf 47832447000599)) (node (lf 125907840311491) (lf 117659287765078) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214755541699262988326) (lf 8855464099248444571744) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3441003) (lf 8191264177221939052564) (lf 3441003) (lf 3441003))) (node (node (lf 1318945) (lf 8456159256) (lf 1318945) (lf 1318945)) (node (lf 8707854107422429315212) (lf 126450683035702) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194349) (lf 1103512761327796256) (lf 16175194349) (lf 16175194349)) (node (lf 9329000472) (lf 8781397866791225835556) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 13221568645) (lf 12886007898) (lf 8781650087062056714310) (lf 13221568645)) (node (lf 130303739076749) (lf 116558702215222) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076770979996205891734) (lf 8486466156383682871372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293453) (lf 7305658325498614562824) (lf 3293453) (lf 3293453))) (node (node (lf 1187857) (lf 1117010364392734806) (lf 1187857) (lf 1187857)) (node (lf 12752076954) (lf 136349911810154) (lf 12752076954) (lf 12752076954)) (node (lf 1585320401457315872) (lf 117654858448982) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195211) (lf 909804097522712588) (lf 3195211) (lf 3195211))) (node (node (lf 48930482233365) (lf 136348770959466) (lf 48930482233365) (lf 48930482233365)) (node (lf 98531217821735768159698950) (lf 123156846067808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 1080989262411546724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3252619) (lf 828752501456273430) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453079184) (lf 1035940071326973976) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 16040714439) (lf 1117019159478976566) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 1103512761730449446) (lf 2023635) (lf 2023635)) (node (lf 117658214260822) (lf 8191264186018032074788) (lf 117658214260822) (lf 117658214260822)))) (node (node (node (lf 1122313) (lf 136352327884920) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 131954281513072) (lf 7449600047) (lf 7449600047)) (node (lf 12691900407449987498008) (lf 9150611993433217990732) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3326231) (lf 972878683709308936) (lf 3326231) (lf 3326231))) (node (node (lf 1450129) (lf 136348502523994) (lf 1450129) (lf 1450129)) (node (lf 869299194036617376) (lf 112163072344140) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778806339) (lf 8855473100950141190230) (lf 6778806339) (lf 6778806339)) (node (lf 3490135) (lf 828750302298767380) (lf 3490135) (lf 3490135))) (node (node (lf 121506572230805) (lf 10469720088) (lf 121506572230805) (lf 121506572230805)) (node (lf 1777801) (lf 123158187999286) (lf 1777801) (lf 1777801)) (node (lf 15906676941) (lf 1103463281693196296) (lf 15906676941) (lf 15906676941)) (node (lf 3506559) (lf 101165136936982) (lf 3506559) (lf 3506559))) (node (node (lf 303139) (lf 1026938369496236056) (lf 303139) (lf 303139)) (node (lf 1080987069697327248) (lf 116561118314580) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 8523800631) (lf 6051162634893771505672) (lf 8523800631) (lf 8523800631)) (node (lf 116559775957003) (lf 909828290939273254) (lf 116559775957003) (lf 116559775957003))))) (node (node (node (node (lf 1204357) (lf 11543756807) (lf 972878686393663536) (lf 1204357)) (node (lf 7046750245) (lf 1080989262411497496) (lf 7046750245) (lf 7046750245)) (node (lf 1531270608053633044) (lf 1035951072483262560) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 6493929528659879837704) (lf 1941725) (lf 1941725))) (node (node (lf 95118293049477) (lf 963886877550231636) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030833297) (lf 1035945572509204566) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101305037) (lf 1035944469373599828) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 828743704692031500) (lf 3309867) (lf 3309867))) (node (node (lf 10182981044251920580612) (lf 1035953265466703883) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 46734412128323) (lf 116559776006228) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099008066820260004) (lf 126450951569498) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391845) (lf 792714905257377812) (lf 3391845) (lf 3391845))) (node (node (lf 6375596055) (lf 11543756824) (lf 6375596055) (lf 6375596055)) (node (lf 13758980293) (lf 116555346772022) (lf 13758980293) (lf 13758980293)) (node (lf 131957436235982) (lf 1103500665894404116) (lf 131957436235982) (lf 131957436235982)) (node (lf 117653515730955) (lf 972878685319921696) (lf 117653515730955) (lf 117653515730955)))) (node (node (node (lf 1409359877) (lf 126450682740747) (lf 999910180299456586) (lf 1409359877)) (node (lf 11611234467) (lf 116559776546900) (lf 11611234467) (lf 11611234467)) (node (lf 48934106488855) (lf 7896161338824648720460) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 720650714149552136) (lf 3514795) (lf 3514795))) (node (node (lf 1433745) (lf 1117009265149542484) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 1117015863360159840) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105785658223678075989245982) (lf 1035944469642133588) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3547567) (lf 7453223273088327909388) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532435) (lf 1117019160485757030) (lf 118208171532435) (lf 118208171532435)) (node (lf 13758931077) (lf 123156845822042) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720846534) (lf 8855473106447699329120) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3285391) (lf 1071938082557460500) (lf 3285391) (lf 3285391))) (node (node (lf 10625756950164884619280) (lf 123158187999256) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7449731147) (lf 8456454198) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 1103489671851704356) (lf 974947) (lf 974947)) (node (lf 136348502523928) (lf 7453277329477995986980) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 11074183301) (lf 125357211574372) (lf 1071967769371410506) (lf 11074183301)) (node (lf 1062944631225090188) (lf 126454307012662) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348821) (lf 963882478899740748) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 747672311913824264) (lf 3260687) (lf 3260687))) (node (node (lf 2214731785) (lf 123151745499147) (lf 2214731785) (lf 2214731785)) (node (lf 69823216672799) (lf 136349911859320) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321437) (lf 8412724221582542372950) (lf 15101321437) (lf 15101321437)) (node (lf 3440973) (lf 5682272796012252938260) (lf 3440973) (lf 3440973))) (node (node (lf 10330573011789929414664) (lf 1117024657037197323) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15503843527) (lf 1080990365949755494) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860044900) (lf 1080989263351119972) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3449251) (lf 6494001593950499291158) (lf 3449251) (lf 3449251))) (node (node (lf 2886000675) (lf 112158642372632) (lf 2886000675) (lf 2886000675)) (node (lf 16174932173) (lf 8456585270) (lf 16174932173) (lf 16174932173)) (node (lf 1728691) (lf 134703463465030) (lf 1728691) (lf 1728691)) (node (lf 126454307315814) (lf 999889284209819684) (lf 126454307315814) (lf 126454307315814)))) (node (node (node (lf 9731907717) (lf 954875276826345483) (lf 9731907717) (lf 9731907717)) (node (lf 16040468655) (lf 1035940074951065676) (lf 16040468655) (lf 16040468655)) (node (lf 136903762043093) (lf 1080976068272013388) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195163) (lf 7969885227341442498568) (lf 3195163) (lf 3195163))) (node (node (lf 1812127763) (lf 8456454155) (lf 1812127763) (lf 1812127763)) (node (lf 106115221553312) (lf 123158188621920) (lf 106115221553312) (lf 106115221553312)) (node (lf 6913024035) (lf 1117010363385987158) (lf 6913024035) (lf 6913024035)) (node (lf 3277145) (lf 6125057704176870785044) (lf 3277145) (lf 3277145))) (node (node (lf 121506840682637) (lf 10469851160) (lf 121506840682637) (lf 121506840682637)) (node (lf 50032947060803) (lf 131954281152566) (lf 50032947060803) (lf 50032947060803)) (node (lf 1957999) (lf 1103466580496564236) (lf 1957999) (lf 1957999)) (node (lf 10469179403) (lf 999881587628425238) (lf 10469179403) (lf 10469179403))) (node (node (lf 94569074278532) (lf 1117010363385823256) (lf 94569074278532) (lf 94569074278532)) (node (lf 5704933443) (lf 117660629811286) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 7969624018563054534664) (lf 16712130791) (lf 16712130791)) (node (lf 11543461899) (lf 1071957877524906022) (lf 11543461899) (lf 11543461899)))))) (node (node (node (node (node (lf 90117) (lf 126455380754443) (lf 8781559997477323096102) (lf 90117)) (node (lf 3691307043) (lf 131948912263192) (lf 3691307043) (lf 3691307043)) (node (lf 14295916691) (lf 1080981571198910550) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264484952) (lf 6124985639985762959368) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 352267) (lf 1026932871938015243) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 116558702264404) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 1117004866230616140) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244321) (lf 8191327221019652587528) (lf 3244321) (lf 3244321))) (node (node (lf 10403111059) (lf 1035951066443415563) (lf 10403111059) (lf 10403111059)) (node (lf 13356277955) (lf 136352328155256) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 1026943867054456922) (lf 15369789603) (lf 15369789603)) (node (lf 3473755) (lf 7969732111551181389844) (lf 3473755) (lf 3473755))) (node (node (lf 990878240020267148) (lf 12886310936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 927853687049044106) (lf 1008918473160097846) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826572574823) (lf 134702523580428) (lf 69826572574823) (lf 69826572574823)) (node (lf 9060139032) (lf 972878684917268506) (lf 9060139032) (lf 9060139032)))) (node (node (node (lf 1335431) (lf 112159246352438) (lf 972874283515314224) (lf 1335431)) (node (lf 7046832165) (lf 1117019159478976536) (lf 7046832165) (lf 7046832165)) (node (lf 119311307415701) (lf 1117018064799334500) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884563509310) (lf 7969669054559328321544) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7527046280383705464964) (lf 1008922874092453972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564880016) (lf 123155772080218) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1008927826794610844) (lf 8412724220483030745172) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3506485) (lf 7969660049559096819724) (lf 3506485) (lf 3506485))) (node (node (lf 116558702747794) (lf 1117018059967332363) (lf 116558702747794) (lf 116558702747794)) (node (lf 11953940565911115702338) (lf 1080980470345105492) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 61029942616135) (lf 136347495776346) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359079) (lf 972878684514615316) (lf 3359079) (lf 3359079))) (node (node (lf 14966595743) (lf 6040240152) (lf 14966595743) (lf 14966595743)) (node (lf 121509793849485) (lf 1008923970718318646) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407076245678) (lf 1103475377931894816) (lf 131407076245678) (lf 131407076245678)) (node (lf 123154631229464) (lf 972865487422292000) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 4630618117) (lf 136347495350283) (lf 972881980096708670) (lf 4630618117)) (node (lf 130304007577771) (lf 126455381196902) (lf 130304007577771) (lf 130304007577771)) (node (lf 135804653084887) (lf 954875278302806092) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227913) (lf 7453223270889304653832) (lf 3227913) (lf 3227913))) (node (node (lf 1302663) (lf 1008923973335646294) (lf 1302663) (lf 1302663)) (node (lf 2031801) (lf 1117018062383415396) (lf 2031801) (lf 2031801)) (node (lf 123160269340830) (lf 1117009263874359380) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162439) (lf 7453250294686092181516) (lf 3162439) (lf 3162439))) (node (node (lf 18143619768341) (lf 126452293746699) (lf 18143619768341) (lf 18143619768341)) (node (lf 125908377182341) (lf 136350985551962) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 123153758896224) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441009) (lf 828750302432985110) (lf 3441009) (lf 3441009))) (node (node (lf 106113677893777) (lf 136352327729176) (lf 106113677893777) (lf 106113677893777)) (node (lf 1695943) (lf 123153758814262) (lf 1695943) (lf 1695943)) (node (lf 679987) (lf 1103475378334548006) (lf 679987) (lf 679987)) (node (lf 11544002699) (lf 909828290805055524) (lf 11544002699) (lf 11544002699)))) (node (node (node (lf 188423) (lf 12885770251) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 116561118724180) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882073) (lf 1117004865827717196) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227925) (lf 7453277314084833198088) (lf 3227925) (lf 3227925))) (node (node (lf 11879456909) (lf 126452897726554) (lf 11879456909) (lf 11879456909)) (node (lf 12953575599) (lf 11543461942) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961569) (lf 1008923972731666518) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424597) (lf 828744804740546580) (lf 3424597) (lf 3424597))) (node (node (lf 10537361555) (lf 136348771008632) (lf 10537361555) (lf 10537361555)) (node (lf 14564253893) (lf 11543756906) (lf 14564253893) (lf 14564253893)) (node (lf 1630363545429098538) (lf 9150666050922397696102) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3219847) (lf 747680008495218710) (lf 3219847) (lf 3219847))) (node (node (lf 11476983971) (lf 1035944469373550616) (lf 11476983971) (lf 11476983971)) (node (lf 1974477) (lf 963882483328925772) (lf 1974477) (lf 1974477)) (node (lf 2023543) (lf 134703328591940) (lf 2023543) (lf 2023543)) (node (lf 136349911810059) (lf 7969786164642314584102) (lf 136349911810059) (lf 136349911810059))))) (node (node (node (node (lf 548875) (lf 11543592971) (lf 999890383721447462) (lf 548875)) (node (lf 95668720124038) (lf 1035951066443415576) (lf 95668720124038) (lf 95668720124038)) (node (lf 1744981) (lf 125357211287642) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 7305577260705321746440) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1400971) (lf 112157300195335) (lf 1400971) (lf 1400971)) (node (lf 7583703057) (lf 116558702395476) (lf 7583703057) (lf 7583703057)) (node (lf 52232909840411) (lf 8486466160781729382484) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 5534689831825006821388) (lf 3309863) (lf 3309863))) (node (node (lf 7748434236364146507923) (lf 1080987064931844192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624729795) (lf 112161729495116) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1117015860944044122) (lf 57731139018789) (lf 57731139018789)) (node (lf 3318163) (lf 828753600833699860) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 11543461912) (lf 2214846487) (lf 2214846487)) (node (lf 113263322349706) (lf 1117004865827602486) (lf 113263322349706) (lf 113263322349706)) (node (lf 61030076833839) (lf 1103492968776024076) (lf 61030076833839) (lf 61030076833839)) (node (lf 12885098507) (lf 738678306798600224) (lf 12885098507) (lf 12885098507)))) (node (node (node (lf 1597579) (lf 117656804573238) (lf 999903583229689918) (lf 1597579)) (node (lf 1333122666856742920) (lf 8456585240) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 9002984002601856041108) (lf 1117019164310962278) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 6051252706886319079432) (lf 3227907) (lf 3227907))) (node (node (lf 647185) (lf 1035944471588290644) (lf 647185) (lf 647185)) (node (lf 1466531) (lf 131951865233498) (lf 1466531) (lf 1466531)) (node (lf 53332690034719) (lf 9150593983432754987092) (lf 53332690034719) (lf 53332690034719)) (node (lf 3424567) (lf 6124994649384040972300) (lf 3424567) (lf 3424567))) (node (node (lf 1237015) (lf 125353654730852) (lf 1237015) (lf 1237015)) (node (lf 14295802051) (lf 1008923975818674262) (lf 14295802051) (lf 14295802051)) (node (lf 61029808136231) (lf 136347898544218) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211625) (lf 7969885233938512265236) (lf 3211625) (lf 3211625))) (node (node (lf 12819095703) (lf 7113981976) (lf 12819095703) (lf 12819095703)) (node (lf 14832738445) (lf 117656200593462) (lf 14832738445) (lf 14832738445)) (node (lf 1657386792662138928) (lf 1103492970118201376) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 126450682494987) (lf 7305658340891777351716) (lf 126450682494987) (lf 126450682494987)))) (node (node (node (lf 9463472261) (lf 112163072041036) (lf 972886378143219782) (lf 9463472261)) (node (lf 97318390243469) (lf 11544002686) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061571270) (lf 963882476483821644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 6272640657369000624136) (lf 3195149) (lf 3195149))) (node (node (lf 1695903) (lf 117656804737110) (lf 1695903) (lf 1695903)) (node (lf 12013887643) (lf 1117019161895043174) (lf 12013887643) (lf 12013887643)) (node (lf 1843297) (lf 1117009264277127252) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 7453340366678639755276) (lf 3293511) (lf 3293511))) (node (node (lf 48930482233367) (lf 131950724382826) (lf 48930482233367) (lf 48930482233367)) (node (lf 12027736546106338197510) (lf 123156845903968) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 8855473108646722584676) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391859) (lf 720658410730946582) (lf 3391859) (lf 3391859))) (node (node (lf 864779649745649808) (lf 112156226453528) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14966972619) (lf 125352782102582) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 1103492970520854566) (lf 2007251) (lf 2007251)) (node (lf 12886179979) (lf 7969849213937586257956) (lf 12886179979) (lf 12886179979)))) (node (node (node (lf 1237127) (lf 131954281373808) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 125357211746404) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769369) (lf 9150593979034708475980) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 8781442887394336833544) (lf 3227927) (lf 3227927))) (node (node (lf 1187977) (lf 9329000538) (lf 1187977) (lf 1187977)) (node (lf 106115691389089) (lf 131952938975286) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 9150611998930776129622) (lf 1859683) (lf 1859683)) (node (lf 3359063) (lf 675621314945531924) (lf 3359063) (lf 3359063))) (node (node (lf 88521223397517) (lf 112160655638552) (lf 88521223397517) (lf 88521223397517)) (node (lf 1777861) (lf 116561118134326) (lf 1777861) (lf 1777861)) (node (lf 16175177957) (lf 131949851967594) (lf 16175177957) (lf 16175177957)) (node (lf 3408255) (lf 891813891356016662) (lf 3408255) (lf 3408255))) (node (node (lf 15235113123) (lf 116556688949272) (lf 15235113123) (lf 15235113123)) (node (lf 1843345) (lf 1008922877649223764) (lf 1843345) (lf 1843345)) (node (lf 8121147447) (lf 134706147213416) (lf 8121147447) (lf 8121147447)) (node (lf 12886310923) (lf 855785095410728998) (lf 12886310923) (lf 12886310923))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136350985674872) (lf 909820590197129258) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 123153758814232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1531272257522516036) (lf 136352327729242) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905573990584) (lf 5903633718300100444168) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 9887797105876965343236) (lf 1117004866834595916) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132504104607919) (lf 117658213892182) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558297154224209946) (lf 963886876946251860) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162411) (lf 6124985642184786214924) (lf 3162411) (lf 3162411))) (node (node (lf 1677893637) (lf 1117015862219309152) (lf 1677893637) (lf 1677893637)) (node (lf 15235375299) (lf 1117004869317623884) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727093284) (lf 1080989262411497562) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490145) (lf 747678908983590932) (lf 3490145) (lf 3490145))) (node (node (lf 4228112411) (lf 11543592984) (lf 4228112411) (lf 4228112411)) (node (lf 182524098199564) (lf 1008922871206674486) (lf 182524098199564) (lf 182524098199564)) (node (lf 110621361578709332299202606) (lf 1103464382010146836) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 116553869885451) (lf 747685506053357600) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 7158066364012550996100) (lf 123154631229494) (lf 999907981276201030) (lf 7158066364012550996100)) (node (lf 1342130966160039946) (lf 11544002614) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 48934106587207) (lf 12885934186) (lf 48934106587207) (lf 48934106587207)) (node (lf 3350935) (lf 7231844327605877866504) (lf 3350935) (lf 3350935))) (node (node (lf 1187979) (lf 1080980468130512980) (lf 1187979) (lf 1187979)) (node (lf 169328146415636) (lf 1035951070067343456) (lf 169328146415636) (lf 169328146415636)) (node (lf 69825364451415) (lf 8855464092651374805076) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277119) (lf 7453205258689818394636) (lf 3277119) (lf 3277119))) (node (node (lf 84022336846697872777953286) (lf 126453166194790) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182403) (lf 1080981569856733270) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 9150612004428334268512) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457387) (lf 8191327227616722354196) (lf 3457387) (lf 3457387))) (node (node (lf 1297054836638023696) (lf 116561118134296) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1695823) (lf 7114276918) (lf 1695823) (lf 1695823)) (node (lf 16175194289) (lf 1103473179177041956) (lf 16175194289) (lf 16175194289)) (node (lf 131948911722503) (lf 7453250307880231714852) (lf 131948911722503) (lf 131948911722503)))) (node (node (node (lf 10000375941) (lf 12885639179) (lf 1071965570348154950) (lf 10000375941)) (node (lf 792728653582860428) (lf 117658213859382) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061472918) (lf 963882477557563468) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 7453232278088559411208) (lf 3162383) (lf 3162383))) (node (node (lf 1140957193) (lf 117656804900950) (lf 1140957193) (lf 1140957193)) (node (lf 11946770586) (lf 10470015082) (lf 11946770586) (lf 11946770586)) (node (lf 193520556818464) (lf 1080981565830021206) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293515) (lf 8781559983183671934988) (lf 3293515) (lf 3293515))) (node (node (lf 48929945329673) (lf 8456585223) (lf 48929945329673) (lf 48929945329673)) (node (lf 14430036163) (lf 1117018063457157220) (lf 14430036163) (lf 14430036163)) (node (lf 7584161893) (lf 1117018059967381604) (lf 7584161893) (lf 7584161893)) (node (lf 3375481) (lf 7969732112650693017622) (lf 3375481) (lf 3375481))) (node (node (lf 1008911880453062800) (lf 112157300195352) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 16040845519) (lf 126452293746742) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 134702523875376) (lf 2023603) (lf 2023603)) (node (lf 10469720075) (lf 909817291662245924) (lf 10469720075) (lf 10469720075)))) (node (node (node (lf 1677795333) (lf 12886007934) (lf 1677795333) (lf 1677795333)) (node (lf 11879702699) (lf 136352328024184) (lf 11879702699) (lf 11879702699)) (node (lf 12691900407449987481624) (lf 1026932873683042380) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3408153) (lf 999900281473581064) (lf 3408153) (lf 3408153))) (node (node (lf 1204243) (lf 136347495645195) (lf 1204243) (lf 1204243)) (node (lf 106115624272048) (lf 116561118855252) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778806307) (lf 9150621006130030886998) (lf 6778806307) (lf 6778806307)) (node (lf 3539287) (lf 7231844334202947633172) (lf 3539287) (lf 3539287))) (node (node (lf 121506572230797) (lf 123155772080152) (lf 121506572230797) (lf 121506572230797)) (node (lf 118760544960648) (lf 125357211287606) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906676909) (lf 1103469878763061256) (lf 15906676909) (lf 15906676909)) (node (lf 10470121479) (lf 7305766419586253045782) (lf 10470121479) (lf 10470121479))) (node (node (lf 827429) (lf 1035945568885194776) (lf 827429) (lf 827429)) (node (lf 1728595) (lf 1080980471687282772) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 6124949611188743929864) (lf 7986798679) (lf 7986798679)) (node (lf 116559776407636) (lf 972878685722574886) (lf 116559776407636) (lf 116559776407636))))) (node (node (node (node (lf 1335429) (lf 11543756811) (lf 101166881767472) (lf 1335429)) (node (lf 3288653833) (lf 1117018059967332376) (lf 3288653833) (lf 3288653833)) (node (lf 1531272257522401300) (lf 123158188081248) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16376496348) (lf 828744803935240200) (lf 16376496348) (lf 16376496348))) (node (node (lf 112710479093893) (lf 963886874261880843) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607889) (lf 117658214023254) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101304989) (lf 116555346821204) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 7010429357724455305228) (lf 3309873) (lf 3309873))) (node (node (lf 117108525670547) (lf 125351439925259) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042086981) (lf 1008922876307046484) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 1080990361923141722) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424613) (lf 855785094202769428) (lf 3424613) (lf 3424613))) (node (node (lf 6375858207) (lf 12885344280) (lf 6375858207) (lf 6375858207)) (node (lf 14832738507) (lf 1080980466318344246) (lf 14832738507) (lf 14832738507)) (node (lf 131957436235950) (lf 134702523662358) (lf 131957436235950) (lf 131957436235950)) (node (lf 9060433944) (lf 999900283084193824) (lf 9060433944) (lf 9060433944)))) (node (node (node (lf 2483101701) (lf 7113981959) (lf 999917876880851032) (lf 2483101701)) (node (lf 11745452195) (lf 117659288174678) (lf 11745452195) (lf 11745452195)) (node (lf 47834326425623) (lf 954875277229064268) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 6125057697579801018376) (lf 3547567) (lf 3547567))) (node (node (lf 1695889) (lf 116557293273172) (lf 1695889) (lf 1695889)) (node (lf 11437512780695877238806) (lf 123155772325984) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025162959) (lf 8855473099850629562452) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178821) (lf 738667311682322444) (lf 3178821) (lf 3178821))) (node (node (lf 86871553228934) (lf 1117019159478976523) (lf 86871553228934) (lf 86871553228934)) (node (lf 15369674949) (lf 125355869110362) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720846502) (lf 9150621011627589025888) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309935) (lf 828747003898052630) (lf 3309935) (lf 3309935))) (node (node (lf 1297089471455625232) (lf 125357211287576) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6375989319) (lf 1026943867054456886) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 1103492970386636836) (lf 974931) (lf 974931)) (node (lf 136347495104523) (lf 7969786163542802956324) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 13221666949) (lf 125357211287563) (lf 999917871512141912) (lf 13221666949)) (node (lf 1062946280693858444) (lf 10469851190) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882133) (lf 1008918473160212556) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 8781397851398063046664) (lf 3293455) (lf 3293455))) (node (node (lf 3288473609) (lf 123154631229530) (lf 3288473609) (lf 3288473609)) (node (lf 1432179319744348190) (lf 12886310966) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101321433) (lf 8486511197877514797142) (lf 15101321433) (lf 15101321433)) (node (lf 3457357) (lf 5903633724897170210836) (lf 3457357) (lf 3457357))) (node (node (lf 1269787) (lf 1117024658312331376) (lf 1269787) (lf 1269787)) (node (lf 15503909063) (lf 1117019162968784998) (lf 15503909063) (lf 15503909063)) (node (lf 61030076801099) (lf 1117018060370149476) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473785) (lf 828753600967917590) (lf 3473785) (lf 3473785))) (node (node (lf 11208532131) (lf 963886874261880856) (lf 11208532131) (lf 11208532131)) (node (lf 1843407) (lf 1117024657037197366) (lf 1843407) (lf 1843407)) (node (lf 1108019663920054450) (lf 134703731900490) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 10469851143) (lf 1071946878650482724) (lf 10469851143) (lf 10469851143)))) (node (node (node (lf 79174032212100) (lf 112159246467148) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 112160655884364) (lf 11745452199) (lf 11745452199)) (node (lf 15101272279) (lf 1117004865827848268) (lf 15101272279) (lf 15101272279)) (node (lf 3244315) (lf 8191246156226359771144) (lf 3244315) (lf 3244315))) (node (node (lf 10134659219) (lf 9329164378) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 125357211877476) (lf 1597507) (lf 1597507)) (node (lf 7181459523) (lf 117656200757334) (lf 7181459523) (lf 7181459523)) (node (lf 3342681) (lf 6493992585651732906004) (lf 3342681) (lf 3342681))) (node (node (lf 121506572181645) (lf 131951865233432) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979623499) (lf 136352327729206) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 1103469879031496716) (lf 62129856929895) (lf 62129856929895)) (node (lf 10470121496) (lf 1071939182069088278) (lf 10470121496) (lf 10470121496))) (node (node (lf 125355869642914) (lf 117656200593432) (lf 125355869642914) (lf 125355869642914)) (node (lf 5704933395) (lf 1008923977160851542) (lf 5704933395) (lf 5704933395)) (node (lf 16712130775) (lf 630578721601978376) (lf 16712130775) (lf 16712130775)) (node (lf 11543863386) (lf 7969885243834116915238) (lf 11543863386) (lf 11543863386)))))) (node (node (node (node (node (lf 548869) (lf 126455381057638) (lf 8191327237512327004198) (lf 548869)) (node (lf 3691372583) (lf 136347495645208) (lf 3691372583) (lf 3691372583)) (node (lf 14430134467) (lf 1117010368217940054) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161192) (lf 6493920521460625080328) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 614411) (lf 1026932874555457612) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 1008922875233304660) (lf 16040583343) (lf 16040583343)) (node (lf 16711885013) (lf 963886874530332756) (lf 16711885013) (lf 16711885013)) (node (lf 3277089) (lf 972852293282758664) (lf 3277089) (lf 3277089))) (node (node (lf 12013723795) (lf 1035951068926492768) (lf 12013723795) (lf 12013723795)) (node (lf 13624713411) (lf 12886311038) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1035951066443415642) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 8191093040436098662420) (lf 3490139) (lf 3490139))) (node (node (lf 990879889489035404) (lf 112161729380376) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 927853687049044106) (lf 1035940071326974006) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856897103) (lf 1103486371706159116) (lf 62129856897103) (lf 62129856897103)) (node (lf 9328574488) (lf 6125057710773940551712) (lf 9328574488) (lf 9328574488)))) (node (node (node (lf 1597575) (lf 116557292929078) (lf 1071953475720249392) (lf 1597575)) (node (lf 7046733833) (lf 126452293746712) (lf 7046733833) (lf 7046733833)) (node (lf 121510330671253) (lf 125357211500644) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884026638398) (lf 8191029983444245594120) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7527046286980976582794) (lf 1026937272333533268) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080969475564863632) (lf 125354795368538) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1826911) (lf 8486511196778003169364) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 8191020978444014092300) (lf 3522869) (lf 3522869))) (node (node (lf 116558232961156) (lf 1117018061242564708) (lf 116558232961156) (lf 116558232961156)) (node (lf 11953868503918561476612) (lf 1117009267364134996) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029942616103) (lf 8456585306) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408231) (lf 999900282278887444) (lf 3408231) (lf 3408231))) (node (node (lf 10671579287) (lf 123151745204248) (lf 10671579287) (lf 10671579287)) (node (lf 130305886871693) (lf 1026938369496236086) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 134702523744288) (lf 1974385) (lf 1974385)) (node (lf 125351036649479) (lf 1071944679627227168) (lf 125351036649479) (lf 125351036649479)))) (node (node (node (lf 2483200005) (lf 8456159239) (lf 972885278631592004) (lf 2483200005)) (node (lf 95119232770189) (lf 11544002666) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881943) (lf 8855392030659290234956) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260681) (lf 7969732104954111623176) (lf 3260681) (lf 3260681))) (node (node (lf 1433735) (lf 1008923970718318603) (lf 1433735) (lf 1433735)) (node (lf 16644571321) (lf 125354795581540) (lf 16644571321) (lf 16644571321)) (node (lf 123160269275294) (lf 116556689129556) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211591) (lf 792710507210866700) (lf 3211591) (lf 3211591))) (node (node (lf 13745439023113) (lf 126453166358630) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172895966150788) (lf 11543756890) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 9150666047623862812768) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457393) (lf 7231844335302459260950) (lf 3457393) (lf 3457393))) (node (node (lf 123705863938193) (lf 12885934104) (lf 123705863938193) (lf 123705863938193)) (node (lf 1827023) (lf 125351439925302) (lf 1827023) (lf 1827023)) (node (lf 1666396739890462770) (lf 134702523793446) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 10470088758) (lf 972878685588357156) (lf 10470088758) (lf 10470088758)))) (node (node (node (lf 319495) (lf 12886040682) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 117660630351958) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 8412724216084984234060) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326229) (lf 7969786148149640167432) (lf 3326229) (lf 3326229))) (node (node (lf 1187981) (lf 126450683035659) (lf 1187981) (lf 1187981)) (node (lf 12953575583) (lf 123156845822006) (lf 12953575583) (lf 12953575583)) (node (lf 15101304993) (lf 8486529212276024311894) (lf 15101304993) (lf 15101304993)) (node (lf 3473749) (lf 7305586274501646270484) (lf 3473749) (lf 3473749))) (node (node (lf 10671579283) (lf 11544002584) (lf 10671579283) (lf 10671579283)) (node (lf 1777863) (lf 1117024660526923888) (lf 1777863) (lf 1777863)) (node (lf 1630363545428901930) (lf 1080990362862747750) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3416479) (lf 7969786155846221561878) (lf 3416479) (lf 3416479))) (node (node (lf 12013854883) (lf 116555346771992) (lf 12013854883) (lf 12013854883)) (node (lf 1679505) (lf 1117004870659801164) (lf 1679505) (lf 1679505)) (node (lf 8523817079) (lf 1103512763877933126) (lf 8523817079) (lf 8523817079)) (node (lf 136349911965816) (lf 8191147093527231856678) (lf 136349911965816) (lf 136349911965816))))) (node (node (node (node (lf 286739) (lf 11543863402) (lf 8781650069469870669862) (lf 286739)) (node (lf 1035923583015338118) (lf 123152416636952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972369429) (lf 126456722931802) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437720) (lf 7969660047360073564168) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1663115) (lf 112157300195339) (lf 1663115) (lf 1663115)) (node (lf 1369155862660497424) (lf 1080980469271363668) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 50033349713947) (lf 963886875604074580) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408169) (lf 5682263784414951669772) (lf 3408169) (lf 3408169))) (node (node (lf 1220629) (lf 1080987065200279648) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 1008918478260535372) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339076) (lf 123153758814298) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375457) (lf 7010510426915794632724) (lf 3375457) (lf 3375457))) (node (node (lf 4228128799) (lf 123156845821976) (lf 4228128799) (lf 4228128799)) (node (lf 1679437) (lf 112158642372662) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 1103503963892465676) (lf 69826438324303) (lf 69826438324303)) (node (lf 112155286503435) (lf 6494001599448057430048) (lf 112155286503435) (lf 112155286503435)))) (node (node (node (lf 1335443) (lf 9060433974) (lf 104465953521726) (lf 1335443)) (node (lf 1400875) (lf 1117024657037197336) (lf 1400875) (lf 1400875)) (node (lf 9003002017000365523092) (lf 126456723128422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 6125039683181291503624) (lf 3260675) (lf 3260675))) (node (node (lf 647199) (lf 1035944469373550603) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 136349911810138) (lf 1466515) (lf 1466515)) (node (lf 69825498701911) (lf 1008922873220038740) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522871) (lf 7453160222693544607756) (lf 3522871) (lf 3522871))) (node (node (lf 30238247673875) (lf 126450951569415) (lf 30238247673875) (lf 30238247673875)) (node (lf 15369543875) (lf 1026938374328189014) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798918) (lf 8486529217773582450784) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359083) (lf 8191246162823429537812) (lf 3359083) (lf 3359083))) (node (node (lf 14966579351) (lf 131948911968280) (lf 14966579351) (lf 14966579351)) (node (lf 15906480269) (lf 123151745499190) (lf 15906480269) (lf 15906480269)) (node (lf 202317723713584) (lf 1103500666699710496) (lf 202317723713584) (lf 202317723713584)) (node (lf 9060565016) (lf 7969741127546529169444) (lf 9060565016) (lf 9060565016)))) (node (node (node (lf 10000343173) (lf 116561118552148) (lf 8781623065464292442182) (lf 10000343173)) (node (lf 130304007577765) (lf 12886179894) (lf 130304007577765) (lf 130304007577765)) (node (lf 8191327264458147414166) (lf 8265105227498765598796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 6494001586253917896712) (lf 3244301) (lf 3244301))) (node (node (lf 1695919) (lf 117654858416139) (lf 1695919) (lf 1695919)) (node (lf 12752142506) (lf 126454307209318) (lf 12752142506) (lf 12752142506)) (node (lf 53332690018337) (lf 1026938369496268886) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342663) (lf 7969903243938975268876) (lf 3342663) (lf 3342663))) (node (node (lf 48929945346057) (lf 136348502524010) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027736550504384708614) (lf 1080987067414872160) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584161895) (lf 9150621013826612281444) (lf 7584161895) (lf 7584161895)) (node (lf 3424627) (lf 6125057705276382412822) (lf 3424627) (lf 3424627))) (node (node (lf 1008894837821505680) (lf 1008918473160097816) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 16040714443) (lf 126450951569462) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 1103500667102363686) (lf 2007219) (lf 2007219)) (node (lf 116558702633044) (lf 882795693897973796) (lf 116558702633044) (lf 116558702633044)))) (node (node (node (lf 1368199) (lf 136352327852152) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 126456723374182) (lf 4228243495) (lf 4228243495)) (node (lf 12691792317210438565912) (lf 1008918475173527628) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3277079) (lf 882806691161735176) (lf 3277079) (lf 3277079))) (node (node (lf 11879587985) (lf 131950455947354) (lf 11879587985) (lf 11879587985)) (node (lf 106115691323553) (lf 136350985551926) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 1026938371241181270) (lf 6913040483) (lf 6913040483)) (node (lf 3408215) (lf 828747003763834900) (lf 3408215) (lf 3408215))) (node (node (lf 121506840682651) (lf 116558702215192) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613961) (lf 117660629778486) (lf 1613961) (lf 1613961)) (node (lf 16175177933) (lf 136347898544234) (lf 16175177933) (lf 16175177933)) (node (lf 3441023) (lf 972878684648833046) (lf 3441023) (lf 3441023))) (node (node (lf 8338730055520019054755) (lf 117653784674328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1974417) (lf 1026937276158738516) (lf 1974417) (lf 1974417)) (node (lf 8523800679) (lf 5460866824533992112136) (lf 8523800679) (lf 8523800679)) (node (lf 112161729380363) (lf 882806693175001126) (lf 112161729380363) (lf 112161729380363))))) (node (node (node (node (lf 1106053) (lf 136350985551883) (lf 999892582744703018) (lf 1106053)) (node (lf 3288653861) (lf 1035953265466703896) (lf 3288653861) (lf 3288653861)) (node (lf 1531272257522515988) (lf 12885934170) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 6051207670890045292552) (lf 2007277) (lf 2007277))) (node (node (lf 95118293082253) (lf 1117004867103031372) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 1008923974744932438) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558295504352788506) (lf 1008922871206723668) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 6272559594774731063308) (lf 3195179) (lf 3195179))) (node (node (lf 5704458261) (lf 123154363039840) (lf 5704458261) (lf 5704458261)) (node (lf 8338874188302428700867) (lf 112161729790028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 1117018059967332442) (lf 130307497435301) (lf 130307497435301)) (node (lf 3514795) (lf 828759098391920660) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 131952938975256) (lf 6375596059) (lf 6375596059)) (node (lf 1495237412451287052) (lf 1026937269984591926) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361574202983892762670) (lf 1103469879568367636) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 117653515730951) (lf 792721502327144480) (lf 117653515730951) (lf 117653515730951)))) (node (node (node (lf 1089541) (lf 125353386082358) (lf 108864000032838) (lf 1089541)) (node (lf 10994736874783047434250) (lf 12886311068) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232775721031) (lf 1117024661869101168) (lf 52232775721031) (lf 52232775721031)) (node (lf 3449251) (lf 7969714090555602108424) (lf 3449251) (lf 3449251))) (node (node (lf 1187975) (lf 1117009264881107028) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 123155772162144) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364418639) (lf 9150611997831264501844) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309887) (lf 6125057699778824273932) (lf 3309887) (lf 3309887))) (node (node (lf 84023517438318590189256710) (lf 1080990361923141643) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14295867589) (lf 1117010366875762774) (lf 14295867589) (lf 14295867589)) (node (lf 135805726941351) (lf 1026943868799320160) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506539) (lf 972858890352525332) (lf 3506539) (lf 3506539))) (node (node (lf 10625756950164884619280) (lf 117660629778456) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5302214727) (lf 131948912263222) (lf 5302214727) (lf 5302214727)) (node (lf 16175177905) (lf 1103475378200330276) (lf 16175177905) (lf 16175177905)) (node (lf 131950455947288) (lf 828759099465662500) (lf 131950455947288) (lf 131950455947288)))) (node (node (node (lf 11074117765) (lf 123158188318816) (lf 999910174930747466) (lf 11074117765)) (node (lf 1062946280693907620) (lf 10469720118) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798001593970114710) (lf 8855401037858544992332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211535) (lf 7969741112153366380552) (lf 3211535) (lf 3211535))) (node (node (lf 2214731789) (lf 117656200593419) (lf 2214731789) (lf 2214731789)) (node (lf 1564735) (lf 1117024659453182064) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 1117010363385856086) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375437) (lf 972854492306014220) (lf 3375437) (lf 3375437))) (node (node (lf 48930482233353) (lf 9060728938) (lf 48930482233353) (lf 48930482233353)) (node (lf 15503777987) (lf 125355869323364) (lf 15503777987) (lf 15503777987)) (node (lf 8121032805) (lf 125352782151780) (lf 8121032805) (lf 8121032805)) (node (lf 3408249) (lf 8191093041535610290198) (lf 3408249) (lf 3408249))) (node (node (lf 1335331) (lf 1080976068271767576) (lf 1335331) (lf 1335331)) (node (lf 1695949) (lf 131948912394294) (lf 1695949) (lf 1695949)) (node (lf 1859795) (lf 134702926594110) (lf 1859795) (lf 1859795)) (node (lf 125354795688036) (lf 8191327236412815376420) (lf 125354795688036) (lf 125354795688036)))) (node (node (node (lf 1677860873) (lf 12885934091) (lf 1677860873) (lf 1677860873)) (node (lf 11879702695) (lf 12886179966) (lf 11879702695) (lf 11879702695)) (node (lf 123709622509781) (lf 1035940071595622476) (lf 123709622509781) (lf 123709622509781)) (node (lf 3490073) (lf 101164197412872) (lf 3490073) (lf 3490073))) (node (node (lf 1543675923) (lf 136348770959450) (lf 1543675923) (lf 1543675923)) (node (lf 106115624272032) (lf 117660630483030) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181492323) (lf 1035945570495938646) (lf 7181492323) (lf 7181492323)) (node (lf 3178841) (lf 7969714097152671875092) (lf 3178841) (lf 3178841))) (node (node (lf 88521223348365) (lf 125354795368472) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 126456722931766) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 134702523547656) (lf 15906480301) (lf 15906480301)) (node (lf 123154362793995) (lf 8191327228716233981974) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 125905692565667) (lf 117654858416152) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 1117009268706312276) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 6493884492663606050824) (lf 7986798647) (lf 7986798647)) (node (lf 11543461895) (lf 999900283486847014) (lf 11543461895) (lf 11543461895))))) (node (node (node (node (lf 1597573) (lf 11543863422) (lf 891809490222497840) (lf 1597573)) (node (lf 7046832167) (lf 125352782102552) (lf 7046832167) (lf 7046832167)) (node (lf 119311307530437) (lf 1035953271506518116) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 7010438362724686807048) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 112711552966797) (lf 116557292978260) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 1080981568782991446) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832804045) (lf 1080980466318393428) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 7231790286609372577804) (lf 3375413) (lf 3375413))) (node (node (lf 117108525670533) (lf 125353654567012) (lf 117108525670533) (lf 117108525670533)) (node (lf 46734412128261) (lf 1026937274816561236) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074083391570215076) (lf 1117019159478976602) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457381) (lf 882806691967041556) (lf 3457381) (lf 3457381))) (node (node (lf 10805829787) (lf 112155286749208) (lf 10805829787) (lf 10805829787)) (node (lf 15906480331) (lf 1117009263874179126) (lf 15906480331) (lf 15906480331)) (node (lf 1080995317645164718) (lf 134702523695130) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 6039994379) (lf 101165808025632) (lf 6039994379) (lf 6039994379)))) (node (node (node (lf 4630585349) (lf 7113981963) (lf 118759604682840) (lf 4630585349)) (node (lf 783720904639398026) (lf 11544002650) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232641372183) (lf 8265096220299510841420) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 6493992579054663139336) (lf 3383707) (lf 3383707))) (node (node (lf 1302667) (lf 116556688949259) (lf 1302667) (lf 1302667)) (node (lf 1573049) (lf 1035953269090599012) (lf 1573049) (lf 1573049)) (node (lf 123710025162911) (lf 9150621005030519259220) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195205) (lf 6494001588452941152268) (lf 3195205) (lf 3195205))) (node (node (lf 963857191810515078) (lf 1117019160754192486) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14295801989) (lf 126455380754522) (lf 14295801989) (lf 14295801989)) (node (lf 1071983720075411622) (lf 1035951068054077536) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342703) (lf 6051252714582900473878) (lf 3342703) (lf 3342703))) (node (node (lf 106113677910173) (lf 126456722931736) (lf 106113677910173) (lf 106113677910173)) (node (lf 7449731143) (lf 1035951066443415606) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 1103500666968145956) (lf 974899) (lf 974899)) (node (lf 136348770959384) (lf 792723701350400036) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 13221798021) (lf 125357211607140) (lf 1071975465952804952) (lf 13221798021)) (node (lf 1433647) (lf 131951865233462) (lf 1433647) (lf 1433647)) (node (lf 48934106603545) (lf 1026932871938129996) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326223) (lf 8781415865796572561416) (lf 3326223) (lf 3326223))) (node (node (lf 3288604689) (lf 125353386082394) (lf 3288604689) (lf 3288604689)) (node (lf 1432213954964602910) (lf 112161729380406) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123710025179297) (lf 1008923971389489238) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490125) (lf 6051207677487115059220) (lf 3490125) (lf 3490125))) (node (node (lf 1270031589404983306) (lf 131950724497520) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 127008023044291) (lf 126455380951142) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076604459) (lf 1080990361923174502) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 7305658333195195957270) (lf 3506553) (lf 3506553))) (node (node (lf 11476967587) (lf 116554273030168) (lf 11476967587) (lf 11476967587)) (node (lf 1974479) (lf 131949851967542) (lf 1974479) (lf 1974479)) (node (lf 2040053) (lf 134704671424600) (lf 2040053) (lf 2040053)) (node (lf 10469851147) (lf 828755801064947750) (lf 10469851147) (lf 10469851147)))) (node (node (node (lf 1138699) (lf 112156226453515) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 1117004868243882060) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930391) (lf 112158642618444) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277083) (lf 891787499989942280) (lf 3277083) (lf 3277083))) (node (node (lf 10403094675) (lf 1026943869403299936) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 126456723505254) (lf 4765294659) (lf 4765294659)) (node (lf 7181459491) (lf 9150666042126304673878) (lf 7181459491) (lf 7181459491)) (node (lf 3359067) (lf 828752501322055700) (lf 3359067) (lf 3359067))) (node (node (lf 720662262378037388) (lf 136349911810072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99739700883462732043010058) (lf 12885934134) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574827) (lf 1103472078054785036) (lf 69826572574827) (lf 69826572574827)) (node (lf 11543830552) (lf 828753601236353050) (lf 11543830552) (lf 11543830552))) (node (node (lf 125355399856260) (lf 123151745499160) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107619411) (lf 1026938375670366294) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 5534689829625983565832) (lf 16577781975) (lf 16577781975)) (node (lf 123156846141536) (lf 8191246172719034187814) (lf 123156846141536) (lf 123156846141536)))))) (node (node (node (node (node (lf 155659) (lf 11543592967) (lf 972868785957175334) (lf 155659)) (node (lf 6912663591) (lf 8456454168) (lf 6912663591) (lf 6912663591)) (node (lf 14430134419) (lf 117660630106198) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161176) (lf 828743704423596040) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1155211) (lf 1035940071326973963) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1026937273742819412) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 8265105231896812109908) (lf 16711950553) (lf 16711950553)) (node (lf 3227943) (lf 999873891047030792) (lf 3227943) (lf 3227943))) (node (node (lf 14161207443) (lf 123154362876000) (lf 14161207443) (lf 14161207443)) (node (lf 14161584323) (lf 954875282731991116) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 123152416637018) (lf 15504007331) (lf 15504007331)) (node (lf 3244383) (lf 738671709728833556) (lf 3244383) (lf 3244383))) (node (node (lf 1302559) (lf 116559775957016) (lf 1302559) (lf 1302559)) (node (lf 113263389532298) (lf 112157300195382) (lf 113263389532298) (lf 113263389532298)) (node (lf 69826572574799) (lf 1103489670241091596) (lf 69826572574799) (lf 69826572574799)) (node (lf 12885098503) (lf 828752502127362080) (lf 12885098503) (lf 12885098503)))) (node (node (node (lf 1204363) (lf 116553870131211) (lf 891817192172601406) (lf 1204363)) (node (lf 7046832137) (lf 131948912394264) (lf 7046832137) (lf 7046832137)) (node (lf 9003002018649834406084) (lf 126456722964582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 675614717875765256) (lf 3162371) (lf 3162371))) (node (node (lf 253969) (lf 1026937269984591883) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 126454307012698) (lf 1466419) (lf 1466419)) (node (lf 53332690034775) (lf 1008922871877861460) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 666609717644263436) (lf 3359031) (lf 3359031))) (node (node (lf 954848892909928580) (lf 125352782102535) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11953940561512599404548) (lf 116559776301140) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731273252903) (lf 1117024657037197402) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424615) (lf 101165002719252) (lf 3424615) (lf 3424615))) (node (node (lf 12819095707) (lf 125351036895256) (lf 12819095707) (lf 12819095707)) (node (lf 15906480325) (lf 1080981565829988406) (lf 15906480325) (lf 15906480325)) (node (lf 62129856913457) (lf 1103489671583268896) (lf 62129856913457) (lf 62129856913457)) (node (lf 125353386082328) (lf 6494001601647080685604) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 4630683653) (lf 9060728886) (lf 1071964470836527172) (lf 4630683653)) (node (lf 130303739125925) (lf 131952939335792) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311441649815) (lf 9150539935839179931724) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 738665112659066888) (lf 3326217) (lf 3326217))) (node (node (lf 1695879) (lf 1035945571099918422) (lf 1695879) (lf 1695879)) (node (lf 16644571321) (lf 126454307045478) (lf 16644571321) (lf 16644571321)) (node (lf 1008928926440472734) (lf 9150666041026793046100) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227975) (lf 999900281742016524) (lf 3227975) (lf 3227975))) (node (node (lf 48929945346069) (lf 131948912394247) (lf 48929945346069) (lf 48929945346069)) (node (lf 1630279) (lf 1026943871886327904) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1080987064327864416) (lf 66527500755045) (lf 66527500755045)) (node (lf 3482023) (lf 7969714098252183502870) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454621) (lf 954875276826345496) (lf 123708011454621) (lf 123708011454621)) (node (lf 1958095) (lf 1080989262411497526) (lf 1958095) (lf 1958095)) (node (lf 2023669) (lf 1103489671985922086) (lf 2023669) (lf 2023669)) (node (lf 12886179975) (lf 101166076461092) (lf 12886179975) (lf 12886179975)))) (node (node (node (lf 581639) (lf 131954281341040) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 12886179930) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332377) (lf 8486511192379956658252) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 8191147077034557440008) (lf 3162391) (lf 3162391))) (node (node (lf 10805715081) (lf 126453166162010) (lf 10805715081) (lf 10805715081)) (node (lf 105565935485086) (lf 125355869110326) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101272225) (lf 1026938369899003990) (lf 15101272225) (lf 15101272225)) (node (lf 3490133) (lf 7969669061156398088212) (lf 3490133) (lf 3490133))) (node (node (lf 711654513434574986) (lf 10469425176) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1630345) (lf 136350985601144) (lf 1630345) (lf 1630345)) (node (lf 1630361895557480490) (lf 1117019159881777254) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359103) (lf 792716004769005590) (lf 3359103) (lf 3359103))) (node (node (lf 15235080355) (lf 1080980466318344216) (lf 15235080355) (lf 15235080355)) (node (lf 15101173905) (lf 963886881375436884) (lf 15101173905) (lf 15101173905)) (node (lf 8121147495) (lf 1103500669518282826) (lf 8121147495) (lf 8121147495)) (node (lf 10470121598) (lf 792724800862027814) (lf 10470121598) (lf 10470121598))))) (node (node (node (node (lf 548883) (lf 131952938975243) (lf 1071947978162110502) (lf 548883)) (node (lf 126455045701766) (lf 1080987063388209176) (lf 126455045701766) (lf 126455045701766)) (node (lf 46734814781461) (lf 12885770330) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708437688) (lf 8191020976244990836744) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1155085) (lf 1080976068271767563) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 1117009266290393172) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558297154224275530) (lf 8855401042256591503444) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457321) (lf 5903624713299868942348) (lf 3457321) (lf 3457321))) (node (node (lf 1677893651) (lf 1117015861950873696) (lf 1677893651) (lf 1677893651)) (node (lf 15235342531) (lf 112161729626188) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339044) (lf 1035953265466703962) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408225) (lf 7969741118750436147220) (lf 3408225) (lf 3408225))) (node (node (lf 6375612447) (lf 125355869110296) (lf 6375612447) (lf 6375612447)) (node (lf 42336231399437) (lf 963886874261880886) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 134699570495500) (lf 69826438291535) (lf 69826438291535)) (node (lf 116553869885447) (lf 828753601639006240) (lf 116553869885447) (lf 116553869885447)))) (node (node (node (lf 1597587) (lf 123154362794038) (lf 909834889216999492) (lf 1597587)) (node (lf 1342097980609806346) (lf 131949851967512) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 9003002018649834291348) (lf 131954281152618) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3318163) (lf 6493974564656153624584) (lf 3318163) (lf 3318163))) (node (node (lf 647215) (lf 116555346771975) (lf 647215) (lf 647215)) (node (lf 417813) (lf 10470015066) (lf 417813) (lf 417813)) (node (lf 69825498701903) (lf 8486529211176512684116) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211583) (lf 675616916899020812) (lf 3211583) (lf 3211583))) (node (node (lf 30238650343447) (lf 126452897759334) (lf 30238650343447) (lf 30238650343447)) (node (lf 117111747289283) (lf 1035945573582946390) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 1026943867457142880) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391851) (lf 891794097059708948) (lf 3391851) (lf 3391851))) (node (node (lf 14966841503) (lf 136347495350296) (lf 14966841503) (lf 14966841503)) (node (lf 121509793800333) (lf 125351037190198) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317723664432) (lf 134700912672800) (lf 202317723664432) (lf 202317723664432)) (node (lf 7113736203) (lf 747687705076613156) (lf 7113736203) (lf 7113736203)))) (node (node (node (lf 11074084997) (lf 117660630179926) (lf 999907975907491910) (lf 11074084997)) (node (lf 130304007577741) (lf 112160655638582) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061571222) (lf 8412679180088710447180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260685) (lf 828753600028393480) (lf 3260685) (lf 3260685))) (node (node (lf 7600842271574581133446) (lf 117657073172566) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12752142490) (lf 131951865233514) (lf 12752142490) (lf 12752142490)) (node (lf 193520556818520) (lf 1035945568885227606) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162443) (lf 8191264172823892541452) (lf 3162443) (lf 3162443))) (node (node (lf 18143619751945) (lf 136347495776267) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027736550504854511622) (lf 1117015864433901664) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8121032807) (lf 1035953267077333092) (lf 8121032807) (lf 8121032807)) (node (lf 3506547) (lf 6493992586751244533782) (lf 3506547) (lf 3506547))) (node (node (lf 1008911880453079196) (lf 1026932871938015256) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14966972615) (lf 1080990361923141686) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 134701315325990) (lf 2023651) (lf 2023651)) (node (lf 116558702665812) (lf 891802893152731172) (lf 116558702665812) (lf 116558702665812)))) (node (node (node (lf 1630343) (lf 136352327729163) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 12886179946) (lf 7449468967) (lf 7449468967)) (node (lf 12691900403601495457816) (lf 8855464088253328293964) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3293463) (lf 891813890416492552) (lf 3293463) (lf 3293463))) (node (node (lf 1319057) (lf 131950724382810) (lf 1319057) (lf 1319057)) (node (lf 106115288670369) (lf 11543756854) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 1035945569153761366) (lf 7181475939) (lf 7181475939)) (node (lf 3424599) (lf 6493974571253223391252) (lf 3424599) (lf 3424599))) (node (node (lf 86322065875085) (lf 117658213859352) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564237449) (lf 12885639222) (lf 14564237449) (lf 14564237449)) (node (lf 16175177901) (lf 1117024657439916144) (lf 16175177901) (lf 16175177901)) (node (lf 3473791) (lf 999900282413105174) (lf 3473791) (lf 3473791))) (node (node (lf 1351717) (lf 1008923970718318616) (lf 1351717) (lf 1351717)) (node (lf 16175079569) (lf 1035944475413495892) (lf 16175079569) (lf 16175079569)) (node (lf 8523800663) (lf 5534653800828964536328) (lf 8523800663) (lf 8523800663)) (node (lf 116559776374868) (lf 891813892429758502) (lf 116559776374868) (lf 116559776374868))))) (node (node (node (node (lf 1138821) (lf 136350985707640) (lf 891813893100847152) (lf 1138821)) (node (lf 2617548809) (lf 125351439925272) (lf 2617548809) (lf 2617548809)) (node (lf 12544182333624451366932) (lf 1026943873228505184) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007261) (lf 6124994647185017716744) (lf 2007261) (lf 2007261))) (node (node (lf 112710479126669) (lf 112158642372619) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607917) (lf 1026938373254447190) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101305045) (lf 1026937269984641108) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 6493920523659648335884) (lf 3244331) (lf 3244331))) (node (node (lf 5704425477) (lf 123153758814219) (lf 5704425477) (lf 5704425477)) (node (lf 1613893) (lf 963886880033259604) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 125352782102618) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375461) (lf 7969786154746709934100) (lf 3375461) (lf 3375461))) (node (node (lf 4228112407) (lf 136350985551896) (lf 4228112407) (lf 4228112407)) (node (lf 182524098150412) (lf 1035944469373550646) (lf 182524098150412) (lf 182524098150412)) (node (lf 132507192058031) (lf 134702523645972) (lf 132507192058031) (lf 132507192058031)) (node (lf 117656804573208) (lf 891813892027105312) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 872488965) (lf 126452897726518) (lf 1071965575314260038) (lf 872488965)) (node (lf 11745468587) (lf 112161730035788) (lf 11745468587) (lf 11745468587)) (node (lf 52232775720983) (lf 136352327778424) (lf 52232775720983) (lf 52232775720983)) (node (lf 3482023) (lf 8191075019440519381000) (lf 3482023) (lf 3482023))) (node (node (lf 1302673) (lf 1117009263874179083) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 1080987066341130336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105784551419033653416149022) (lf 1026937271729553492) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 6272631652368769122316) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 1080990363735162982) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15369609413) (lf 117659287928918) (lf 15369609413) (lf 15369609413)) (node (lf 131407143297191) (lf 1035951066711900256) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244399) (lf 999880488116797460) (lf 3244399) (lf 3244399))) (node (node (lf 1297089471455674384) (lf 12885639192) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 6375989323) (lf 136347495645238) (lf 6375989323) (lf 6375989323)) (node (lf 132507124990128) (lf 134702523777060) (lf 132507124990128) (lf 132507124990128)) (node (lf 131950724382744) (lf 7305703376888051138596) (lf 131950724382744) (lf 131950724382744)))) (node (node (node (lf 13221601413) (lf 123158187999243) (lf 8781650089261079969866) (lf 13221601413)) (node (lf 1062946280693907596) (lf 125354795368502) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 9150548943038434689100) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 8191102041038283653128) (lf 3244303) (lf 3244303))) (node (node (lf 3288473613) (lf 123154362794074) (lf 3288473613) (lf 3288473613)) (node (lf 69823216672815) (lf 131951865348208) (lf 69823216672815) (lf 69823216672815)) (node (lf 193520556769312) (lf 117656200626262) (lf 193520556769312) (lf 193520556769312)) (node (lf 3391821) (lf 1071933684510949388) (lf 3391821) (lf 3391821))) (node (node (lf 10330573015638421454868) (lf 8456585227) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14430101703) (lf 126455380787302) (lf 14430101703) (lf 14430101703)) (node (lf 8121098345) (lf 9150666049822886068324) (lf 8121098345) (lf 8121098345)) (node (lf 3424633) (lf 738672809240461334) (lf 3424633) (lf 3424633))) (node (node (lf 2885984291) (lf 1117004865827602456) (lf 2885984291) (lf 2885984291)) (node (lf 15101190349) (lf 136347495776310) (lf 15101190349) (lf 15101190349)) (node (lf 1859763) (lf 134703329247300) (lf 1859763) (lf 1859763)) (node (lf 126454307012619) (lf 972867686445547556) (lf 126454307012619) (lf 126454307012619)))) (node (node (node (lf 9739988966106397196292) (lf 954875276826345479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 954875281658249292) (lf 12819243183) (lf 12819243183)) (node (lf 14564384981) (lf 9150621000632472748108) (lf 14564384981) (lf 14564384981)) (node (lf 3522841) (lf 1071957875511640072) (lf 3522841) (lf 3522841))) (node (node (lf 1812111379) (lf 9060728922) (lf 1812111379) (lf 1812111379)) (node (lf 106115624206496) (lf 12886311002) (lf 106115624206496) (lf 106115624206496)) (node (lf 6913024067) (lf 1080981565830152278) (lf 6913024067) (lf 6913024067)) (node (lf 3227993) (lf 720657311219318804) (lf 3227993) (lf 3227993))) (node (node (lf 121506840682645) (lf 126454307012632) (lf 121506840682645) (lf 121506840682645)) (node (lf 50033081294923) (lf 12885770294) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080994217999302828) (lf 134699302060040) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 10470088728) (lf 972859989864153110) (lf 10470088728) (lf 10470088728))) (node (node (lf 125905692565637) (lf 1080981565829988376) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 116561118478420) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 828739306377019400) (lf 7986667575) (lf 7986667575)) (node (lf 11543830618) (lf 101166210678822) (lf 11543830618) (lf 11543830618))))) (node (node (node (node (lf 1138823) (lf 12886007862) (lf 7969903263730184568880) (lf 1138823)) (node (lf 7046750217) (lf 126450951569432) (lf 7046750217) (lf 7046750217)) (node (lf 119311307530389) (lf 125357211336804) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884563640414) (lf 7231799291609604079624) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6346382602072256233604) (lf 116554273030155) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080969475564880044) (lf 1117010365802020950) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832803997) (lf 1117009263874228308) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 7305577262904345001996) (lf 3391797) (lf 3391797))) (node (node (lf 85771907383428) (lf 1080989262411497483) (lf 85771907383428) (lf 85771907383428)) (node (lf 55530505150469) (lf 1035944474071318612) (lf 55530505150469) (lf 55530505150469)) (node (lf 1099008066820014244) (lf 126452293746778) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3506533) (lf 891813891221798932) (lf 3506533) (lf 3506533))) (node (node (lf 10805829783) (lf 116553870131224) (lf 10805829783) (lf 10805829783)) (node (lf 13758980237) (lf 116556688949302) (lf 13758980237) (lf 13758980237)) (node (lf 131957436039342) (lf 1103472079396962336) (lf 131957436039342) (lf 131957436039342)) (node (lf 123154362794008) (lf 8191264183819008819232) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 1409392645) (lf 131950455947318) (lf 122058139566174) (lf 1409392645)) (node (lf 97318390292645) (lf 123156846313568) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151174) (lf 8412670172889455689804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 828752500516749320) (lf 3178761) (lf 3178761))) (node (node (lf 1433739) (lf 117656804606038) (lf 1433739) (lf 1433739)) (node (lf 16644571321) (lf 125354795417700) (lf 16644571321) (lf 16644571321)) (node (lf 123160269340878) (lf 1035944470984310868) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227973) (lf 828753600296828940) (lf 3227973) (lf 3227973))) (node (node (lf 117657878806662) (lf 126452293746695) (lf 117657878806662) (lf 117657878806662)) (node (lf 15369543813) (lf 11543593050) (lf 15369543813) (lf 15369543813)) (node (lf 1108012517094375590) (lf 1080987063388291168) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375473) (lf 6125039690877872898070) (lf 3375473) (lf 3375473))) (node (node (lf 123705863954589) (lf 12885770264) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449862223) (lf 123152416636982) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 134701181108260) (lf 811091) (lf 811091)) (node (lf 8455913479) (lf 8781442902787499622436) (lf 8455913479) (lf 8455913479)))) (node (node (node (lf 1105927) (lf 126456723202150) (lf 1071978764487688286) (lf 1105927)) (node (lf 3288719403) (lf 136349911810102) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769431) (lf 1035940071327088716) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 828759097586614280) (lf 3178773) (lf 3178773))) (node (node (lf 9731940489) (lf 125351037190155) (lf 9731940489) (lf 9731940489)) (node (lf 11732696719070564040734) (lf 116559775957046) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101321377) (lf 8855446079352376918102) (lf 15101321377) (lf 15101321377)) (node (lf 3375445) (lf 6124994653782087483412) (lf 3375445) (lf 3375445))) (node (node (lf 10404368998033136959498) (lf 136348502573176) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8486466157489704943750) (lf 131952938975338) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 58830516477995) (lf 1117019159479009382) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539321) (lf 7969741119849947774998) (lf 3539321) (lf 3539321))) (node (node (lf 12013838499) (lf 1008922871206674456) (lf 12013838499) (lf 12013838499)) (node (lf 16175079631) (lf 136347898544182) (lf 16175079631) (lf 16175079631)) (node (lf 2007269) (lf 16443179112) (lf 2007269) (lf 2007269)) (node (lf 131951865233419) (lf 828759099599880230) (lf 131951865233419) (lf 131951865233419)))) (node (node (node (lf 106507) (lf 1008918475777507404) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 112160656048204) (lf 16040452267) (lf 16040452267)) (node (lf 16711885015) (lf 9150666036628746534988) (lf 16711885015) (lf 16711885015)) (node (lf 3178785) (lf 8781541966586139164680) (lf 3178785) (lf 3178785))) (node (node (lf 12013707411) (lf 1026943869671735392) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 12886311018) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 1080981566769725526) (lf 15504023779) (lf 15504023779)) (node (lf 3391835) (lf 7010501419716539875348) (lf 3391835) (lf 3391835))) (node (node (lf 990879889489084564) (lf 10470015000) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291179273090748661770) (lf 954875276826345526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 1103473177566429196) (lf 62129856929871) (lf 62129856929871)) (node (lf 11543863320) (lf 7453250302382673575962) (lf 11543863320) (lf 11543863320))) (node (node (lf 125355869642884) (lf 125351037190168) (lf 125355869642884) (lf 125355869642884)) (node (lf 14430150867) (lf 1035945574925123670) (lf 14430150867) (lf 14430150867)) (node (lf 136356019618006) (lf 5903624711100845686792) (lf 136356019618006) (lf 136356019618006)) (node (lf 123156846174304) (lf 891803992664358950) (lf 123156846174304) (lf 123156846174304)))))))
set_option maxRecDepth 524288 in
private def p31638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x177430746118bba1842836c08920d9059e0448166a38b17e486e421380da084a8e1c28522a147060cf868980d61a228dfc08101ee05728dec3ad212946ae03591aaa37715d412a51b98822267a8dbc4df214546d6029811ea367068c26e81cc86bf01bc1af46b58e161ad28d8c4ad1651035e03f80d7008202428d7c02f068946b60f99082a357067c09d51a98506449a8d3c19f019d469601883448cb309fc2d140b18cb202c288cc04b00d244628d1c04f2135468602790bca33f03c41e180cea33b03c48cdc3c5019d46661a38538a32f020c8a451958d8618fa8c9c6790d8946461e3859ea31f1d2c392465581621b1c32a46d19a4a341c2568cd08d8f1d8c368469b811609cc0674387811a0e1a32bc299019d194e07681cc80ef02c434d8134800b02c432986570ec21d4431f86c700ee00141a4438b811a0e2a8c6c06d04ea033a8c5c0f1019d46261e284c887cb0f94067518781760a8a32ec65d0161461621e83bb230718cc1a751818ca602c23a5c7650e961712146c0db051945fe03080770c87190c3a88683036945f60308076a2df02c48b78652a2f7018401e8076a2df1d848b742df8c3a0b7a359c7390d654476058911d0371448e00980b1224618a28bcc06b035a111409e46bf8ea21afa8bbc1dd04ad1b3635b86cca16b05d485a517583ba07e28b9c65501614496058912502b945c630082c2a2db0184069916ca2df1924048516d812201dc8b5d14b0c9945a61fe84a70921459e2538d348e8b01b43a2510387ee104a117c083045d42ee034804d22051a66034804d2175194634c870b0ca14596071824b0539450604380e3049645028b1c979022a2a2a105c27504151a3e3a3868ea2c302dc061912ea1fb0fdc23490fc8c7318e4373474584ea1d128afc5e50c0945763b586ff8eca1bfa863c4d1218e181a3abc7590ead196e32d80b0a2b71bc438a87708dc31d943705159838e0bda8abc5ef095a188a8aac5472105442e070910a8ecf1da43b390f88cc319843b1864080f7013c03d5153802e01ea8a8c3c7019d453e026807a8d2b01ac0d5813a846308c405891230d291a4e3b0869280f701a403d46878ea21a1a03dc0eb00f54536341914b8ea2190a8a4c06301621a6c09b514781de139c0e8464b8ec6192a8a2d0710e2d450e28791118b8a444438b514180aa027a89fc7630d2944f60e382f8a277062489cc0b10126194c3b08648a26f012c0268182a21f0f0488746338d9a02c4319865ca26b195c058513381620d2c32b91318ea21b1a887c087221d0d46180843d06a10a3614680b0a25f013403d512d811a44ae1e080ce8c5f18bc058466b8ea219aa34dc66b0ea2195a317c659215a04ca146c65b051a18bc34d510b810e05d488546678ec2199a886c0b1221a18fa894c281224f01b4105467d8e7219f233cc7630cf11b0e3b086c2a24b19e4891c7630ca9448606e911f836602c488ed10d0cfd446e05b829ca233037c03d468981f604ea336c66d0e721a2288bc6670ec218fa88ac68122271d8c33051118ed21d22887c39f070d42ae04690aa8d1718bc345472f8ed607fe3b2872e83f707ec00d81fea21b1d84329510b80a6027a884c06d05021d160ed820a8c6f18dc3a251078bca1884839d0730c05441600e803103f1440e073807aa0ef179483b51018bca43fe22b86068d5b178419a849d084d18ee31d86ac83cf07940f385da812f128404b460d8bba121430650fd882a43ee37386070c7318e43ae463d8c7a1d9a87cc5e50c4543de3aa869f8eca1a7a31ec63d0ea6181a87ac5e50c0d43ce0f08032a1e31b8c20a50ef8be2188a353c7690d4d43b626790eb8dc21d9438750e987ee1052873c3f521a543962fd85dd08fe1832871c2a9040e0ada3a6c74d0b891b8e3ac86e2a1c303bc17c46758c7219d286fc6df0dfb1da437e50dd8bba183231ac6350d560ae286dc43f21b31b7c375c7690dd5435e16782d1055608f286ac2f705370a6c14980ce812f070c04b8180a1a717dc23090d182621102867c32500261aec3b08626a19b187c2d487670ed21cfa865c6032193133c863c7570eb21c42862c5df0a2e186421350c387ea104a860c1df03ba0b4a85fc2cf05a6022c0ee827d047942f603490bb81d201ea85cc497039e07340d082f2a16f03fc08f438386160e0a1e4c08d07920c2c1c550b581f6047a859c11f005a07f2858c0bb01960732857c6c9215b1ce433641e183be07842ed50ab87960e2a854c5fb097d429e037860d0bf217ec1af50a587a6033a851c3c5213d42867998ee908723cb284fc1a30981134e25484d2a13b039c0cf81cca137039c84cc06900f5074e07d8120839f074c05b81ce8c27121c30950978bba184a229c2790b410e0e04683c90705113622985d108994256272861aa127136430d508d86c21132261c08d060a423225fc4c3019612fa848c1a309be423e1e284c4a11b0e641e08382a11717ac844c46b0c0d421e250861aa10b0dec2b250838c0a143c840c7550e331d9438c507f8932186a83ec37b092941ee080810902fd41e61ed83eb019d41de30290758c4241ce3a990718ed21d9a837c5e908c6181a836c10902cd41ae2ea85d10a7e14e4141820aa0d341a4654845b19bd41a622f8465191d419e2f58606a0cb100420180328427078c13d8212a0c7129c830c3fd091d) (ReplayFast.packedGroup 6 0x1b7c49ad0710c3d246616a922c920713b428748e587ea116420a48c98a5e22b63918716910f13b48a147d78e261dc2094c497084d048e094801902451eae3d587d6900715f431047ab90061eac39a8887245224d2443c7ab0e6a250c042808324b91eae464890309361eac4728081010a01fc36e8705244a22b492386ad084e221c18b839490072324481849b1006473449d48c98f5623944a18081010a494c38087030dc61b6c399923b115a0fdc91e92351232200c49d90e521ba23242e784590a2e0c5c209523da47a48e44435235810a02044a188e524a61c0c3999234a4770214040894311ca494c38187330f56127c91d9245067649d621388398baa145a3d5c8e5100624ec4a18081010a49d448184a924a61c043779277115a11e446487ab07fa434c41c527788ae494408a87aaa4eb200c49d88e508ae120c3d588ad24e70454928527184fa0b9a937c50d0e2a1cc2936c0e5014549ae86e85cf0a3149a636d8394a4cf12a42684803a4ce1d544a1915f1006155448c5267900624640ff9234a49f1b8438c850d0b7e104a87fc3f50dc2104a401c8030eaa07fc87f924592860214041856b24ba24d287fc8030eaa1bfc87f8903248a44062ef861aa1ff200c3aa86ff12860204042925311c9200e4a185e521fe4404481880312861794303846508be22b4464833b247f0ffc21551019006493c880923f24cb0cec2175101a202250a927c497247f22b491f924ea4c71ccc2b3525587fe10a291fc4690f5524c61a0851c90071f5c40188e524aa240c0868081010a126c30d85e10bbe22b448c922507ee1c04371841907c20c6c4434803a47e24d44018943010a020c2b98931123215f492d855124c307fc92fc7410b514976498925b8afa159292cc1c705e9495e38784cea4ab495423587aaa18b0cec862525591ca250c2f28081010a12a49178492a4a712a42495247810202141f99246a4a30204042922521e30fdc8788700a49f43d44a1524d8eaa181a925c70f0e221b843ab84150b76181a924c5030a0200ca32bc2910cad491e24a88e4a48b0204042849711ca48944565243852e0bda920c6db0e0548fe2b78802a47b15c491dc9312466246291cc085246f01fc1c95235926248ce0428083244d48c63ab8730a45f48ac380522d83620bd2915c7570c0d48a604280830ad62464498922789de159a912c3f70929488e04283b90d9d488604380e1019d487e00c81f8a31f463c297521d8366474e8e98090a437015c05052198c961b1290bc1a301de466a90ac063087a0d44857813685b7098c16d52138bbe07f2908c49b0309483e01e834b241b46548be520b80960282904c3c70b39481e2ba83b0a40b069409d5203832e0ad409944e189c2186a885c0ed221605d4029824f014204a4900c49d23ff178430d51fd810e060a8fdc49f0c3547e688c817c861f0c3c18685daa24b020c1349124a3ef0eac0bc80a0a25f093c89751f58e4e47ce380848ea167012c8a0824b216547c61fb848ea3df01ac0d580cea3db45f48b5d16b012547ae0d6813aa3d31a548f3c0192131469e03591a68b6b16d430d51e5849a186a8f1c26b226947860c9815ca3bf0b9406751dd84ee06bc8ce51db835e42928ecc47707fe1ab28ebc2fd0691470e0d5806b238547560da809323a7192c340401180220d2a852c28521491936331864c8ca300dc0698650a3a304d4856862ca39f03940bd83ab014147362ee861aa39710f409b51c9882204628cfd0c103f14606218852106bd45b6128861aa277013c84c513987860d7a897c3ad014542e62769082a167028c250817e8de31bc42e250a78dfa123a3b4c0e50752028a328c0910ca208d2184c1790c350c1e18483070bb51d9602690988ec71c4c2674761824a127c0c0475980fe44e23a8c0d522750d461db83508e9f01fc8b6474d8bba429a3a4c49f21711d1e02c90b28e7b01bc8cf473b80b207e2309c5dd0c250576040815c82bf02040af434d80ce0d321a5c0670695024603f809086ff02141bf434980ce0d221a7c067069d08260328208826f018c09b413580c604d2099c06302650df6042837c812701fc0494235810608d21c0c085070108ce04182328e7301ac89747278eb21d3238dc7590e4d1bbe3ac86ee8d571d6435547158eb21c6a36bc7650dad18ae3a8862a8def1d4437b46638ea2198a367c7612301189e3b086268d731d8436746a58d721a92348c6b90d2119de35c86768e271c5438947058e2a1c12378c7150de11b9e38a86e68dbb1c5436e47338e8e1cca394c7470e511b6e3a386da8e3b1d1c38e46318ed218c2396c7690e591c8e3b487228d6f1adc39e46fb8d6e1bea360c6b70d811c2e385873a8e131ce438446f98e721be2342c7390d0918a63b186288d7b1d8c35e45c58e9e1712318c7490b89004e31880128c5b18b4009462b8c56004a314c6290025189e3138012a37f06248df420b80da082a8e3c5f90c1942de02c90b68147021c05145198bbe14621c2c08d07090e260468388841f01b4107420d80da0832108c06d042108f6045823c88531784214413b80d604ea0a0c06b0281028604380a0813f021c04f40a5810e029209fc06b027d04f6035813c8a2f177c28b451f8bbe147a28dc5df0a3514762ef851c885f1784217442b8bc210aa213c5e1084d10b62f0842c8c1f)) (q (ReplayFast.packedGroup 6 0x186a9b4c11508353cfe036806b029a055479f534f85524d3a9b3c4391e99483e17e920ea6cb3eac1108fe0a6c7085410b8e64a6bf086c0a98efaa6bb38640a38e04a6b301b4035806926b2385c0a98edea6b301b4034814d028e380a9a7c4ed120617d48884f6180de01ac1ff84509cf722ac1038824918f231c49ac0c701861312463c93500da231c7128e7b200a087c82d4e7b80da01ac73d8f61126a231c8e28ffd08c2413e417820712013ff69a787829cf7231c21c89351c4a01b40378ffd043e413a712c06f00d601a47418e25087239ea463c93526b201ac037844d1056081c8e288c6a6b301ac037844d00da01a48028e571ec205343cb5355918e081c41550519ce2052c70d4f9b9de23e6c703806b00d240360a18e1a9f3701ac77880691c613bc67788149029e3b8a778cef1028a3d0a7a4c2090cda04da774c021002a049271bc1491f3524d69aa80c7018602d423f8485098e4d6449a8ee91c6e07441778f4900d23a1c10e8e669dd3030c06384c700420054092806b00d23ba471281431c1d3ba6035935d029e3ba27a4d35900d64d749af4e3780d601a471b935d1e9124d649a9355090a030c063847f098e4d642ee806f25e2403482885b30b624d8c17c8207103d4d8e03480c3016a01ac0e6861b02ee4d867398f6f028a3c92806c0c3018e131c0359360926b4d5406180c708fe131c035900d126a4bc49b0c83725de231a49ac0c3018e11fc2639355090a4d64034806b126a38949afc21f1ef124d630580c3018e11fc2639355201a121422b8069004200549ae8935024a04c4707811511314d769ac814500420054092935b843e3cda9acc06d00d601a401080151cae3d840a281251e21403606380c500de01b429085a1201741448058ffd0a464032828d359209e149482853598a4e14ac82f493580de01b4417882b108e20dc2f78541099e15e449a870ca6ab115c3cf87c126aa1e0c3c4860f0ba617ec3cb935b05aa4d629adc79f059e0bd40ad81b109aa1c3c3cd86ff22d14d663b190eea6ab1f043cf860b08ae1e0c2f8935526af187c3b1c7630ee14d56037806d0af215043d485890f594d4e10a8e68a67b4cf48695351894207329a7c2070f514d36716821d1c5d3e3610f82271f191f363e68776a6973c64702821f1e113e5e037806b00d23dac73781491f2d4d2610d82171f694d1e2b9851ea68b01bc036934389fe14fa80bc06f00d239bc10d9016a6831d2c92b533f802a008c0fe533d8dd61c3286cc3f526764364869533b822a239299cd0990036449a16dc18d05b54cde24f8426a66b0074012802b006241942154f959f2a086c7c95333819602ec0e85331817602e42d1532f83ce449a369c37f0b221c2c369532d8916057a16fc19b04e20b7a995c19101f204da994c26704114c9e23d928120f14c9639987029e0325d408a8a868f9b04543e64edd9e023c0c21c8edca6471d5438c850ca643179c3015139a2720dca98fc4850d594c762e082b2a63713bc28650f78aa24c6c38e850f0b72170430290f705654c6e350875b056616f43025319834249ea98ac4a9262a16fc2dd93178ac21cbc30f5315895248d4984531383e60acc35086a30e3a1b9c28785bf08294c462f28602a61f18640c0817f00a6028a986c4ff0a2d4c2e36e871ea4df13bc9378560a61312a4247530789de1c5c3968560a60b15ec27a8560a60715d404e8256a6030cb419f8032a35f00648d752ff850e16aa8c7c57b09ea463a97ecfdd1fe215747fc52fb8e2a1d0a97cc2071fed4bde2a6893ca5eb043415952f38dbe1bac22052b588fe4ad2978c5f90c1d4bbe0988f6ea5db00a489352eb8b8a4ba63738412a5cf021c0138017011204940c152e5810e005c045802903fa0962971c0870116095c129857325794b862408426a5bf1c7435052c1810e022c14b92c0a5bb186412b52d5810e022496a52db892e11d492a437986ee0de489152d989de143a96bc5570c094b5624d81c703014b4e1bd8560a5a3154c28752cf86f6123a3e7c46721d11dee3bd81150f9d4b361fa845d08294b2e1bd8566a5931a943744761810e009c00b80890ec205f2963c61903014b1600b802903f14b0e9098258a58315bc12b52bf84b24af600b802903f918d631a876ca4bb0c0492e52bb8952124295cc03723d94ade04380890c3206048e08182a56b17ec30852b38e4e1db2955c27525554ac602b80a2a55f176c0f582d2a55b020c12f865aa557076c10652a9898e02dc1f852a789ba131a952c0f107e14a8e04283b70d9d4a861138ff6a53f014c94ec0e30482028a94dc5ed0c414a660d080ce874312641d0861aa52f068c067529584e608f23b3c7670ea54a4e1fb8490a5234204302528180d64a02947c4ef0a214a3693d80cf01120b4a945c5ab251318dc3ad520da41a0d22943cea3029a3a2a942d15d09214a0e15e8610a50301bc226437d89160df293fc059024914de29b820ca4fb064407c815ca393011c8e4527b811609f40675279882211b2330c41122fa198408c5277875a028c2b783f0a4bb18a4320407780c601da923c3bd0a460d2a922c1a5020604f291ec275054148ee2b182d5045a0b3291ac7050ee21c0c399857d0ac216e430f522d849e0a9607180a2853f0a9405c829ea453128404e8184a287028412b4943a3ba0be249dc8e5095a) (ReplayFast.packedGroup 6 0xb340d38166873312741cc83c1084e10041c5546d8bfa150aa35c11b006551a6259848ea8cf0f041c5546581960b9aa31c4ad1999255607e811e9197232c2568954a8c31cc43ab92d6a8bf0454516545d8a9a16a2a2dc2a9056551662028032a8af045487e5455858e36daa29c57d0b515146017801d0249513e0b08180a89b1c143b8861ea70b13d42f39384a7eb13d42f693f4a8971b9c38f41eb83d6077428c54498a9650ac9fbd3f70ed94c862a59320a88f17f429c54458baa173c2255443866e4c32a20c465287f12a4a0c943d8dfe495aa1dc1a50206059aa1cc317261950de2e18414a86b418c86f88e4a8671d5430254318eaa1822a17c2d502b60b3aa12c4ff284943c68789418a85b056c16a8727054e0b3aa15c5ed0b06187aa14c4ef25a1509e25390d8a847508c66054258bf214e2a11c583197150862be85891a71507e2be85891975507625484ad1909506e08a897e86230c4401785fb02761152a0cc3f72611505e01982ad282b101c2ed541387ee489486f8412a82312cc66d540f89524e2aa06c05d03f9502e6a084a91a45502627791ad8aaa46b2a03c01d03f9501637e9224a4c7498c38150fba1f6106aa01c4650835500614a825aa7ff03240e853f5a7ea15a265fc57b197d1d9e3b386068ad313d42c48568a20f15f488353fda4b615f49fdc7330ede18829fcc1f70a393c6e78d8f290c3a3c929fbc75722bd4fd63938730a7e7160c94d53f1833a033a9f7c11512e54fb62939072a7d7179484153e98eaa180a9f3c27f0b6d4f961b2853ca7c70b0c17a53df81fa049a9dfc45f13b54e7e13f859ea6731c4c39a46d387721b4a892c193224942ce07190b2a6470f341c548c98a8a2322961c5472645475606a91d49f2b18549614f8d9f1a3e5297cc54f25f124ee2f7893aa5530f14954521583324852852c08721494cb607b939ea62b09d499c52e18afa4c520cac195265949de0729276a54f068c95352b1807e02421a8c06706a11d3e01b874ea47b125c970523783ca083a902c1a9277d47de0d48166a39f067c09e512f81d248f27dcc54512053ece14185369d73040c9024eb781ca44ba400c0e123ed1fc60d4906c8fdb014c8e747af8f5e48dc3f888011d6e203c03f8083010a3b0c3f68573048e247c75c92330e6a1b741ca850b1da13ade3f8880100fe02142b7856b1d6e07ec75c4eb78ad615bc9f148018f5e4f7c407856b0f5e4f7c3f887ed071a01fc0418801070e033411e8031071120060fd93e31d6d1fc63d78fb901ca48dc7d9880f0fda0e3405180532562186404080850ad6200491987f90e6a1c1424a922507e610b43f84fb38fda186430a808500fe020c2b9856f22da092448f8fb324661cd436e83950a16404a7dcc7af0fda0e347dc80bb070d3ee63f6838d27be3ee405153e383e620029efd2370fda021403f85730ade247c9ef92329f7300741c44e6387a609fc0674e439cc6390c10d8fb89cc7085410b8e62a46f25242b7880a8f5f020404293e30f5e129491b849311d148de3f68085246d242616482f68f5f1ebc9f18862919b0214466906311d11ebe9f187af12124f8c3f692390daa1bf4040808512ae494c474506f850e0bda3d7d3e30c321ebc27481c70fb91ebe9f184811162121c23d894f0f5e233431cd3d90c7241ba9f1c7ed010a01fc9f1857327be0214041923324b624a29f1c08500fe020c40d93e1a4b64f7e39a86dd07254f760ed91268fdb4f742b985710fd94f769ee88830aea20029eed3dd27be4f842b6880ea7c31fb49efc56f0aea223a9eed3df0aea4f7444653df90164f7691993db89de1cc438a92d0a7b3045496652d183e64b4291bc7030db648da9ebc477084d4f5621393d38ba243729e8c27504211a3611589030e321a32906c02d003207f2002c0050006002c90653cf83b6083a9e6c5d70a7d4f2e2d792890c1113560d884d4869b0bf41a640a581ca02922cec27f0b394ca60ec9328a793016409353c786364a3a9e2c49708514f0e2f985e90bde359a9e0c2d3047e42fa852c06901be4292905c0df2415074e02681d2946f28dc520831b14710c1e2ed83072743141c01950738bca41cc30f5365a6ca086c9d053bf879613129dec1f314810a7607681cb03a20a7415193bb89364e229dcc5390bfa04f22cdc1ab05cd16662cc80cd0b354ede2c186210eda1aac38d82b70b8214ba464c4ed1206160c46453b584ea08329d9c45d08c2118c65553b1a2620d22991c5e709da4c8c30253afa75a228422f8898a75b119422d88c2a70b4e1430253ab894206129d4c5cb0b8e11529d3c16b014118f631e861ea3ab00fc8ea53a589b6130290ec0d524394e8e0cc843d02694e8610b8fb6a73f00fc08c539d871e024a326c03f01aa19329cdc06f00da17f429f5399a51216a29cbc5fd08a94e563ad8608a72709bc3ac539180de01ac2ea85cf08a94e3e2f48606a71b10f4461538b8ece457a9c4c56f0c354e1e01080150bc204929c2c6310ea54e0e3649131215a44d40038134a70313fc28c537f8baa173c2285353a6a639623a8c0810ea11506911863e8a7b15042e7853ca6fb17f49a2537b8bca187a9bcc71309a14dde06180b503a23e6a326c0930c9a04629bac56b0a2d4dce276850ca6e30a5c17c4f9b80d601a47cd536f8262386a90cd21901254db60fe936b8ae6))) (q (q (ReplayFast.packedGroup 6 0x41c43aa81ff0dc21a7c3fa87f916162d1431385bf07f20fec27d940305660c5c18e822f0b1215f459e94c7168108be2b1862104d2075c3158697045d189e370841509f704544c541eba9c207ac27d915c8ab7515c4c143278c4e1aec19344fb88ca0fdc2ad950906f6510440c8aef055217ac91586070eaa1b843a58413082a13ec27e881b0e020c74088862d245e123c33e84ab02b9542623294d916c648ac3889508a45f0fdc917907d16c554e627f851aaa13119425484cea93b0d6ca2353f5845a52728aecb510bca515c4c6456987ee15a411693f4963f15ac9c047f38ad6147a3f7c35b0a7d07aea9d953901362c841bd8b270bca12a497094b916462c7c3f787f30ad6531c9c0833f065a5424a7781eb21824574166553b81362c1aa9cc09b163554de36d86e48ab70fdc2328add162a2c3c15485eb288212a491586070eda1d5430f855b0e9554d60ae867d0c5943268648606aa6749041c8553182fe060c07080a2a45f1194917552f87ee41f2917c5e5245d54b61bd9440a45f48bc95dc3f7257554ae15582cca76f17c49db5529855217ac15b508da3824232a93c5d70a0609f2a92c1252a29548e8ab90ef1751545e044801f2a2107ae0f59516aa4353bc166551f895a4362a8bd5172a115476044802904f9546e2f285eb0bce2f4aa8cc4f50af6158aa75c37b29d5545e062823caa2b533c1679513834205fa82bc4a90b120dec82b5511859e0b4404594eeaa1f265c2308b34aa1b022404582d0aa1702cc05e81d10ec15426a77803329ff058c13e54f981761302a7acb4322d22cd2a77c2ab055a00ca8fec08923f953b606680bb0541533e0bf818301c2074291dc37b2475519ea3383b0a22b17a42f58ba28233046488a81b4a94f15f49bd409b8676026aa1ec37b25c22d9204dc09b097e4f5e1ff849f27ad4f561bd92e0a07312149ea409b813653b419d9039287a2d1424f94a708ae109c1ff8b3708c22662a53c49f16c62d9c58a94f906f648ec59b543da072127c2b891cd16cd40e619d8b63093e40e4a708b45162a0dec91d9089166d48ee253943d20c540e624f845708be11ac21383ff13f5026e19d809a862713d42c4923b2535026e04d94ed093e0c4c59f8b4329f2540c5718b29168217c4256857d0c3e1dc438984cf08ae4f52189c09b29da0c4c24f84a929ea529c81c94cf0afa4b841bd8b1329f22c2456e85ef07fa187c3b686ef21a62612a67cb1116ca0dec8e394eea073127c2b890390e1e1c340ff907129fe15f430f86250b720b542b18517045a533aa7fd1cd16c9529e5af8b6115d217c48e38b570b061534866546b8b760b542b18491045a529a81cc49f0ae20ec42678457084e10bc2ea85d902de42fc498409b862653b4a7a849f013640e459f8b410afa49d48448b28a4eb12b422f876326f542261ff93d6a07317942549275207215f4970937b06f61db43ab9089130940e62548b1106f645c481c527589522ba44c9846b2192422a763d03920620e3c763480983860bda04dc31329da53d424f85710762026c4048b41010e179424f94ff29ee145c27f88e328d520262b885e5093e12a440492750ea641c4a57937b0afa510c5ac48098136021c2b8880928d6145aa83c4ad17f153b6a768b50aa0715ac8e654eda9da2ce220ec5d1083a4372a35c49f0baa140c280946b085953b619d8b4b2a0653d424f94e1169a2d3c58694f906f653b2a71c57d06f64214a718561045a0b542df82d12a0b056c83e548f8a2e523c28f5503a9ea2d34a80c557273153fe3a1875724e953f62758560a9f74a2c8af54f987fe11e421354f78b06152c2d452758c0e115c93a54f5893e53ce2b59100a9e30a0c29f54438ae2510aa77c4a925c252e45ac4313a93615c41a083130a2d53b659594eb87fa12cc91a848ea73315f49cc915ea9d318dc2d454e78966187aa72c15b092951a61fe9468a9c715f42b085b90c4153862ef8571210d537e01982ab060d537638086ef21a5536e3778700a9b317942f58bd886270c4ca3354d78ada4732a31c4a928c545760ad82d50c46457492954d5896612a4670427d85a60b3c13e823ca9a715b490054d189663362a67c5d70599533618b9290a9972bbca64c5eb2359531e2b5930ca98b41c487754c38e621c6c29754c189521c043b69253285f50bc87c54bf8b125214397929aa97b033c11e82e5059952ee8649310a5234a4498d54b9a90a1cbca5752e9a5d21c7aa5bc31b282552d60b982588d971c2c36554b3a24e150aa58c115082952ae893853e8ad30fdc27a85890bda52142b487310ed61c9ca558620a93f13bc0f9850e87b30e2c1ec83888ad313d41fb86ff03fe1d2c912949f0ad152be2c485ed0c3d4936154874b249952b618d924ea9570b5415382cca93f08b4a4f54a995de2cdc0988998a94f056c16854a5968650645a754a38b8e172429c54a187c6526aa4fc15b293b0a9c169549b87820e1a98ac0e9262952661169226a92f14f4283820aa92b12b430f54938e461d4a8aac4ed0bce4552a48c2a90bea18c2a47c5d7217d523627581ef0a31522e2fd90dca913121c86e54778bce51daa43c45b08ca3362a42c4f50b121582a41c055014152061438254a8ff0154a3ec0e5014151ee9808516a8f307cc48154778a8e1812a3acd3308b233aaa39c31b218551c61fb9384a8df) (ReplayFast.packedGroup 6 0x47645895263895253fc5b294d316260dec9319252aa470b3c16992af05aa08b42f185fd0c461dac0ff8b6116b61624a8a546baa9a025caa9952302b651aaa91c4a9059e0b54a91876d16c22bb459a84ef2aab0ff4a985553812e2d9aa35cb3507fa51aaaa6c0971685552e23b9254aa8318945938b6308ca541e2aa94f583e64202a52cb4507ee2c969268aee8c4b53d404b8b4f012e2c945b38b6109de541c2e68aed16860fdca9887010e621db4a52862506f62d942b68b12aa0f025c5b38b4307ee12a4a83815b25761c043718627132d54c615485f10e4d541e1678aed05aa0aa42f892b321dd531625494c50dbd53fe2be87f90e5e158aa7ac09701362d4aa6bc6b90c914e5638e9394a97b52b43aa5081a1021822926c5eb249952a62bc8562a8d751ac2778b60a8d753d45768b2d0e012c9604b8b24a103420496c543d88d2116c4f7456d8ada421a853c5f7214d50d6aa0928ea14f04c485345c58bee0aa42e254219012033a989c22d0acd4adea2593c6a14f552c248463ba14e1c5a04bc09b012e18ec5a351f3842e056231dc0971696439404b863b16a22ce459584ef09660ff45868ae506f62cb48f9463b812e1284a6b8b5109de2ce45958ae50c762d328aec37b28d13f4601694fe8c7717bc1fe84b30c753de6318871725b12e96a10915d1a8d2cb615485f70e4d2bc699d8a069197056c0bf46f38aa64c4a31dc2a92951107e95b9502812f439404d809716aa12fca318b3b174a232c5968ae7131e0ff4154813121a61bcc31d81fb1ef20aec10c8f54812f026c25f8af1012e107c7e884a911962cc45748993026250d27e8c41f119650f4a5081f3095251ac584837b03f63f42a35c4a903f63d547e8837b15ba04c44c2543d8bba15dc8fd946a9197491409f802d055a09f220fcb6309de46c459b8aef13320ff415485f70de2434a04bcaf1097e107ca1e88cb16c612a42ee9087012e2cc4574899308c204c486c8f75090a2c82a26c711099d50f657884bf083e026ca1e84a9118e1774843809703e65132a54d2b30ff1513625094d7095207eca268f5516662bac0988994a8d707cc254944d16662bac4ca90d916455136a268ae10be24512a26c5ef228b15f42a9861f228a4b62a1ecaf1097e107c04d91b1118e177484394a9012e50d60fd81f31ea9025e922813f02824adc04b802d055a032406594bca363129c59b4af1968a46c459f8af11652471c59e94af0ee21c4c4c58461099d2c6622c947295fb1284a6b4af1aa622c6220fc41f15ee2c142548af115fe0deca5c8afd238e50d220fc09b15f61284a6b841f1601189625484ef0afa1894a35861e883f2c14250841f15ee2bfc27791d915e62b6c1fb840b095217c43fc876b0dfe1d2c95d82a702b650f29fdc1451ec9107e20f815b0942535c5828b0127f62bd457b8aff0bde45a42be944ca50712a42568cd2974b17bc2f88ba4a36312a48d8441f883e174c1569282a8c312a425689eca7f712a4a835283a506542c25084852a9a518406481a121ad107e20f9542a7e74feca8a441f89420b3c16994d7083e177495785f905aa08b458293f30ed607fc57f95150b122bf2a8ac4ef0ac5107e250951504fa00c40168409083e4f4a9f9d15716664fcc59752afa55e09f2aa8c4f50bea15ecaa7c2070a5d5536250914728c150f6a1e827caa97536c22043e587aa0f92aa4d2252a8f4c942b0554580621022aa1c09b15f552661bd8390a8270dec18d910328261b940ad873329320b4a95ac2bd256953761fe84a729ba45a2aa0c6fd0e2d54fe187835eaa7b0c6c881953ba896144aa81c44f08a20f3c262548f803600b4a475269a4d21c0aa30c17f0302509e0298124a67b0a0c99752f38a2e01740fc522b87ea4baa83ac3f525e5418e83a86069f3f179ca3093049e634cf42674b1781960fc2585d4db20c51cae25389f6862b10141a983148ad31c3ca92455987960e1a0f5c57d29f5026e04d81eb0ad2156459f8b2115d22d8c25490e5166243644c945599616026c0f5856921ca12fc2ac898715be2c9c58c8b1709520dec1fe94dd20c51566a98837b0ab22cdc5779427133115661fb84a925c25064a5c87010dde1564575899521a62cca2acd4e10c021424a4d9503245641540b9817102da15647678f311f3e1cac06a864b256154c65718b451652547c4c555278e021b8c8815525895a133a585c09b03d615a4a7090e5160e2b7458a8b0b161212a486c8984aa13015c0c154e387fa129c869543595e62bfc57b8af106f6439457a8983022a50d2a4ec3172205232e46588c6a91f0494a98544186f64c12938c2d324e20b3aa1ec01b005a5492917c33f0a3520660f783170a3d15a65a881eb103248aca70809b16962c3458d8b4d15ca0aa459c83f706f615a45a485f921ba115c4c68115082a1b9436f873320e21bf4a71522baa4e15aca47851900ba467a8aec57b1a7920660f5809b02b653845a58b1b161a2d4459c8ae506f60fdc15492250ad21c045a486e30bf2437422b94b113191fe62be85f10c3d1fd61e583848fdf1d6c394852e8f9f13fca4e4627822a1f3a117c5fd0fdd07aea7081eb045e2d0a27dd1a9288d08be04d8b25169e2c4c5b38b6106f650f425494190ad652e43818b5b0db64c3418b839083d7026ca7081eb16722c6459f8ae3055217ac23286070ea6)) (q (ReplayFast.packedGroup 6 0x46c62ae86d29cbf397c71f93491f51041e08385da8ed3015c3b44b5196a246c45a24e5fa9be397a821d05d2086187482d4fe59c4e10f473e4e679ece10f480e4e579cce3f941138e569ccf087410f8e66aa3b0a0c10650638bca418a31ec5e50c7952262568cd4a83b5074a44550396ee16245ba54df8442085472754db857a425a868c91511ee129c4695049a092149c80250a7a1a2429aa65ce752036086c7fb54a5893e4194019811b0851523e4e2811517ed522664384b319295186a3089fd096627baa1aca07094e27ea72fcfdf2692397a002c0670009504e02d81248d571aac3b653f78936473256fc5e515bd4e662fc853ea50b4a147ef821f1cbd4c9625092069dab3a143a78ed4a62f153c480531181fa0602946c5e719e94a1610e82271c9d498e2948630a4bf4fdc9bd51df85c6477a88ac49b0c35429e8538bf4a1a3434422d90d108d226d2883c015004a01a4037834506e541be837845b08d227d287cc46313cd43465f384631365429e602845d138541be646846313c90e761ce861a9fa317dc1fe837b0966204ca6d848e9bcf11448f5844a8ab726042ad4c7b96ee26fc0988c00967b17942f48cfe8ab7156c2f08b3c969712cca534b49a86a41f2590c0b9016e0b9a587c3df07de4a32572c4ef0ac1156e2ad898187d2025a2adc55b15ca53645af85510c061d5459087fb249e0c6c587481389662d223bfc3f707ea334a2adc09707d2156c2778097038e2b943bf94a5169617941fb924d13011dfe2778b230efe204a5a5cb41168a15448838b4b173b0b548374b0582623db22adcae515e62c1457b85e50ab52d3613b82e68fff1ffc1664b4b8afa4a2c9884b4987fa4342572c09707d22b942e68b3d812e126c3fd8b3c96730af43074ae595ca43945b08ae50ff6439459c8b4328262c4a59ec5770c352ce657287fb21ca025c24d8cc3188e327c1bd847b07d20f6c2bb83871bce186a592c71924bd11f62fd847d21b92b963fd8b2516722cf467c8c7b1ada348c1fa831b0966104c36f86fd0922056c5724b3d967a2b940ad8b4928262d0a5a4cc6318ae0f9c25984910e021b8c9ec89d6967b34aca098c8296731fec5928b031922330c62384ef1672056c64f83e720fa1c045968b9c9673025c0e3849b04fa060400d926c964b025c24d91cd161b0fa42bb4ae5812e126ca47827c95c717bc59e861e95bf17bc2f88ba8929b17e4a44480787fa429a3ffc22d2a291ff62f784b307fa4a1430f47fb87c2025a312c0bb09910f9e1fb83fd19210f5e1f383d7019d0c8624f8428860f28242318cd881374c9483e4097860e025c04d8b46812f026c19083070ff6026c18383210c4a2cec5aa80972a051eb622f87ac8ff711ac4c747f788ca2c723d6c46b13e11bb622f8c888c4b0c1caa1432181360c1c04b8b52860f0c845a58321060e0ab415585d90c4a127c37684570852109c08e87fd0ffe4452376c6ed0c4a127c2778321060e17643fe8ae516722d443ff85eb249a181c1fe8755165607fc3bf8b4d29a62c341bd94850ac22d242bc84771fa210a23bfc55127311bb604b8321169d189637686250642498a376cadf0c490c8618382ad0556176404b86ed0642127c3bf84570852109c08e87f708d60cac3d687b129dd1fde4a8894d22291dfe376877f012e536457f8b3f2aae2d8a3bfc6ed012e2d82190c6ed0c4a0c842328b208643189437694d9167e2d8c405880716422ba41fb84a9249a181c27884f30eaa1d4c37086ff20e2440c20a92bb21f20c8408881932a691bb618382ad0556174c2ec80970dda2c94a6f8ae3093e1fdc22b846b1ec210a4213811d0efe44523fbd4cb0bca181c9ca849f0fee1fec98b54cb89de532a571d5410dd92b7e2779523102526065718adf28ae260298bc477262d537e3768adb299313bca6453178852109c08e9115865600ca592c6ed222a541c2779559166e0ff45925115aa9a2d12409d4a5164d1bb63768625093e13bc183809715da204c5a1881716ce12a42f891d916260deca5c931716b615e4aa58fd1855a0aac2eb85d3023a00cc1ae85388ddb13bc18382a7012e2bb459a8b430bee129c1fe874b0dda434c4cb4307860e2d2caae84ef2ab60c1c7e8951d222a07cc5a893eb0ffa0ffc24f85e10a8e2d242fe84770bb649542138505023a537a88ad55d060e13bc88a91acaabb0c1c04b8b4ea74317f42ed85052741556e1838b4b09de1894aac830716a1498e58d84691319456e259942e967b456c2204307a4c62cf4232846b08ae0c1ca83477d8aa24fdca5343079fa254743be89870bc2127c1ff9255084e047418b92c3132217f4183550788d6117c4c44b3d967a498ca8384a90bca181ca1785bf2359541ea838b62aab317948d655578c0e4e562549394aa0f541c931555387ee50be3aa87530dfe41c4a178490aa0712a42f293950c0d51ae25485e521914e563a9875d20e21c4c87c84d105aa06c49f147678bca1d9a59ecb3d167d4abe9ca850e967b51acaa985e107fe498c7e88b4515c6262c84587550ea607fc8388313167a17f49578161027611dca815553967e498caa0d5232a8151ae931946b2a9b2cfca91c5e5281151ae9318d2519ae13bc2f491aca4c7025c312954d28d617841ff8b670952548c0ad84a916c22bb427785f124c608b416682d50c461dac37f925306f6) (ReplayFast.packedGroup 6 0x14a4415845711a60a3487a875d0e2622fc2674529905e22ac450882b08860a34037806d00d621ec2fb82a90262237446384ad090a22ec1fa811526763b9476f86df0c6213ac294853f12812376450887b0262031c06184c7051a01ac46e82c31edd21ee420828d10f6231a455c82b051a008400a81251156121446e48ab9142031c06184c7118e0b0c45546358bde18d48ab48ab80d64bbc42048a1851a1ee445088c6905f23b4468482b9056234c41787c1115623b44af48ab91a6031c06184c7051a01ac9c7875d0e2622fc712890b1ee920be14684610f8120ae06380c3098e0a3445f88c7105e234441588aa920324047fa482b9056245479648ab922a1d9a417c8bf105e031c06184c71c4a231c14680b500da01ac45587b908c240147ba81491f420744177821b204122ae037806b1ede40ec21c9032905f0a3422f85ef2191110e221882f0c023d82417c28d105e22ac235890e915720bc06380c3127213144554939851a11843dc482f888620bc7b048ab8bc623442fe9281127211dc4554f61851a21b446385fb10e6399e256884e905f110c01080150c0220bc25287891cce213c9408477058204949bb4e67888620bc14684a710a120be733882f0886243c05a80c303a218040368021002a0b047cb8f9b024a213c2fe885f08ee241c7f94e678886243c05a80c303a21804063806b00d210c426382c11c6f3dbc71b8e72921f110c3c4482f90e6110e221890f051a20bc2f190c88887110c4178e6705193cb6036806b200a0ad47ba4e6788be24562358796921f110c45f443f87ea10fa485c14909a1241e29593ec920301ac15a8f6e91fb03640d9914d22f920be221882f11fa0a3446e80c70186131c46893af116a008400a87b9024a122408a8f3291fb110c476c8c7117f0a3486884ad117d22863e084ad0f2d20be221828d00de01b4035882f118e17e443d848511fa12b44768941040e22847af48fd91a622fe25488be91db01bc03684ad087a10dc4a082071ff520be22180c7018601b403588d1058623b47ad84c7105d23b616187b9088601ac03488ed11ef386c10f8f7091db2344098884091c70cec9ba48dd92be12b4468487b905612b442344438886031c061847710f5230e23290c68887031c061844310f7131494044438bfa17ec2f1844310f624e4455c84105520a344af88b500de01b401080150f72049447881150952189c1fb8f111e5a498c36f487b8bc6115c14686070bf617f445588c311c621ec3aa86e1272a22ec31387c090f7178c22b86070eaa1b842e785c7113a23b43cd811528060c5c9ba856d11ba0c6c43d48e38042005409380c3016a07343bb82c31f3522ae45587a928ae238a461c5e308ae0a34303875320e2230c45d942b09522272461c5e311861f0446bd45711ed230e2f184572b1e181a43fc4771ec121569448604905f01bc0368fef087a3fd23cfc145028638e2146c82f051a243c87288c3118e01bc036806b0f3e04c443f91c70c1a413c42a88a1886a3d7243fc28d121e4394461882f0f3e04c4036806b00d2008400a88a1024a04547758edf043e37f242ac28d121e01b403585f9209e3d6c3058f5e8eeb54540f7822d04a90a3614689010bce4c5c3ba94328fff15bc14b85b68eeb0a340ff890b07c621fc48a8901120e13d42c4856106f6235a146c90b051a1554ac588fd114224549be84ff26ea4eb44618317096b43d487f8754851b16943ba80c500de01b4035806900be008c29e8579122a241c8af925f20ee1d5416a819b03fe20bc16b88550ffe174c2fe82cd118608f425a8fe5052e0a3473347ff80da01bc29e85790a7e4d142eb87ff11f9242e48580c7018a167a9c6c4ff00de01b49cc5053850e0bca485c90b2b26243cac689010a9a231c48a958d1202160c037806b21ca3dec9c69052ab27242cac68901122a56462f392d72b1f1d6c31b94f6ab1b01b4037853cab17155c2aa890b11fa56262b5958786764c329d7c431275e22d422c890e919317b44645325813a4c92498c571126142960d790a4a5630354958556d8ae655b28e7c0fb239d0de604283788c5f018c317538380c64e0a9afc21726bd011602282fd0a1610441945585a22a025aac1c295051e033aac0c7190a2555fe24084e8aafb03bc8a8557b83920bdaa00cf231ce205147b650ef895243ba04ac095280155e606480cb0b3d0ec6043808d076155de2e885d30215545e05e80bf05ce545a06fc0df01450cce28083330a2d55d60a781431c3155ce33c86408a6b14d42ed5571838e4842ab7c3f7083155b628181f50a314ffe05c93feaad706140c080fd24fd5226a6a94891a1555a62819562a78700cc0b19510a51b4f0c94655679fae3a1410b9006aa4f12a4a17550faa4e5062806c46b18792d3ea878b4e9de33bc4718900d1c0d50562fe9414aacb022404582d2aac715ac28c5561835e0b3aaafc3c5098d1b4e180855d0a561b4aaaec2d520ed4bce02e8516a237032488d521f8bae077c979501f805a487a800d0011d02086c80f555b8dfa494a7a3c3890a020c1428e4ef59e8e3bd470681491dcd55661038ca4aaaf03d409a554d852e096a7a3ce351c46053c7a34e358286051471a554385864dc2aa0c55d046954d6738901904363fca312c0b70c4924d649a9280aa470a0410654df850a168a9a4c03922f9)))) (q (q (q (ReplayFast.packedGroup 6 0x555a6d0c5dd153d1b4e6d48db11b4636843698daaab53171c2e581a3033e113a993c4bb264d569e2ee85e1151d569608a8a8e9153043430b85e1115156862328469141d517e2e385cb00d601bc2284caf9596151456a48a5914a32bc2ee85e12b423242657c5df0bba32bc08a89f8995f155423489f0914b115c45285dd195e15242aa85532b4a517c45cc5c70b920d6c29c85cb08960f4c22881ad0b2e0fb445c55a58bba568e08a8a22a9e3165c2db4caf88ae22942ef85dd195e045450d4caf88ae2294232854f0aae32bc22b88a508d2153c2ef835b142932be2e585c708ae112c22881ad0bbe172465783c5117253c42ef85dd0bc24e641f481b6995f0fb41f58d30917301ac08686170bc2033c454d1fd0ef522962ef85c90b8e17742f085cb117222a465a88a50a9e155c65795a32b4a32ca45cc5c90b8e17742f085cb0a9215542a98cbd116a22e4663835b2b4b114429c844b035a0f4c2cb83ed019d568e2ef85e106b632baad0c5df0bc21554644559f89da179c8d65435a8c250d4509546d86b651b2aa7c5f52a9d567697d93d10b6d194e0ce8652ab3715ec2d4559981fa47da3bac2870ee947ee2f091faa49f493c9f4556184720b4aa78d4f10a714d4e2b98518868312741a084269fcf06a4ab04fbd9f7a4d4c7234fbd9fce086c10b8fbc9fcf3ebc1108fe6ab2f0184acb4fe984d6099c12f8fe8ab2f018c0338e20ab27018406d825f01614dee254937aa19717a425390ca823303d40c58118aaff126c0b3512b893e44aa06fc04b01bd55f602a926c8c770fdc277831b0a1a0dec31d52ed80b6109a86dd0c307ea436a8ffc3fd259d474e2be8562a19b17ac96b4e8187a63a0280dc5710a3d3ed624f842c9ecb15142c185ed21993876045827f2af9382e30b817e961b21547e3901b042a3fda42ac855044608647ef48559f6a08747d44837893a10ba0ddc48321b906de0dd81b6874321542d7430583e62b9a0ddc54f0aaa155c6a541b7836e355c2a68d4c836f15242a98d6281af4bb4067404184363b0201dc03b22f900060d884970996178406a836d0742108c2748e0b0376414430d830500021e9c02082e9106e035c327822104461a140db818b1c4d010606a836d0742108c70581bb092e06c42f0861b09d20c1400087a70082132c58680910c9e1a140db818d03163872586c1491ec900060d8851500020bdc12681fa8003414406a84cb05d2442441b8b0d000206dc0c591d302aa086c7af4e81850a167a000c247106e0354340864b0002024412f8261006e392a586c515074e2c32000c6810c9619fc41b80d500fe0244000807306c23a040a591d39c2e08747135051a0a205540a48f6c9ecb05541128f76906f20dc0aa81491ec920de8e98e188f4f1e9c0aa8836a3a7052c73247a79c8a052c70a47a5805a047a37bc037012111ce07c81348377130c26580d503761a0c8a58e0b0742108c1b6808f00fe0cec1b095750816132c0dd86830dee474c0d8849707d244c433f84e923fe4b540c081a90f4a1ed43d98a1920f20974740855508e51e9696a840b0996474cabf87a70f4a41e412e8e810aae11ca740ce231cf23a040c583b50d9d55fe2a8854508e639e4ac58e80a3ff25d42a9897aa3a7389c742958d1cf93cde24b91fe9c17125c1d08423036213a407d91ea87430db40d884971c16474c0a8848109d23cdc77a430587420c128e9c0d51c1600fc26591d303753b6632580909c170db404795710362382c24b80372afe38340d884db1e6e564c7738ed902aa062447e4e0d8316052447e4e0ba5b606c4aca84db1e6e38341b08e0aab2b125cabf4e0d9c1a37f40a5843912dd3cde96d849709b606b4214840302793cbe79b843d1e5d564e24b84e90fe210a2ac7c26d0d9d563621c846cab170c041da834aaaeb00dc8be5573835a0502455c8ab2aea3812aaec1431d31409e7f782b5204d53ee2b98516a99f039c0cf81d0a11f06b484741e383c609ec8935403a7ba013c05c9098a7db533c9d7c19f02fd4eb60268124a73334b465784651a991fd61128e02860b0c143fa46cb8d9616429cac3bf099d16561df8594a6ef018c03282baa68b15bc12a45878b0e12bc30f531781f604fa97dc28304214bbe0d58140a5671b849ec5263850e16ba85cc5e7217147b62fd847921b9472e9598622a38f15f459292d8a29b16a497d850ca0a741dca7d82d520a544ae8328426a1af1ca43b7477589de1c7439987750a1d43462be955d05ee0a1ca7d50c7a4c21582827c459072254dc86144b588b612d281ac06b2a22040c019503389163df2796c52b0a4a40d2772c7190dc2144c757c2b108313aae16785cd05a2022c843857521ad389611b80969bdf067404480ef225525060b781669273079c107415f807203dc06c815f2ae645f248ac35f0062083a487c199086e555a485c3bb23ad241e0758069035e466a480c3b506020d22476c38f23d9237608191f691a7028400e83848cc300e433048bf8332472a455c14f02923b82450ceaf1bde087c755483782923d4a417c4a509a120ae19d8573261914a64158529105e45c441b487b8c8a45f241bc457051a4e3c3a99071018e030c263806b106e21ec3e08131117e3dba41bc457051a031c06184c7108e01bc03684ad0c7a40cc7fa8579120e14f441b487b80da12b44809156905f) (ReplayFast.packedGroup 6 0x16cc4ae8963047e0a5c148916511de01842d283e307ba0e144ad8187126e378c6f58d8f1bd2373c01e838f07724e4a49bc937043e374249bc937043e371c6bf8dc31b9609ac17f838f236124de03089370a4a0d946e68d7f1b86372c0aa957504d615024aec5b30bbe17242e3829107c60d8429c895d041a50344b1cdbf043e36ca4aec5df0bc2006c8d2495b8bbe0a642b786570d36021c95f4951852e177416382251bbd252e0cf9146928b17741638d96925724ac2ef920d0bba0a5c1638ddf044a36da454c8a901cd24ae00c8299052e24aa454c5df0bba22a46bb845b03e634ca454c5df0bba178422c845f115124de49b85250a4e379249bcdd10a463722495d099124317741638d74920b0e7c1c148ef806200747ca48e1894e2ee2459c077270622560078348912322247e38ff7042e39d2444c889043e086471f48899f520894727488585a6069c166486b92ee04545444041808221ac6fa821d1be521ae10f82271d79010676280411bf520e694294ca90673e349a68e3890230dc43e147e18432087c72447cb8f963e1410f8e2a8f97089410c8e2c8e9b4d2c3a68e1104363c4a3a6c74d043a380a3e1cfbd0f9623843e18fbd0f96238471e47cb9f7a088c11282191c991f0e10e8e3a8ebf016c07d812487630d8428b42018ade4b9200fc01f0402021c044875f02fa0ec23afc201004e005c3af43b18f964b043e1401f803e155c1d84785867620e491e475f8ec2047a1d8c2010ec21f82100c201076224ac3af8201011a021c408878511661274482478592561d7c00f87b711de11a41fb8115082a1b9c3ae90f511290ec62b880bd01660cdc1f0935107610806100892b0ebe21aa3bdc33b2111080610081c70f0a20cc00b8027023e1dec438c49709024992419c92b10660bbc9718870906702cc00b9099004e08040e3811f1c0e543417682271e291e1649587850402071c00f85510fa91e1644489208ebf155c00f4201926e02f405981d1039a24ac00f80c1017e021c04595652a1a0a9c2e985d705aa0bb426292dd04a622448fe81ef0b3e2254442810d0a76080415985e50d3a1a94353875f056e43d43c2846b106524de05e80b3012e0732495c0bd01660fa40e881cd2582025a489c4812789225600f895d0aa224aa444c555003d21c600f85571021007e00f88f5003e21c400f87e51112244c49b87612582256c045950d05da4c0c4b1895127aa225249bc01f102d24ce1bd9547091d247697181f88e9b087c1138f08803f007c060802b06ca1d32444c01f018200ac444847d129a0d7a486c5d92ac9241619a920691cf15d4843488990e24b543f247d98ba6175c29c401f8fb2222400f88e70579007e00f80bd018202cc05f80d7011a009c04492f10c1e17ec09e84c90b46087c7fa8f5b1fe23df47f78ff90a46464a473c01f017a030405980bf01ae005c04580290112543416985d30c1e0ba497181f911c3087c11382251f4d222606080bf017a007c059808b01121f9443892d5012e0b4c96080d711124bdc4ad47d9a2a65084a8680bf017a022c04482e705a623842e9893d0c1e0bac3b087d891c302fc06085a30052083473f85271c952246043808b0ae6095a444c5d3279922162cc888911c222142a2889091c30234470895d121a252c82b88ee91c3151449588ff123a4f544704889926e2414499894511ce4f544444e4b817e03042d180bf005208340468e530116392c72d85231265392e725855d1cb5508604580892842174c169542181160224a1085d705a5508605f80292955464e07c835186a2464c0ca4e7f9cfe149472853f98ae2145a993c56f23994c2e9688a709213242412b50b98ae60d0c9fc4daf81c602826d0c5df26d512462ef84909ae7468417c49db8b9a559245cd18d0a7522a60f98cb4914b07cc5624397872e4c2c2894491849607ea206c6c30de9039e452840d02a236bc22b840d114a124423495b308d6054c0a888a9021a18544ed91192346039c6b98d7711723684ad493270396033485c958304b542e62ef93bc9aef177c2f081f31945276e2068153114a35da248c15302a204344ed81152172185c2488184a17317842ee85df196a07cc6b982c31ae935ce8d18dbe93b70454ad348b98bba22e41638dde9173071cab88491a23235ca206c8a5092217742f089e9081a10442ee85df143607cc4ed88b91459276e2ee85df143617844f48ee50e8256d42d448b98bba0b0c2ef85e11bae36dc02e81fd00621df61f183448923229422b85c70bc2172cadb849113b607cc45c89e72172278c1ad844b094a1df44f54e0bab0650823bec5e10efa279245cc5e103e622e485c89e29173115c45c4491ab6e12442068411114a50cc4fd449188ca56dc45284911426103420894328923115c2068411114a1734ad584a5092225fc4b8942f22bd124622b88a5082256ac252840d021a1784adc8a070922071ca4744918c2e0f840c28e0b09222762adcc8a508221034a1995b68923023c0ad839724821242adbc8a508ae177c2e685e113e22784208840d143a457cad584a5285e27faad5c5c70b9656ac22554338bca3b94a195195a32a2402adac5dd146215f451455b38bc2517c44c55b1838e13a2888d1110a194c9e99380ce9b4317844b78da108d22a02ad7c3732b5b03941d4921aab570d846f14da9832e)) (q (ReplayFast.packedGroup 6 0x363421884391d4a0f3e9d28ea286a3000c74f82351d2614ac29a8e8b01e60084013894b079e034406783c507823a941a88ea0879f08d474985930a6a3a2c11a8e93079e3a6415a8dc31d350f3e0018e9f077a14d47458191015e0204031865d0d9a196c34582351d2614ac00842098cb6197434586cd0023004410442e180063a7c29a8e8b01e60084013894b01a2033c1e283c11d4a48547504235805a08d41708dad276a3a5a170c23505c20f3c14082611d350f3e11a853285c3000c74f802d077a5474754410b8216101c31242618a6a3a2c040819101e602bc03191730cf2478211ac5350006056c11a828304c108d6abb87d90a72175408540038a6a3a2c00182351d263a6415a8e9b06ce37b44a582e1079e0f466e08e96879f0d9c6bf42e184ee086c74b4235805a082c0f191271d2e3a541408dad046a3a6a16dc5351d160084013894b23ba03c474d918d056a3a4a001c3c306ce37b416d8e930006362474b4003805a252c001827505c10b6e1b38daa800714d474580f3000609e413a827704e63aa47498e9b1d2a0d94753852526521a2c1b3866f1bda4a1c90141338cda4ca2001c5351d1602bc0798021004e252c0678d8701a203b46f68e8f0292062c099862f215a000c43d423585b63a5c11a82df1d250b866e485371d510b7e13a8260846b14d474581970106018c05782b5046a0ecc1e783d101623a9475486b305bd08d629a8e8b056a076416d8e97032e020c03180af01e600bc01389510d2e1ac489a823505c2163475482791b990b6e29a8e8b032e020c03180af01e600bc1e48ea10e163a4c15a86b512a21ac489a82db076e3a3c8488ea48d6b0ecc1e783d1255a3a9475486b505bd25463358687026e4604994470b815e14d4745819700c62544956870b005a3ecc75489630a420f247538ea10b4e15742c84963805a083a4a8c02d1f663aa41dc89628a6b14d46c58e9704ea3a4c4a88dab9b5637b26c5cd8b0a6a02e48f34535804e14d41308dcd1d2514d605d85351d3609847498dab23d237b26e6cdcd1d4d0e2e1da838b1d4137364a5821d043e3a5c6c38dec9b974c8c7504d7f843637b22cfc021004e252c06891508a6b040c16a8105059d14ce016820c815f02bc12e8261805a449a0cac5330a6902be12e8021004e00b44a58e9304de09841338ea91d2e3a54057823d0cae167a057ce9304de3aa41e68ea107a23a7c18083d31d4a099c74a826d1d3602bc07982c91d1a065433d91311afd3636137843d0a5636326e4c3bd07723a7c750808d0e79371e1428dc39296370617482e69b7b09e48a84dbb81b205548be4db984d655026dad383069136c634593289b57087c753494b9b563a4c6d88ded1d4e252c7538dab1b6708747494db19d4e36ac10f8e929b5b037406d8e8f1b4637b26d5c0b70192449c00d81db213237b474882251d4d369e11f82a09b0706bc6c14da39d4e468c6cf93151af5367e7498ea71aee252e4a58e968b2735dc74b41b98a4209ec74a808304ea3a5c1418ea900c6097495686cf0e1619fc0dc85930b4e3a9a0dcc0cd0192187475284c70996137c26d8e8f1d46052c0dc4009832e018c15a8007226a4524343800d0411001e00380091e913646218852106b63a7c03391829b1f097413a82771d263a6c0ec82b51b1b0824336932a820f04140834d8b9bda36261138ea69b0f01a407480ce9b0b020c13491349b070f1c9d24d81835a04f26bfc34b1afb149c7534d7b9d22088c74b429d83420a726bcc3cd070d35de10e8ea692c70f24750495d86ce3a7a224c4492489256e07991aa92a33a9c4a5c21923423a424a2c24b0ed124be4b6897308ca25f2495c46908d6328a490c22704423f5a482cf991c6205347a148ef829a054c0aa8eda9153259408a8a388efb0ff449946d385fa491a118c6d304620a5c1b889208da724ac14b86d30bc24eb42ee82c7234225146ee83e9115236da369c231052e24822a0c2b11b2d08c64a8823087b301741a242318a821b4c11f88ef0bbe1784118805d0ef908c62a086d3047e23bc1188905125e0f646c5492f8b66364411f85c91b1e36042ef92bd0b8e0a442ae894b0e7a362429c8523125e0f744ad494b9b2206740d081a31af236146c6861d09163492482c297125608c4369894b01a6241495c494b8bba1784163927f128a054c0a28ddd1296366a482c541052e24142ee82c71b0524161c685410da608fc47785dd052e0e24482838f058e375a482c5dd058e376a3acc053024d08c61488297046203640698d9f22ca35ea369c29706a9150614b824b06ab1774a2a423180c217242e38291052e16942d9895d0462367c6d38db122ca08fc01e8d7b11de368c13583551b5a0f8c1b283890a7236ac955838f0da50d562d98db104d635ec6d384570b6636c42ef85e107c60f741c4910712b636ac0c383b9071e1d62118c95d0b6617242e38291052e08c429d853900da0f0c4ad83e306aa0d942a08db91bc245940aa874f1b0d15060c38061007a258c120824b1b6a37046de826b120a05546dd854122f9258e2ee896303b6484c02c8389058e25146ed8d83029e23b601e88ec92c736f46be893782aa1d3a118c061052224dc03692ab041a084c01881d51b6a16cc6e0826b01060f8c1ee838912b636ec0c3855d077208c249bc963126e008c00a9212926f) (ReplayFast.packedGroup 6 0x37e62df84408a0b068c28244d589aa490a4a1c94324b137d62ba91fa9bdb4a2c30248cb821a232a6f4c58320ed379e1ad85fd07fe112a6f2c49b2b61378e93182f89bc315d430d4ddb89da553a6ebc3c703b12c162318b049ba336cc0944dcf863651cca25850c9b9b548c10982cc9b97372c6b185891ad1372e2be85831abd37266b38d6f0af635b26e3c4f50b1214ba6e1c3e90911370619b93749b7b324c23489fa964b15f4592931a879b160c1e6449d893a109a6d9d08d09d136c607681d09b5b114407d8de69b5704c415d4da784220a041664da38a9a55426cfcf8f1eb60524727409b86f6026c2b04d918e861c6caa7463380ce18ca6c7c45f271d36360fd81fd0ade45da6c5c445248936260a4814b1bf135fe0c581b49afb05448e4415f829e057a6bdc11514c535de19b901a992315f4a8a4009847e0022571c3bb099a10d41a4840d08d902ae3628641069202ac8be466181ee19821bec3b706f9258e0c0805302fd257602c805503052546080945892971964a6f82cc928303f40b3493b80a651f2482c0fd033a059a45fc0e110f7014c0504837a9123522319c6d3077a18ca3f0c5ef292a2b8c49d877102864de2385c7190d3e4c7428746b58d6a403c7ed82171d111ad63f08e5b044a3ec2359c31b0a191ac627f922e8d2f16ec20a468b86b64d0a343c57504b519be1ad866d88f6113232ec02f003a047a32dc115151918969d9862508d211ac643462f811a0f2c94b4625a76633849d984671921167e2538cfe8b27333c2568d048b1b34249418d288a6b14d450889e908b227e229bd4010a6e3b8c0a98e1a8a6f05340a38e068a6b14d4a1e89de8a6b11949df4533938e273423289d68a0b42c42634407a90a13d4a6143d1852e0bca1e7c37b246a124a1e6c54509da45321c5c37b2a6647fa1a8d05112090d2e19a883685c315cc28e42df8b9e174486242db87fa456a142c16305a609140be427f862e0dd4992427b8b8e186a130c317096908d60de816d028255da104c5551a69076614292988397048c77841b981c601540519087228104de07e89408023037400840af88fe0b1a001cea7015e000c1138dec815f3a5c0578ea6826709cc6d3410b83c61d1412c40af800637b410f82251d261d147484003800602bc74b400381d6000c7548ea7003e01a44a583c7019e0a0c6d940af80063aa4753801f00d2252c002407780a24262004c04f22e9000e75380030a462572001cd9f00063a9c9e893cf1af5000e1b38e9f077a3a9c1b68e9d05fa0d2c89880670af2007c6d18e8f00d2000c4a5853d0012013c0ed80330a0a4ee4745874503c644240c58e971d2a3a6c6d68d84801315e41b3853d03c60022008c26522690026753836d1d220d9c74f83bd1d3a0bf41a586c5227e03ac00f894b1d2a35ec0eb918d078236e47504007831e4a8a002c0f11b79000e01780031d3e00141d9838a800b001c75280050022042c74980031d3e14d474580af026601dc754852b001206e474d4133819a00440858e93000e3a940018e9f0a6a3a2c07980a71b5a3a5c16d827904e604dc7548e950cde14ac6d840778022042c74985351d1602bc079828504fe3a6c74a8197056a465a008c0071d4a000c74f85351d16252c21884391d46004403b80cd274900460018e9f0a6a3a2c21c8ea30862001c7528021004e00440c58e8f242e0334953401182163a4c0088e9b026606e613b85928267042c7498e9900223a6c4a58d7707a100460018e9f0a6a3a2c0858e93056a04cc75481d91afa14d474580af00c644d4343913102163a4c00180111d3d04ce0858e9300063a7c29a8e8b00c602bc2958209000e3a94017808521563a82085c10b12c609ec74a8083015e09d474b8dad0a6a3a2c1408e9b032e36440dc410b800e3a94002c07700063a7c29a8e8b0042009c4a59217078a3a3c067818b01d637b40a48005086210e41e7400580063a7c057800480ef0084013894b01a2466a003c02d000e3a4c8948e9b000e3a4c16f8e971b5a14d47458199000612940858e8d021200b41079127272e06e2003c5351d16001c15a81cb1d35001e6bb8e9700063a7c03b8ea90a5604cc29a8e8b033210f405780f305c2001c8a441cb9aee3a5c0018e9f00ee3aa429581331296370474c413380063a7c29a8e8b01e609cc13b8e951d360ad409988be80ef35dc74b85351d1606640018e9f087a042c74680af01e6252c13c859f03b2452403b82b51d1e3a6c17680ed02c6072a0ecc02f010a372a03bcd771d2e09e42cf85351d1606640018e9f087a02bc07980772292557415a8dc71d35042e0018e9f0a6a3a2c03180af010206440ec8e9704c236b4290810b230a3a92085c02703b23a5c11a8021129636b41a880cf0a6a056c017801929de042a0ecc1d91d520084013894b04f2167c8c5835183b23aa429a8e8b032202040018e9f00c602bc1d983cd07a619747508ea50d9a101a130c1d91d5214d474581910102000c74f8063015e3a5c6d683510cba1b3413083cd07a63a847528407860210f41a44261929607647548e97046a009c010826086a33a5c11a81d91d520084013894b0766098699880ce846b36b40ec8ea900063a7c01780cd050a3a6c1c5826083b308d4749859306a203340018e9f046a3a4c29585351d16252c13982771d2a3a6c0ec8d8f056a))) (q (q (ReplayFast.packedGroup 6 0xa343e587c7116a119c47887b524cd1f1e130828d018a06c43e5908b08d61d7438987d10f8e14a23e8c1b1105e0a323e3c261051a03140d887cb08d6422c3ae871324ce1d54370806f00d622743e383f329611f2e2f887b90f22230c254879a8f8f110c22a47c5840e15349db47b58e1e1b843134675802a008c33a81f8818b09840638021002a14a4092818524ee0314a2f861a818b061400a80c724ee02d40368023018a0f8ca79861b014607f41188810818b031c06280b500da01a400a802307e248a415087ca84c30fa41304675802a008c909936c84c3098442087c50cea20d405781c7107e155c03580690fd20b0c3c18f9b06a24e1c22b848111ce182441294bd104519d624d85df0c3615cc3f444179e12381410b8efa84c30b0c036806b00d21f1c23d84810f6a19d413088d1026223dc7ad4261890211ec22b806d00d601a48338261082e04c47ad821f1c3519d6010801509ba04947cd441788ae419c240847b00d609840988f7084c31d7433a87550dc2132c037806b1132212c3e8886d082e3dac15a826090db04bc7b7818f02ad1f46057806b00d2043477881c70fa1105e26580af00d601a40108015082e3c948138e3684c302bc7cb826105da405a425c06f00da01ac0348f5b1fde393c7fa812f028a105e1dd84168f6b1ed43dc90cd0eb618dc2ab80af1096071c3bb47c7a0523dcc3da87c725021f04252944910da1ea23e3c7b5219a1d6c31b87c70aae212e6f180ae8f8f1e5c3da8557015e01b403481c70f8e212c8268f6d267e397a7b6c7b50bd60a1c1d047c7815e01b403580692a6a3db417687c6a09b008400a811f10e140a63dc8f73815e005403580690a6e00847b983509097212c3cb845b0f21409e0e381209e7f39ec44c8f3f1049402603693591e1d3cfe057806d00d6008400a81311ebe4d647b9806d00d601a40988f3f1c2d3dce0e3811e9ed316249f94f61a7f63c5a7acce17042a385274dc2171eb11f2e0fc87c2837706ec24185d127891c1e0368069096f1f2c7c58e39042e3e4a20bd0e9096e1c1c89891d706920fe420b4e67814605f249ac57323f521ce21e8f5e90db01bc035937f2735219e25384ce8d0f0274343485f8ae64fda427c0a722f9213688b8472909711a42318898903f108ca0947c78f8e01bc0369027056a10e47f947c780d609847b4843920510986037806d00d609823c4c47f090e14a2130d0271ee502be13080af018a02d40368069054620e2130c7c710be207c4398789002a008c0fe958926fa531c4268261109d207e057806d00d222423e3c7890f8e207a3f7c4ed0fdd1f1e057806d25f11e2643680af0c263d8430740af815e21ca193c4f7064d02be3c487c7235602bc42747c7926a14a23c4c78910961f1c16348599eee10f48254851844239523e3c5a5018e0314037806d129a121c42f85a10b064134804852720b91e26425845710a2213c3c487c690a301bc035928126fe1294428847d10d921469cd944910bd1e2642587891cce21b23c4c49b129a1e2442f845d109a3a6c42c8f6509662142425c86707d2212a733c4630f11212e4338e6710da212c1464e67851a439473388c690970f8c42585e523622134232860721921d5425284ad109e4a049c8836b27364dd442f88590a8e52b28d8c5e52362432425284ad109e11dc94051b188d61e228d5c4310a51469602d9508a337175c2e985d90a7e4cf43ec4337866e4fe28cbd0dd2327173c28d518d893e10ba862c5cf0ba212148624db595462a542598aba916702249f8400b9166002c6da4eb180fe0214758518b86f652da7a1c5e91e8546162409183892e10ba312d065085914d63128534a30334cc6ad8d571aa64b8468a513380ce0ef4899516588222b8a8adc411008e0ca2808c083010a40428a9cc210aaa30d28a8c4f50af624ca34bc6e10d2d453602a81fc9fcb3f947435149974a34fa87cc45b21f1398e0458e62a28f10dc2395107a9a234d287ad32124625462879c5490aaa2b2a855d0411e5a3fda32dc65b12f542466b38d6f0a8a356a6e5d0af08e537266e58dc8a03715cc80d956d260114ee2e985d70a75423604e857528cd421e201811e86830d042ea8930a0af1194874505189ea553a6fec14b1bf9406e80d8516a073506c548501ba49207dc28f500daada51ea7dec6830cd611ca7d9c3ff02513ec6ad2897c9f4f41c494d4f999dee1e7c7a54f9588d240327c6c25304261f0a7c2cd4508ce331a134c26d04d23f727a4c36b06c24dfa7a1c5eb0bca2eaa76dcadf0bee2f7a762c5e90bca335a75ed4891a553a460c48e909baf03bc6eb4dc78bda371a0afc18902bd3aa62f794949d4f020cac9455b8a12156a752c21b25413a8e06995749d430a5c9a2490f828e243a485c43512153a7e0158e9e9d3b180474e49058ade553245fc175117d0c460b4890486170c2c18848138bde204a71ac1471c693a7e00b95169d3b17949464e9b867640e274cc1fb03fa077496e4e9781c2486a74ac0e1274d3a4e02c90f29d2303540da4473832211ca0dcc24b03713a3e14082109d1b0c6c232924e9d171d7438984d69cff13b458c854528961aca72dc56f23f5394e47380969c9b4c7c2e8860c864f13b427c83269c97083495585030a3136362b782971b1a553271fc5f9284a4d0c9c08e3d85064f7271dc6ef2899) (ReplayFast.packedGroup 6 0x292c25a8a3a8d1717f434551538aaa29028a6d53707293e5e7cb8254a25b1e5c17b512b81c2095a88dc5752401445e161925891ef12f447b51079a2e129c67650ff8246000a879c7692ae143562db874521a943861618f72a1ab0d8429e50cba2e23dca85fc11508d2181c81387550a161b849b45079838e025a835c0fb1b0141a607e92c686630cc49fc420d84260832833c54f197541963dc957aa09b015402c8184a053153c4de50238ae64452521c09714854026ad08ca908d6279a59ec097148d28be1f5876488b72cf428b831708b628bc08a9022945f402425a8a2ea04f181c3aa86e10d3e50dc15950238c0e1d543708517062e106a22dc45b08d240225acc54f16b120be28d851f0baa20ba80dc573108d3ece06480b7054108367d9820ca02f09d407882a09853155c2a78c28a01b02e406683f0a013155c4fb4f898aae41a2436d2a521c20fc21a1c01906863e2419985df003e145c2ea85cf10d93136232845b18993ff60b1884a9f6709d412a4fab817202827cdd019043a3fca7cbd48304ad3e2600f851f0a320d0c4084f798bae487c28c4f73a6e2007c7b6c7ff10820f427b5ca0908ca27827b1c32b0f21343e2a78d0e9e573cac5354f4d8aaa180477690c90a9e4e6279fc54f18393cbe7958a409df7155477d4f2b8c0243ca784d1071a053bee2a78d4e9ddb153c6964ee9803e0a6ca7880ce9d2722a47814e63816e53e231ed0bf012e41b2104ce6307d23a2c31e90c9041139ee1ee8e7a9d1b43fc3b54e8b9d161554376c6ed19453a2e2aa94869cf70fb40674e638bca17a42aa8cec9c6f09548a682569c3b08c488d4e0ba5da10a2702c6190b6d21b6436842c9b7b36f422d846313d537be0d780ce9baf18048a94dd18952344a6c4c11b00012c3e2ab8ac0905f18642134405880a20ba490ce852ace2484105902292bf1e5c3e0412f894204ba08cc143023123de1ff849711ed254618b894388ea3eca47bd2db08ea3742478c2c3107d235e04e84a1030118d6098863480df15f4037483f838e4b5441f8de480bf017c9c540af894202ba468c3fd23e9231e1fe80b49187396c04b48bb8e2e1cb4a8a48b5870a10a2459c19f02811e9e3d388b31f12053479e48b38f4e38aa450c2c3227922760d5845481c7038c15148999d724fb20d3c1a72a25189608a86f28003000431248938002398a43fc001116521b60008e929097000480d484780024032420c0011bad20fe00089428c5f0004317483580022542417c001274120b600090d4904b00048964005800200120ecc00103b1208e0008e0a9023000492447e98002505a3e8c00122551f360008e1c8f830004a9040d78002035a3dcc0012b051ea60008dee8f3700049e147978002477a3c8c00129490f5e00083d68f13000458743e580020f923c1c00129dd1dde00095108eeb0004980472580024c6234dc0010d351c1e000927a8caf000432b46b38002488233ac001242d14a600091da8a1b00048ee44d18002467214dc0010535033e00080ce8887000483c4033800200ca1c2c00120c90de6000906a865f07fc392429d9bc21fea146c4ef1ef109867978eea825f000404e9229264a37bc0c1412d8b7e1aca083c5752399031e18d8e8d0b7216ec974850c818b52b49f4406988d201a205ac1f30a924d3a057c09d264a060c1ba94e480e715d404e825880df18dc3ba85aa80db0dec937406b805a5512034d4ad28610096197849c80470bb414e4021820e04f2000c0b5004a11f40004015aa621db2000c0b500460094036806b00d200043cb894d1ffa005401084391e9a385c1128f628043009400080b5129a3ff4062802300da01a472a8fad044a401a00ac02300de01b40348fab1ca208947ff4001818a009405a8021002a43742fc8001024a3cfc0399355022a4022000c025018a02bc86e85d1016a008c036806b00d2008400a8129278a047c9fb81c70f861c1c75b80011b122282039c0c5004601b40348021002a102c22e812500e61f0a062c789004902d605a80248047009401180b5a1ca14a2011c023002a00940fc81fd271a19d405a806d00d2217c24b8ee90f9a03143d4878900e61d32062c0250cea125c011801503fa07e442f87cd1dd202d4037806d0f123cac78785271e69030e964945a816b009422b80b5118e12949408528816b00940108015004607e40fe867510be125c08f8777004a4e349ac8e7b08ba43949aa407585fa0c92039c0af00d601a429b82ef1de9017e2528de4804b0b0c1308443018a0a3406380c3016a01b4035806900be009401080150f0614a443f81251f3607340b684a1070a134442088b5112623c408a8e071e163b8c790807500e60814101812d025e0de2268c0c7004a0e140358069002a008443f81250a6e115c7cd81b10fa201ac034853708ae3e6c0d88825105a04549258f211dda122c268478384c2110c14680af0f8221fc3c887b908ca1e6c1fb87e905ea0b543c19067249a1d4c27586a72a524e6c7fe47e9851a06c43c184650fa33a2c83347cb88be432a3e3cfd51d06085c80240c5818a0984221887f0a511ed610d8f62818b03140108015024201b403482c30f9a381c785821f1e4d031613080c50f6a06c414688251082211c41685e50952230a3e0c2610a511ed63da87c10f6a257c2f588d711751ed606281b104c2)) (q (ReplayFast.packedGroup 6 0x1d540ff919d06560cf460e878306253b6ea4f8afa8c7315bc2f58eb1137647ec31c4eb182723ac430146398c722ff2758c7550e32527a5bccb7516f24c842bd90f50eb608b431b92ff04a939c6a818b7c9ccf2f841bd8be89c972704a2b8c109b5b04e42f586030eaa1b844dd811521d2302a6b9c141248a4c5c9d74d0f8282491498b80b7033e399a31cc63917d923b606988ec9853025c51a4b59804e3ba2063c465018d0a76250829c913317a476d46f781a61bda198c5010661211e0408eb0884305dc2108122846b05dc11a44078b12101a40cc2751c950a1615682848cc3054c33047c1aa1a40d22a7d50d0f8114ee98b8898896b016c1a2445b828a3dda1bcc35d0a850d0e244903c8667323409889e4832b0d6c2fe83ff1b5a48fa09cc1391a1e116cab68573032a12d419985570a7617ac833854f022a11a4813881906f10cce00f833b093e0ccc1a18d8900650de62ab853b20ce153c2f5846921f50656687845b0ae655b40ca8139003e180427f882b03f24c349c08847096a0cfc19683791f12058c156879b2782442416184891f35116e0ca8d0f0272180425a845b012e0de671282c306f11e168d18d7288b7155c5ac41959a1e04e40ca8e710ae630a43c284ff03f2155c22d8bf29ce304e42ab8b00832b04e46148d0f1ce204e4a21900d23220652738c139012e155c5384dd7838e126c98895709a1f04e468785571bae12d43008e251b860b0c738883f0c7211ec77d50298f2e45626ebc1390aae375a712c48111e12c162408eed1609343e09c8d0f0aae3892057c317015d1aae35588029a1f04e430081b7027212d42ab8e711a1e11ac84587530dd642fc77d94e3205142fe84587550dc217ac8ce8dc3217e189c68950298bd616348645019a1d2499c8df92ba8f5b3ae416843078f5a0c1a7b9c57d1d513d3634591a90f9d35966ac85471ac93cfe4e08b051805247e4a49233123d0de624d9443038e44f41bc93810d6248b4908818101fa04921bcd56b209a0a9612582a4861b00c418683789e570dac6f24efb8aaa33a2776c13f262e100c9e24e8b82824bbc0cf82f49bcf11dc6f34e718aaa28626e1c5551965343e2aa8d308a9f153c5104b0fa1f2323c23489f68653004c3608328896b155c25a42838f9e1a2c1419190896b04e45238557161e370c2b98785027212d40fc8d0e896b04e45468a9d15ae12d42a78317261a2b22712c555178d370e5878e252886370a712c139161e40348c881951b87155c09c8d0f8a9e2b22587c1391a1e15445874d0f827215545604a758efe104a3ecc57d1a9d14ee2a78bce8a7311dc1ff85fd06b6379c228908f09f7125c8b841f986b655b427f84fb0d150656ab684ff0ae6449c1d8853c827304e40ca83e9118506560fc860121c214ec1ee819503f2007c3ec853910963cfa42ac477247d1f660fc83e307da180415f853b032a4f3c1ee81390ade3e5c32c8e050fb20d0c84c88388fb3065479f453b827214ec3b3c33b0fe514ee0ca8f2a84130cf402c842e832b0fa409c81f92196230c0fc83dd0272180400f82bf04120a442d986570fb206541b3853b22862242104c3ed07c615bcac38f9703c608e410481fd009e20e2104c56f07da0f8c3b38f9683cb518c78441cf80b205f20cac1e3224e0794442413983f2180487081f90272180415f8195039e07e400f884b07ba0fb40fc801f29be3ba20e7c01f03f20f7409c884b039e180415f81952ada083c1048539855a450a104c7f306da22420cad56d0bbe15bc27f94c7163e0ec41b6919b06f208242d98195107108262b790d4827307e430090e107d204e4776951b1df63d3425485551a1d073e0fc856f0b6d04e61ee83e903f2007c09c86570b66082474581cf0e8a14ec8a142098bfa0d6c29c41cf8c020afc3ec836506ce39c41128fc482730fb41ee801f03f204e40e78597019e15e442a8601057e0fa42b781610a0e43041048e3703fa0914027805902fa067c6e185372869215630082bf03f215bc42a450786b6477a0e7c3e90ade073c745835b0a0d073e2b78601057e21540e78e0507ba0fb41f4856f14ea07f40ed93e52032089c7384a75803625748268e371c4a21fa42ac2550ecf078c42a41cf86ce500c29e413987da0f7409c81f90c02007c7b9884b039e0064162909902463ba416a92ef07d21804244853514ea14dca1a87669ee704e47b983e90c020b1474584890aaa40a28a1c657047e2212814c1231e023c8a7b9d0cb03f13ba601780190f821ddc11b8165019d073e00f884b005e00642b782970ffe0f8c05082570cb23ba43cb81650eed04e60fc91dd07d218041618f73039e15bc00f884b0032450c84c956d041e40a40e581390cae20e28a1d56d0d16510c0f1820b228547760fc860105863dcc79f835b23ba477e8ef91e78b9a466a8efc5fd1fce221411c837908aa06ac75c82ce8fb31f6429e81e3110947762b7801f0cae033c2cb8507a88e14f428381e31c6d113e227836308a91bb6a4386ec8b27164c2549410a3b70fdc96741f987d207e28d8cbef08d226f279fc5551e7d46ae5de8465172d3dae4958f6a83f307e42a78a429ddb155477641f987d207e28cec49f22e317f41ad847707fe36b4aa541f9812e07e28a9cbc308ca2e7a29cc5b3292e14e20fcd1532b12531c58f8317067e07e40ed868b1472) (q (ReplayFast.packedGroup 6 0x26a64d0899f135a26a44ce89a71cfe2692296c0cd28c9143e276852d115a143a5b6cb6d283e508a5b6ccc9197e331257ccb6d15f13086663857d199515462a89090983f33242328d46983b31a42328c448aa335942a585511a9d306e8b38d1696d32da42c6489d8ba617640d7889c981b12fc60647d98af61f62606c8372075288e5118cbd08ce34ea5bccf8514592dde65990e91a252dce73a8f9d02923dc25b4cb6916da1514a31910696db164c68f84a719e92da657c85451e112be62c98d3c906f522441b8ebd094e340225ed51b0c090d761ae91e688b73cd422d8e84897712f425d829a95e73e640a781491dd52b6e1038976880b5054202803294e3380410a8e029083381417c884105e51e7e3cf8e268417089c10f9021041640124ddc9bb26e129be4fc8a05096628c2536cff3029a3d6a535ca6b0a4a149c81b4a6b9fde148c7fc4a699f463a140a48f7694c70a4c174823d05992936105912905ed214642893631c8a086c7dd48519fc621447d649bf937e086c7b049bf9e1e05147af49bba5823db2137c0d52239099e133826f1cb926e68158f6f056a3fd24c1c0b9019207324b4d30725b125461e284e89283417c80a855d20a921966758d150966356a2cfc57d0af633d22c6c59f19be351c259858c8b3f4a0c2cf858c90c740dc7fc8527208121866c885a890bb33b42318a1c904308dc22147878b7e1062096c12d1dc91abe2d484d7099e16bc9ca8265031e4482000c1f7000102be8749103021a02ba31cc08b010e096229dc4f50b12553a220cc3d08be30e21a1c4ef22210046315801085830b4c442894084db0b044df82c104da11a45f8834304da11ac1608c1b09f6125c4a18c270ef60c5c9618c1e868709b42318c0105830d0c160899a86870b04136846916d609b4235846305820d0c5b68b71092e1dea1a1c26d08d6118c160813916da2dc45b9894323b213ec18b8b691ce201b45b74313862e04348c642c1868609b4234831305822bca189c31306870b044c14313862609b4235846305820d0c24b877b15e90d0e220849f14d10c4e136846b08c60b0409c8af90bd618143aa871915ea250c18b931b15f50b764b9845f12dd0b0616e82c112d10b76160826d08d2298c16e826d08c60b0418984970ef62992189c2dd04da118c16081390bd629941a18a6a85bb09b42358a6905830b0415485eb04da04e430082dd1366429c4db89c507ee457c9c28755137a1d2c27781f913750b7616082a90bd609b409c8313126a0b744dd4313893e26e422f89b50ef64f5ca6689ba858309b423584690bd604e430082c1214e2fac302875b0e5250245f685df03f24eec8d88da317e50b06136846b08c6180416085eb0272178424f83130c0a1d6c394844127761dec41587871b462ffa220c77b17f50c4e2f58139062617aca048c1686270aa4189434392a24a42189c60505ba2ff44a1831318490b76302875509de4a443a583171db509b61a18b77068626fc136834314dd09b61a18aff068609b460f85eb126a2fc4a2b8c0e84db0d0c29d8c2f10c6218409c85eb0c061d4c37586a70eaa1b8434f871905524b440f995810b7e13c4279945b062e52c40868113021e2fc43148fb50d5e17641ff8c0f18f6300415d82b908820b6c136819b05b914ee1a18865027217ac30187550dc214ec60f8f891b12306c5f88627181d14ee1a181390bd6180c3aa869f0bd604e415491ad03e60accac085bf021a045418b8bf11d623ed460d8c330bb2549c60743438686266c29d834315b514ee29d8343149914ee1a181390a7653d45b985730c121d5449a8b6b022a1a5c81381ef27022de229dc34310421804162813929ea2dcc6c48b6b0c1204543aa8697204e07bc77443438a760d0c4b4453b868628d431c83430a7604e42f586030eb61ca442e81230c020b146bd8f2690bb368c4158a6c8f0f125c240877b1dda3cfa31cc63914e20d0e1a189830a76177c2b9911506861e2c3c3885d027217ac301875d0e261d6c31b89b90b5e16a4144828b0afe135c864818f223d21761a1863913810d0e42e83430bd62bcca2b8af6868714ec1a18b058bbe408a1a1cb0510ba14ec09c8c290bd6180c3ad87290eaa1b846d1834303f22fbc60c862718190d0e30082c506852c1631c885d0bd6392c5f9485d8a76127c30082c510ba30743bd8b0515e9307649a853a90bb14ec49a8c288a7714ec31c81390bd6180c3ad872910ba30846d18c1d1b5a26ec30082c509f62c145fe4edb87e648f229dc1390c7214ec2f586030eaa1c6453584ef261514ee31c81390bd6180c3aa87190a7626eca1489c08a7704e431c853b299236b66d68bec8a7717ac30187550e321804162849f207a11dc29d8f710262300ca148bfc8c730fa476d81390c7228d430082c5207a3ba47cd958903f212227cdc601058a4f3c97c8a6c9db718e42b585df222a3b6a7c4c5df27753bee08e811b10213b6e76d8c289b13127c3b3884b067655b40fb8d889dd340f41b587f29db704e431c950b0bd6180c3aa869f1db607bca2d810d03ee07d4425802f02c60ab4142879b05a64ccc1f687249db718e458f860102720b14ab4820f207a1fcc1b788909d6315bc79b46398c7229ac42ec5eb1d6118e609c85eb0c061d5438c8edb0c7253246d68bed299217ac3018c2527ae0c4e42e875320e2) (ReplayFast.packedGroup 6 0x2b248af87550e3207cc8aa92d916ad2b2604b8a4094f32d540f9915516b90c76008831d0c020b0c7128a41120f07cc7e3483b862e46123fbc6011c4a290220dc2c305e50fe674782f6863b0c7400880971e5e0fe43fb8a392b3e106a1fcd51b0c061d5438c883b148228e418d93bd120629e218ec60105860c7492c913d04ee4b541f483f8863b1804161801102460c740088f2f0c02004416181231dde2b2423d85ff120e4f447e38f271fee0c14103886a920f11ec4838b0c95d3084414082f29593048c30082c311523c8a483d59d041e185476d431d836e0c72422c29b225920f600d820e90773cbc3018755107629023fbc7f7168d20ee38c93bd0a2520be62490c318b1106e2328ab2881f175477d8fb4880f4b5422143fb8b062b4a1fccfb308850c764548f26802320bc008893507f100460088f6107f215cc18e813907f6101c8a9938122be46ac3ad858329d1101e008831d1ec20fec09c86090eaa1d6c3ae86e10c6e1c4c203945317862e7c42488451772189c357440790762e6441e94d917662efca2b86ae87f72e6c5ea8b8917822f74a968bb487f320bc04b831d905e177c24d936b159220bc13681c7002204e45758ae921a22bba170c33f065a1e6a008c2e1105e004449a809685c320bc1368f6d002300447b089070ae60b8409c93810bd64b5c3ad863716da16a2008c9070ae64e0441789070ae6177c88a801108ca11a47b08e8485c33d8400889070ae620bc15485eb0272177c88a8c1d27020b846608c9d19760dec1038407183d0b862328d3f1a1251c469c4011920e346c17084ff09d62d8c09c85eb0c061d6c394875503fe15cc7b0801119722db411694811bd9004609c85eb0c061d5415489071a360b84275874b09fe177c2b9882f16c644541fb8de3002231846c88c5e80230fec1fc85eb055204e430187530d4e4ddc3ae87130eb618dc3aa86e10dae1a7c300841b063a103c15981f109ae16bc2d484cf2472063c9ca80109bc7341c6c88d048837106c15882c31f81346e18b8b63105e241c2b985df1e8e04e42f591151ec24e04ab68599041e346c5b68ded1fb608548074d1b8bd6180c3aa86e126d2106c88185eb0552180c3a986a726ee1d74389875b0c6e0ac47e98faf010a081c3578d0496c7241c7b081390bd6180c3aa857305522d8c18b82e109d613fc3a581390bd6180c3ad87291a360fdc6f18cc89a3734a4690853b1a352d8e2b981390bd6180c3aa86e116c61d6c3948de32206348429d93811a35378e09c85eb0c061d6c3948cc10a764e0465d4b639a52440c6644907905e025c1368de308ae37942ac84a51ec24b542f581390c0a1d543a986ff0d4e3e2459f83a1050e456416a82e32a52017c4838e43162a0dec5b14f8996be2c4459191db1681378e4178f6104da025c0e3849b0bd604e430187550eb61b8437f86371f1220bc13681c7027218046f14f8996be2c4459188cb16812cfe59f8f0916893d8658f8f891ec209b27c4c5df105e3e162b5958495932b244174f6d8c023892465d52f119643a27b0cea10ffe3d061e38658959315ac2ef911495134a24a29482f951255a4136882f120a482c58f826d052e3d02417c82f14722a2458f9569041e09b43008ac9052e24149058e5e95932b245194f41841e180472f4ac995922a241368f41027217ac301875b0e522c7c1f687f3243624145228a430a76292a7a0c46507da1fcc90d8905147d2b261f48a89951229744178a89151a2a2456782a90272291c2b98aab07ee4e149c08ac89e1b2b2429d8ad695132a2452d8a4f146629541bd8d651f3e2962544c82f1e1a04e42f58a889e1b17ac7868aa91e7f515c4bc4f0d827217ac302875b0e5209b46d18f09159a04e41368f0909fe4d4c5254f098c023bfe2be82c320a52a26302875b0e522a2c51c8a891acb15cc9c0482f8676359422b882e9acb0cec9a381391dfe0cec3b38a332a7209b43008f09058635945864f09850e17ac301875b0c6e16bc5234e5f8586397a6f1c2c31bc53bfe19d8481105d3bbe4b2846914713ba60d480ce8bfb17f43f44cb996da158c5cc954f197108ee11d895e9c133c3470482171dfd2c5e05b8b169dcb33ac68a8d5323fe31c276dc06b03cd2d3e2a98ad496572cac5a74ebda232468412b4eb1940a0dec4eb4e85941a282c5078d91134939fe9b28e51042a3982738cc711a2a0dec6a948bb91764b6272ed3d105ed392e2a98c7e9ad3154c6b44e478aa6349a717ccb50aa6331a378c5f70de136b6a7692a4854b01541524d7b8c6e1c4c3574a899512368c5284bc598d6311c23389d6865f0dec1974a839af62a041fe8a82970f04e45e28b99177e031c5c3432fa60a0cbc6d14d91a19a524c6d14a95a5de05040cf924285bb0b742358a949a8f351c6354d89a8ea32d26bdc3f707ea2a4a679c6df0d4e0aea378c6f129c52a562318a94975333cc5d485f317a133ce2fa85f719e52caea83898d08c62caa6b2d3d11a7b08441408d3c9a9f3e2c7ab81491c8d351e22c8c569a7b260c17b4cbf86f6311263dccdd08c62832634ccab063631aa61cc4a121192d2618d8b48985f32d42338d3286af0d5c1f848ab91563bbc71781451e8130a62f580c48cdb032411e888486a70d4c3364c27943a345c87e8cb6984b0b3444282e695e728a4516857d14611e7e579879f1c21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9448fd860100de01a42848469038e126c161956b049644f2258c6011f2a14ca102c75d0e261d6c31b87550dae48e435742039d7204ec15682ce818b01bc28480c50bc2127c9c48468818b169430086b7052e01a420d81ef05aa1df425885090bca457c83b938b0eaa1d4c1df87190d3e1a9c96c8b87055254a4a2d91552106144c9bb82b9040a080c02380f509e2164439b866b0c56243c45880c511191df630086b7052e228403746b78a1211a60fd8068825b11945df406f827204b40378a6109de17ac28488a5210504b6569806f88d2457c35b875b025a15d403783e3168d11a68af875d0e261d4c37587550dfe1b840968a5b0fb61f741548469156a2aa43be8a8b23b22a6ca7189788efb179423283f72576415ca0c9019220618c407b811705fe19ec279862a88d3457c3aa86b7025a15d424c861b22362a2c4bc916302464acc2348d9908f62a6a35bd15f0eaa1c6428493bd25b22912359d083255e17ac23589b08c7b12b454945bd92063e9c38b412d827204b452785eb0a8207bc84184ef14f504b609c812d0a8207bc53085eb210613bc569412d8bca15040f7813922be420c3aa84ef0e321a7c52d851328b604b418b810d151621548c28aa915361f2c55a459589661df220cc31b08311506034826c89f715e43ff44918a92376a200c43111310096200802487a3431430643978bb218f218ec0b320c9008e13b8022837312440dc4289a6364dcc6b0411389de24ca034c13900220f44034831d072e13ec0098c7d09de46b42f58b8c8027127c0f9801309de4b6495790830e3e1c8422b85bd0dba1a94159810d231a495418b94991d89004e46181f322aa350c6b5895312ae43dc4578a2b0c124abc9e5810f02261d6c2dc84f109e60a2431b90c9002616a435b859489f731cc69a8d551252249c4618d59143a11ac30493cb0eaa1d6c3ae828905161b5c31b87130b52133c2bf8d1706f652641c984d7031e010c8b7439780d20f441cb84b183e612c46368c4918fa119484044b183e6031c27783dfa55e420c2f59152818f350c0638cc4872f0f4403480111a6a32dc23286090eaa1b840088a1d0c4e345a18ec06907a2004456281f315762b4c27792af08d625fa034c0691eda01a41ef83d103e60fa418e8c81189243dc08a89d8863b071c24d831d198a332427792d921ee420c38b810d0b761bf40bf950519410c7618d812d0a261d5439086050d4a16f41598397021a023cab8406987be0f4418e8069092e17849c481f315a62b5c27790f7210604342f492db154101a61ef83d114fe2a44034897e87bf0f441ef8f6d07a2004418e83df096213ec2a08bcb049e17acab8810d184d13ee3fb84b18c0222821efc01115890f4653c83df07a2004425884fb0b0f1794a04915f0eba1c4c3ad86370b0e1acc2d48583115e133ca3584a50da2379c68c48af93ea11ac8ce8a1e8d67127c8af87550e3207cc289870b062e04347da954b0bb2337416d8d068b0f457c3aa87190bca07cc8d685130e1616fc18b810d27ae3ed42c685d9285e348227dd15f0eb618dc27d94530bca34c450c8aef08d6432227dcd2f142e11aca358d1088bf339c22f84ce89630f7c53c915f0eaa1c643598ac9063f1794a04915f0eaa1c6409684fb0ea641c43ad86370bca279458a88b1115e07cc8d6846b0b5e161c2d490c90a261c2c27884f304ca0a2c258831f021e448a359c5e500221acc4e78c3f28ae3172359d15f0eb618dc3aa86e116ba1acca298d312a5a344a359cd2f0d66285a5aeccb328a632c2577cdd11a6129e61e88f6d14f12b260f992d90e16274c08a8c4294f318041e888a1063a29e48af875515de093c5644aef8a820904564d571021a07cc3854a7980220f7c18e83d122be1d6c31b87550dc2180445082870fee1504161824f107e55c422b810d0b5e2dda3fbc60115dd150624d861b04b2173416982cd02de0ba42a08db687bf0f7c18e83d114f2457c3aa87190bca18044618ac90fee2c9ca35846b0a652c9ea4f8c608fef457c3aa85e5025a502464d87f713c92b2638c84fb025a2734a2b8c5a89f7527c65343df87a20c742b78a791d420a5c00888c31ed60f7ca358c5d22be51ac64b875503fe1b8427d86b3045a52c42df94a90b6d1ace6888627196113ee4ff8a172a5a27821efc5e51946340ca2b8a0887a30f441ef84fb168e457c3aa8719285225e455a846b28d62aa227dcac907a30f7c18e86011d422414161937107a242c4070872487bf0f7c0088b270d66457c27d8754968f1794a048ace964f0f7c8af87550e322b240f992d922c61c2a096c71902592b26008915f0eb618dc56446b3957e3c2456043df863a3a844828601046e0b0c9b881c107be1aca4facc7b08be11ac4fa4b159a7e31e40638cc095df126c0e3824103020b2488b4aeb85860be2564cac128a62afa53cc1c70c02550a51bc09714951fde235946a89f71c640f9870b0a26043441d431d8272004418e8ac90c020b0c483412d863604b218ec4fb063a18047128a4a89f7004418e8b5513322bbc58a8b2708d230a218ec31d146e1804712915f0eaa00443fb848112ca180416184fb1dda07cc7a88fc5028e1c2a51bc31d002228dc0e3860105860bd417c883f05aa115c831857907d2405c9f24a37a2be1d5438c8a41277a28dc289431d8272004453c831d0022) (ReplayFast.packedGroup 6 0x7a47858151088f0dc47f941e9826e393c0688738826f05547f9836503d201c40d88d9f026e111c0d582ce888f04dc03881b102aa3fcc63e814f1e16367c07d813d088e3afc23b9426888f3df44578fef1fea063c06c803701f604f4218808100c2034440f8fed23ae317c89884471fe104de03881b102aa3fcc63e88af1fea063c0a78f0b1b3e03640d281371d7e49142188fef01f600dc63b8ff1103e3fb4480838f243131de03f92450862069407d806101a2207c7f691d72262111e89a825d104907a60f48ebf00e206c40aa8ff318fa053c7858d9f01f6036498b844708623fbc4578cbd006e475c17dced90d8907a603881b102aa3fcc63e8ff5031e053c7858d9f01f603640308c77035606947be9317088e22bc7f7843101023fac0648053010e35340f4803305f60d24898913504c63f7c120823c9a9b3fbc7ee91251b0a003c9d84d4781f23d6a69dc15f1ef934766e2861a98fb3e3c63e8e4e997b207c7f646438c863a8a37bc3831fe1034606880e501d63afc7278037197a1bdc8be4d1ba5623c2a66ed1f71ef933260c7818d03163fd47f58f5b088a360a65ec0eb01de02dc63b4c7d9b3e053c222906b1e151bde320864b01d6393c07286f71d7d31de7c78e4f1b3e053c3448f0a84ff13bc13f4c2b8bba394a5adc59920812b2e7838e11042e3c4a511c4a11b411cde6158737159524f63ff83c729bd1cde5ad893d1cb632f46b382970586568c9b8913d036234ec51187371a392f4611b8256927b2b2c5e88b5b127a02e40668237051e4c0c8ac83f0927b2f445ad893d016e032c0b081bd18fa235c1f8493d97a2357c88b8d67127a358a5e8cd6305c60b946b38bd11a9a357c56585df16b615cc88a893d9a7624f468e93d507ca31da5e8cd631ace2f442f882d51abe200c3b58719285132e61fe8b2c8f0f14443738786990306dc8204c7da2b231f414b8b5a98fb2d6c8ac81c709360604125824f220235340db81f31b7e445263dc5ef0afa539a63ccf01021e3ec2636c5f50bda2f7a45dc8bb10a11d8e25687631d5131860258eb72125317e17f838f06fa535c0494c5d878a37ba3f7c5e70fde51da3d2c01b0f49316604191e2905b20b40e1c1c3019d314e0fd8c4d1b7d047608e8384989b07cc5a9448991c61222202c13920ed0d76015835d080930e68af875503fe1bfc254837b27164c2492982d50b7e056c98982d098530ff425991f4984f4c341b18e3e983f170496846ab8be21aac15b4c1d827207aa60dc435087a3dda5e1c8e30a692ece0fb81f500652e1e4b9896f12fe161c4b64b779a8e311a10ecb77170e39f410e8e50970f089c10d8ffe96ef4074730821f1fc12d8e73c84371c412d767fd84371eb92d1e0338085076a44d2593c185030203f49d64b2588fe0e72223c447027d29e6739848b1c51079653c81e519d92c562ef8f8495df052c0a68e3895b73f9c2644ac9a0fa2aee38186db29312ad623d8de48fc3116425683f50fc123c62ef88f08a6315242768530912b55f412890928777199c361843d077622549d1406b80d6078253cc1e518350e7609f8141003202dc84c439b87360e7245dc8bb14f229ec10a8e7f0872385a53dce410872385253cd3650442086c9b34a4f82a64d7c0a68ede92bf03244af48ef9dea23bc5278e3502a2384a527c8ef1bfa37fa515cfd52042085480248bb917610e47a78e9b1c3125e621e8e8292bf02dc151495783c61f0a499c0cd230d24a656d89668cdb36c4064866c88b71d3422d8929028e054c70c821d1c2d24a64df8e55043a399222dc45b028e054c713425383c64f44129466d81da0a8a13ed3d30855059e336816704f923c62b8907e917739fc7db48ab91561e7c3a68833044e08740a18e168e931d2417c48af9fde0eec7fa48a58cb640e42c1886a913349148e792c690f339c48c048778a3a1f6c91e47f78676103c28b463d895218f228ec5730a0607d428e47db8baa42e41c247d78cba4cd23e8d12b1f2d1df625490ed21d11cde93390eb21d11c2e25684cf0fae50aa35bc5831aa909fe592827f218d15462be88ba8513154414446b388ee16e4258466b893e04748d28fb48b73047419e8fb48b23382c25845879d1a3aa2299cc830636332a220cc4d088113ce045808704ad13c611c952a89633d8c3e843df8d5a421c1a5410f802609b2063c09d094248a40878180818b058c1694013827201bc06380131bea0312087c0fd2825031e03780130942031c97381bd018a043c189c28f07c9043e25092e70a124c0c343920d063e077401983391871031e0378013018a48a404e84a1030203f42ba94512826519a062c0c5012e01ba062c3e1002701a40f7806f0026115c06280c7021e16e430287550e160c4cac0410fa10617942f586b31785031e30088f0818b004c062810f096201a40f783df09de031a1efd3eb07bd043e009850900d20c7c037849b038e41340fe81dd00de115c6f283c525aa0fac4af401380d207bc062806f0a6618243aa871925b21c2c0868513062e043c24f842d0bb20ffc0098c7d164e0b6c629401380de161c009431f8062501a087c06903de031429986090eaa1c2c38c92d9063e4abc28984f109e6274c023810f022a21e443b90ce863f01a40f786090eaa1c6496c80c7863e031a299c50900d201bc0f784690c121d54385810d2ae2)) (q (ReplayFast.packedGroup 6 0x44c44858ff5112a2c3201dc0431d7e05d47c7816f1efa06240128361007604d61b68e4e8077132c01180d9036a1a0c342914b026a00ec7d441358ed20ea46e28945048a22547ef8fdd115e3a9a021c043026a393a0cec36b1fe504d6011874e8087010c090c36d1fd9010e02180d301aa0df47274043804a010c7f981351eb60dc426580231c9e139c7c781211afd04d60218ff3004a132c01180d101f645e47fa87391c9e139c7c7818f0c850486341914b1d45024e7be80250996008c75186450d0a3a448e08f8e8087024c7ad8043071a0e3ca4d8ff08087010c01180d103361ce47274093812610e47f7802306ce04d2049c02500860674364864f0242024c7f7838d071e1bda0cec0250996008c856868508e635fc7be81691f1d048617e80430996008c485834912023fd41de8ff109be3fe47c78d7f0d02192c049838d1af100966e28121073600920cdcea301a645aa012c19b1d7e008c0128ff306e204d63a78e4e804b04d409080d10706115c1b990970e7200942ac844c804b009429a419b82420f041cc4121804a03440cd80fb0e72067419a8120833b04d47f680d103361ce4727803d1fe2008c0ce8ebf1d46034c1c7916a833b066c0ce8ff301f645e47fa8ff106ca3fbc1da8ff701a21ce472781351fda008c0ba816f1f1e3df406c848b241e29ac2a688390b66280a0cec0d103361ce409a845706e60f0c0ce8ebf0733014c93b87ed1a390676068819b0e7204d47278fed1fe2008c476419b9eb63fc40ce8ff30336013419ac05911210676011837106ca393c7f7833502da240475f86c910722244856819d22810cd61b28fef06e2393c09a8fed086210f47fa83c505f6427c7c742fb807a38320cdc19b0862115c01290970a69066e7ad8ff1026a3fb4011819b06ce3fbc48086c50d92192c85684731efa0bec0b4816f1f1e3afc02180d527390bee01183671fde240436490ad08e63df401293de83373d6c7f880250046393c17d83230c7e199c239819a8647393c0118ea3107222448a08ebe85f704d47f6803d004623b475f817502de3e3c7be884d1b7504d6011836b06da0d847f98e4f1fde04d47ad843909863fc40b689011d7e1b24ad690ad033b05bc0ce4135804a1d7a007c6c30cce0d24007813483374f7c7be41378eca393a022c0d10ec9009602280251fe203e47f682ff0816008c21890890fda3afc021838f064a1aec36086c30c8e24047518fef06ce393a07cc023097e50d47fa4025804a526a03acd811fe90116261802501a20d847f78ff106023fdc2118ff3084a102c0118139008a0fc41e283c71fea3fe421a9247081a11ba022cdc5008a16c430d40459fee425c29e8a6b02721cda012c04500ea3fbc0cd83c3004a3fb424e83ff06ce0d7c72794430ba218441ff80f9026e3e3a07cd1b71fea20dc08781e480eb01147f9838d0816008c03a8f8f066a3fb424e82fd07fe2b8c7fa83d50982061c0d481ad1efa3d6c07c8439026a19a433886bd0df60c8c087846e833b11cc7be4075808a01d40cdc3a72401064e21c816da32a3a8a03acff300463fb424e83ff236e0c448e78ff51efa3d6c21b8dcb121501161c6840b00460dc42118e4f1fda00f402283651fde01d436086471d4645f475f80db22163f7a022cfed06e2393c0228f8e826f3fcc1c6840b007a36ec32086bd064a0bfc1cc8ff0808b036401e802306ca45f47f786410d7a01d2011c1371f1e0114727802314da3fcc0a991c11e15008e0ce8ebf008a393c069806100fe04dc7c780d109ce008c0e691b3030e06840cf8ff51fd63d6c1b2836b1fee3fbc4578fed087a0bf41a49131226a09c413182691ff23f7c44485b30265008e022836506d6008c0b685b3107105b67f68fef1fee067475f80451c9e00dc0698ff905f61b4a011c36b1fda0d947f782fd1fee007c09b8f8f09ce067475f80451c9e034c03f80d11b8a3a947ef88890cda008c0b68133037a3fac7be8269000a05a47fc8f0b0c6605140cd8c5f1eb505b600f8fef033a3afc0228e4f01a601fc09b8f8f1b8a19b401181bd1fd600140c98ff914d609c4899404586e204dc7c7816d09be3fd47f9836d1fda0d9c7fb8fef12161b1435e90bb23463c2c0228fa886fb42ec7c7416d826e3e3c0b690bb1e150ca6091811f0202109a0b6cff306da3fb409b8f8f01a204340a384111eb6067c84e94cf231a0ca4250816d1efa0df47f8808d104a0f04806829b10810df67f9819d1d7e0e3c61d8f9509162f147fa90a90c210ca608681371f1e3fcc0a38f5b213a067475c8182833b0ca41d681371f1e06740bc8d1c86530ca41be82a511210df641c832986fa04dc7c7819d02d63df404081751e1603dc0bc80d100960db406f837106ce3fb48c68ff31fee3fbc208814700ce0bf47ad832927da3f7c4dd83f1103e0f1c2d38ff886fb04dc7c7819d02ea3c2c2738ff302a631f20cec1371f1e034488c8e4f033a07342738ff314da054c5bc8f0a833b446472780612b5a3fb409b8f8f030e06740d181a1033e3df47fa8feb1eb602040a28f0b221622fc7ef838d073e036c1318ff105fe0edc32a837c98fb44647274c778902048a62fcff5088a12fa5bcc0532169207e804909716f107a68048b78826f034409b8e4f03d23d6c0a187651e150ca68d0929d1f523f74024850b03ae0ca20f4c1371c9e) (ReplayFast.packedGroup 6 0x3602d8feb04e206340248ff300763fc404280251e160034727806100720364081d10d1b750036090805b1fd609c40c680491fe600ec7f88085007a393c00680a780ce0112006c03b1fe202140248ff300b63fac0c68271007a393c00680d501ba3afc7ef8ff7011a1aec36186d30089023601d8ff105fe00947858411008e456c192850b071a0a947d4400d80763fc4042818d04e200f472782ff004a3c2c2088047004644d48b992230cc61afc89f867f064a0e341c78ebf0096010c8e48fdf001a4a746dc8fdc807b018406c910d0079016e0248ff31fea00ec7f880251e1603440d783c50e0e3f7402d8fed008e104417f808d1c9e018406c803d0c82452c35e8325071e3afc04385291ff231640c4818b1efa3d6c08191ea811b009478580491fe6016c7f684111fea00ec7f8802301a202347fc90a50a523afc044838f0c9a024e07b8f7c811b0094785805b1fda011c7fa81af01a20f143838fdd036200ec7f8826b011a143404480871efa05f475f8773071e1d42046cfdf1fba09ac01d8ff10aba3fb47fb85a7008a1b4c29186ca80b704d406c80251e1600e47fa80491fe636ec320864b00b6024475f405b8c7e1a4c0d780d1078a1c1c7ee803b010e14a462e92fd04ba08ca024cff506d600ec7f883651fde0ed40338085004603447f683c506e2393c7fb80d9241e45ec00f8a6b0c7e3324367825d019e06b417d8f5a807700ec1b280491d7e02347c780251e16024c7f680470076008c02d838d06e2066c7274049809202347c7803b06ca016a046c0931fda00ec01180d11b8a06cc75f83c1073e139c1b283f11fde0dc40338e4f1fee023412e81d71ff24f9453586d3077a1eac90780a70231075e1cf83c10b620c2446941199c9e44c489a80db1fbe0a94444408d80760f041b28fef01263fb404680251e16008c068862f0f52469c7fa88af1efa3d6c21e80f702324e8a0d9c0250076024c78583711c9e3fb4023802303360e34a4d4127a74610f408cc6710d9a475a049c36b007501261d283a31a3900ee01d910f1d7d00ee7f980251e16023c01f803b1f1e035419a8ff500923df42618fed0822024c7ad811909964812049c3c1024e0e1a024c03b1f1e00947858ff301ee024c3318d7d009100ee01d8e4f00463fcc1e48fef1d46191437c86410d7a18fc361837503663fd40128f0b098646dc7f6843108220bf48eb834d08de456c1de85470fdd00ee1e48fef1fe60094785802306da3fb47fb841103ae3d6c01d8ff512161b14889932d1d723df201dc4df213a425c8c6803a83af3fbc17e80251e161044033803f00fe008c06880f508720d247fa81a306fa475c1a680ad14d6555c8e888930cd219c47ee86bd0df6075c8ad915508dd0df6362911323910d2648790af12150cd61ba81b31fe6008c06a818f099a06d41b686831fda44c448580448367393c06981b31fe1074e0128f0b033e069469d8f8e836700947858e4f0072008c0e9917d0c7e1b0c2618ff303663fb20e9cdc5073506ce48583831fdd05d62ab8dc2826f0d847f74127a75650ea02dc05b06e2393a02dcfef01b2049c31f86450d861a141e0802301a20dac7f6813707e23fdc3698ff90b66332402d41378046132c26d81b5031e3fd2093c0d9004a3c2c01c8101804645f2049c0251e1619ec8df4075804609e402dc0431fbd01262618fec808b0d9c7f7404381ba06ca01dc13913d1009602d8fef007600941b38322804b016c7f780d1007600941f0887b1d7e191434280451eb6132c01191c11f1e3a447be8449008a3d6c01280fb034a55fc02191c109d101160218ff300760094265802301a2012407e8f7d008a0c8c31f86450cce1a148a38ff507c2137c43d8f8f1d223afa024c03b00ea3df404980491c9e013408f40499f1e01247f680431fe600ec01284cb004600f432286851d2246d475f4093804a024c26f8ff4812701d47be80431fe60094265802301a210dc8a38671215a1bec322846d081604dc01d80231d461d6475f4075862201d47fa80431fe610dc02d8fef00923fb401d80250996008c7c783671c9e00f432286f908da102c09140758092010c01d80250fe204a4091403d807a36ea02dc04900863fcc01d80250996008c02d840b092e109c08080751eb610e4ac686f50cce0eec2398cdd1fe901d6012805b092e012402184270202250c2058fed05fa3fcc01191cf1f1e2b8c03a405b80b60f84012405b81a200ec43d8ebf068e010c7f980250996008c0498f5b0872016c45784df1f1e049cacc8f7c824f3ef4748409380863fcc0248fed0076008c0e98e4f1d4618fc361890b1fea2374049405b8076010c7f980491fda009426580230872475c36490ad0df211cc2388f7d0a8203f49e4404980860db4727803b2b5a3afc1b08fef00b63fcc0118ea30c7e191433386850df20124205812701f603f47ad8f7d087211ca024c0431fe600ec01284cb004656342368f5b086210d407d91cf1fea47dc7be8e911f1d010e0128c77007700ec7f680431d7e05d47c7816f1efa062401284cb00460124727803d01b245fa024c367004a3fbc1f0803b1fda0bf41b88ff300ce010c75f81751f1e05bc7be81890102014c01280d11b8a028c19a8eb704964a748498fa91fba3fd402481d712161b1431487391a8d0cd626580231b8a3f7c06e81b50d06))) (q (q (ReplayFast.packedGroup 6 0x16e5ee8bd30af62f62025c04b194e277c02d90e5190d016e02d8ca509ea2e4c15485f52ab204c415d86a900ce1d2a02dc05b19522e4c02582a921ca321c2fb80612886328c64a855303e60ff41468ca680c30184653406787fa3252030cc3d0096277c5c990e5190e17e486e8457192a3f44656405b80962e4c8e2845713be32b465390e507c6321c61e8fd11929012e0258ca31956004c5f5404b995604e458d8cab009600440fa8b930ae632b42f588a30c0a1d6c3a98beb0e5241c45428ca70a76329402d8ca910060b54170930c80b70a5c02ac41b07da0f743cb404b9636288c5424049969e2b0a01cc0390e6d010e593913700f221fa006c00d0fe60dac00687f307d2558c1b08f49211e5112006c2831aee00448728dc9001a010c2cc80448087010c00694ed08a64f4435a4045808a012474482211fb5012611382231c9101168128e6b044a3efa021d0e51aee00342b9956d26a613fc10680111b92166435a400d86da003487282c700f6147c30c8d77268e037c87280110a36140c2eb80eb21321d940228019008501160c28a48808741e40b3400d80f635dc00890e5001a0db428d9539268e140c9da952305e62c0a006d119008601ec6bb801121ca0034075909900ee147c9a386190ef601340228b27161a41e414f40459f623bf410c8f26808701ec87285df0fe6558c58f833f0baa173c49c82c3213203a4586403d87da426201dc5e718d900e67968862804b153466340239e7241647bd904720be3e9476b905d028e06642668044801f02e413c88b880130024021800d1c9e00240038f8f004637141e18ff7044a3ea400786411d460c8c75f883900aa0c2415291bd24ed003e0128f0b001e3fcc2088023001a393c01d8ff105fe00e47fb82251f52001c7c780d10d7a444c192838d071e3afca41816b01264722007c365001100361b38009800e3e3c01d8ff1004a3c2c0118fef076a0024006800f06da3fb41b88ff323ae1b14889895b2391003e72780251e1600e4007800d00763fc47f7830100ce001c7c78085004637140b6890101563afc366816b0c8e3df49a480f701b618a47ef81f106123ea402a8eb6801f00240038f8f001e137c7fa803b1fe2008c75c8f7d091625c2007c0071f1e00240cf80d10399003621880071f1e003427380f8801b3fbc7f984351fea10c407c800709be3e3a004cfef1eb600340048439088d00260048f5b00763fc47f78901004a3c2c07a803b1fe20c041da802301a21b1436486c7215a0dfc9d184731b523fd47be8feb011214a416492fc801b3d6c7f7803b1fe2009478580231c9e00e4006800f120100367ad8fef086210f421c8ff51fe6001c7c784dd214500260128f0b1eb603d401d8ff11fde0ed40038f8f00460e340048fed071e3afc0068e4f024e3fd40d184df007a10c4aaf403d808e475c007c6c90d9a42b4323884f2aad00360128f0b01ea00ec7f883b5000e3e3c011804b1d2a0dc47be8ff3032210e48e4800f0cbd00267ad8fef00123afc09a803b1fe2008c1b581931fe500267ad803b1fe23fbc1da80071f1e009478580231b8a56b40b58f7d032200247ef836d1c9e00e406d819d087245f4007863e801356b402b8eb70611001e004818f00763fc40128f0b0046001c7f68047001a00f41b883651c9e3fbc06c917d22962d1a022c38f23a900f67f9803b1fe202140038fed00120edc0c7800d007a393c0128f0b08220bfc011836715c63fba006c00900920034727836706e23fbc21a8ff2801b02a412e80251e16001c7f6804700763fc400483b7004600348be863f00c23fbc90783bb1eb6011402d8ff71fbe007c0028a6a80c3009478580d106ca0f0c7f98ff7121e007c7ad80cf00b700ec7f881a52066074a024c0a90092393c0128f0b000e3fb4023803b1fe200241db802322fa18fc32286c30df2475c7f783651fe6133493c404980763fc40038fed05fe00240128f0b00460d9c1b88fef22ca3fca022c0d104c6097c1328feb1fba3fe404591c2801b42b432280a9004a3c2c0038fed008e0402003c00d1efa022402281a5026a00ec7f88009076e063c0128f0b00460344030803901b245f431f86450d861ae4003868504ba06d406783c707863fe47f783011202562c253858b0701011600480251e16008c7ad836d1c9e00e406c917d0c7e0eec09b400d801200ec7f880251e16122c0af8134801300ec7f88009076a3fbc006804386c23fb2006cff5009200ec7f8800907723fe47f980251e16003472780391b76191434286410d7a02b41d980d108220bfc192838f06ee3afc0af80871efa06a403a80ce801b00ec7f88009076a0112004c00d1ff2016c7f5818d00923fcc7fa803b1fe202140128f0b01a20024727803901b236ec081864104c609a43258fdf112604640d48ebf1efa090433087691fd900260068ff900b63fac0248ff31fea00ec7f880251e16034404680a70086098c1348fdf112600240d48fa91efa03dc1b68ff71fda142c17f8d7d22b61b04332408d9fea0f4c0248ff30362009478580231b8a035406e8ebf1fbe021c02580050b663adc0d48ff721660db46308fa90a3e3fb4952850b069610444f0404380b63fac0248ff3031a00ec7f8808522e6192c367867f02323afc89a86bf0046010c7ef836d1fee02347f64119804a346a081c0610205) (ReplayFast.packedGroup 6 0xa342a685830045111e1e3859c8873148488c825305ee468c9a9828d0b3215342c1900f1fb60854812439785d60ba40c2817d05924b7215bc4f506ed0a2e233877c8017081c15485f509da07cc96887170e421a9c39186910d4a0adc15d852f0a6208a4115945b032e09c42c2828b028a002a0bdc42b0a4243940bd86190ae635cc2cc832519fe2eac6768cfb09da4b444568da2864b0a342a685831ef63a2482e814d13420e5c4f8428d974e33a467b854903e60a34481417b8bba437447390e50856148484b91fb27ee42a40bd82ef05d24f441478269064a2e9c2c689f7191e337c103846720090c962a68583064a27bc5d182071f2639640aa9006864b148495292090786402c7d284cd208509a667f8bab13f6324c671854d040e119c803417ba1ba4fdc2ee90a9239a47ec47385cf21ca10ac290819b09e605ec7c68253008210dc80d823505ee20cc16a8439064a33fc671854d04d10c962238ba719a6323c1928cde888f15343e28269174510e64fb89a10f8a27ea21bc31f07b244e20bdc5cf02e605ec0bc957711de406c4fb89f113f650d47b2442b8a42437487285cf08561864ace83ed086e0a5c9608a950ffe15e421c87c303de111c0b9817b02f255dc22d82f7203627c44fd82d50a9216f2223c2970a421864ace84390f860c8c96e426984d2133449b8e868873446489d825a886f10ac24d809688574c9c4c04423808a2cdc2c48b30882f096c0278e988823483493f440d85e608fc166440b863654ec20c43d587fa0eda1e9c11513e50e5e0f9820711910d0608a896e860f44640278d8c85bb4cd421585d9080655945d98167072e0774442412987aa043c094830708ae0d0419d860116560b740fa81f7093e12c4486842682530f5409c83d302520d2624b8da08253115c1a0833b033e04a42ec840b08c60cec09485d906922bd2205c9991312262c16d915e87a709b409c810f07a6217420581c712ea118c54b440b87d2434450c846319d10f4e1ea89f5021e0f4c2058463119e0dfc598440b8f620dfc4c943d59b7a41bc300853507d2540458743d399ce118c50b43c996a218f46da43c1894e2aba1ded4dd03a6123437842218436293c1de81471eb1086e20b8a710442086c77c43bd949e4d721ddc1b11e1e050c0a78f5f1caa3ae48fc43b99e8a38cc0a28ef2876f118479843b58c3252d21d4cba51a6d0cc6198831e874b11642c343a3821e132c1d1809712ca0e8e1d283a3074f0bfc13643018ffe0fb442583dd0f2e0c021d2c3a50272273c61c89fe874b0e8c1d28a230c02132ca698971125e51aa1d2c4cb13fe25d44618f6b28d50e8e09c915f0eb618dca2983a30bca502450c43a38272457c3ad863728a6280c09c84a922be1d4c83894a7132a30e44ea8a2312f50ca6194842e873f1c8c2984341868200421cdc5cf066d00f6027803c87331b9c2e2438386f6074a1c0c37b23e902beab280ae84a74f3c129437f867621da082c105027d04662f3811886fb3a745d4426f80fe09ba11dc0bf04750dde2a6886086bb0a5c531434d925630ba0cac47703290c7605b831c869337941e28ada867f11d441f847d05850cd627f85df0ae655b409b835d0bf90c96a628626864708fc7a085b6832314b44a5956503210bfe17f92c107da212c3ff83c729be0c061e38b5885ff26ec2b994c705860d8471f42fd858626ea17dc4f525a50b1e16a841a854b48d48ff40678dc21bfc033429f86d64712146c8ad0a750a0e196930c84ff0ffc359427985222f42135cf671cd2051478c426994d23b52132d0e519b5098e2a981f30a264b7c159425f85761a9c38b40c3822a030c9b4425d9d163b8a11ec207001208ce9e88ae8841b15f43b141f1812e29220e9cb0b29c506d60f98a1a80031214000897d0902230c22b8481090a000451681b508ee28444fc8a29099e1c348388f73146106d600084850902284423b89f9094e2812000c1d3036a26b40da81d308ae11dc4fb85e903e2286409c86030eaa1a7c19d87b7055225ec24f840f041a07bc1598995021a1474000420d926200420f8c1b503a6004c4e041d3827207c423b896f03e2074c3e5897083e3120446141d78ad61fda0e9c481036a283c0e98a090f4615ac3fb897283a7120423b89ef0bd2115c09c86030eaa1c6450681b5141e4b640f783e30a8106d624081b5142612040da8a0d08ae11dc4f7938f0ea641c45a589fc836b11dc22b81b50f2a1e6409c86090eb635ec3ae41b588ae04e42f486030eba1c4c2408477286a133a0d9ca0913e2549450e41ada31a43cc04b41a5812e25920d1c4991bc1067e19d849710e2120402c8328833b078c8848254833722cc97782f6833300a400b891c83271e5c1364191a28616da0c4ccef199e0dec628416d892e11d4274415f9d6228a209bd2f30a3104d610c8df2824f3aec76082171bf5048616682d1055a55fa08cc5ed0be63402081c0bf0182168a080cb5d042e2d8a07cc2e505ed00e615f803881eb29ac85540ab83ba02aa06fd4af21ae371a06ccc4d1b6d03460f9898e815f1e5c16640ad8c36173416640ab847a4a549f3403980720022054c57d04fd029e24f877a812741d49ec408d9f6243fa044c23705c60b42043c05301fa05bc08f407b840e002203cc48507b101d67828f11042e383a033c3f7015d018652e858314b1)) (q (ReplayFast.packedGroup 6 0xbc00e88a5027e0284704807511de000c30e8271031a0efc3df826e82030bdc22993d10246041c0298431008a06649358373114a04048d7813e82033b74080843d086a3b9a123c4e5037504d60dd84e5026908962a6900e826b04d417b80f107d204cc86e85d305990666091900b10d6383c9ad8f10826b425c174819907b60fac3cb4127824e04d46f8821f1d6904d61128134837706ec274895100a610c486e85d315b5086e1b68209a276465a022c6b527a20112101c2190fe906ee4a680530862425c17781bb1b42086c1018309042a44143e14203a12e06ec10d90dd04f60bbc0298431040625341b9832d0411086e1b691a3232d08260298431227214541cb88ba837725340dd8397041106ee029894d0862080c198821b0376071c038836d2346460c1f484df056a07cc7808a19142a15341304209a12e014c4a6843104060bbc198833905d622ec8e681fb04a6091c104854e867300c400e831f041e426c45d4331a12e0bbc4a6805308620854184801d063e426c3e14309929a014c21883088437071c84b82ef129a28bc3d28747041e1f0a0ddc0530862080c4a681bb042a086c184c3db06bd086e84b801d063e426c11042158422033448a41bb8392071c84b82ef00a610c4101894d020e06ec88c9483014220f445d41bb8376253484b821b038e0bbc029843104060854129c0530862253408391a3086d08561298053117601c415a81f31e0208540988a56842b3b8410a8ede856b3b74146886b1e02081c1ef421b838e014c218820303f606ec9de821a84cb3ccc7ba81431f41086e4548edc840722ccab984e8820f0f84083820304ca07ea101d1c5020e30ac18482030662086c1f1909727a20ba402993bd08623ecc0a083391e063f2c7d68f53056a0a3210dc10718560c24101805304360ce62118964866315c4935421b9d2622a478b82231e69052e8508f012072196c7b2886a820f0c242ba81070296086c0298431212e437419885cf0bf20cdc89c92bd241a0ebc19c80331d3207741cdc2e90a9d086e02984312232468c8d08417073643720a5c57518560c241018053212e086c88c825904b624140f182ef01d201dc8cb843921ba17e421884bf073a0d9c223943516d20eec0a54447a01621ac8504439a1ba17e4223421b8aea30ac184820300a610c425f926b043510ae0f193d104a9086e02990dd0bf2086c78083bb0a9221aa10dc5f900a610c4215821b03e64f440f280748857014c2188f051e0650d4211c45d08c2012a1ddc4311e020a348b181f30bee0aa427792d90e2e2a0c3184309840630ac0914203a7a61ab20aace2702aa3d2a0b7c3bb1f21054e9e99336828f04fc54a80191a1d02961288308813f260c1084053a38a080c84b816f21ca02940298a53040e108c906813f279e1d1c04f842b11de051c1778152885705bc872896e813f080c0b790e5014a014c0f78a53040e108c906813f03f64f3c3a3945b1c063c3c76f86a1029a1ca44f8809f09f61242211c1ef00e2294c10383df152d080e872820280a705bc872805315310f7e2a4868c80a705bc8728053014a294c54b85491476002c4828a9c814b43742e783df21ca4d4c05243df82de43941ef8a3a87f30fa425143dfa1ca05bc4b79097279e05bc1e8812321ca0f7c17788b32346116a1efd0dd0b9e15cc28b832d03ee0f44ab6816f024643941cd88ef25de1f021d8c54d040e403a1cdc5730b9e0e7475e91a101160bdc80d82c92aed09961cd90dc814b05bc51d405382de446405280530426083c9e7821127a2006c05c8264814b4374ad785cf066e02942b983b080a744640b780530e8e48348a0947f21ca04fc1f1845b013f27cc4f885490845014e88c90e502de0fe404f842b0696014c1ef442ba1ca05bc84b812312de088647782ef0441027e09f8141003202dc04f83ab020d0fe688c816f07f2015c6d787c287f3425c88c90e502de0fe417787c287f324ec1fc9138884726844f989f1001627da1fcc02f027e23bc4b7406580ca563a10dc21b0426083c10882532376006c7d54397842648dc6d3415382a626fa146c967022a2942132c09f237602820a3ce5502a2051c71688b31c2d080e54c816f840647140b790e513e633d41468c8b022a0fa413284670efa333a192c1f306360acc35086a30e3a1e1a146c203238a05bc8728e5b165d088611088508407522c101816f21ba17e467a8cf113e60a2c672855303e633bc8e38cf485170f4442f8c8b19b6333c134c1150515080e0b790dd0bf22cba0bdce8f1cb905be0bd842b21ba43942e9898904d244645998b3715c215343e282d5059e0584101816b02de1e7a134c28d212e05ec87290dd0a420c9416f826905de1f0c97d8422864b425c21589890a420c9417788b308b64bec9e780451666160c59b432582fa49144774269851a1d8486e85cf0ba61744872817b0856148498b82df07f24f447d994ed01e21a6c0f6826907c2126c2c8839684d310ac290817b29da114c87293d121ba1744952931f29c20c9413443f987f21f0a1cbd451227212d4a0990690a310b7e0fd901f05be49fa146d14f02f655c404b414b9e6a3bac0a58ef682f710ac29090970bba05ec88c825321ca0e7486e85d10b9e239c8a79571064209a41cb843905de03a48d0818502fa01dc84c9353097e0ed400e8389088e) (q (ReplayFast.packedGroup 6 0x30d45f28c23182615ec2a2806c824f08fc1cd405da7ae041c23b948b00ba422416182f901de1d2202ec85500ba4f5c85b823f0581041e95a810184da29ca02ec101256a47649eb805d020304048ec8855128611dc14b82950eca0d5c1b94101a11218649eb91d9032a11dc12a825b0426482ca458e5e806700cc3c1956081d75594050c199006501c608f954b0c3207f431c405d8a8229ca02bca6915de0552029c4f1012d01460de82f6809f365c30d404182f20be201fc42f00a222d201ecadf08023402011c2c30033471401e909700a600640278041084610c401f839d020e03ac17780e9262a1a6410d802302de12fc132805d15f2015c10384ad11c1008e01f909701d603a402980190082013c211821b05d2543434c931523420bbc01e8431073a01c4083810104ca0d9c58b80050046028432d8f01207221ac2a29042820310c495440eb80a6041c00c803d08624aa401f80eb2132006c1078053003201040278423227600f4218839d145610c41b3805d10b103ae075803e807b00fc01e810107da426400d820f00a600640278041084610c41b381270a9212fc0f29048824f425c01f90990036083c0298019009e0104211803d024e10c41ce8765097e2be413282ef145500f601f856b007904060298019009e01042118431007e0e7408081311eed00f601e926a820300fc0808127860e07ea080c0530032013c0208423007e446448283051fad010601f911900e2013c02083ed0eca01dc89d821b120a03444c789910a920f7c7eb8fcd1e0e081c8dc4041807e01041b680eb0411010602080b3816615242a68a18816728542a98a208083013c00c810700a6015c0208a1513c627440f9831b08b23f5c822831f07b101060208a1901662782020c1f30be610c44d4804128f20aa410387930f1e279c38b871f0e321c8c3898741110e14c421986ae816711643858a1c80af012c1fa80571a5a319c50581f3022a102a02bc5f3008228245dd93d9055204c41038cf2808317cc1fa843103e651e438f86e727b226a41548886807f00fc0278019020e014c21890970082015c21b87c31b5a040414792a9254a48241e18373062e46bca0982210166052cab38b690f8d02ce5048a0f14260f345054041807e0064083804100af4034108404180a610c40838019007e02cc6d6813521ba013c3e1805705be4414962901f0e9a44e409f877503aa07741b0900d255255f4acb821d2412049c0a5804102a60e2408b81112002404492e8ea2826b02cc00c804f212e263402b8397012e04040918220816743742e7803f009e00640838053086215cc9a9956d239a145c9e7810101660d8480692a9241204d40a589a5141e284c50582070b0608920a5c45913c627ac256900a826b04d40a9814b1836416a0a9c9791c45052e10f8873041504d68258ffb043e39e2093c9e713c627ac5b6854d095a417a082c4ad13d5040601f8019020e014c21881410336032c95240b380a600640278423007e10c4123812302ee12fc534805d04163a0a02ec58d0a9a2be202bc04f00a610c49e7901f027e49fc123403f807e43742e7856b026e49ac2e983ed07ba015c17f803e80af45d4057403f809e041c0298431212e02cc8d7813f282610dc02b803100560c0c10787c3048e0bbc149829701a212dc3b4805d1dba049c01f810080af425c083804f0166014c2188437235e504c09f83450036005c01a8057041e24143e1824705de0a4c06884b700ba0d84080ce7b030e23f453d40b3a12e014c2188107009e43742e9843722720dcc018813506ba1f0a02ec9211c8a087c7d6404f80ba054c027405d80ba013c24f90dd083a174c2e785f904f60c847058101223201dc34c90bb065602cc40492c702f61e4416481ec8203017486e85f9065604041cb87c28203013c24f841d1c16437413d85cf0ba6017400c8107212e1774177814b01e216d43b083f129da1e4412181ec80bb013c24f805d27a606ec213405d809e054c18f810700ba47140fe81db03ba0754027849f0bba07ec0f78053086235cc00c90dd083a178c13d83211cb645b4126836d00824aa42cc810d062e10c41c48101020a250480a8e871fd21942082c4310b1a2be460d81e504c6143c154858300b504065b48e56809f04040829119009e46841e88e990e8e0ca420e84288333077c0ee946f218104160808105042a0f4402990dd0bf24f3c218920d027e0664123d09711de0bbc22d42158e8e10940ddc5152399041602984310fae0412080c053020209f432e914f086204168e291388203425c08082e9067a041408f80ff01fa0b3a082c36d212e04040a58053238a0f441748105044206664ba897112ee231c4b341058862491408282ce831b10c46da84ad0781052e8e293d08203040400c90dd0bf234f209ad1c5042904061b687c2808b1fc470589550851008e09182b4803306ec26c81bb0c3204d49358053086201141ce911900e2125c24d8123129a041c00c80c9016e07041088077213200741f4836724120e240a582b501423c0443588a50a92008a050c26104323c3c21a8b5c803343742e981bb008a0f6c1f59099002e0064abf80758f2e0b3a022c1bb09b2091c09a81bb092e126c30c894d0996425c1f483db07d601141748e8f0f850116091810700a610c417b93d108a604041af84b7008a) (ReplayFast.packedGroup 6 0x270c502815f010227a405580fd2a721cda07ec3f7038e126c98291510e621cd425286e30e0a379422b88ca8157281404089e907c2057c1f48a2d1386275c5148f2b094a476c91a8a308103028419d83e9145a0f844a1808081430f8405080ab062e03fa055c0a11386071c24d83e113ae28140af80ab0302023c1ca89970daa009c37e89f914de4182055c3e1140a02844e181c713ae28a40ad8abb07c2057c50289d7145241f424983fd094a05b44fc40a18142043450d89c3038e126c1f089d7145227a418d80ab011e06040ad8a052ade437ca9740ab81420f8450d89d713d20c6c08689d7140a057c8a6956e814328a450d89c3038e126c1f089d72ae205fc047815b132e02ac4f48a0502be0282055c9c30936071c0bf815b2ae2023c1f08027107627e451489d7140a057c1fe8395248241f2050c31b24d254ba036c9c301fa01b408680a10aea041c7d885e10155041e04e9570814325f405087170dfa275c036810d01fa270c514849b038e55c40bf825102b628148fd952f13d101b60f7806d01421c84352945b135d01b64e180fd12fa12640e3806d245102860508a1b145207bc947831713ae4f1c4f480ff92860fa40408a2c81fb02840fd40ab8c36445424b8fb08143265c2ef8573222a25f2043c54928f102160339256810700041a5408193f228a451889d7140a057c53782a480ff0c6c1f189d680fb20dc805873680db446c091809d2ad50156257858f24bd000e001805500da000c2f285eb109101b6302813900050156036875503fe021c02a891f0eaa1bfc0018081010a01f400980fd11bd01f63aa86ff03fe000c00980810106237c48d94d3110641f42df92ca80ab1d540ff86d7014201fc00182970c0201f402a407f800615aca5080ff00fe02ac008407f8bbe15ac30d8003294204e4042807f07563b4207fc0030272021404190128143203c2b9808500fe020c3ef8a23111e25241ca8567062e13d4050408780da1d5407f80030026246c043875501fe1d5436b808500fe0e4c3ee8a23111903fe0ff80850106496c2b385bf0dfe0204042849511f1021e3aa880b03fe020c042925b103501b61368003800601b43e44071890212c2001c06d10de01b4043800280bb045402540038fd630aca4d805d00fe01c4001808501063b0c42382c91d96041c9998eb310ea047c76784bf01fe1e2a08fc08500fe18741e38ed2820f017403f8085108e05842628ecf10ea214c254885681ff021403f814302a23ab42228ecc80e303fc02e884702e201c207fc05d01fe0e1c06583cb07120c2c0838181093e5142083c171264e215c08f810681ff4ccc1c340fda44a229a02ec0fd013a0204042805d1cb621d409380ff1106220443e92530e061ccc919888c81ff03fc42d41278ade0204042808329423dfc122926b06d64d1a07fc081010a01fc07f88d90096489418d926881ff214c040808500fe494c38186db0e660e54919831b1161017604e805d0102021448b88f9112e049c91c80270daa501445e405d90d2027442b808501fe0204042807f0726017436a955b11d1049e040808500fe23e446a8393248245a208fc87510d2021403f839300ba1b5437e88cc820f0214447889701ff2234970887c81fb05cc038c5dd0f5e186a036c06d00e203ae2438018810f1ebc9fb40718fc6253c40a807105aa01b424d808501060b941718961108617c49fe8959271217343c4407180da126c0e3808312c220549218da112b2248c2a981f30aa2253a036c06d00e21eec036807111e602040428083010e22dc3f1896124a61c0c39988c312b2496c4a74087822a119c928407180e21ebc04380eb0f2647ec3bc40eb810e0064042848508fe226c0e9882681434c343d54087810a020491287030db61c0437185dd00fe189c3bc8e5307261e32038c01900e211fc46040718f3a01c444f87d30f5e47ea038c5dd010a01fc9ec86e50db61f4c729839310f901b648888d9122e006422b883100da231423c804b24e61e82036c01908ae020425988070f410176042807f01064f82022c0511059009e29c80272a96017419e80eb023e03f407f91ed00da0114009873700760cac18b85e105824e243bb822d1b920b5401480130e6e1c5c6579372805341c439686212a2a35b2013c02701d6017419e832b00e200a405040718c3247b40368045002603ac02e833b23b201c412d8e9715d501c614b8086805300b402e833b067a07f2013c0eb00ba0cf419d8029004e01c2075ce5b23da01b4022801300ba0cec043cdc90b320b0c640404580da47b417e805d067601b48f6833d065611dc8ec83ff008a021caa583210c3221e44ba81390a822ac4235810709e61e0c90680ea820f049c81e40878b3201b48f6805d067647642f08425010e0b0c0db90411b9247940344087808a47b402e833b23b221e402e8087008a01b419e832b08ee47641ff85e1020e052c3c880bd083e13ca0a5c1e100d104d68bb825a820f021c2e9811b00da47b402e833d0656559401982c306220be2043c05d23da0cec02291d9010e21e2022c05d00da0cf423b83ff25b6125c6d988f7020e047c02280270112110a083c33f00d9021e3a3854080db017419d806d040215bc19e832b08ee0ffc083832104fe046c3c1823900663094043827880db017419d91ed062e47641368c310e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x17746778135026633940f992d90e322a643a0829d18a2514c67888c31916333c2c9863a8267049c1e88c8b024e33d466d801908ae04cc6678189287d04d607581268267049c2ee8e531531049e39b812700263392093cb2f024e336c2ef8573222a2a62093c12719ca04cc597857323f62a62099c737191611940938ce5165e0df454c8a23002207bc1e99026824f043c39b411f87f24c9a063c26d17ea2fdc5b590e517ce17dc063811f129a2fbc093876f0c3e12cc5f44127824e2fcc3948da317e1047e063826d17ea2fdc8728be7009612b4754876f0ee218dc389811f08ae133a08fc12717e64714a2e8bee818f2fdc0938bf30afa2fc2005cbed00162fbc4a680c7001647145f740c796d6012c23f811f1365002e5f68b6b024e2fcc15485450bea081c00581f3010e221c063871708760e7a093c3e917ee012c09384a917d1049e5f88bf7024e2fbca5c83e31ccd049e1f48bf1024e04be1368bf4824f2fdc02591c508ae43945f384ad0ad21bfc8728be707c62f848ff8be8823f2f9c1548be9077a13bc5f84107894e0eda07fcc9b0afa327207ec5d9054e4bd421640f587c211a2001c00323a1039e00186ae81c3000c19340df8006448a06ac0030c5902c600180b081a7000c8b940b3800618aa00ec01d1bb90296778804081230c6c0f983250b82170c288944b083102369e7842a81070a0413a82f080f3081c06f40778a92143a032c31707490136241801880934adc58c403f845a1f4201bc03f1a5600dc5dc82a9007e34ac22b847f090e121466b8d0d140e328499d85f70262045495986e90ce61aa435281590576085c159403f968a04e4557803f1a2e012465085730bbe18046928c15222a343423286090eb618dc0268cd700ca34a42d4959b0af21f3c68f4065852e106c0fc893c809b1d5437085df0ae644545788d0c809300fc68b88fb10560dfc0138d1f1a1a335c6c7875b0c6e2abc0eb8d292b36349201fc013182900de00c8c14803b039c6cb401b8f0a446400382f9052a00dc03b90990036005c00e804d009218642ba818500d200fc7d8808d1dfa3c740f9838918e20e3c790403f86e200fa024d11905f20a5484c804d00ee00dc1478007137609641b8806500f2024408a808306964634034804881233e740a8903c810705d471740799e4e3bf410c81e30011019600389bb008201a41f0812f010601947938f230aae07a2032c65b1e02155c4834037852a468403b9346800f26ec30792f10032173c003803705f24f4414a800900ca2c948d0909926a6013410c80b31f0e3d440a18efc80cb000c4dd92f10c1e17ec003803705f20a5474593d100120064448821f0266092c7188df71c361664133818b01aa39dc1b2836b1cde18cc7364037a5e200d41198839000e00d497889bb0b3208cc00480370a4a087c73b4037a5e2183c2fd8035000e3a2c1198009006e2f4c67a8a25043e4dba01bc60f0032001c01a8065049a177430d84e3215217ec74585cf25e226ec2cc82ed046600dc00f80792036108411a86532aed01e600c848509c6177418f84211e3621ac4738b69071201e49b089b91d8e2672032d2f10466224201bd11925e208cc448824b1071001e00c8007006e038403280910342139c0e64091806e4bc401a823305e6092c4484065806e00d49788233000e17740528890806f000c97880350466002407e8e75000e183c2fd8e8b1ee200644dd8ec9006e034c41c828f05da40b4a8681970c2603d40de8091104619241d9806481eb42c42d0836501e900d61b88018800f183c2fd8e8b1ee20be47ce82950316001c88c90991d9200d40268f2702864872003d2f105f24f447ce80070c1e17ec74589bb01fa2dcc10389b1135a160c5ad40fd81fa4bc4119860f0ba617ec4dd8e8b01fe2dcc176840d112103fe5128a21143e15f45ad40fda5e208cc41c40ab8156325a063cfb9040e097a055cc9b0aa607cc8e38ca081530f1477440a181920b940b080f902fe0604755929f05a1023e17184428103126c83c92d51bca254425d83ef205101fe56a8ad10afa2b62020ca2900fe275c0208a2d0102284450293d5146101060208081118625f203fc04129a601fc047897c80ff01fc50d85531459023e03f8a1b145a28c451480a9132d01fe4be8a23132d01064be8997008201fc511815e80ff01041ba89c30f7a023c250809d240e031c0de807f045a0c4c981407f811e0274250804106ea481c06381b100fe28b450d8081142228a45028a3119224ce4269408f82be010203fc9c300820dd40af82970ade128404e8687240e04d4a064041811e28b4020822d132e27a451480a11436489c0f987310e2a01fc94740a193861ef4180408f8082265c4be8a29045a028450d8a23011d02869ed9226811f28a42d2822d13ae023c39b8af30aca028439a85530dba286c1c88573287102869308564811f13d42bd854d218d010602081b5010228444e18997008207bc7508a2d145227a43de857304b2023c4be8a2313ae0e4c36c86d50dc61cb498282b111ca1cdc19a89f88083265c050897d1452270c0408a1100820a5c5168a3125c22812020c9c3058615cc2ef82570082186a050c9971452286c4e1897d05860284516855315e625a2050c56f1d420a5c9b88e3704ae05ac860408192fa01b605083e9145a0f844eb806d1452) (ReplayFast.packedGroup 6 0xdc07d8d151a4602b409b8d26815b2edc5a180fb1a2a03b4631806f1cb6327c9e387210d4a02b4a2d41379c8e471a09ac1c71bca042e050918881f7003c5a1806f001a349c69180370ae6445468588f501f6514c39f90711ee6335408583350e6d042e01b8b43001a349c69180fb28a61d0c38d8da3176d03ee0078b4300de00346938d23006e15f42b991151a1623d42a68737066a561c9868cd500ca327a079c1bd289d03b6007829d00dd03a65d7802f1769038e00781a281b33a2c7b740bf999a00bc669406f947a299c0378aad0032115c01b80d9155615bc05f87ff154615e43b1847f152503660378aad14ce25c451e80d9154a006422b8a550552121431280aa81b329540178573155600dc554857d01ae1664553808d0761035e2b980d1984e0062037caa9147a01bc552800d155600dc52a85eb02722a2430240c98a9637a2056c1150081013e09c925e801f054c007401da7de012a007c04f001e0dc46ee804f0b8e17742f085cb0a6a10c400e93ad01f60d9c228400f87d2013c2ef85c90b8e17741b38ddf01a2013c6ef800f1ba6500c1118db680e73084661404f82a635d46ef800f044e374a007c9db001d010e3768d88801f003c0a981391bbd003e0218163001e0bbc0de80c8801f003c118815300e5003e02181630bba0104078800f02a6006c17a81ab0159010e2ee80f10bbe010c626823102b2033c02781b7026d013e1ac83c72945010e2ee804101e2185c2ef85e10c2a035c11881590546010c1778ddf1b6e38bc906810a8087056406b82310bba010407880430c2e177c2f08615019e03640dc920d227649fcab5813d02be3ec402740d98bbe17746df81b706b20014a5140d781e2177c0fd800f06aa0a4c73d40d18a7e06da007c5df0b92171c2ee8fb329da0a840aa800f036d02b60748d9a80e7177c2ee81fb01b1013e6b881491b29010e2ef807303f6038ca768fb30bba0b0c6db80d1008604d46ba827501ae013c0768da48087010c2e4912f045d01ce02185c900e64c54117407382960ecc065804306b601cc056828f13b6148421885dd058601046ec8d75069e1b1433c804f1b4a0bb46ea80f309a24ea2079ceb90276367407991e0809f185c30a814f0292013c3448d9a829701cc0568295051e276c2ee87b9058601046ba80c9037a0bd46d291ef0292366a064c6170bbe17742f0861502460542039c043015a004c0b280690bba052c0f18073058603220b2c0430e8a052e2e4822e821749fc08a804e81c7177c11881fb0bba054c6ef8db702723132056c0ad029608c430a80430b9209dc071810b045d02b60a582311266010c30b85c90c2a02b40f1939f28d9052e2ee814a82c738744af415f8bbe17742f08c791b2505662e6827704e60b32064c6170bbe178430a8f010246013a021c0430bbe17740db80c9008604da0aac5df0bba314a09bc5dd0b3237246f540e99aea05246d240c9808604e42cc8deb050e03240748d611aba040e2f283a081d3177c08787d91a9503262ef80c90b1215ec0878d58819b0fec56740c98bbe043c35b8d50808708c4021801f0206203440e88050b1237aa021c13701d2185c30a8043019203346c3869b04ee02b2066c0cd078a1cf49d440c9826e03a439c8371008604dc21885c70bba172c1b3844b078a0a6c15f801c8087032c06481370c2e177c2ee85e10c2a054c85e91612232013c0218c7882a71774161415198f2013a0a5c5df03f60d541368c4c826f08c49e881358bba177c0fd82c31aea36dc10b8008810b119c254808482671cc408fc3f72a610306290823c817f00642ee84e0817b081c789403f83d615f48689085050e00fa045d1f120c2323a03ec44116ed00e63a681450f6a09aa017d4f30266003458a402b831a36d431e8aa0802f0064a6d400daada0bfc1f485df001a005c09a800d1fce00ac2ef83e905fe55b400b8573066a0f1432b894b0b6d00ae1f4800d00563f9caaf402b801a0fa42ef82ff2ada04d400bc08b002e00ac05f807d017a0304263400d8072003401c811f25c60cd409b8237029600bc425414ba5c607dc17f85730f0606442a741378072047c97183350ae60c8c97182ff184a04d6156884a823f07dcab682ff0bbe0a4411f8c250bb2174c2eb94fb00fa0c0c22a859b0f5901f661285d70ba61fa42a780bd05cd00e62b98039026e53ec28c832d00fa44240f1854e80fb01f401c83e911c637042ef84a3271101f601c94fb00fa047c2fc91c506c614fa08fc57329f60cb409b82ff1d3e1e0c425816305a608dcab682e107ba0fa408f80b703260afc5e184891819047e17f82e680fb00e4a7d832d0ae604dc28c82ff00fa3a7c425878302c60c8c169407d807253ec19688e31b8215cc09b956d05fe0fa409a852d16420d7c90d827905ce02f43c1811f00f904d6a7d832d0ae604dca8687770a9e212c11b81651cf500e62b985d709fe00e41668323026a0e9c17f87671aee047c53941358bae00e416795651ff900e601c80cb019a175cab28e7a82670fa41e883e3094500e62eb84ff0b9e177ca9f803880fb252cab280b70326373403e403989fe175c4a595650b9e0bfc2b985b7053220640c98b390071049e5ff89f3026633940938cf5165e0a2c54c4133824e00640998485191504ce09989f3022a154c0488cf107c63142099c12719ea)) (q (ReplayFast.packedGroup 6 0x1d4c838800b26f615f40878ac080a7011c0878ab0808f09b4023804301e9011e04b810f027202248af875d0e26011c697800b0952014c658802708bd014e23284ce808f002c09c808922be1d4c83885e504da043c023860100a634c460e8803050e0b1a029c10f027202248af875320e21d54136804726f6503c2be82d500a6019c0348c6f015207f4a9685d90b7232ca033c10f00ce02b4659408984da011c0878d551ab202cc0218d3500162f2c86687550dfe022403380ad196d02260878d3518e602c404440b3821e2d52044c15f19d9011e023849b02a2054c087846915f5011e08780970112054c1368e5b052e002c06e8bcb124e35546398cb70bd611941fb86070eaa1b8437f90572206476ca9780f7008e0c64255815d0cf602cc27e924c81bb09b409c8601058e503a054c757021e12a416d94c12aa602a40138c4f06f6339a054ccb106f630fa044c1530272043c69a915f0eaa07fc37f88ff1a5e025c63280a91cb6012c005952f23b60dec0ad81e5290a022469685071cf502a60878c16813b25748cf406788ca019a042cbdb17ae4f545c5407384ae0b240be4043960a010a036ccc3188e01cc08940438086446451795708087010c07588a080870a3c14a92d5038e126c01b824f0302010c0548de48087126c0e38037049e0604005815b2ae2093414b80eb01c6115c23d8481113201a40368005010a010c6a740859c5e35a48c58e4a808707bc03481f3000b2b0c61180dd16a634cc020800b000a356c0138085196a0d3408a8e7121e100165a98d5319d6002c0028ac31846356c49284a1013a054c0798d570afa1ff40ad808907c900164328ceb000a34cc6118d5b10f23b9438286ff0ee21c3c56191571cb60b5402184d4800b308c0028ac2817300c405c823a81bb2d4c002c49b038e00dc05081511aae354c6ad857d222e2f2415482d50d5617c4401876f0c6e2284492828705d2093400285ab04323f22042ccb5010a2b0a069c47f003102c6218813902c62f2c4938c730bd605ac30187550eb61d7437086ff0c6e1c4c2d485af099e135c3ec857f0b0212940c780dd1bce034c0588cb70cf21c2425c90e9237e54ba0b5c46b1439058e0b1857d027241cc0b2c4a90015058e23583a282bf002c0f291fe810f40c4817848b1f0100866008087004200bc5fe8af50ade057c5f18a650292396c0058bfb018e0dec18d8c070952543ca5c8457238a049a010cc01180e058c5fe8c030042154c3a0945282c729946008c0302be2f8c0b18bfb00164f54603416395ea15cc9fb808682bf2bd40aa8a64810f09b460240218e320084043812680431b8434f81f3004230142fc90dd0c1a115c06389b5296204542e182b2804307cc38c855525b23002007c00f0041056600793ba82ab003c4734153801e15b20a8c00f2711052e00781e6827b003c9974137801e0c3a07fc00f212903b600785da815b393405640e98bee36aa06cc00f1ca502b6007829d240215c42ba80ad017f043c52040ada40215d452440ab858640fa049c1f3163901be08a806b8d2e409a01bc00f0c35004e7868a5c8017004c87280370026002c28483d100d6006424380ab017e01bc2be8cd080df004c0058509006e0f44035806f0032121c05580bf1742115c0498b2901ae334415b828a8157004c00c8457012602ac3b180130032115c049806f00962eb40568d0501b213d468340d987ea0e649ec40ad81ae025a055c013005e02ac684857d1a0d02ae009801908ae12b471d84ad002600bc28480ab015a160c0748c9d0efe434a056cbb121ce3262055c5790bde004c0179425068e10fc07f4093802600bc4fe89ed14060834500406b8026002c1e8803717f2031c0358c0901261f844db4093802600bc60880370afa303a035c013001601bc42f8af68017004c0058487212e002c009848700320af2005c013001600642428457006e01ac5d68ba113462e4425690ed267501ae009800b0032121422b80ad006e0aa403589ed190a045404886f318960f8c669406b801e0aa4037806b28c212b4a0e8115053a0c9462d406b8be2004c00c8457097e01ac02589fd0262024a035c0130032115c035800f2a3e17c4154806f053a272c18d922b09de2802035c00f0552004c00c806f13ba04c431a80d905aa0a7430580ab028e07cc7aa81fb00d60a5c2b792430ffe38dc02887cc801700dc25f801300de2fe46048b6f095a26dc230813121b2002c24f84851ae63dd2056c0370026302c6668019090e12144ff8d03192e547c5d740ab81563272009c0ad002609b2038c5b900e1004e0568013027a04dc03780ed012e0fa45a040ed81da04de2b9806f026e05260079114826f02b401b813922be1d4c838813700de288c00881f703ea15cc2f2814911b6341cac888031a0a0b54141879a829302b401b813922be1d6c31b813728a6052436881292975052609b80ad006e04e48af875b0c6e514ca7b8d1911d60cd209bc00f015a0bfc0378a23002207bc2b980370bca348488a8d09126a32742328136827b003c056803700de04f424d81c7167604e468890d12712344a09ec0ad006e179409e8d1325ae155c3ad863728a6344209ec00f1a0602b401b85e500de15b44618069192e07bc2328d11026f409c08a83a281f7516c08a8465040903b60568139167d02b607d8d1503e6) (ReplayFast.packedGroup 6 0x37617e810100b20374169817b0132073a062c2ad018905ee00682ab03f9059e005816702ba00f48e5407382aa03ba02cc07300b2090416480dd05fa003400280ef030205f424f810d01ee024406340738592037446b80ee807700ec7b4405985fa0404006823901ba15bc02c82fd0ade067415f8b0c80b309140fe805900e505e62b7814901df0bf408040dd87d2068417e80ef03a1021614b856f07ba537c92180510cb21f42028c03700a205e43e692dc807f00fc06e400180020212036c00100d90016000800482ef00040f840a58002029203fc00100fd01060008040807b000401e4029800200a2012c001004905d6000873682e70004626416f800214ca0b6c001149105ae0008c6882cf000441b416380023ec20afc0011b91057600083e682730004a6a413580021f92096c00119f904a60008ce08227000461a410f8002311a081c001171503f60008b1281f7000462b40f780022f9207ac00118fd03ce0008c6a81db000453e40e180022ae206fc00115a903760008c3081b700045bd40cd80022d9205fc001160502e60008b668167000440b40b180023512055c001186d02a60008d6e813b0004641408980023402037c0011a9101ae0008bde80d30004665406780022bb2030c00117b5017e0008ad880ab000459a405380022a7a027c00114bd011e0008a8e808b0004663403f8002002c01f8045008635046b6940b008e01041348cc3004e0f5467c404780022f5a022c00115a100fe0008b60805700045b28b610afa2d9a009c56f006e4b043cb82f7008a200413c40118952012a000c01304da00fc02381390c020cec056801103de015402982ff004e17fc25e87550d3e017c0008ad3159a02cc56b40018056002c09c84bd0ea61bac3aa869f025202b400881ef0676013c030945b021a0b7400088131536167c54e405f893e03f4ab2851d081e1f6c0764053807e025c02a8047002602b4008833b007e02a42b593751ef2014a02ac047002602b4008803f02721804415805f00aa0f2425f80aa80ab00fc02380131056025a009c03f00ce012c023801300aa15cc09c8069025218243aa86e1019250e420940698026011c0fc805480cf011c01f801300aa01a409c806b22be1d4c83880b90272011c01f826d00260154035915f0eaa1bfc37080690ae60bfc0fc9443261a04a418b800b0b1a29d4033406b80d215cc09c81f928864c3409483170c121d5436b86e1105e5264005406980d207e4094406982725364302875d0e261d5437081f900d2012c662941d099d01a6044800a80ab00fc02a80971489015609c805522be1d6c31b803f013a514c59e405f9e9a076c3454055807e28da009c0b1008e004c511801103de04e401f800d097a1d5434f806900be0154a2d812d00d5015601f8069008e02c40068139097a004c511801103de017c03787530d4e1d6c34787552a360abc08b811101921d2c27b84f9017e2f5469f89471ad6081c8718055045208ac16c82d701b6037a05fc03f00d2011c058800d027212f40098a23002207bc02f806f2a360abc3aa80c90e96044408b81150eb618dc05f94f71a8502fe09c84bd0eaa1b842328413017e222c07040bf8eb618dc2d482050b06254a037c7550d3e04e45e68d5d18ea34dc49680fa80bf04e425e875b0e521d54a8d805f017e11940379027055e03249c28a2081930fdc00540bf9a7245248288bc080bf12f43ad863700be2e942d4405f897a1d4c838875b0c6e566c02f80b982ca529a02fc465097a1d74389875b0c6e1d5449f806f01cd004e09c803f008e02c400684bd0ea641c43ad872900be004c0598acd294e059455940b3ab223644530405f8272011c058800d097a1d6c3948599158e033402f40b1807e025c04e80a9946e290cac88a46813b00fc04b80470ad60f8c251803680d300fc0348097147101a609c84bd0eb618dc3948047001a2db403485a91982414465d4069973e2e5cac88b9a80bf04e4300812305863ca44359163207214ec1464053a03e140c0b3403f807e23c4023403f808e00fc005805300be00fc02383e904da010c56b87e715a629846c883351599017e1368043069229fc09c81291e86180c3aa81ff0dc209b402183e915ae2a44044805f008630b4a208c3280bf2b4ca208acc80a7017c023801104da126c0e3904d00d212049368dd700a501a624d81c7209a37944a8926d030255c40d4873b0172101a02fca4b007f01a401f805f1469022e2be837b20fa16fc2b0406987d2017c01f8a470272180477f8a44807f017c2f2804707d215cc13688f100163cdc01f80691e7d02262b981f9261a04a4a4e406984da011c2b983e900be23c40058f37007e1794a2b950112f500fe09c8a8b22be1d540ff8a8d007e29da02fc047160a02240348047002204e40458aff013a0a1c8ac82d52212017c20280c90af24f945ab409d8272040a045c0892a0201a2044c0470ae20522034c04707d2126c034877b090204d45804069801604e4023801122be1d5437f8b2316222d7ca97815b0139019e65f808a80a749b493f9570808f014c02380be80a7014c023810f1589014e0238053021e2afa029c047021e014ca808ac080a70fa4023810f1562014c09c915f0eb61ca4023810f0faa09b452b853b157a1ffc2bc859724ea39ec2838a9680a7011c029813922be))) (q (q (ReplayFast.packedGroup 6 0xc60008159008600a40d78e8100163a7c01992710a5a0b9c2e985d709920a041bc8063007d00a600080431d3e00a401d866b005a00cc0188070805b00b4038403b800200ec026c57501fe235a01dc001008600ec0978001001a010c002831b01ed00ee0008043009a071401d802900163a7c24d8159001a0014938852d05ce0b1415385d30bae0ab40ec8281027600fc1c38087234a113c1a28303007a05742a181b70685005e2b192cb002d0136000849b02fe258c01d804324e20ab4092403b80520b5400080431d3e126c0068005037e06ac0d3896300b21e0c01982d3023600fc116804d015600ec337817480b300041a980310002010c74f8071009b002c0ae803d0002010c0ac800d000a00fc277804d054e1d2c3b58189100602aa026c00d000a00fc277800b02ba00f4000815900860b4c116804d0ac64fcc3988089165a01aa026c07d007d00a616a800102b2010c74f849b001a17442ea85d905a608b411b823900b202dc0659579037e069c026896320f6047441a8033005204dca594029807e00140ba815f023200a49f9871702de0a2202cc5d90002010c74f882105a5011612480368003002c06c806f00ce0034002803f00020bf402c8e5b008a0dec07b404585a208b4277922701b604cc0634001807e0364000806f00ce02c403080f506f612a4006800509de17c402285c3054e4c24167870505aa1dc4877400181b2019c037800d000a00fc2be800101e60deca758ae502521cc401387150dc605ac02593c7056255ba000c03f001a001427784a927aa01e407d8027021e0fdc000822d29fe040a000c4a90b4a0b4416982d5054e472c2f8800080f34f542d283fd0bde05443b581ff0e964fd48e9406f81b20034033815b00de01e40a680b1000a03cc0518027030e0f3c01f40a381e6012c0bd803e80f301bc0ad8067001a001401f84ef01b200fc25480010be20aa402293d50afa1fe43fe876b01f61bfc0139293021d011607a837b23ea06041fb812d004e0112037c15b05fa055407b82fd00ce0034002803f09de01bc3808e5b025e047c06d406f86f6494ca34952f0252009c02540678016036404e800d000a00fc277837b00d60aa4033802700d205bc1fb94990db21c543718eaf278d019e0c38089007a2342008c09d00d205bc0c2400d944600340338e9f001601bc49a80ab007e01e40ba815f002203da03cc0f7007e04bc1bd8335030e044c91a91da80df002c0068067007e288c03c806e80fb06242be80aa80f303dc0c480ab29d607e4010406f80160034033803f1446018e0ba815f01ee13d4055859502fa018a033c00b126a019c006852102be010c01f8a2300de03d40798103013a01d6254854d00f101be00880a9065e01aa008c37b02fa0044a5c4067801a05d40218a23007e15cc98681f9062e019c07a80f3013a01f410680fa80cf05741bd94990daa1bf4247813900de01a4827808880c7031c013802080af0fdc097404d82c2221439288d6804b55940578075047e2422011c0230ae601341ed88f1008605d4005803f070e16640af8057052a018c12d82d5033a482c012837b1c86400a02bc0230ae6013431c83db006e015c3cb93e280af07240e08797019e08dc090404d8046010c0078599033e048c0af82c31e51009607a809d0f8a040a011c023008606dc007815f0b323ce40a687471fb5008e0ba8023000a05d40db817312061c5c391849100cd008e06685830171003e0758023001e058a011c0eb0936071c011810d2ae2010c0a483ad2afa039405183e922322ad43b4817f001e4914020879f009a00143588175022a0092026c04d00ae050c719850b1c55015e70a850b1c3d0136086814f028a0ee42858f3c804704340e3849b02fe008cab880eb1b16446402082c31de1008e011883e803f0bf40b6401781ea15f404e400f809a043496d91850902244c201800f2b2a01046c0836d002e015a007c01f021a244c2ea85d1009a4614240833d25b602940e481c1001e010484c8536814b244c2019185009a4b6caca836d1b02029200fc1c7021a07041759185067a0cac489906d0eed005e00f829f002d007e19d80050aa6007c0778189003e03320c4c1130086037a077c01f002e0c5c056818901de02c407a812d0016129c1c5803e8313009c8ce816c81df0cec2a98004803f007c077816c829b07cc002401f802e06241b5833d06c20fb41ee83e906da007c8ce84b1005a479c0a682bf008204fc1a881d127fe21fc0d082ce829b0dac1b682fd03f605cc26181ad262e010416187a71f8605340054189ab12005e00b8175067615240024169890a006200bc36b002d05360b491cf236e062453c814d2076122c7c141899e76122c7b74187827201bc2538088830b0fdc56441818bde30a205dc5f521c502860de80a080c702ec18e400380c6000a0bec4f50bda0bec1bd83f70e625524a1694be82f30cd40ba416792a20fbc422415181ea02747b9803e806b00d41b894da81bb07ec56593bd00e7380410f8ef880b301640bc82fd1186040202cc2fd0ade0164039825504b20a4431c80dd294203bc04c8c25169a175c44e878306060c5206ec2fd020205e402c82fd05aa003401f800509de03741698073076a054206ec2a702ce02aa039c2fd00e607bc01f800d000a002c06e815b025e03dc0bdc3f71691) (ReplayFast.packedGroup 6 0x6c02a80530032115c06494b10002010c370870f0dbe41c437286370e3a006422b801100c2017c069805719b2135c0d88ce719da17c42be803280af000437486a5056619dc36f86a70032115c02b405f8002006422b805e80c30004021801908ae0aa402fcbbb099e05945e540558002006422b8053019252c4372871d00aa0aa40088a5680ab000400c845700a60324a5886e90d4a19dc36f86a70566034c02a80010032115c3798a5700af04c48f980e880ab000400c84570de62a5a029c0010032115c00f805300aa10542e183f50de6034c4f840558002006422b86e50dc21c74387801101a606ca029c0010036007c00c84570ae6002c1fb90e90dca1b7c37486e10c6e1a943878053184e0016000801908ae282c00284ce80a7000400c84570a9a013c3c080e71349013ea2d948d2921007e075800080370004075800101a6069404b8a33147e28eca8f8a4a800f0034003802b003621ac007828d003e01ea00dc05f0002001c015812300ae3c7c00c805501d6014c218812b087a3c94731850503960dbc89d801b009e4ef477e405f800e00ac09180530862097200fc00d000e027c00f40578002006400680070056048c1b48e071e4e089c10f8f1527a2002202ac00d000e0152029c057007e014a02cc02b1501015e000800701a60d04000800d01a6049c003802b0246015c54e802f152e152479340578002034c003800d024e00ac091854d1e4d015611989290011014e006802b024e03045c7401f81060842003c001003e001c83c404f8002464c307401f8002013c075804d05f2007ca76886c809f001c000404d800203ac06c401f80024bc406981530c1e051c4dd85e3009a007c4c4805300aa013c4c840558056261a029c001005e263a027c0010032115c27685491b9d007e00089bb25e208cc00f812700f62b8200fc00125e208cc00489bb005e07ec015801f060a3f1c02781151dfa514425a8fc106362b9a027cb97172a149c2928076803f07ec015801f0262024c7a8404d930a2b74584802b003e2c1a023d4e300150116000801908ae0106881800a807f034c00040379596080c039403185de260c9ee874c805b00dc0158031005a196a018c02b0062154c7808da1115100c601580370062196c01e8da122c63c04a1487190e82514c81c403d805622a2018c02b005b15bc454402b82d20002013c72b141d008e0a58a4c803f00042fb81310552006422b8115256619cc354815712320ae2008cc1f0de500369788000800b28942548a0a80030044005801f000200ac01f804305fa00b424b80e31b420014277805f001a03d401187010079003600f802718f653ac006876c805700ac0b6402d805a007c0138054805b007c01380010086014a011c01f004e02a4096955500c100060bb82fd0002010200fc02d0046000400f4023802200b400f85a50046003c0188047026a017c02780e3055203b41928005001600fca75833500a500b6018816c803f00b4008801f008900b601683e9008b0044020c02b01bd00f68ae803e80230044080403b8212102200ac4eb29f5000600080e100760bf403f805f007e013c01e80531d521dac0ff8041000a324400593d5002a03b4056804680833aa43b6871b0ae6368c0ba9587261a0194023403d8002017c02780e100760bf403f803f004e011c01e800b002b4b8425483f70abe00543fc403d8002017c02785f1026a00f4399876f02ca187a01ecc912a3205e4002403b80020402019c621173a16b2013c027007647b4019403ba3da009c053816c806705b40168033000200142ad8457017e05242bb849b038e3794040810a806700043fd4031800202fc015c001016600b424d80a1011e000401687fb01fa00fc01880cd0292071c17b828701e24c3c05c802b02b6002c2d687410dfe07fc0454031805a126c05081c702920004059856b000a156c22b8166805b000404b402987fa041a00bc1bd0385004600080be801b040c65c80fa800300fc01480010086005c16482d5001605840ad800d000a2d34981802d0022009c01e80f706f602ac2be88030e5e2b92008c4ef002203dc2be837b2a92031a016c0010086056408940178002010c0168027001600cc0008043005a009c014800b02b600340028017059a0a9c01e80e3007e13bc393870120fa03da00bc001004e00a4005815b02b20034002822d007e13bc07180170e6a1ccc382876f20fa03ec04e8c7b01e900b60058001008600b4166803f046e00c4006800509de00a4005816102b600040218e9f02b201f404d83d701ed00c61fb80c6805b002c000804300ae000401482cb0016056c0ac802d007e1d0c380804320fa03dc9818287031201f42d6402d800200340218005007e13bc055953101b500a6000804302b20034002800b00520b44167822d0bb20a9c156803f09de013400b87310dc600b401d8027006100ee01e872700670ff40104031893604940228182805b126c02180990cd6060c086812f07ee00ea014c00101c600040148033001a0014021803f09de0564252800b1d3e00b41f985d905a608b411c8017070a1cd4036870523b603da016c001005200cc0068005008600fc2778159094a0b540058e9f00620314016822d002e010439887330dc61dbc02c85bb07ee188c034405980da045401dc41901ed00ce24d84df12c5)) (q (ReplayFast.packedGroup 6 0x40158003000a196c069945b0d461b9c4728a9c802b00040158003024600bc14b88a901b9004e000802b01d6034c0018123000a006422b874d0cb60074016802f07c6381481c8f010af21d8c02c831b022a25aa008c02b00060014546400fa77a000e00080eb0002000c0aa8afd000a2cf2001c003001e025c000802f000e00ac3ff8035052e002c208920d1c7a004417586951155004614b856f0ffe0144921400f8002000c017801908ae003c2ad898e801f0004001802f04021ffc14b83c7001e005c07c8e7a801f1ffc2cb80848017000414b803512ae3a82001c001001e0014015801113ce283c0018a1903e6034c4fb8049144d000e00880030d3a1a8c3738097000a26b401589e70ae6002c02a804507ee288418b80152921000e0008005002226b415487b3141e00ac4f3800f132a15cc005805507ee28842fa80030dbe011418b80d329f6009c51384eb0701000e2fa820707ee15cc15486fd0d4e013ca4880bb0576044408b84f709f2065c06a80030cfa49f48b440118002003c015800500221b943998013173604540488bc7012e035c5ea8bcf00160deca428bdc8027004437486a5001e001401582a90026012c02e8325003e34c2009c00100221ba435286df0dd60014015801b0026007e00080050032001c08a945b03de2cf46d08573268e4d4c6b2836f0bae023401b87c302e20ba4167401b80020044154800f000a007c08a832500ae006a00fc00100221b7c37580050056004e0698047191d004600880128037034c6744013800200140158b9b022a4b340698ba680230004007800b01a600ac00280110096337c02e92cc80230014015862719820e0c647400f800200ac002800f188a275408a8013259a0042009c001000a2e2415489d50056311408a80570023034c62a400f800200ac017800f139a26744ec85f10552271c4e7801908ae002c06489d3095213bc9a0400f812e1ffc2b78297078e15e40058011001e07bc48280950132004a008c0010056006422b804b16fe31242f884a926ad003e000801908ae045487486e90d4a516c5c1877d1719001600d800f29c2007c04b857300aa002c01980050056012c0088c43188201d462440118002006c007801f012e15cc02a800b00660044002802b009600a40698c8d065e049a019c001000a00ac00f804b0032006c00794e116fe115c00580d3173248ec5c7401b800a00ac52880010552006c0158011001e001400f804b14ee002c0698337150213ac1de401b800a00ac51c838d003e00ac00784a31b410046000802b000a00444e3899f001e261c06b800b13c60cbc4f24011801e5384002802b12d9003e002802b001e0044026896c802300fc00780050056007c0258011009a00cc52882a900160ef42778a8a8023003c002802b003e0364543400f8002003c00880d3000a00ac00d8c928067001402c401b8002154c0f991c7000a00ac0698c8c8023000400780050056034c644400f80020014015801f0096006422b800f196e0834658400f800210c4002802b003e012c00c8457001e267c2fb801b099e1c3c38880110e321bbc6fc92d080370014015801f020a012a008c02b000a07cc4cf85530e1e1c6496c8332801f00042a981f3003e00ac00c8431000a1694007812b026220a4008837106ca40346a78fcf0cea10f47ec4011805600140988829025610440008007003e00642d2837106ca40343cf93dd05de19d401c8fe4801f00042a981f3003e169400380190056003c208920d027e0dc48068e270f3e4f741778038801f007c2d28f57162e0502002c001003200ac0088115006600f42b98055000a0a344bb836b0a2e458c275857b06ed0016019803d0036004408a810d0016001400783170085003e000899d0ae601544e885f505520fdc00c845725d613d44e94005800200cc01e8573001601540088115001e043400c845700820aa4021831722061b9436f86e10c6e1a9c38780050a9a17d4197937701ce2832021c573000e55b428f851703ee175c280956510221e6c1758284808300040088115001e006422b89a501a626ac91d89a0807b006c0088115007a26744d3831b008100f601e8011001e0454504801b139e002c50b93d5143900f6000801b00220454007801908ae07cc2a98043007a2732021c001002204540f985530036006422b803d01a627242fb89d9095a45144e94041800207cc2a9801908ae144c38f86e7008100f6a9e800a8067004400780970079006e00881150036003c06c89648037004408a802b02aa0a3400583f700363c048b1800107ee0aa427794290e2e18c406985f712dd006e000802b02aa0a3415480d722c624a44bb854d0bea463a008c0010032115c00d8053002215cc019815500160fdc02190e90dca1b7c37486e10e6618dc352870f00be015403084cf094e12a402d80d3024d016e2b985a50a9a013c02d85a880c315cc2d28061177a34dca2d837b03de4d4c1d494fc80c3013ca208bbe80bf000400c845721d21ba435286df07ee15cc02f8b8301ae013c633405f80020fdc31386df0dd21b84352870f01a6000437585730032115c02a805f009e219c5c0405f824e538c5c2405581a20002019c0010ae6006401980d3184e296409382a900ae4f62019c02b024655b42d285210a9a083c05e8a5b0af6166479c40118002) (q (ReplayFast.packedGroup 4 0x1b7c1cb90710dd6002421f852b1d520042007c001001e000e001801300370e5c03d400f8042001c0118021003e001c00e800b0022006c15485f702624acc35482bb040e003a011c4ad0039000601084870001008684b8000803f121400040038006306200ec0030041006e00189c48033000c4de401780062dd200ac0031335004e0018b708023000c5be400f800630b2005c003018d001e23f8000800b0af4001c02b00060014545800101a600ac0018005150200440178a87002a03ac025800b0026006422b928f0e3215a2002c0010022002c01780050552004c01580eb01a6000c00c80070c16115c061897312de25d44bf8b8707ea17dc256857925d602d486d84eb233225da005c00103de00bc005800e800b0004003800300560a340758123000a00645198a5d07c61ffc2b7808500160dc41ee83ed06ca51fc8f38031004900460018005003a004400f801b002e547c4bd401f8002034c00180051539004e000801906e2004a00bc003000a297200ac02b00062a42009c013000200542ec81e301a600ac1cb82d3061a00ea00ac00101d6000c00c80070c16008c4c1813c802700ac0018013002a004414b8a38802b000c0158123000a005432d8037003a07bc00b401d800203ac0018005156d006e001800515ad005e001800514ba) (ReplayFast.packedGroup 1 0xa00340008021000e007c0078003003a002c00490d900360062004c02108ae005c00a85f327b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31638 : (runProg 6 (evenMask 217) (s31638,get4 s31638 0) p31638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h76 h84 h90 h91 h93 h100 h104 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4231 u22 22),Z7619,(R u1 Z3 1)⟩,⟨Z917,(R (R (R Z4879 u76 76) u109 109) u117 117),Z917,Z917⟩,⟨(R u121 Z2117 121),(R (R Z5621 u32 32) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6734,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4527,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5012 u14 14),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2279 100),(R Z5751 u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3470,Z6870,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z422 65),Z4654,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1672 1),(R (R Z5244 u22 22) u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z5816 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3737,Z7088,Z3737,Z3737⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4769 u22 22) u76 76) u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1897,(R Z5455 u91 91),Z1897,Z1897⟩,⟨Z2829,Z6054,Z2829,Z2829⟩,⟨(R (R Z3989 u76 76) u91 91),(R Z7354 u28 28),(R (R Z3989 u76 76) u91 91),(R (R Z3989 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4320 u32 32) u91 91),Z7727,(R u65 Z25 65)⟩,⟨(R u20 Z982 20),(R Z4895 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2175,(R Z5640 u32 32),Z2175,Z2175⟩,⟨(R (R Z3233 u61 61) u64 64),Z6757,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z295,Z4562,Z295,Z295⟩,⟨(R Z1231 u84 84),(R (R Z5028 u14 14) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u126 Z2394 126),(R (R Z5767 u109 109) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3568,Z6895,Z3568,Z3568⟩⟩,⟨⟨(R Z488 u76 76),Z4684,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1732,(R (R Z5273 u22 22) u117 117),Z1732,Z1732⟩,⟨Z2613,(R (R Z5832 u109 109) u117 117),Z2613,Z2613⟩,⟨Z3783,(R Z7131 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4804 u76 76) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1956,(R (R Z5473 u91 91) u109 109),Z1956,Z1956⟩,⟨(R Z2876 u127 127),Z6298,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4023 u76 76),Z7483,(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4362 u91 91),(R (R Z7768 u28 28) u116 116),(R u1 Z41 1)⟩,⟨Z1105,(R (R Z4931 u14 14) u22 22),Z1105,Z1105⟩,⟨Z2212,Z5712,Z2212,Z2212⟩,⟨Z3352,Z6799,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z326 71),(R Z4591 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5044 u14 14),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2449 u109 109),(R Z5783 u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3641,(R Z6969 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4706 u127 127),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1755,(R (R Z5289 u22 22) u109 109),Z1755,Z1755⟩,⟨(R Z2664 u116 116),(R Z5848 u117 117),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3827,Z7191,Z3827,Z3827⟩⟩,⟨⟨Z794,(R (R Z4835 u32 32) u76 76),Z794,Z794⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5491 u91 91),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2946 57),Z6398,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4046 u76 76) u127 127),(R Z7523 u28 28),(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4453 u32 32) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4965 u14 14) u91 91) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2249,(R (R Z5728 u109 109) u117 117),Z2249,Z2249⟩,⟨Z3413,Z6832,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z362 71),(R Z4628 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1579 u29 29),(R (R Z5213 u22 22) u91 91),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u104 Z2491 104),Z5800,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3708,Z7042,Z3708,Z3708⟩⟩,⟨⟨(R u93 Z628 93),(R Z4731 u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5308 u22 22) u117 117),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5865 u117 117) u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3866,Z7224,Z3866,Z3866⟩⟩,⟨⟨(R u65 Z847 65),(R Z4862 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5598 u32 32),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6614,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4112 u14 14),Z7581,(R Z4112 u14 14),(R Z4112 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4238 u22 22) u117 117),Z7629,(R u1 Z13 1)⟩,⟨Z943,(R Z4883 u76 76),Z943,Z943⟩,⟨(R Z2131 u109 109),(R (R Z5625 u32 32) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6739,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4536,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1189 20),(R Z5016 u14 14),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R Z2291 u76 76),Z5755,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3503,(R Z6883 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z431 65),(R Z4659 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1695 65),(R Z5259 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z5820 u109 109),Z2560,Z2560⟩,⟨Z3754,Z7096,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4775 u22 22) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5461 u91 91),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2836,Z6074,Z2836,Z2836⟩,⟨(R (R Z3998 u32 32) u76 76),Z7407,(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4332 u91 91),(R Z7737 u28 28),(R u65 Z29 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4899 u76 76) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2185,(R Z5644 u32 32),Z2185,Z2185⟩,⟨Z3319,(R Z6769 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z305 7),Z4568,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5032 u14 14) u109 109) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2404,Z5771,Z2404,Z2404⟩,⟨Z3574,Z6900,Z3574,Z3574⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4691 u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1736 u36 36),(R (R Z5277 u22 22) u109 109),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2629,(R (R Z5836 u109 109) u127 127),Z2629,Z2629⟩,⟨Z3789,(R Z7136 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4808 u76 76) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1963 104),(R Z5479 u91 91),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6322,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨(R Z4030 u76 76),(R Z7491 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4367 u91 91) u127 127),Z7827,(R u1 Z45 1)⟩,⟨Z1112,(R (R Z4935 u14 14) u22 22),Z1112,Z1112⟩,⟨Z2233,(R Z5716 u127 127),Z2233,Z2233⟩,⟨Z3372,Z6805,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z330 71),Z4603,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1487 93),(R Z5048 u14 14),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5787 u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3647,(R (R Z6999 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z551,(R Z4711 u117 117),Z551,Z551⟩,⟨(R Z1787 u36 36),(R Z5293 u22 22),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u20 Z2670 20),(R Z5852 u127 127),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3833,Z7199,Z3833,Z3833⟩⟩,⟨⟨Z804,(R Z4850 u76 76),Z804,Z804⟩,⟨(R u71 Z2016 71),(R Z5497 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z6422,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4071 u14 14) u32 32),(R Z7530 u28 28),(R (R Z4071 u14 14) u32 32),(R (R Z4071 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4459 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z4984 u14 14) u32 32),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2258,Z5735,Z2258,Z2258⟩,⟨Z3424,(R Z6837 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4635 u109 109) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1637,(R (R (R Z5218 u22 22) u91 91) u117 117),Z1637,Z1637⟩,⟨(R Z2503 u128 128),Z5804,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3715,Z7050,Z3715,Z3715⟩⟩,⟨⟨Z679,(R (R (R Z4738 u14 14) u32 32) u76 76),Z679,Z679⟩,⟨(R u100 Z1853 100),(R (R Z5432 u32 32) u91 91),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2745 u61 61),(R Z5869 u117 117),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3881,(R Z7248 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z854 65),(R Z4866 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5609 u32 32) u109 109),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u57 Z3021 57),(R Z6666 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4194 u22 22) u91 91),Z7587,(R (R Z4194 u22 22) u91 91),(R (R Z4194 u22 22) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4244 u22 22),Z7674,(R u1 Z17 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4887 u76 76),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2151,(R (R Z5629 u32 32) u109 109),Z2151,Z2151⟩,⟨(R Z3120 u128 128),(R Z6746 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4544,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1212,(R (R Z5020 u14 14) u127 127),Z1212,Z1212⟩,⟨(R (R Z2318 u46 46) u61 61),Z5759,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3515,Z6887,Z3515,Z3515⟩⟩,⟨⟨(R u26 Z450 26),Z4667,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u65 Z1703 65),(R Z5265 u22 22),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5824 u109 109) u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3760,Z7104,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4779 u22 22) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5465 u91 91) u109 109),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2848,Z6098,Z2848,Z2848⟩,⟨(R Z4010 u76 76),Z7419,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4343 u91 91),(R Z7745 u28 28),(R u65 Z33 65)⟩,⟨(R Z1046 u22 22),(R (R Z4903 u76 76) u127 127),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,(R (R Z5648 u32 32) u117 117),Z2189,Z2189⟩,⟨Z3327,(R Z6783 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z317 7),(R Z4575 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5036 u14 14),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2411,(R Z5775 u117 117),Z2411,Z2411⟩,⟨Z3609,Z6926,Z3609,Z3609⟩⟩,⟨⟨Z503,(R Z4695 u117 117),Z503,Z503⟩,⟨Z1744,(R (R Z5281 u22 22) u117 117),Z1744,Z1744⟩,⟨Z2637,Z5840,Z2637,Z2637⟩,⟨Z3805,Z7160,Z3805,Z3805⟩⟩,⟨⟨Z758,(R (R (R Z4812 u76 76) u91 91) u127 127),Z758,Z758⟩,⟨Z1975,(R (R Z5483 u91 91) u109 109),Z1975,Z1975⟩,⟨(R u104 Z2907 104),Z6346,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R (R Z4036 u76 76) u117 117),Z7500,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4438 u32 32) u109 109),Z7831,(R u65 Z65 65)⟩,⟨Z1121,(R (R Z4956 u14 14) u91 91),Z1121,Z1121⟩,⟨Z2239,Z5720,Z2239,Z2239⟩,⟨Z3378,Z6811,Z3378,Z3378⟩⟩,⟨⟨Z334,Z4614,Z334,Z334⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5052 u14 14) u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5792 u109 109) u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3663,(R Z7025 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z559,(R Z4716 u117 117),Z559,Z559⟩,⟨Z1791,(R (R Z5297 u22 22) u127 127),Z1791,Z1791⟩,⟨Z2677,(R Z5857 u117 117),Z2677,Z2677⟩,⟨Z3854,(R Z7205 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R Z809 u76 76),(R Z4854 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2022 71),(R Z5501 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z6446,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4086 u14 14),Z7554,(R Z4086 u14 14),(R Z4086 u14 14)⟩⟩⟩,⟨⟨⟨Z141,(R Z4464 u32 32),Z141,Z141⟩,⟨(R u7 Z1149 7),(R (R Z4988 u14 14) u32 32),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2267 u36 36),Z5741,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3430,(R Z6844 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4642 u109 109),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1653 u94 94),(R (R Z5236 u22 22) u32 32),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2515 57),Z5808,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3722,(R Z7072 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z685,(R (R (R Z4743 u14 14) u76 76) u109 109),Z685,Z685⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5436 u32 32) u91 91),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u126 Z2815 126),Z5958,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3885,(R (R Z7255 u28 28) u116 116),Z3885,Z3885⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z4870 u76 76),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u104 Z2080 104),(R (R Z5613 u32 32) u117 117),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z3031 57),Z6717,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4215 u22 22),(R Z7591 u28 28),(R Z4215 u22 22),(R Z4215 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4249 u22 22) u127 127),(R Z7693 u28 28),(R u65 Z21 65)⟩,⟨(R u20 Z974 20),(R Z4891 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5633 u32 32),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6753,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z290,Z4554,Z290,Z290⟩,⟨Z1224,(R Z5024 u14 14),Z1224,Z1224⟩,⟨(R u126 Z2388 126),(R Z5763 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,(R Z6891 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z462 u14 14),Z4675,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1717,(R (R Z5269 u22 22) u109 109),Z1717,Z1717⟩,⟨(R Z2608 u116 116),(R (R Z5828 u109 109) u117 117),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3776,(R Z7126 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4783 u22 22) u76 76) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1951 104),(R (R Z5469 u91 91) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6154,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4015 u76 76),(R Z7449 u28 28),(R Z4015 u76 76),(R Z4015 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4351 u91 91),(R Z7756 u28 28),(R u1 Z37 1)⟩,⟨(R u93 Z1054 93),(R (R Z4927 u14 14) u22 22),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2198,Z5708,Z2198,Z2198⟩,⟨Z3337,(R Z6791 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z321 71),Z4584,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R Z5040 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2427,(R Z5779 u117 117),Z2427,Z2427⟩,⟨Z3620,Z6953,Z3620,Z3620⟩⟩,⟨⟨Z532,Z4702,Z532,Z532⟩,⟨(R u100 Z1751 100),(R (R Z5285 u22 22) u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2660 u116 116),Z5844,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3823,(R Z7172 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4831 u32 32) u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1993 7),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6370,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4042 u76 76),Z7516,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4446 u32 32),(R Z7842 u116 116),(R u65 Z69 65)⟩,⟨(R Z1127 u94 94),(R (R Z4961 u14 14) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2243,(R Z5724 u127 127),Z2243,Z2243⟩,⟨Z3386,(R Z6816 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z339 7),(R Z4623 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1572,(R (R Z5056 u14 14) u127 127),Z1572,Z1572⟩,⟨(R u104 Z2482 104),Z5796,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3674,Z7037,Z3674,Z3674⟩⟩,⟨⟨(R Z570 u28 28),Z4723,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u100 Z1797 100),(R Z5304 u22 22),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2687 u36 36),(R Z5861 u127 127),(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3861,Z7216,Z3861,Z3861⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4858 u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z2059 104),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2963 121),(R Z6542 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4104 u14 14),(R Z7564 u116 116),(R Z4104 u14 14),(R Z4104 u14 14)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4515,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u71 Z1165 71),(R Z5007 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2271,(R Z5747 u117 117),Z2271,Z2271⟩,⟨Z3443,Z6865,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4647 u109 109) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5240 u22 22) u32 32),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2522 57),(R Z5812 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3729,Z7082,Z3729,Z3729⟩⟩,⟨⟨Z693,(R (R (R Z4747 u14 14) u76 76) u117 117),Z693,Z693⟩,⟨Z1876,(R (R Z5440 u32 32) u91 91),Z1876,Z1876⟩,⟨Z2825,Z6038,Z2825,Z2825⟩,⟨(R (R Z3975 u14 14) u76 76),(R Z7290 u116 116),(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4874 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),(R (R Z5617 u32 32) u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z6727,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4223 u22 22) u109 109),(R Z7596 u28 28),(R (R Z4223 u22 22) u109 109),(R (R Z4223 u22 22) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4235 u22 22),Z7622,(R u1 Z4 1)⟩,⟨(R u20 Z919 20),(R (R Z4880 u76 76) u109 109),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u121 Z2119 121),(R Z5622 u32 32),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6735,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4531,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5013 u14 14) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,(R Z5752 u127 127),Z2280,Z2280⟩,⟨Z3471,Z6878,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z424 65),Z4655,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1689 65),(R (R Z5245 u22 22) u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z5817 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3738,Z7091,Z3738,Z3738⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4771 u22 22) u32 32) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1919 u109 109),(R Z5457 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2830,(R Z6062 u28 28),Z2830,Z2830⟩,⟨(R (R Z3990 u76 76) u91 91),(R Z7358 u28 28),(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4326 u91 91),(R Z7728 u116 116),(R u65 Z26 65)⟩,⟨(R u20 Z983 20),(R Z4896 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2177,(R Z5641 u32 32),Z2177,Z2177⟩,⟨(R (R Z3234 u61 61) u64 64),Z6760,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z296,Z4564,Z296,Z296⟩,⟨(R Z1233 u84 84),(R (R Z5029 u14 14) u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2396 u109 109),Z5768,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3569,Z6897,Z3569,Z3569⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4687,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1733 u36 36),(R Z5274 u22 22),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2619,(R (R Z5833 u109 109) u117 117),Z2619,Z2619⟩,⟨Z3784,(R Z7133 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4805 u76 76) u91 91) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1959,(R Z5474 u91 91),Z1959,Z1959⟩,⟨(R (R Z2877 u117 117) u127 127),Z6302,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4024 u76 76),(R Z7484 u116 116),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4363 u91 91),(R Z7792 u116 116),(R u1 Z42 1)⟩,⟨Z1106,(R (R Z4932 u14 14) u22 22),Z1106,Z1106⟩,⟨Z2221,(R Z5713 u117 117),Z2221,Z2221⟩,⟨Z3353,Z6800,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z327 71),Z4594,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5045 u14 14),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5784 u117 117),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3642,Z6976,Z3642,Z3642⟩⟩,⟨⟨Z547,(R Z4707 u127 127),Z547,Z547⟩,⟨Z1758,(R (R Z5290 u22 22) u109 109),Z1758,Z1758⟩,⟨Z2665,(R (R Z5849 u117 117) u127 127),Z2665,Z2665⟩,⟨Z3828,(R Z7192 u28 28),Z3828,Z3828⟩⟩,⟨⟨Z798,(R (R Z4836 u32 32) u76 76),Z798,Z798⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5493 u91 91) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2947 57),Z6402,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4056 u14 14) u22 22),(R Z7525 u28 28),(R (R Z4056 u14 14) u22 22),(R (R Z4056 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4455 u32 32) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4981 u14 14) u32 32),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2252,(R Z5730 u109 109),Z2252,Z2252⟩,⟨Z3415,Z6833,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z363 71),(R Z4630 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1581 93),(R (R (R Z5214 u22 22) u91 91) u109 109),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2493,(R Z5801 u127 127),Z2493,Z2493⟩,⟨Z3710,(R Z7043 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u93 Z631 93),(R Z4732 u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u100 Z1846 100),(R (R (R Z5309 u22 22) u117 117) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5866,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3868,(R Z7225 u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z849 65),(R Z4863 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5599 u32 32),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z3018,(R Z6622 u116 116),Z3018,Z3018⟩,⟨(R Z4115 u14 14),Z7584,(R Z4115 u14 14),(R Z4115 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4239 u22 22) u117 117),(R Z7630 u116 116),(R u1 Z14 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4884 u76 76),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2136,(R (R Z5626 u32 32) u109 109),Z2136,Z2136⟩,⟨Z3107,Z6741,Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4537 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1201 20),(R (R Z5017 u14 14) u117 117),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2310,Z5756,Z2310,Z2310⟩,⟨Z3505,Z6884,Z3505,Z3505⟩⟩,⟨⟨Z436,Z4662,Z436,Z436⟩,⟨(R u65 Z1698 65),(R (R Z5260 u22 22) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z5821 u109 109),Z2576,Z2576⟩,⟨Z3756,(R Z7097 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4776 u22 22) u76 76) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5462 u91 91),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2838,Z6078,Z2838,Z2838⟩,⟨(R (R Z3999 u32 32) u76 76),(R Z7409 u116 116),(R (R Z3999 u32 32) u76 76),(R (R Z3999 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4334 u91 91),(R Z7738 u28 28),(R u65 Z30 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R Z4900 u76 76) u117 117) u127 127),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2186,(R Z5645 u32 32),Z2186,Z2186⟩,⟨Z3321,Z6779,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z306 7),Z4570,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5033 u14 14) u109 109),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2405,Z5772,Z2405,Z2405⟩,⟨Z3575,Z6904,Z3575,Z3575⟩⟩,⟨⟨Z493,(R Z4692 u127 127),Z493,Z493⟩,⟨(R u100 Z1740 100),(R Z5278 u22 22),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2632,(R (R Z5837 u109 109) u127 127),Z2632,Z2632⟩,⟨Z3794,Z7154,Z3794,Z3794⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4809 u76 76) u91 91) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1965 104),(R (R Z5480 u91 91) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6326,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4031 u76 76),Z7494,(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4426 u32 32),(R Z7828 u116 116),(R u65 Z62 65)⟩,⟨Z1114,(R (R (R Z4936 u14 14) u22 22) u127 127),Z1114,Z1114⟩,⟨Z2236,(R Z5717 u109 109),Z2236,Z2236⟩,⟨Z3373,Z6806,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z331 71),(R Z4606 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1490 93),(R Z5049 u14 14),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2454,(R Z5788 u127 127),Z2454,Z2454⟩,⟨Z3649,Z7003,Z3649,Z3649⟩⟩,⟨⟨Z553,(R Z4712 u117 117),Z553,Z553⟩,⟨(R Z1788 u36 36),(R (R Z5294 u22 22) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2671,Z5854,Z2671,Z2671⟩,⟨Z3835,(R Z7200 u116 116),Z3835,Z3835⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4851 u76 76) u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2018 71),(R (R Z5498 u91 91) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6426,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4072 u14 14) u32 32),Z7535,(R (R Z4072 u14 14) u32 32),(R (R Z4072 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4460 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4985 u14 14) u32 32),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2261,Z5736,Z2261,Z2261⟩,⟨Z3425,Z6838,Z3425,Z3425⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4636 u109 109) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1638,(R (R Z5219 u22 22) u91 91),Z1638,Z1638⟩,⟨Z2507,Z5805,Z2507,Z2507⟩,⟨Z3716,(R Z7051 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z680,(R (R Z4740 u14 14) u76 76),Z680,Z680⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5433 u32 32) u91 91),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u126 Z2809 126),(R (R Z5870 u117 117) u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3882,(R Z7250 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4867 u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5610 u32 32),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u57 Z3022 57),(R Z6710 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4203 u22 22) u32 32),(R Z7588 u28 28),(R (R Z4203 u22 22) u32 32),(R (R Z4203 u22 22) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4246 u22 22),(R Z7676 u116 116),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R (R Z4888 u76 76) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5630 u32 32) u109 109),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6749,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z269 u14 14),Z4546,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1217,(R (R Z5021 u14 14) u109 109),Z1217,Z1217⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5760 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3517,Z6888,Z3517,Z3517⟩⟩,⟨⟨(R u26 Z454 26),Z4668,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u65 Z1704 65),(R Z5266 u22 22),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5825 u109 109),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3762,(R Z7105 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4780 u22 22) u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5466 u91 91),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2850,Z6102,Z2850,Z2850⟩,⟨(R Z4011 u76 76),(R Z7421 u116 116),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4344 u91 91),(R Z7751 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R (R Z4922 u14 14) u22 22) u91 91),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2191,(R (R (R Z5649 u32 32) u117 117) u127 127),Z2191,Z2191⟩,⟨Z3328,Z6785,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z318 71),Z4580,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5037 u14 14),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2413,Z5776,Z2413,Z2413⟩,⟨Z3610,Z6940,Z3610,Z3610⟩⟩,⟨⟨Z514,(R Z4696 u117 117),Z514,Z514⟩,⟨Z1746,(R Z5282 u22 22),Z1746,Z1746⟩,⟨Z2652,Z5841,Z2652,Z2652⟩,⟨Z3806,Z7167,Z3806,Z3806⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4828 u32 32) u76 76),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1977,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1977,Z1977⟩,⟨(R u104 Z2914 104),Z6350,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4037 u76 76),Z7506,(R Z4037 u76 76),(R Z4037 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4439 u32 32) u109 109),(R Z7832 u116 116),(R u65 Z66 65)⟩,⟨(R Z1123 u94 94),(R (R Z4957 u14 14) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2240,(R Z5721 u117 117),Z2240,Z2240⟩,⟨Z3382,Z6812,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z335 7),(R Z4618 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z5053 u14 14) u117 117) u127 127),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5793 u109 109),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3668,Z7026,Z3668,Z3668⟩⟩,⟨⟨Z561,(R (R Z4717 u117 117) u127 127),Z561,Z561⟩,⟨(R u100 Z1793 100),(R Z5301 u22 22),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u20 Z2679 20),(R Z5858 u117 117),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3858,Z7211,Z3858,Z3858⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4855 u76 76) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u71 Z2023 71),(R (R Z5502 u91 91) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R Z6494 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4091 u14 14) u109 109),(R Z7555 u116 116),(R (R Z4091 u14 14) u109 109),(R (R Z4091 u14 14) u109 109)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4466 u32 32) u127 127),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1158 71),(R (R Z4989 u14 14) u32 32),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2268 u36 36),(R Z5742 u127 127),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3433,(R Z6845 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z387,(R Z4643 u109 109),Z387,Z387⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5237 u22 22) u32 32),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2516 57),Z5809,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3724,Z7074,Z3724,Z3724⟩⟩,⟨⟨Z687,(R (R Z4744 u14 14) u76 76),Z687,Z687⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5437 u32 32) u91 91),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2816 126),Z5970,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3898 u14 14),Z7258,(R Z3898 u14 14),(R Z3898 u14 14)⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z4871 u76 76),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z2083,(R Z5614 u32 32),Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z6718,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4216 u22 22),(R Z7593 u28 28),(R Z4216 u22 22),(R Z4216 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4251 u22 22) u127 127),(R (R Z7695 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u20 Z976 20),(R Z4892 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5634 u32 32) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6754 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z291,Z4555,Z291,Z291⟩,⟨Z1228,(R (R Z5025 u14 14) u117 117),Z1228,Z1228⟩,⟨(R u126 Z2390 126),(R (R Z5764 u109 109) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,Z6892,Z3550,Z3550⟩⟩,⟨⟨Z473,(R Z4679 u117 117),Z473,Z473⟩,⟨Z1729,(R Z5270 u22 22),Z1729,Z1729⟩,⟨(R Z2610 u116 116),(R Z5829 u109 109),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3778,(R Z7128 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4800 u32 32) u76 76) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1952 104),(R Z5470 u91 91),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6194 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R (R Z4018 u76 76) u109 109),(R Z7450 u28 28),(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4353 u91 91) u117 117),(R Z7763 u28 28),(R u1 Z38 1)⟩,⟨(R u93 Z1060 93),(R (R Z4928 u14 14) u22 22),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2204,(R Z5709 u109 109),Z2204,Z2204⟩,⟨Z3339,Z6793,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z322 71),(R Z4586 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),(R (R Z5041 u14 14) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2432,Z5780,Z2432,Z2432⟩,⟨Z3632,(R Z6957 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4703,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u100 Z1752 100),(R (R Z5286 u22 22) u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2661 u116 116),Z5845,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3824,(R Z7178 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4832 u32 32) u76 76),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u7 Z1995 7),(R Z5488 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z6378,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4043 u76 76),Z7518,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4447 u32 32),(R Z7849 u116 116),(R u65 Z70 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z4962 u14 14) u91 91) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2245,(R Z5725 u109 109),Z2245,Z2245⟩,⟨Z3388,Z6817,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z340 7),(R Z4624 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R (R Z5209 u22 22) u32 32) u91 91),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u104 Z2485 104),Z5797,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3675,Z7038,Z3675,Z3675⟩⟩,⟨⟨Z599,Z4724,Z599,Z599⟩,⟨(R u100 Z1799 100),(R Z5305 u22 22),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2731,(R Z5862 u127 127),Z2731,Z2731⟩,⟨Z3862,(R Z7217 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z840 65),(R Z4859 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5506 u91 91),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6546 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R (R Z4105 u14 14) u117 117),(R Z7566 u116 116),(R (R Z4105 u14 14) u117 117),(R (R Z4105 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4522 u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R (R Z5008 u14 14) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2273 100),(R Z5748 u117 117),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3445,Z6866,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4648 u109 109) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,(R (R Z5241 u22 22) u32 32),Z1659,Z1659⟩,⟨(R u57 Z2524 57),(R (R Z5813 u117 117) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3732,Z7084,Z3732,Z3732⟩⟩,⟨⟨Z696,(R (R Z4748 u14 14) u76 76),Z696,Z696⟩,⟨Z1879,(R (R Z5441 u32 32) u91 91),Z1879,Z1879⟩,⟨Z2826,Z6042,Z2826,Z2826⟩,⟨(R (R Z3976 u14 14) u76 76),(R Z7292 u116 116),(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4875 u76 76) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2093 57),(R Z5618 u32 32),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3047 121),(R Z6729 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4224 u22 22) u109 109),Z7614,(R (R Z4224 u22 22) u109 109),(R (R Z4224 u22 22) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4236 u22 22),Z7627,(R u1 Z7 1)⟩,⟨(R u20 Z922 20),(R (R Z4881 u76 76) u109 109),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u121 Z2123 121),(R Z5623 u32 32),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6737,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4532,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5014 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2282 100),(R Z5753 u109 109),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3472,(R Z6879 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z427 65),Z4656,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5246 u22 22) u32 32) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z5818 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,Z7092,Z3739,Z3739⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4773 u22 22) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1920 u117 117),(R Z5459 u91 91),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2831,Z6066,Z2831,Z2831⟩,⟨(R (R Z3992 u76 76) u91 91),Z7398,(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4330 u91 91),(R Z7732 u116 116),(R u65 Z27 65)⟩,⟨(R u20 Z986 20),(R (R Z4897 u76 76) u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2180,(R (R Z5642 u32 32) u127 127),Z2180,Z2180⟩,⟨(R (R Z3235 u61 61) u64 64),Z6761,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z297,Z4566,Z297,Z297⟩,⟨(R Z1234 u84 84),(R (R Z5030 u14 14) u109 109),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2401,Z5769,Z2401,Z2401⟩,⟨Z3570,Z6898,Z3570,Z3570⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4688,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1734 u36 36),(R Z5275 u22 22),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2620,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2620,Z2620⟩,⟨Z3786,(R Z7134 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4806 u76 76) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1960,(R Z5475 u91 91),Z1960,Z1960⟩,⟨Z2878,(R Z6310 u28 28),Z2878,Z2878⟩,⟨(R Z4025 u76 76),(R Z7488 u116 116),(R Z4025 u76 76),(R Z4025 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4365 u91 91) u127 127),(R Z7813 u116 116),(R u1 Z43 1)⟩,⟨Z1108,(R (R (R Z4933 u14 14) u22 22) u117 117),Z1108,Z1108⟩,⟨Z2222,Z5714,Z2222,Z2222⟩,⟨Z3355,Z6802,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z328 71),Z4595,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5046 u14 14) u127 127),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5785 u117 117) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3644,(R Z6990 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z548,(R Z4708 u127 127),Z548,Z548⟩,⟨Z1763,(R (R (R Z5291 u22 22) u109 109) u127 127),Z1763,Z1763⟩,⟨Z2667,Z5850,Z2667,Z2667⟩,⟨Z3829,Z7194,Z3829,Z3829⟩⟩,⟨⟨Z799,(R (R (R Z4837 u32 32) u76 76) u127 127),Z799,Z799⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5495 u91 91) u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6410 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4062 u14 14) u91 91),(R Z7527 u28 28),(R (R Z4062 u14 14) u91 91),(R (R Z4062 u14 14) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4456 u32 32) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4982 u14 14) u32 32),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,Z5732,Z2254,Z2254⟩,⟨Z3420,Z6835,Z3420,Z3420⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4631 u109 109),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u93 Z1582 93),(R (R Z5215 u22 22) u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u104 Z2495 104),Z5802,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3712,Z7046,Z3712,Z3712⟩⟩,⟨⟨(R u93 Z637 93),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5310 u22 22),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5867 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3875,Z7244,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4864 u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5606 u32 32),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u57 Z3019 57),Z6650,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4116 u14 14),Z7585,(R Z4116 u14 14),(R Z4116 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4240 u22 22) u117 117),Z7631,(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R Z4885 u76 76) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2140,(R (R Z5627 u32 32) u109 109),Z2140,Z2140⟩,⟨(R (R Z3118 u116 116) u128 128),Z6744,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5018 u14 14),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2313,(R Z5757 u117 117),Z2313,Z2313⟩,⟨Z3509,Z6885,Z3509,Z3509⟩⟩,⟨⟨Z440,Z4664,Z440,Z440⟩,⟨(R u65 Z1700 65),(R Z5261 u22 22),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5822 u109 109) u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3758,Z7098,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4777 u22 22) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1924,(R (R Z5463 u91 91) u127 127),Z1924,Z1924⟩,⟨Z2839,Z6090,Z2839,Z2839⟩,⟨(R Z4007 u76 76),Z7412,(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4338 u91 91) u109 109),(R (R Z7739 u28 28) u116 116),(R u65 Z31 65)⟩,⟨Z1023,(R Z4901 u76 76),Z1023,Z1023⟩,⟨Z2187,(R (R Z5646 u32 32) u127 127),Z2187,Z2187⟩,⟨Z3323,Z6780,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z315 7),Z4571,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5034 u14 14) u109 109),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2407,(R Z5773 u127 127),Z2407,Z2407⟩,⟨Z3579,Z6911,Z3579,Z3579⟩⟩,⟨⟨Z496,(R Z4693 u117 117),Z496,Z496⟩,⟨(R u100 Z1741 100),(R Z5279 u22 22),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2634,Z5838,Z2634,Z2634⟩,⟨Z3801,Z7155,Z3801,Z3801⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4810 u76 76) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1966 104),(R (R Z5481 u91 91) u109 109),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6334,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨(R (R Z4034 u76 76) u117 117),Z7497,(R (R Z4034 u76 76) u117 117),(R (R Z4034 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4430 u32 32),Z7829,(R u65 Z63 65)⟩,⟨Z1115,(R (R (R Z4953 u14 14) u32 32) u91 91),Z1115,Z1115⟩,⟨Z2237,Z5718,Z2237,Z2237⟩,⟨Z3375,Z6807,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z332 71),(R Z4607 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5050 u14 14) u127 127),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2461,(R Z5790 u109 109),Z2461,Z2461⟩,⟨Z3651,Z7023,Z3651,Z3651⟩⟩,⟨⟨Z555,(R Z4714 u117 117),Z555,Z555⟩,⟨(R Z1789 u36 36),(R Z5295 u22 22),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u20 Z2673 20),Z5855,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3837,Z7202,Z3837,Z3837⟩⟩,⟨⟨(R Z806 u76 76),(R Z4852 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2019 71),(R (R Z5499 u91 91) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z6434,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4082 u14 14),(R Z7544 u116 116),(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4462 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z4986 u14 14) u32 32),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2264 u36 36),(R Z5737 u127 127),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3427,(R Z6840 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z368 71),(R Z4638 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1640,(R (R Z5220 u22 22) u91 91),Z1640,Z1640⟩,⟨(R u57 Z2509 57),(R Z5806 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3718,(R Z7058 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z682,(R (R Z4741 u14 14) u76 76),Z682,Z682⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5434 u32 32) u91 91),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u126 Z2812 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3883,(R Z7253 u28 28),Z3883,Z3883⟩⟩,⟨⟨Z859,(R (R Z4868 u76 76) u109 109),Z859,Z859⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5611 u32 32),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u57 Z3029 57),Z6713,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4211 u22 22),(R Z7589 u28 28),(R Z4211 u22 22),(R Z4211 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4247 u22 22),(R Z7685 u116 116),(R u65 Z19 65)⟩,⟨(R u20 Z971 20),(R Z4889 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5631 u32 32) u109 109) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z6750,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z287,Z4548,Z287,Z287⟩,⟨Z1222,(R Z5022 u14 14),Z1222,Z1222⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5761 u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,Z6889,Z3519,Z3519⟩⟩,⟨⟨(R u26 Z456 26),(R Z4670 u127 127),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1706,(R (R Z5267 u22 22) u127 127),Z1706,Z1706⟩,⟨Z2605,(R Z5826 u109 109),Z2605,Z2605⟩,⟨Z3763,(R Z7118 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4781 u22 22) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5467 u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2851,Z6110,Z2851,Z2851⟩,⟨(R Z4013 u76 76),(R Z7442 u116 116),(R Z4013 u76 76),(R Z4013 u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R Z4346 u91 91),(R (R Z7752 u28 28) u116 116),Z35⟩,⟨(R Z1049 u29 29),(R (R (R Z4924 u14 14) u22 22) u32 32),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2194,(R Z5650 u32 32),Z2194,Z2194⟩,⟨Z3333,Z6789,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z319 71),Z4582,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R (R Z5038 u14 14) u117 117),Z1358,Z1358⟩,⟨Z2418,Z5777,Z2418,Z2418⟩,⟨Z3611,Z6946,Z3611,Z3611⟩⟩,⟨⟨Z515,Z4699,Z515,Z515⟩,⟨(R u100 Z1749 100),(R Z5283 u22 22),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2657,(R Z5842 u127 127),Z2657,Z2657⟩,⟨Z3808,(R Z7168 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4829 u32 32) u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u7 Z1990 7),(R (R Z5485 u91 91) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u104 Z2920 104),Z6354,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R Z4038 u76 76),(R Z7512 u28 28),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4442 u32 32),(R Z7840 u116 116),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z4958 u14 14) u91 91) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2241,Z5722,Z2241,Z2241⟩,⟨Z3384,Z6814,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z336 7),(R Z4619 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1553,(R Z5054 u14 14),Z1553,Z1553⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5794 u109 109),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3671,(R Z7032 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z564,(R (R Z4718 u117 117) u127 127),Z564,Z564⟩,⟨(R u100 Z1794 100),(R (R Z5302 u22 22) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u20 Z2681 20),(R (R Z5859 u117 117) u127 127),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3859,Z7212,Z3859,Z3859⟩⟩,⟨⟨Z811,(R Z4856 u76 76),Z811,Z811⟩,⟨(R u104 (R u100 Z2057 100) 104),(R (R Z5503 u91 91) u117 117),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u121 Z2961 121),(R Z6534 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4100 u14 14),Z7561,(R Z4100 u14 14),(R Z4100 u14 14)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4467 u32 32) u127 127),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1161 71),(R (R (R Z4990 u14 14) u32 32) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2269,(R Z5743 u117 117),Z2269,Z2269⟩,⟨Z3437,(R (R Z6846 u28 28) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z389 1),(R Z4644 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5238 u22 22) u32 32),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z5810 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3725,Z7078,Z3725,Z3725⟩⟩,⟨⟨Z689,(R (R Z4745 u14 14) u76 76),Z689,Z689⟩,⟨Z1871,(R (R Z5438 u32 32) u91 91),Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R Z5990 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3947,Z7287,Z3947,Z3947⟩⟩,⟨⟨Z897,(R (R Z4872 u76 76) u117 117),Z897,Z897⟩,⟨(R u57 Z2086 57),(R Z5615 u32 32),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z6720,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4221 u22 22) u109 109),(R Z7594 u28 28),(R (R Z4221 u22 22) u109 109),(R (R Z4221 u22 22) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4252 u22 22) u127 127),(R Z7716 u116 116),(R u65 Z23 65)⟩,⟨(R u20 Z977 20),(R (R Z4893 u76 76) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2164,(R Z5638 u32 32),Z2164,Z2164⟩,⟨Z3231,Z6755,Z3231,Z3231⟩⟩,⟨⟨Z293,(R Z4558 u109 109),Z293,Z293⟩,⟨(R Z1229 u84 84),(R Z5026 u14 14),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2391 126),(R Z5765 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,Z6893,Z3563,Z3563⟩⟩,⟨⟨Z484,(R Z4680 u117 117),Z484,Z484⟩,⟨Z1730,(R Z5271 u22 22),Z1730,Z1730⟩,⟨Z2611,(R Z5830 u109 109),Z2611,Z2611⟩,⟨Z3780,(R Z7129 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4802 u76 76) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 Z1953 104),(R Z5471 u91 91),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2874 u117 117),(R Z6254 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R (R Z4019 u76 76) u109 109),(R (R Z7451 u28 28) u116 116),(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4355 u91 91) u117 117),(R (R Z7764 u28 28) u116 116),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z4929 u14 14) u22 22) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2207,Z5710,Z2207,Z2207⟩,⟨Z3341,Z6795,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z324 71),(R Z4587 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5042 u14 14),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2434,Z5781,Z2434,Z2434⟩,⟨Z3633,Z6960,Z3633,Z3633⟩⟩,⟨⟨(R Z541 u76 76),Z4704,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u100 Z1753 100),(R (R Z5287 u22 22) u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2662 u116 116),(R Z5846 u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3825,Z7188,Z3825,Z3825⟩⟩,⟨⟨Z787,(R (R Z4833 u32 32) u76 76),Z787,Z787⟩,⟨(R u7 Z1996 7),(R Z5489 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z6386,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4044 u76 76),(R Z7520 u116 116),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4448 u32 32),(R Z7851 u116 116),(R u65 Z71 65)⟩,⟨Z1129,(R (R Z4963 u14 14) u91 91),Z1129,Z1129⟩,⟨Z2246,(R Z5726 u109 109),Z2246,Z2246⟩,⟨Z3390,Z6828,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z342 7),(R Z4626 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5211 u22 22) u91 91),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2487,(R Z5798 u117 117),Z2487,Z2487⟩,⟨Z3677,Z7039,Z3677,Z3677⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4728 u127 127),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1805,(R (R Z5306 u22 22) u127 127),Z1805,Z1805⟩,⟨Z2735,(R Z5863 u117 117),Z2735,Z2735⟩,⟨Z3863,Z7220,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4860 u76 76) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5507 u91 91) u127 127),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6554 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4107 u14 14) u117 117),(R Z7568 u28 28),(R (R Z4107 u14 14) u117 117),(R (R Z4107 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨Z194,(R Z4523 u109 109),Z194,Z194⟩,⟨(R u71 Z1169 71),(R Z5010 u14 14),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2274,(R (R Z5749 u117 117) u127 127),Z2274,Z2274⟩,⟨Z3446,(R Z6867 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z418 65),Z4650,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R (R Z5242 u22 22) u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2525 57),Z5814,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3733,(R Z7085 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4749 u14 14) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1893,(R (R (R Z5442 u32 32) u91 91) u127 127),Z1893,Z1893⟩,⟨Z2827,Z6046,Z2827,Z2827⟩,⟨(R (R Z3982 u22 22) u76 76),(R Z7322 u28 28),(R (R Z3982 u22 22) u76 76),(R (R Z3982 u22 22) u76 76)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4876 u76 76) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R Z5619 u32 32),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z6731,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4226 u22 22),Z7615,(R Z4226 u22 22),(R Z4226 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4237 u22 22) u117 117),(R Z7628 u116 116),(R u1 Z12 1)⟩,⟨(R u20 Z926 20),(R (R (R Z4882 u76 76) u109 109) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u121 Z2125 121),(R (R Z5624 u32 32) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6738 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4535,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z5015 u14 14),Z1182,Z1182⟩,⟨(R u100 Z2285 100),Z5754,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3501,(R Z6881 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z428 65),(R Z4658 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1694 65),(R Z5258 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R (R Z5819 u109 109) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3753,(R Z7093 u116 116),Z3753,Z3753⟩⟩,⟨⟨Z705,(R (R Z4774 u22 22) u76 76),Z705,Z705⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5460 u91 91) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2833,Z6070,Z2833,Z2833⟩,⟨(R (R Z3997 u32 32) u76 76),(R Z7401 u28 28),(R (R Z3997 u32 32) u76 76),(R (R Z3997 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4331 u91 91),(R Z7734 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z989 20),(R (R Z4898 u76 76) u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2183,(R (R Z5643 u32 32) u117 117),Z2183,Z2183⟩,⟨Z3317,(R Z6762 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z304 7),Z4567,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R (R Z5031 u14 14) u109 109),Z1235,Z1235⟩,⟨Z2402,(R Z5770 u117 117),Z2402,Z2402⟩,⟨Z3572,(R Z6899 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z491 u90 90),(R Z4689 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1735 u36 36),(R (R Z5276 u22 22) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2623,(R Z5835 u109 109),Z2623,Z2623⟩,⟨Z3787,(R (R Z7135 u28 28) u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4807 u76 76) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1962 104),(R Z5478 u91 91),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2885,Z6318,Z2885,Z2885⟩,⟨(R Z4026 u76 76),Z7490,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4366 u91 91) u127 127),(R Z7817 u116 116),(R u1 Z44 1)⟩,⟨Z1109,(R (R Z4934 u14 14) u22 22),Z1109,Z1109⟩,⟨Z2224,Z5715,Z2224,Z2224⟩,⟨Z3359,(R Z6804 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z329 71),Z4602,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5047 u14 14) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2452 u127 127),Z5786,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3645,(R Z6998 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z550,(R Z4709 u117 117),Z550,Z550⟩,⟨Z1765,(R Z5292 u22 22),Z1765,Z1765⟩,⟨Z2668,(R Z5851 u127 127),Z2668,Z2668⟩,⟨Z3830,Z7198,Z3830,Z3830⟩⟩,⟨⟨Z800,(R Z4849 u76 76),Z800,Z800⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5496 u91 91),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2949 121),Z6418,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4070 u14 14) u32 32),(R (R Z7529 u28 28) u116 116),(R (R Z4070 u14 14) u32 32),(R (R Z4070 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4458 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4983 u14 14) u32 32) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2255,Z5733,Z2255,Z2255⟩,⟨Z3422,Z6836,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z365 71),(R Z4632 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5216 u22 22) u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u104 Z2498 104),(R Z5803 u117 117),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3713,Z7049,Z3713,Z3713⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4736 u14 14) u76 76) u91 91),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5312 u22 22) u127 127),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5868 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3880,(R Z7246 u116 116),Z3880,Z3880⟩⟩,⟨⟨(R u65 Z853 65),(R Z4865 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z2071 104),(R Z5608 u32 32),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3020 57),Z6658,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4120 u14 14) u127 127),(R Z7586 u116 116),(R (R Z4120 u14 14) u127 127),(R (R Z4120 u14 14) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4243 u22 22),(R Z7632 u116 116),(R u1 Z16 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4886 u76 76),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2145,(R (R (R Z5628 u32 32) u109 109) u117 117),Z2145,Z2145⟩,⟨(R (R Z3119 u116 116) u128 128),Z6745,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z247,Z4543,Z247,Z247⟩,⟨Z1210,(R Z5019 u14 14),Z1210,Z1210⟩,⟨(R (R Z2316 u46 46) u61 61),Z5758,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3512,Z6886,Z3512,Z3512⟩⟩,⟨⟨(R u26 Z443 26),Z4666,(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u65 Z1701 65),(R (R Z5264 u22 22) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5823 u109 109),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3759,Z7103,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4778 u22 22) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1931,(R Z5464 u91 91),Z1931,Z1931⟩,⟨Z2842,(R Z6094 u116 116),Z2842,Z2842⟩,⟨(R Z4009 u76 76),(R Z7413 u28 28),(R Z4009 u76 76),(R Z4009 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4342 u91 91),(R Z7742 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z4902 u76 76) u127 127),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2188,(R (R Z5647 u32 32) u117 117),Z2188,Z2188⟩,⟨Z3326,Z6782,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z316 7),(R Z4573 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R (R Z5035 u14 14) u109 109) u127 127),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2409,Z5774,Z2409,Z2409⟩,⟨Z3608,(R Z6915 u116 116),Z3608,Z3608⟩⟩,⟨⟨Z499,(R Z4694 u117 117),Z499,Z499⟩,⟨Z1743,(R Z5280 u22 22),Z1743,Z1743⟩,⟨Z2635,(R Z5839 u117 117),Z2635,Z2635⟩,⟨Z3803,(R Z7156 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4811 u76 76) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1968,(R (R Z5482 u91 91) u109 109),Z1968,Z1968⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6342 u116 116),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨(R (R Z4035 u76 76) u117 117),(R Z7499 u116 116),(R (R Z4035 u76 76) u117 117),(R (R Z4035 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4434 u32 32),(R Z7830 u116 116),(R u65 Z64 65)⟩,⟨Z1118,(R (R Z4955 u14 14) u91 91),Z1118,Z1118⟩,⟨Z2238,Z5719,Z2238,Z2238⟩,⟨Z3376,(R Z6808 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z333 71),(R Z4608 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5051 u14 14) u117 117),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5791 u109 109),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3661,Z7024,Z3661,Z3661⟩⟩,⟨⟨Z557,(R Z4715 u117 117),Z557,Z557⟩,⟨(R Z1790 u36 36),(R Z5296 u22 22),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u20 Z2675 20),(R Z5856 u127 127),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3840,Z7204,Z3840,Z3840⟩⟩,⟨⟨(R Z807 u76 76),(R Z4853 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2021 71),(R Z5500 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),(R Z6442 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4084 u14 14),(R Z7550 u116 116),(R Z4084 u14 14),(R Z4084 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4463 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2266 u36 36),Z5740,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3428,(R Z6841 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4640 u109 109),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1649,(R (R (R Z5221 u22 22) u91 91) u127 127),Z1649,Z1649⟩,⟨(R u57 Z2512 57),(R Z5807 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3719,Z7071,Z3719,Z3719⟩⟩,⟨⟨Z683,(R (R Z4742 u14 14) u76 76),Z683,Z683⟩,⟨(R u100 Z1859 100),(R (R (R Z5435 u32 32) u91 91) u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2813 126),(R Z5872 u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3884,(R Z7254 u28 28),Z3884,Z3884⟩⟩,⟨⟨Z864,(R Z4869 u76 76),Z864,Z864⟩,⟨(R u104 Z2076 104),(R Z5612 u32 32),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3030 57),Z6714,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4214 u22 22),(R Z7590 u28 28),(R Z4214 u22 22),(R Z4214 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4248 u22 22),(R Z7690 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z973 20),(R (R Z4890 u76 76) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2160 u58 58),(R Z5632 u32 32),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3205 126),Z6751,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z288,(R Z4551 u127 127),Z288,Z288⟩,⟨Z1223,(R Z5023 u14 14),Z1223,Z1223⟩,⟨(R u126 Z2386 126),(R Z5762 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,Z6890,Z3521,Z3521⟩⟩,⟨⟨(R u26 Z460 26),(R Z4671 u127 127),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1712,(R Z5268 u22 22),Z1712,Z1712⟩,⟨(R Z2607 u116 116),(R (R Z5827 u109 109) u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3775,Z7124,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4782 u22 22) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5468 u91 91),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2858,(R Z6130 u28 28),Z2858,Z2858⟩,⟨(R Z4014 u76 76),(R Z7446 u28 28),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4350 u91 91),(R Z7753 u28 28),(R u1 Z36 1)⟩,⟨(R u93 Z1051 93),(R (R Z4926 u14 14) u22 22),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2196,(R (R Z5652 u32 32) u127 127),Z2196,Z2196⟩,⟨Z3335,Z6790,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z320 71),Z4583,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R Z5039 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2423,(R Z5778 u127 127),Z2423,Z2423⟩,⟨Z3613,Z6947,Z3613,Z3613⟩⟩,⟨⟨Z519,Z4700,Z519,Z519⟩,⟨(R u100 Z1750 100),(R (R Z5284 u22 22) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2658,(R Z5843 u117 117),Z2658,Z2658⟩,⟨Z3821,(R Z7170 u116 116),Z3821,Z3821⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z4830 u32 32) u76 76) u109 109),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u7 Z1992 7),(R (R Z5486 u91 91) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6362 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4040 u76 76),Z7515,(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4443 u32 32),Z7841,(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),(R (R Z4960 u14 14) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2242,Z5723,Z2242,Z2242⟩,⟨Z3385,Z6815,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z337 7),(R Z4622 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1571,(R (R Z5055 u14 14) u127 127),Z1571,Z1571⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z5795 u109 109) u127 127),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3672,(R Z7036 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4719 u117 117) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u100 Z1796 100),(R (R Z5303 u22 22) u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u20 Z2684 20),Z5860,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3860,(R Z7213 u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u1 Z817 1),(R Z4857 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z2058 104),(R (R Z5504 u91 91) u117 117),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2962 121),(R Z6538 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4103 u14 14),(R Z7562 u116 116),(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4513,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1163 71),(R Z5002 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2270 100),Z5745,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3439,(R Z6847 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4646 u109 109) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5239 u22 22) u32 32) u109 109),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2521 57),(R Z5811 u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3727,(R Z7080 u116 116),Z3727,Z3727⟩⟩,⟨⟨Z691,(R (R Z4746 u14 14) u76 76),Z691,Z691⟩,⟨Z1873,(R (R (R Z5439 u32 32) u91 91) u117 117),Z1873,Z1873⟩,⟨(R Z2821 u117 117),(R Z6022 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R (R Z3974 u14 14) u76 76),(R Z7288 u116 116),(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩,⟨⟨Z909,(R Z4873 u76 76),Z909,Z909⟩,⟨(R u57 Z2089 57),(R (R Z5616 u32 32) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6721 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4222 u22 22) u109 109),(R (R Z7595 u28 28) u116 116),(R (R Z4222 u22 22) u109 109),(R (R Z4222 u22 22) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4318 u32 32) u91 91),Z7719,(R u65 Z24 65)⟩,⟨(R u20 Z980 20),(R (R Z4894 u76 76) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2166,(R (R Z5639 u32 32) u117 117),Z2166,Z2166⟩,⟨(R (R Z3232 u61 61) u64 64),Z6756,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z294,(R Z4559 u109 109),Z294,Z294⟩,⟨(R Z1230 u84 84),(R Z5027 u14 14),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u126 Z2393 126),(R Z5766 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,Z6894,Z3564,Z3564⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4683,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1731,(R Z5272 u22 22),Z1731,Z1731⟩,⟨(R Z2612 u116 116),(R (R Z5831 u109 109) u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3782,(R Z7130 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4803 u76 76) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 Z1954 104),(R (R Z5472 u91 91) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6294,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4022 u76 76),Z7476,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4358 u91 91),(R (R Z7766 u28 28) u116 116),(R u1 Z40 1)⟩,⟨Z1103,(R (R Z4930 u14 14) u22 22),Z1103,Z1103⟩,⟨Z2210,Z5711,Z2210,Z2210⟩,⟨Z3351,(R Z6796 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z325 71),(R Z4590 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5043 u14 14) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5782 u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3635,(R Z6961 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4705 u127 127),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u100 Z1754 100),(R (R (R Z5288 u22 22) u109 109) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2663 u116 116),(R Z5847 u117 117),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3826,Z7189,Z3826,Z3826⟩⟩,⟨⟨Z788,(R (R (R Z4834 u32 32) u76 76) u117 117),Z788,Z788⟩,⟨(R u7 Z1997 7),(R (R Z5490 u91 91) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),(R Z6394 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4045 u76 76) u127 127),Z7521,(R (R Z4045 u76 76) u127 127),(R (R Z4045 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨Z88,(R Z4450 u32 32),(R Z7852 u116 116),Z88⟩,⟨(R u7 Z1132 7),(R (R Z4964 u14 14) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2248,(R Z5727 u109 109),Z2248,Z2248⟩,⟨Z3412,(R Z6829 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z361 71),(R Z4627 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1578 u32 32),(R (R Z5212 u22 22) u91 91),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u104 Z2489 104),Z5799,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3707,Z7040,Z3707,Z3707⟩⟩,⟨⟨(R Z625 u29 29),(R Z4730 u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1817,(R (R Z5307 u22 22) u117 117),Z1817,Z1817⟩,⟨Z2738,(R Z5864 u117 117),Z2738,Z2738⟩,⟨Z3864,Z7223,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z845 65),(R Z4861 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z2064 104),(R (R Z5508 u91 91) u127 127),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6562 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4111 u14 14),(R Z7578 u28 28),(R Z4111 u14 14),(R Z4111 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4526,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5011 u14 14) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2276 100),Z5750,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3469,Z6868,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z421 65),Z4652,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z5815 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3735,Z7086,Z3735,Z3735⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4750 u14 14) u76 76) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1894,(R Z5454 u91 91),Z1894,Z1894⟩,⟨Z2828,Z6050,Z2828,Z2828⟩,⟨(R (R Z3984 u22 22) u76 76),Z7337,(R (R Z3984 u22 22) u76 76),(R (R Z3984 u22 22) u76 76)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4877 u76 76) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2112 121),(R Z5620 u32 32),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6733,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩,⟨(R Z4228 u22 22),(R Z7616 u116 116),(R Z4228 u22 22),(R Z4228 u22 22)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31638 ok31638)
