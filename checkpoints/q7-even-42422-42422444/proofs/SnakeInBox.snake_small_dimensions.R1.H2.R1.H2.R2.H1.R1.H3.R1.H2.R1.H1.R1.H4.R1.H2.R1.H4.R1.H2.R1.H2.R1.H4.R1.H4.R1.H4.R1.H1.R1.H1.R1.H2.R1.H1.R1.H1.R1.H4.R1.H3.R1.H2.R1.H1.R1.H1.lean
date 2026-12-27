import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s32353 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235835932) (lf 1071957877524906022) (lf 90117)) (node (lf 15369281699) (lf 7896071240443822080028) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 136352864600136) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 8191029983444245594120) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 963880280480464968) (lf 972885278631592004) (lf 1155211)) (node (lf 1062946280693907596) (lf 7896071249239915102252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51132995625029) (lf 786522) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018049) (lf 8191210127429340741640) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269907) (lf 136348770959466) (lf 1269907) (lf 1269907)) (node (lf 100617327796375) (lf 900819988146356278) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006221000) (lf 1130491477466808342) (lf 136354006221000) (lf 136354006221000)) (node (lf 3359031) (lf 7969732112650693017622) (lf 3359031) (lf 3359031))) (node (node (lf 10805813389) (lf 1026932871938015256) (lf 10805813389) (lf 10805813389)) (node (lf 1153027620231119008) (lf 7114276922) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1062975421309026468) (lf 1130500274902138922) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359083) (lf 792721502327144480) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 94567328989228) (lf 7010555475006696325162) (lf 1597575)) (node (lf 1035927981531652230) (lf 9150503880653881835548) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132458688525) (lf 1117004865827766348) (lf 51132458688525) (lf 51132458688525)) (node (lf 1728691) (lf 7010483398720960593928) (lf 1728691) (lf 1728691))) (node (node (lf 112710479126669) (lf 116557561462868) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 8486421102795223040044) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 16643981408) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 1071931485487693832) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 85767946993688) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 8412679167994082541622) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 1130496975293464602) (lf 6510321749) (lf 6510321749)) (node (lf 3506497) (lf 101165136936982) (lf 3506497) (lf 3506497))) (node (node (lf 10805829787) (lf 136347495645208) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 900825485704495168) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 138000521297968) (lf 57731273498697) (lf 57731273498697)) (node (lf 3449251) (lf 972865487422292000) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122437) (lf 100064887046198) (lf 855780693203468336) (lf 1122437)) (node (lf 58827026571307) (lf 10469769244) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 116555346821204) (lf 6375989323) (lf 6375989323)) (node (lf 16577650871) (lf 6494001586253917896712) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695889) (lf 14362001419) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 11543461932) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 1130485978969063432) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 7010501415318493364236) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346057) (lf 1035922479140667416) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211759) (lf 9150620988537844842550) (lf 35738356211759) (lf 35738356211759)) (node (lf 122609909481630) (lf 138001058627616) (lf 122609909481630) (lf 122609909481630)) (node (lf 3342667) (lf 6272640667264605274138) (lf 3342667) (lf 3342667))) (node (node (lf 53328528744465) (lf 7527046286976412385308) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377247941) (lf 105560230592576) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288176133265261412394) (lf 1130514570298343492) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 136348770959367) (lf 765702103586127908) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1368199) (lf 126452897726522) (lf 130854232637510) (lf 1368199)) (node (lf 33538124898341) (lf 100067101294636) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679505) (lf 1117010363385856086) (lf 1679505) (lf 1679505)) (node (lf 1007707) (lf 7010555456314998652936) (lf 1007707) (lf 1007707))) (node (node (lf 3288473609) (lf 9329000544) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680295) (lf 918834384642457654) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865689) (lf 1130485979237498892) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244321) (lf 909828289194442764) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897410068490) (lf 963875879145439256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356260913) (lf 109957605818426) (lf 35738356260913) (lf 35738356260913)) (node (lf 15504023779) (lf 1130525563267301412) (lf 15504023779) (lf 15504023779)) (node (lf 3440987) (lf 8191210137324945391642) (lf 3440987) (lf 3440987))) (node (node (lf 2886000675) (lf 819740900531290140) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 963880277460566088) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 5682227753418909384712) (lf 1957999) (lf 1957999)) (node (lf 125353386082328) (lf 765703200816054310) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 548875) (lf 1116978478555529244) (lf 855775195645329446) (lf 548875)) (node (lf 15369281669) (lf 8486367050803601473564) (lf 15369281669) (lf 15369281669)) (node (lf 58829979623499) (lf 954875278302806092) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 6272586614173472079880) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 1026930675532202056) (lf 999917870841004102) (lf 1155085)) (node (lf 3288719403) (lf 9150449846254446313516) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262711230532) (lf 1117019159478976602) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3219847) (lf 7969876220142187741192) (lf 3219847) (lf 3219847))) (node (node (lf 12013723795) (lf 1138794) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 8412634131997808754742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398212635) (lf 1130500273559961622) (lf 51133398212635) (lf 51133398212635)) (node (lf 3391803) (lf 747680006213517334) (lf 3391803) (lf 3391803))) (node (node (lf 990879889489084556) (lf 116554675683352) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 786490) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 1130511270018580522) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244399) (lf 909828290536620064) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1335443) (lf 100064886734902) (lf 792726999885283370) (lf 1335443)) (node (lf 7046750245) (lf 9150539909450900865052) (lf 7046750245) (lf 7046750245)) (node (lf 13758980293) (lf 9150611993433217990732) (lf 13758980293) (lf 13758980293)) (node (lf 958549) (lf 8191075019440519381000) (lf 958549) (lf 958549))) (node (node (lf 7526974222789667537028) (lf 1117009264881107028) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 7896161321232462676012) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 1117018059967381604) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 5903651734897633214476) (lf 3195149) (lf 3195149))) (node (node (lf 84022336846697872777953286) (lf 85769020735512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178124558541550665754) (lf 1035927976699183158) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 1130507970409906202) (lf 6241820701) (lf 6241820701)) (node (lf 3195205) (lf 882787997316579350) (lf 3195205) (lf 3195205))) (node (node (lf 10671579287) (lf 7114326040) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 8486421113790339317824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274569) (lf 138002266783818) (lf 7047274569) (lf 7047274569)) (node (lf 3187075) (lf 6494001601647080685604) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 100064887128118) (lf 972874283515314224) (lf 11074117765)) (node (lf 58827831861283) (lf 9150620974244193681436) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449862223) (lf 1035944469373648980) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583272) (lf 747672309632122888) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302663) (lf 126453166162010) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 11543511084) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 1130494775062216712) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522841) (lf 7453232280287582666764) (lf 3522841) (lf 3522841))) (node (node (lf 10330573015638421454856) (lf 963870381587218456) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11732417495893935505438) (lf 136351656640566) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122609909481630) (lf 1130514567882424352) (lf 122609909481630) (lf 122609909481630)) (node (lf 3375445) (lf 747682205236772890) (lf 3375445) (lf 3375445))) (node (node (lf 87046201075363972919820304) (lf 774704904257503260) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7822338331541218279556) (lf 126456722931776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742821) (lf 138002265882694) (lf 7315742821) (lf 7315742821)) (node (lf 100064886702104) (lf 792723701350400036) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 4899151881) (lf 475147) (lf 118759604682840) (lf 4899151881)) (node (lf 26941055082509) (lf 954857684640153644) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1117010363385905238) (lf 5839167571) (lf 5839167571)) (node (lf 1007677) (lf 855785093397463048) (lf 1007677) (lf 1007677))) (node (node (lf 11879456909) (lf 1138784) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161687) (lf 1035927976698921014) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426767385) (lf 1130494775330652172) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309863) (lf 909804095509413900) (lf 3309863) (lf 3309863))) (node (node (lf 86871821664394) (lf 1035933474257109016) (lf 86871821664394) (lf 86871821664394)) (node (lf 1441187619047702560) (lf 1035940071326974010) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15504007331) (lf 1130500274633703462) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 7969732118148251156512) (lf 3318163) (lf 3318163))) (node (node (lf 15235063971) (lf 900805692213379100) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 1117002666804461640) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911055) (lf 7010393326728413020168) (lf 16040911055) (lf 16040911055)) (node (lf 9329000472) (lf 8781415882289246978086) (lf 9329000472) (lf 9329000472))))) (node (node (node (node (lf 1106053) (lf 94561892663303) (lf 972868784883286054) (lf 1106053)) (node (lf 6912663591) (lf 7527172387765978988572) (lf 6912663591) (lf 6912663591)) (node (lf 99740291233317385788735498) (lf 9150548943038434689100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 693629114103578632) (lf 2023651) (lf 2023651))) (node (node (lf 42333143932933) (lf 13422362635) (lf 8191327257303536304202) (lf 42333143932933)) (node (lf 3154468903) (lf 8412616112101741101100) (lf 3154468903) (lf 3154468903)) (node (lf 14832804051) (lf 16643981402) (lf 14832804051) (lf 14832804051)) (node (lf 3293443) (lf 972852292208869384) (lf 3293443) (lf 3293443))) (node (node (lf 1286291) (lf 774704900767711256) (lf 1286291) (lf 1286291)) (node (lf 12953526455) (lf 7896161326730020814902) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961290) (lf 137998776188950) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211583) (lf 828755799991205910) (lf 3211583) (lf 3211583))) (node (node (lf 4228128799) (lf 14227767320) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 126450951569466) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 138000118644778) (lf 135805726941351) (lf 135805726941351)) (node (lf 3482023) (lf 855771897110446112) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 918834384642424843) (lf 101166479114282) (lf 1089541)) (node (lf 3288637449) (lf 117658213859356) (lf 3288637449) (lf 3288637449)) (node (lf 14832738501) (lf 1117004865827848268) (lf 14832738501) (lf 14832738501)) (node (lf 8121147447) (lf 6493992579054663139336) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 117656804606038) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 9150539918246993887276) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 16643981418) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 6493947545257412608012) (lf 3162383) (lf 3162383))) (node (node (lf 118209782145171) (lf 864785690750451736) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 1035927976699232310) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 1130522264061280282) (lf 14832738461) (lf 14832738461)) (node (lf 3260743) (lf 972859989864153110) (lf 3260743) (lf 3260743))) (node (node (lf 14966579351) (lf 15301640216) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 116561118134336) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121032777) (lf 1130511271360757822) (lf 8121032777) (lf 8121032777)) (node (lf 3416479) (lf 7453232293481722200100) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 12214255627) (lf 104465953521726) (lf 13221798021)) (node (lf 96218878664867) (lf 136349911810076) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 8486529211176512684116) (lf 14966972619) (lf 14966972619)) (node (lf 141303956054201) (lf 6494019600652427411464) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1695903) (lf 136348770959450) (lf 1695903) (lf 1695903)) (node (lf 1466515) (lf 1035922479409578028) (lf 1466515) (lf 1466515)) (node (lf 66526426882121) (lf 1130507969201946632) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 7010528436916257636364) (lf 3277083) (lf 3277083))) (node (node (lf 32437539397651) (lf 105557411708952) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691372703) (lf 963875879145439290) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517664) (lf 1130494776941264932) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490133) (lf 6494019610548032061466) (lf 3490133) (lf 3490133))) (node (node (lf 88521290514576) (lf 9150359765465805717532) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412670172896167501956) (lf 8486421118188385828936) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315693613) (lf 1130522267282505802) (lf 7315693613) (lf 7315693613)) (node (lf 109960491499544) (lf 855774096133701668) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 900799099506311300) (lf 963875882433953856) (lf 882809985267433534) (lf 900799099506311300)) (node (lf 90673421238059478307602444) (lf 1026915279751823404) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102157552558725185994768402) (lf 9150621006130030886998) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105595) (lf 972878683709308936) (lf 2105595) (lf 2105595))) (node (node (lf 1187977) (lf 15301640203) (lf 1187977) (lf 1187977)) (node (lf 101717107957927) (lf 7379562420672666271798) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441764553) (lf 1130507969470382092) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260715) (lf 828747003898052630) (lf 3260715) (lf 3260715))) (node (node (lf 85837127663781805736280076) (lf 963880277192015896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197744825) (lf 116554675683386) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076773038304280644) (lf 1130511269750145062) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490145) (lf 828753601639006240) (lf 3490145) (lf 3490145))) (node (node (lf 12013887651) (lf 1026906483658801180) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 8486529204579442917448) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960177) (lf 6051207670890045292552) (lf 16040960177) (lf 16040960177)) (node (lf 1138712) (lf 792724800862027814) (lf 1138712) (lf 1138712))))) (node (node (node (node (lf 1597573) (lf 94564040146955) (lf 8781559997477323096102) (lf 1597573)) (node (lf 127005875364007) (lf 7896125283639350624284) (lf 127005875364007) (lf 127005875364007)) (node (lf 112163810721930) (lf 13690945612) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056403) (lf 6125039683181291503624) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 1026932874555457612) (lf 1071978764487688286) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 7822338316140471222316) (lf 7449468967) (lf 7449468967)) (node (lf 14832804037) (lf 126450951569504) (lf 14832804037) (lf 14832804037)) (node (lf 3514795) (lf 8191264170624869285896) (lf 3514795) (lf 3514795))) (node (node (lf 14295474309) (lf 900805692213133336) (lf 14295474309) (lf 14295474309)) (node (lf 136352328261814) (lf 8486457137089800208438) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 1130534358420930582) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 855785094336987158) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 1035945568885194776) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 868410) (lf 15235375299) (lf 15235375299)) (node (lf 135255434215590) (lf 1130511270421233712) (lf 135255434215590) (lf 135255434215590)) (node (lf 3252619) (lf 972865486348402720) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 963870384875814966) (lf 909820590197129258) (lf 2483134469)) (node (lf 1333122667527847972) (lf 1026906483659112476) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 15906480269) (lf 8412679184486756958292) (lf 15906480269) (lf 15906480269)) (node (lf 16712130775) (lf 7969732104954111623176) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187979) (lf 1035945571368353878) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 117659287601196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798002144061571222) (lf 138000118751274) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293455) (lf 6272613637970259607564) (lf 3293455) (lf 3293455))) (node (node (lf 963870385950048390) (lf 963864884028997656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 1026920777712959542) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 1130493677161185312) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162443) (lf 7453205266386399789082) (lf 3162443) (lf 3162443))) (node (node (lf 35736342732825) (lf 16643981336) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840344261) (lf 1116998268757950528) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076801099) (lf 1130525565012131902) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539325) (lf 6494019616045590200356) (lf 3539325) (lf 3539325)))) (node (node (node (lf 319495) (lf 116557561364538) (lf 999906881764573252) (lf 319495)) (node (lf 95668988559498) (lf 819749696221659180) (lf 95668988559498) (lf 95668988559498)) (node (lf 1695949) (lf 14227947604) (lf 1695949) (lf 1695949)) (node (lf 136905708208312) (lf 7453250292487068925960) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1140957193) (lf 1138778) (lf 1140957193) (lf 1140957193)) (node (lf 1466533) (lf 11543593004) (lf 1466533) (lf 1466533)) (node (lf 66526963769429) (lf 1130522262853320712) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490077) (lf 765688909446594572) (lf 3490077) (lf 3490077))) (node (node (lf 50031738707987) (lf 136347495383064) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935485086) (lf 1035933474257109050) (lf 105565935485086) (lf 105565935485086)) (node (lf 1859683) (lf 1130507971080994852) (lf 1859683) (lf 1859683)) (node (lf 3178841) (lf 909828290133966874) (lf 3178841) (lf 3178841))) (node (node (lf 105563922071696) (lf 7527091322972686172188) (lf 105563922071696) (lf 105563922071696)) (node (lf 98531217785703672605851654) (lf 954873078608461896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941677) (lf 138003608305758) (lf 1941677) (lf 1941677)) (node (lf 9060433944) (lf 999889284209819684) (lf 9060433944) (lf 9060433944)))) (node (node (node (lf 106507) (lf 1116998269764829248) (lf 999903577860980798) (lf 106507)) (node (lf 97318390243469) (lf 11543199788) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 136353804124246) (lf 14430134467) (lf 14430134467)) (node (lf 2105565) (lf 7231979435594699227144) (lf 2105565) (lf 2105565))) (node (node (lf 1204243) (lf 1117019160754192486) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 864791190456238134) (lf 135802505339063) (lf 135802505339063)) (node (lf 1117012018962530504) (lf 1130525561656688652) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3440941) (lf 8191075027137100775446) (lf 3440941) (lf 3440941))) (node (node (lf 88521223397517) (lf 13422362648) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197695649) (lf 117654187327546) (lf 141300197695649) (lf 141300197695649)) (node (lf 125909316706469) (lf 1130525563401519142) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424613) (lf 6494019613846566944800) (lf 3424613) (lf 3424613))) (node (node (lf 6778298403) (lf 10469457948) (lf 6778298403) (lf 6778298403)) (node (lf 13490495625) (lf 9150620998433449492552) (lf 13490495625) (lf 13490495625)) (node (lf 1941681) (lf 7231799291609604079624) (lf 1941681) (lf 1941681)) (node (lf 900805696709787676) (lf 909828290939273254) (lf 900805696709787676) (lf 900805696709787676)))))) (node (node (node (node (node (lf 155653) (lf 85771235885084) (lf 855775193363628070) (lf 155653)) (node (lf 11611185285) (lf 864776896402423836) (lf 11611185285) (lf 11611185285)) (node (lf 58829174317131) (lf 954875277229064268) (lf 58829174317131) (lf 58829174317131)) (node (lf 974931) (lf 675614717875765256) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 109960491647048) (lf 1071964470836527172) (lf 1269899)) (node (lf 1062944631225090188) (lf 864785692898099244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632900) (lf 1117018059967332442) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105537) (lf 855758702970912776) (lf 2105537) (lf 2105537))) (node (node (lf 1466515) (lf 868359) (lf 1466515) (lf 1466515)) (node (lf 105015642742935) (lf 109963377180726) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354006204616) (lf 1130493676490096662) (lf 136354006204616) (lf 136354006204616)) (node (lf 3408183) (lf 738672809240461334) (lf 3408183) (lf 3408183))) (node (node (lf 14832378013) (lf 1117004865827602456) (lf 14832378013) (lf 14832378013)) (node (lf 1153027620231053472) (lf 136347495645242) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 129757741613220) (lf 101166479220778) (lf 129757741613220) (lf 129757741613220)) (node (lf 3391851) (lf 855785095008075808) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 792726997603581994) (lf 1204363)) (node (lf 8486322024707295297670) (lf 112160655638556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 13690994764) (lf 59928551710733) (lf 59928551710733)) (node (lf 1126035161941164210) (lf 7231844327605877866504) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112711552835717) (lf 1026937272601968724) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 918828889097732140) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 1035953265735155812) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260681) (lf 6051207673089068548108) (lf 3260681) (lf 3260681))) (node (node (lf 30238247673875) (lf 85768349646872) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638576115739) (lf 8486466144289054965814) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321741) (lf 1130500273828397082) (lf 6510321741) (lf 6510321741)) (node (lf 3522881) (lf 8191210135125922136086) (lf 3522881) (lf 3522881))) (node (node (lf 10805829783) (lf 737304) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 109964048269376) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274597) (lf 1130534360165761072) (lf 7047274597) (lf 7047274597)) (node (lf 3473785) (lf 8781623044573571514400) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074084997) (lf 1026920779927552054) (lf 882802290967740464) (lf 11074084997)) (node (lf 58827831877675) (lf 9150611967044938924060) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1117009263874228308) (lf 7449731147) (lf 7449731147)) (node (lf 1117028512710705334) (lf 828753600028393480) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302667) (lf 14362435670) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 1035922479141093420) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 1130488177992351752) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 7969732107153134878732) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233353) (lf 1116987273641295896) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576148527) (lf 126456051843126) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967029918) (lf 1130507970812559392) (lf 14967029918) (lf 14967029918)) (node (lf 3457357) (lf 6494001596149522546714) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293657) (lf 7822194192156302082076) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311429) (lf 1116998268757999680) (lf 125907840311429) (lf 125907840311429)) (node (lf 109412288167125515646877738) (lf 1130525565414785092) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 85770966892568) (lf 828759099465662500) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1122313) (lf 9329000506) (lf 999910180299456586) (lf 1122313)) (node (lf 24741897609229) (lf 864785690750566444) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646737) (lf 14362034262) (lf 1646737) (lf 1646737)) (node (lf 1007675) (lf 7231916385199915925512) (lf 1007675) (lf 1007675))) (node (node (lf 3288604689) (lf 136348770959456) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680279) (lf 954863182198292534) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769417) (lf 1130488178260787212) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 972878683977744396) (lf 3277089) (lf 3277089))) (node (node (lf 711654513434574986) (lf 105559156588568) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356260897) (lf 1035937872303685690) (lf 35738356260897) (lf 35738356260897)) (node (lf 15369789635) (lf 137999715991588) (lf 15369789635) (lf 15369789635)) (node (lf 3473755) (lf 6125057710773940551712) (lf 3473755) (lf 3473755))) (node (node (lf 11208532131) (lf 8486322014807327686684) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 963880277863219272) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076833871) (lf 6051162634893771505672) (lf 61030076833871) (lf 61030076833871)) (node (lf 125353654517784) (lf 7453250308979743342630) (lf 125353654517784) (lf 125353654517784))))) (node (node (node (node (lf 286739) (lf 1116978478823964700) (lf 882796791127900198) (lf 286739)) (node (lf 1026915284114751620) (lf 864776897476165660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 9150539935839179931724) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 6493947543058389352456) (lf 679987) (lf 679987))) (node (node (lf 24740957921293) (lf 1035937874786959432) (lf 118754235842630) (lf 24740957921293)) (node (lf 3288719399) (lf 105564659515436) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 15435874394) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227907) (lf 8191237149027105013768) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 16644104312) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 8486421108292781178934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905947) (lf 138001058545686) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473723) (lf 7969741119849947774998) (lf 3473723) (lf 3473723))) (node (node (lf 1302559) (lf 1026937269984591896) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1035953265466703930) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 138000118366250) (lf 57731273252903) (lf 57731273252903)) (node (lf 3285391) (lf 972878685319921696) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 864791193073483830) (lf 909828291207708714) (lf 1597587)) (node (lf 3288653833) (lf 116558702215196) (lf 3288653833) (lf 3288653833)) (node (lf 14832738507) (lf 125358016593996) (lf 14832738507) (lf 14832738507)) (node (lf 2023543) (lf 720650714149552136) (lf 2023543) (lf 2023543))) (node (node (lf 7527046280383705464964) (lf 1117009265149542484) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 954857685043019820) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 15301689444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 6051225687487578062860) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 1116978477548142616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178115550791936065562) (lf 1116992771199811638) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241755165) (lf 1130511268944838682) (lf 6241755165) (lf 6241755165)) (node (lf 3162439) (lf 972859988790263830) (lf 3162439) (lf 3162439))) (node (node (lf 12819095707) (lf 136347495694360) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115941660810297348) (lf 112163071557696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738633) (lf 138003608961118) (lf 66527500738633) (lf 66527500738633)) (node (lf 3219847) (lf 828753601907441700) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 1116992772206690358) (lf 104465953243198) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 126454307012636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695947) (lf 116555346870356) (lf 1695947) (lf 1695947)) (node (lf 1693419988264583256) (lf 7969741112153366380552) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433735) (lf 7114276871) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 1026915280154820652) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 1130496974085505032) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162395) (lf 747674510937079820) (lf 3162395) (lf 3162395))) (node (node (lf 1261056276323049480) (lf 1026920777309929496) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 11732417495893667069982) (lf 900825483422728250) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690051105) (lf 1130525562998865952) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391829) (lf 7453232287984164061210) (lf 3391829) (lf 3391829))) (node (node (lf 106113677910173) (lf 8412490002516081475612) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412634141899923931268) (lf 12885770304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742797) (lf 138003608223814) (lf 7315742797) (lf 7315742797)) (node (lf 9328607256) (lf 855785095276511268) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 79791760533807327459983364) (lf 1138746) (lf 122058139566174) (lf 79791760533807327459983364)) (node (lf 33538393350157) (lf 963864884029112364) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107603027) (lf 14362083414) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 882806691161735176) (lf 893021) (lf 893021))) (node (node (lf 1187981) (lf 1035953267949748324) (lf 1187981) (lf 1187981)) (node (lf 11437512784544503578662) (lf 100062672142390) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103972048137830297584173128) (lf 1130496974353940492) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3457321) (lf 8781559983183671934988) (lf 3457321) (lf 3457321))) (node (node (lf 1286173) (lf 105560230330392) (lf 1286173) (lf 1286173)) (node (lf 1441187618913386528) (lf 112157300195386) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1035953273856082082) (lf 101166210834470) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375457) (lf 8191093047033168429088) (lf 3375457) (lf 3375457))) (node (node (lf 11476983971) (lf 954848888547131420) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 13422510152) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911023) (lf 7453115184498247565320) (lf 16040911023) (lf 16040911023)) (node (lf 136348502523928) (lf 828759099599880230) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 1138821) (lf 94567328596012) (lf 999890383050162214) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 900805693824106524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 117661435084876) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 7453178234893030866952) (lf 2023635) (lf 2023635))) (node (node (lf 42334217674757) (lf 954875280517398604) (lf 1071967769371410506) (lf 42334217674757)) (node (lf 4228243499) (lf 8486403088396713525292) (lf 4228243499) (lf 4228243499)) (node (lf 14295916741) (lf 1035953265466703968) (lf 14295916741) (lf 14295916741)) (node (lf 3318163) (lf 999873890375745544) (lf 3318163) (lf 3318163))) (node (node (lf 14295474323) (lf 819740897712504856) (lf 14295474323) (lf 14295474323)) (node (lf 16711622839) (lf 954863182601158710) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 1130514567211335702) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244351) (lf 7453250300183650320406) (lf 3244351) (lf 3244351))) (node (node (lf 6375612447) (lf 117653784674328) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 1117019159478976570) (lf 14161584323) (lf 14161584323)) (node (lf 135255904018658) (lf 1130534359763107882) (lf 135255904018658) (lf 135255904018658)) (node (lf 3359091) (lf 882793492593016864) (lf 3359091) (lf 3359091)))) (node (node (node (lf 872488965) (lf 918834388870463542) (lf 7453340383171314171946) (lf 872488965)) (node (lf 7046832165) (lf 85769021243420) (lf 7046832165) (lf 7046832165)) (node (lf 15906480325) (lf 13691076684) (lf 15906480325) (lf 15906480325)) (node (lf 7986798647) (lf 828752500516749320) (lf 7986798647) (lf 7986798647))) (node (node (lf 647185) (lf 117657073041494) (lf 647185) (lf 647185)) (node (lf 4362477615) (lf 116559775957036) (lf 4362477615) (lf 4362477615)) (node (lf 135804250415255) (lf 137998776573974) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211535) (lf 828747003226963980) (lf 3211535) (lf 3211535))) (node (node (lf 118209782210711) (lf 900814488306286616) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 1116992771199860790) (lf 4362575917) (lf 4362575917)) (node (lf 121510263619740) (lf 1130525562596212762) (lf 121510263619740) (lf 121510263619740)) (node (lf 3293511) (lf 999881587628425238) (lf 3293511) (lf 3293511))) (node (node (lf 14966841503) (lf 15435874328) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 963875879816708160) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030211084363) (lf 138001460543550) (lf 61030211084363) (lf 61030211084363)) (node (lf 3441021) (lf 7969741127546529169444) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1105927) (lf 12214951990) (lf 107764488126532) (lf 1105927)) (node (lf 783720904639398026) (lf 819749694074175532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 9150611997831264501844) (lf 16040714443) (lf 16040714443)) (node (lf 140754200477912) (lf 828755799051681800) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1695919) (lf 737287) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 9150620983040286703660) (lf 12282388643) (lf 12282388643)) (node (lf 48934106505241) (lf 1130511267736879112) (lf 48934106505241) (lf 48934106505241)) (node (lf 3375389) (lf 7453250294686092181516) (lf 3375389) (lf 3375389))) (node (node (lf 50029725442067) (lf 116553870163992) (lf 50029725442067) (lf 50029725442067)) (node (lf 864796144030826654) (lf 105559156588602) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457348640) (lf 1130496975964553252) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3539285) (lf 828755800259641370) (lf 3539285) (lf 3539285))) (node (node (lf 105563922088092) (lf 94568469331996) (lf 105563922088092) (lf 105563922088092)) (node (lf 47834058006599) (lf 9150503904843137646664) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315497005) (lf 1130525565817438282) (lf 7315497005) (lf 7315497005)) (node (lf 112159514787864) (lf 882795693897973796) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 109960357789828) (lf 105562445135936) (lf 882809987549134910) (lf 109960357789828)) (node (lf 97318390292645) (lf 1035922479140782124) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 126458199326806) (lf 14430150867) (lf 14430150867)) (node (lf 2056429) (lf 999900281473581064) (lf 2056429) (lf 2056429))) (node (node (lf 11879587985) (lf 15301959780) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 7527136373262611120182) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043093) (lf 1130511268005314572) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309867) (lf 7010456384819777716246) (lf 3309867) (lf 3309867))) (node (node (lf 10478164998020038606860) (lf 109957203165208) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115691323553) (lf 1117009263874179130) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678076773038304280612) (lf 137999849930790) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 7969741125347505913888) (lf 3514795) (lf 3514795))) (node (node (lf 15235113123) (lf 1035913683047759900) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 1026930673317609544) (lf 57730333745161) (lf 57730333745161)) (node (lf 2105583) (lf 6272568599774962565128) (lf 2105583) (lf 2105583)) (node (lf 819740903148535836) (lf 855785095410728998) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 1138823) (lf 94567328858156) (lf 8191327237512327004198) (lf 1138823)) (node (lf 819750800901554310) (lf 918820091930968092) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263322349706) (lf 1026932871938179148) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056371) (lf 6272613635771236352008) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 112159515033676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 918828888023990316) (lf 7449600047) (lf 7449600047)) (node (lf 990910679573217476) (lf 15435874400) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3547567) (lf 8191327221019652587528) (lf 3547567) (lf 3547567))) (node (node (lf 1745053) (lf 918820090991050776) (lf 1745053) (lf 1745053)) (node (lf 34638710399019) (lf 116560447045686) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241869909) (lf 1130491477735243802) (lf 6241869909) (lf 6241869909)) (node (lf 3375425) (lf 101165136658454) (lf 3375425) (lf 3375425))) (node (node (lf 4228112407) (lf 1117010363385823256) (lf 4228112407) (lf 4228112407)) (node (lf 1017928978064244931) (lf 16643981370) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135255904018598) (lf 138000521019440) (lf 135255904018598) (lf 135255904018598)) (node (lf 3375481) (lf 87967910117408) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630618117) (lf 100064618561590) (lf 855785096081817648) (lf 4630618117)) (node (lf 1333122666856742920) (lf 1035913683048071196) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 8707854107422429315212) (lf 9150548947436481200212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130743) (lf 8191093033839028895752) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187975) (lf 117657073172566) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 94564443177004) (lf 11879702701) (lf 11879702701)) (node (lf 1108004270019068054) (lf 138000521404464) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326223) (lf 828750301761896460) (lf 3326223) (lf 3326223))) (node (node (lf 963870386419851398) (lf 94564040146968) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738356244535) (lf 9150611981338590085174) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 1130494776672829472) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195211) (lf 7969714100451206758426) (lf 3195211) (lf 3195211))) (node (node (lf 53328528777241) (lf 6715389547731715719196) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377215173) (lf 12885639232) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076801067) (lf 138001460822078) (lf 61030076801067) (lf 61030076801067)) (node (lf 3383707) (lf 7010528450110397169700) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 9328869434) (lf 118759604551750) (lf 581639)) (node (lf 1417261) (lf 8412535047308448284716) (lf 1417261) (lf 1417261)) (node (lf 1695945) (lf 136353669906516) (lf 1695945) (lf 1695945)) (node (lf 140754200232120) (lf 7969759126551875895304) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 2214731789) (lf 125353654517856) (lf 2214731789) (lf 2214731789)) (node (lf 1515685) (lf 136350985551916) (lf 1515685) (lf 1515685)) (node (lf 53332287332377) (lf 1130525561388253192) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522845) (lf 7010555458514021908492) (lf 3522845) (lf 3522845))) (node (node (lf 85231410240267290920763402) (lf 475160) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 105560230330426) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913040483) (lf 1130511269615927332) (lf 6913040483) (lf 6913040483)) (node (lf 3342681) (lf 999900282681540634) (lf 3342681) (lf 3342681))) (node (node (lf 1335331) (lf 7822239228152575868956) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 8486457146985404858440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676941) (lf 1130534363252768862) (lf 15906676941) (lf 15906676941)) (node (lf 9328869400) (lf 6494019617145101828134) (lf 9328869400) (lf 9328869400)))) (node (node (node (lf 221195) (lf 1116998270033264704) (lf 972885277557702724) (lf 221195)) (node (lf 130304007577741) (lf 7379562415175108132908) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 126450683084890) (lf 14430134419) (lf 14430134419)) (node (lf 1941725) (lf 855758700689211400) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 8412580088802280210486) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311374647496) (lf 137998105378828) (lf 119311374647496) (lf 119311374647496)) (node (lf 3457325) (lf 720658410730946582) (lf 3457325) (lf 3457325))) (node (node (lf 10537361549) (lf 954875276826345496) (lf 10537361549) (lf 10537361549)) (node (lf 141300197630113) (lf 1117010363385823290) (lf 141300197630113) (lf 141300197630113)) (node (lf 129757741859012) (lf 91267720347686) (lf 129757741859012) (lf 129757741859012)) (node (lf 3457381) (lf 7453250305681208459296) (lf 3457381) (lf 3457381))) (node (node (lf 6778363941) (lf 7379562406379015110684) (lf 6778363941) (lf 6778363941)) (node (lf 119310502109321) (lf 126457259802696) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105521) (lf 675614715594063880) (lf 2105521) (lf 2105521)) (node (lf 918820095219302428) (lf 972878685722574886) (lf 918820095219302428) (lf 918820095219302428)))))) (node (node (node (node (node (lf 548869) (lf 1026906486276390940) (lf 7453340380972290916390) (lf 548869)) (node (lf 15369347237) (lf 864776896805077020) (lf 15369347237) (lf 15369347237)) (node (lf 50032947060803) (lf 954875277631717452) (lf 50032947060803) (lf 50032947060803)) (node (lf 1007715) (lf 8781325793804024987656) (lf 1007715) (lf 1007715))) (node (node (lf 1400971) (lf 109960223260744) (lf 111057654333510) (lf 1400971)) (node (lf 1062946280693858444) (lf 8412580083304722071596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308438262711230546) (lf 15301640282) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 3187075) (lf 882780298453483528) (lf 3187075) (lf 3187075))) (node (node (lf 1728659) (lf 1106026) (lf 1728659) (lf 1728659)) (node (lf 7010591510958326464662) (lf 7822338321638029361206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52233044189211) (lf 1130494776001740822) (lf 52233044189211) (lf 52233044189211)) (node (lf 3522871) (lf 828753600967917590) (lf 3522871) (lf 3522871))) (node (node (lf 121506840682637) (lf 13690830872) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027619828400288) (lf 737338) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892455) (lf 138001058709546) (lf 1892455) (lf 1892455)) (node (lf 3441003) (lf 882806692772347936) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 11543085067) (lf 7453277332776530870314) (lf 1335435)) (node (lf 3288653861) (lf 954848889352650780) (lf 3288653861) (lf 3288653861)) (node (lf 12249124504285601153092) (lf 8486529206778466173004) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 991349) (lf 720650711867850760) (lf 991349) (lf 991349))) (node (node (lf 112711552966797) (lf 1035944471588290644) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 9150503889449974857772) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 9150621013826612281444) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326217) (lf 6272568601973985820684) (lf 3326217) (lf 3326217))) (node (node (lf 30238650343447) (lf 1026906483658555416) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576050203) (lf 117659958689846) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321693) (lf 101165405478938) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 855766399552307222) (lf 3547567) (lf 3547567))) (node (node (lf 12819112095) (lf 125351037239320) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 918839883542921280) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 138001461477438) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506553) (lf 999887085186564128) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221568645) (lf 1035927978913873974) (lf 972874282441424944) (lf 13221568645)) (node (lf 32438747488291) (lf 125354795368476) (lf 32438747488291) (lf 32438747488291)) (node (lf 6375989319) (lf 14227816532) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 7010510420318724866056) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 9328918618) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 94565114314796) (lf 12953460881) (lf 12953460881)) (node (lf 48934106603593) (lf 1130491476527284232) (lf 48934106603593) (lf 48934106603593)) (node (lf 3424537) (lf 738667311682322444) (lf 3424537) (lf 3424537))) (node (node (lf 1261056276323049494) (lf 11543085080) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 34638576148511) (lf 1116992771199942710) (lf 34638576148511) (lf 34638576148511)) (node (lf 14966964382) (lf 1130511269347491872) (lf 14966964382) (lf 14966964382)) (node (lf 3490125) (lf 828753601236353050) (lf 3490125) (lf 3490125))) (node (node (lf 87045020344130017658339344) (lf 7895981168451274506268) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377182341) (lf 12885688384) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288176132714901618730) (lf 138001863475268) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 85771235328024) (lf 7010555471708161441828) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 4899020805) (lf 136348770959418) (lf 111063023288394) (lf 4899020805)) (node (lf 33538124898317) (lf 900814488306401324) (lf 33538124898317) (lf 33538124898317)) (node (lf 113263389507728) (lf 1026938369496318038) (lf 113263389507728) (lf 113263389507728)) (node (lf 1007725) (lf 7969786148149640167432) (lf 1007725) (lf 1007725))) (node (node (lf 9731940489) (lf 1106016) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 963870381587251254) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287234073) (lf 1130491476795719692) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227943) (lf 101164465848332) (lf 3227943) (lf 3227943))) (node (node (lf 86871888846986) (lf 105559559241752) (lf 86871888846986) (lf 86871888846986)) (node (lf 35738356162593) (lf 13422362682) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 1130534359360454692) (lf 15369789603) (lf 15369789603)) (node (lf 3490139) (lf 6272631663363885400096) (lf 3490139) (lf 3490139))) (node (node (lf 11476967587) (lf 100066027552796) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 9150548940839411433544) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648378493627121710) (lf 6272523563778688778248) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 126452897726488) (lf 8191120071929467584550) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 882796793409601574) (lf 548883)) (node (lf 1368103) (lf 9150449837458353291292) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 116561923440716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111830139851395718072385586) (lf 828747002958528520) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 42333143965709) (lf 109960491778120) (lf 122052770775110) (lf 42333143965709)) (node (lf 4228259887) (lf 7527172396562072010796) (lf 4228259887) (lf 4228259887)) (node (lf 14564368595) (lf 136347495776346) (lf 14564368595) (lf 14564368595)) (node (lf 3252619) (lf 882780300735184904) (lf 3252619) (lf 3252619))) (node (node (lf 12013756563) (lf 16643981323) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 9150503894947532996662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 1130507970141470742) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506491) (lf 8191102048734865047574) (lf 3506491) (lf 3506491))) (node (node (lf 2214846491) (lf 1035944469373550616) (lf 2214846491) (lf 2214846491)) (node (lf 5570601027) (lf 1117018059967332410) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 1130514568553513002) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309935) (lf 999900283084193824) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597603) (lf 864791193341919286) (lf 972878685991010346) (lf 1597603)) (node (lf 7046832167) (lf 963856088607408156) (lf 7046832167) (lf 7046832167)) (node (lf 13758980237) (lf 1035940071595622476) (lf 13758980237) (lf 13758980237)) (node (lf 8121147495) (lf 6125057697579801018376) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980976582794) (lf 14228185172) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 954857685445673004) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 136354743648356) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260685) (lf 6125012663782550487052) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546408279848181766) (lf 10469212184) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362575931) (lf 12214550582) (lf 4362575931) (lf 4362575931)) (node (lf 14832804045) (lf 137999044624410) (lf 14832804045) (lf 14832804045)) (node (lf 3211591) (lf 82470351978518) (lf 3211591) (lf 3211591))) (node (node (lf 14966579355) (lf 786456) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 954868680561950784) (lf 117111478853827) (lf 117111478853827)) (node (lf 8121032805) (lf 16845832296) (lf 8121032805) (lf 8121032805)) (node (lf 3375485) (lf 7010510435711887654948) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1351813) (lf 1116992772475125814) (lf 972881985465417790) (lf 1351813)) (node (lf 90068884478223274941366282) (lf 1116978477548781596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 1117009263874277460) (lf 1827023) (lf 1827023)) (node (lf 1693419988130267224) (lf 8191102041038283653128) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695879) (lf 9329000538) (lf 1695879) (lf 1695879)) (node (lf 1499315) (lf 9150611975841031946284) (lf 1499315) (lf 1499315)) (node (lf 66526963769431) (lf 1130500272620437512) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 6494019602851450667020) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 1035927976698888216) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 918839882200645690) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018337) (lf 137999447556128) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424597) (lf 8191102050933888303130) (lf 3424597) (lf 3424597))) (node (node (lf 106113677893777) (lf 8486276978811053899804) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670170696942895236) (lf 136352327729216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742765) (lf 16845176902) (lf 7315742765) (lf 7315742765)) (node (lf 105562176487448) (lf 101166076461092) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 79174032212100) (lf 918839886428602432) (lf 1071978769453793374) (lf 79174032212100)) (node (lf 90673421238059478307651620) (lf 94564040261676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5704933395) (lf 9150611998930776129622) (lf 5704933395) (lf 5704933395)) (node (lf 761917) (lf 101164197134344) (lf 761917) (lf 761917))) (node (node (lf 10805715081) (lf 125353654567012) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 1116992771199549494) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103971162662587912732344344) (lf 1130500272888872972) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3522857) (lf 6051225692985136201750) (lf 3522857) (lf 3522857))) (node (node (lf 18143888236557) (lf 12885426200) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 13690830906) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 138001058676774) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 738678306798600224) (lf 3408225) (lf 3408225))) (node (node (lf 12013854883) (lf 85767947239452) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 1117002666804510792) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407076245678) (lf 8190984947447971807240) (lf 131407076245678) (lf 131407076245678)) (node (lf 1105944) (lf 7010555472807673069606) (lf 1105944) (lf 1105944))))) (node (node (node (node (lf 1204357) (lf 900814492534374444) (lf 91266445000742) (lf 1204357)) (node (lf 100617059360931) (lf 109961632350236) (lf 100617059360931) (lf 100617059360931)) (node (lf 927853687049044106) (lf 112156629221452) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023603) (lf 8191047997842755108872) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 112159514902604) (lf 999917871512141912) (lf 42334217805837)) (node (lf 7449468971) (lf 900814490588217388) (lf 7449468971) (lf 7449468971)) (node (lf 14832836821) (lf 1117018059967332448) (lf 14832836821) (lf 14832836821)) (node (lf 3326211) (lf 74773770584072) (lf 3326211) (lf 3326211))) (node (node (lf 1745043) (lf 85765799510040) (lf 1745043) (lf 1745043)) (node (lf 136902151184567) (lf 954863183003811894) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584816600607743361050) (lf 1130525562327777302) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277119) (lf 8191120063133374562326) (lf 3277119) (lf 3277119))) (node (node (lf 2080595991) (lf 117654187327512) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 15435874362) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 138001058758704) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391859) (lf 7969876233336327274528) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483101701) (lf 954863185621057590) (lf 7453367404769078444074) (lf 2483101701)) (node (lf 7046733833) (lf 1116978477548650524) (lf 7046733833) (lf 7046733833)) (node (lf 13758931085) (lf 136353133035596) (lf 13758931085) (lf 13758931085)) (node (lf 7986667575) (lf 7010501413119470108680) (lf 7986667575) (lf 7986667575))) (node (node (lf 647179) (lf 117656804655190) (lf 647179) (lf 647179)) (node (lf 4362477613) (lf 963864884700430380) (lf 4362477613) (lf 4362477613)) (node (lf 1108007568621101266) (lf 137999045009434) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3244303) (lf 7010456379322219577356) (lf 3244303) (lf 3244303))) (node (node (lf 819742003734659206) (lf 918828887084204056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575901) (lf 12214599734) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 137999044902938) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 6272613645666841002010) (lf 3342663) (lf 3342663))) (node (node (lf 8191210140627843104918) (lf 136347495776280) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182403) (lf 117660629778496) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030211084331) (lf 1130514569895690302) (lf 61030211084331) (lf 61030211084331)) (node (lf 3473789) (lf 8191102056431446442020) (lf 3473789) (lf 3473789)))) (node (node (node (lf 73735) (lf 109960491499578) (lf 909834889216999492) (lf 73735)) (node (lf 95669055742090) (lf 7084369473998944649260) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040845519) (lf 125358553464916) (lf 16040845519) (lf 16040845519)) (node (lf 140754200477880) (lf 7010528434717234380808) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7600842271574581133446) (lf 1106010) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 126455380754476) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 137997836664840) (lf 66526426882073) (lf 66526426882073)) (node (lf 3391773) (lf 7969759128750899150860) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 6442926104) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935550638) (lf 105559559241786) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401457315872) (lf 1130500274499485732) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359063) (lf 765696606027989018) (lf 3359063) (lf 3359063))) (node (node (lf 864779649745649808) (lf 819740897981153308) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630687899719) (lf 112163608428616) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941733) (lf 138002266128458) (lf 1941733) (lf 1941733)) (node (lf 116557561364504) (lf 8191327236412815376420) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 109960827576454) (lf 1026926277485690944) (lf 104460584534078) (lf 109960827576454)) (node (lf 97318390292621) (lf 94565114003500) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1117010363385987158) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 101164197412872) (lf 2056413) (lf 2056413))) (node (node (lf 1319057) (lf 126453166194790) (lf 1319057) (lf 1319057)) (node (lf 105015777091751) (lf 7822284278442500816950) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043081) (lf 137998105100300) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326251) (lf 8191048005539336503318) (lf 3326251) (lf 3326251))) (node (node (lf 10478164998020239958028) (lf 109957605818392) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 106115288670369) (lf 14227767354) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678058756990325784612) (lf 1130514568285077542) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375461) (lf 8191102054232423186464) (lf 3375461) (lf 3375461))) (node (node (lf 8338730055520019054755) (lf 85769020981276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535098123517960) (lf 9150611991234194735176) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 17248936113) (lf 828744803935240200) (lf 17248936113) (lf 17248936113)) (node (lf 819740903416971292) (lf 882806693175001126) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1204359) (lf 94567328907308) (lf 972868785957175334) (lf 1204359)) (node (lf 1035923583015338118) (lf 8412634117704157593628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1035940071327137868) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 6493974564656153624584) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098442) (lf 1117004867103031372) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879702699) (lf 918828888426643500) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 136347495776352) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 972852293282758664) (lf 3178761) (lf 3178761))) (node (node (lf 1745029) (lf 954848888546885656) (lf 1745029) (lf 1745029)) (node (lf 34638710399003) (lf 963870381855916086) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869901) (lf 1130493676758532122) (lf 6241869901) (lf 6241869901)) (node (lf 3408193) (lf 972878684648833046) (lf 3408193) (lf 3408193))) (node (node (lf 6375596055) (lf 14362001432) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 7527172407557188288576) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 1130514568956166192) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408249) (lf 909815092638990368) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 100064886997046) (lf 972878686393663536) (lf 4630814725)) (node (lf 1333122667527831560) (lf 85769021292572) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1695823) (lf 117661971955796) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 738665112659066888) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302673) (lf 1117010364392734806) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 94565114265644) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568621101206) (lf 138002266234954) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3162391) (lf 7453205258689818394636) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 94564442800152) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244527) (lf 125356540198966) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913148743045081579550) (lf 1130496975696117792) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260747) (lf 6272631660065350516762) (lf 3260747) (lf 3260747))) (node (node (lf 53330676293661) (lf 774704901707366428) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853765) (lf 1026926274868412480) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076604459) (lf 1130534361105285182) (lf 61030076604459) (lf 61030076604459)) (node (lf 85771235328007) (lf 7453250307880231714852) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 1122439) (lf 9328918586) (lf 122058139484230) (lf 1122439)) (node (lf 26941055131685) (lf 819749697295401004) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679561) (lf 117654187360342) (lf 1679561) (lf 1679561)) (node (lf 2056315) (lf 8191120055436793167880) (lf 2056315) (lf 2056315))) (node (node (lf 3288473613) (lf 126452897726560) (lf 3288473613) (lf 3288473613)) (node (lf 12349489316) (lf 864791188308705334) (lf 12349489316) (lf 12349489316)) (node (lf 66526426865737) (lf 137997836943368) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 7969786150348663422988) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 918839882200645656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015575691422) (lf 1116998268757737530) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 137999715713060) (lf 7181475939) (lf 7181475939)) (node (lf 3359067) (lf 101165405372442) (lf 3359067) (lf 3359067))) (node (node (lf 2617548835) (lf 7896026204447548293148) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 9150539933640156676168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 138004682096744) (lf 15906676909) (lf 15906676909)) (node (lf 9060483096) (lf 828755801064947750) (lf 9060483096) (lf 9060483096)))) (node (node (node (lf 352267) (lf 12886007872) (lf 999906875724578884) (lf 352267)) (node (lf 792728653582860428) (lf 7527136367765052981292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 963886882651390098) (lf 7114326106) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140754267504860) (lf 7453340364479616499720) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 5570256915) (lf 15435874315) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669479) (lf 105565330604086) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354006221012) (lf 1130534357749841932) (lf 136354006221012) (lf 136354006221012)) (node (lf 3522861) (lf 6272631657866327261206) (lf 3522861) (lf 3522861))) (node (node (lf 14832345243) (lf 963882476215304216) (lf 14832345243) (lf 14832345243)) (node (lf 869299194036617376) (lf 14362001466) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 129757741858980) (lf 137999850209318) (lf 129757741858980) (lf 129757741858980)) (node (lf 3506533) (lf 7969759139746015428640) (lf 3506533) (lf 3506533))) (node (node (lf 11611185315) (lf 7527136358968959959068) (lf 11611185315) (lf 11611185315)) (node (lf 14564270217) (lf 1117002666804592712) (lf 14564270217) (lf 14564270217)) (node (lf 140753462198448) (lf 7453160220494521352200) (lf 140753462198448) (lf 140753462198448)) (node (lf 963856091224653852) (lf 999900283486847014) (lf 963856091224653852) (lf 963856091224653852)))))) (node (node (node (node (node (lf 548871) (lf 85771235967004) (lf 8191210143922015158310) (lf 548871)) (node (lf 125905692565637) (lf 8412580074508629049372) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829040083011) (lf 8486457149184428113996) (lf 58829040083011) (lf 58829040083011)) (node (lf 1007699) (lf 6125012661583527231496) (lf 1007699) (lf 1007699))) (node (node (lf 1663115) (lf 109960491696200) (lf 1071967769371164742) (lf 1663115)) (node (lf 1433647) (lf 8486367059599694495788) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879364) (lf 126450951569498) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3195139) (lf 7453367386077380771848) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 868363) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 918834385984782390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278171) (lf 1130496975025029142) (lf 51133398278171) (lf 51133398278171)) (node (lf 3359035) (lf 7010510428015306260502) (lf 3359035) (lf 3359035))) (node (node (lf 14832345229) (lf 963886874261880856) (lf 14832345229) (lf 14832345229)) (node (lf 1597507) (lf 136347495694394) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 1130507971483648042) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457387) (lf 101165807747104) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 11543863340) (lf 7969786166841337839658) (lf 1597579)) (node (lf 2617548809) (lf 8412670146501176623132) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939107644646129676) (lf 1026932872340865100) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958565) (lf 7969714090555602108424) (lf 958565) (lf 958565))) (node (node (lf 6346382602072256233604) (lf 116557561544788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 112161729380396) (lf 12819226795) (lf 12819226795)) (node (lf 65427317907527) (lf 126459138850916) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178765) (lf 6493929530858903093260) (lf 3178765) (lf 3178765))) (node (node (lf 47832447000599) (lf 1035913683047514136) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558541550665770) (lf 1026920777310224438) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 138001058578458) (lf 6241820749) (lf 6241820749)) (node (lf 3178821) (lf 882787995034877974) (lf 3178821) (lf 3178821))) (node (node (lf 14966595743) (lf 126450683084824) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 8412634137495366893632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032807) (lf 16845832262) (lf 8121032807) (lf 8121032807)) (node (lf 3539321) (lf 6272640672762163413028) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1155205) (lf 1035927979182309430) (lf 96764003139632) (lf 1155205)) (node (lf 58827831894059) (lf 1035913683316555804) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 1026937269984690260) (lf 7449731143) (lf 7449731143)) (node (lf 13872496543863466164312) (lf 7231871349203642138632) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695883) (lf 125353654517850) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 1116987273641721900) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 1130493675550572552) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490073) (lf 828753600296828940) (lf 3490073) (lf 3490073))) (node (node (lf 1261056275853262856) (lf 954863182198259736) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 96111964126363120197550110) (lf 12214681654) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122609909481630) (lf 137999447277600) (lf 122609909481630) (lf 122609909481630)) (node (lf 3342675) (lf 7010510430214329516058) (lf 3342675) (lf 3342675))) (node (node (lf 87046200935750735069642768) (lf 774704903854850076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172896167502018) (lf 125357211287616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 1130534361507938372) (lf 1941613) (lf 1941613)) (node (lf 94567328481304) (lf 7969786163542802956324) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1677860873) (lf 1105978) (lf 999917876880851032) (lf 1677860873)) (node (lf 59926403964941) (lf 918828887084318764) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 117654858498134) (lf 1728595) (lf 1728595)) (node (lf 1007709) (lf 792708308187611144) (lf 1007709) (lf 1007709))) (node (node (lf 10805715085) (lf 786443) (lf 10805715085) (lf 10805715085)) (node (lf 65425170161703) (lf 1026920777309962294) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769369) (lf 1130493675819008012) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260711) (lf 7453340366678639755276) (lf 3260711) (lf 3260711))) (node (node (lf 85772310036618) (lf 1026926274868150296) (lf 85772310036618) (lf 85772310036618)) (node (lf 1441187619047702576) (lf 112156226453562) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15504007363) (lf 1130496976098770982) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 828752502127362080) (lf 3277151) (lf 3277151))) (node (node (lf 12013838499) (lf 864776894657544220) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745223) (lf 117661166649416) (lf 57730333745223) (lf 57730333745223)) (node (lf 1648378493358686254) (lf 6493884492663606050824) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 126453166161944) (lf 765703203097755686) (lf 126453166161944) (lf 126453166161944))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470121500) (lf 909818389160575014) (lf 77978150488493595035746308)) (node (lf 3691307043) (lf 105563585773596) (lf 3691307043) (lf 3691307043)) (node (lf 99740291233317385855918090) (lf 963882476886474828) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056439) (lf 7010456377123196321800) (lf 2056439) (lf 2056439))) (node (node (lf 42334217707533) (lf 13422878792) (lf 1071978764487606342) (lf 42334217707533)) (node (lf 7449485359) (lf 7822320301741961707564) (lf 7449485359) (lf 7449485359)) (node (lf 121510330785989) (lf 868442) (lf 121510330785989) (lf 121510330785989)) (node (lf 3285391) (lf 8781532959386884407304) (lf 3285391) (lf 3285391))) (node (node (lf 14161240211) (lf 16644137080) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 112162400469046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 1130511268676403222) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522875) (lf 6494019608349008805910) (lf 3522875) (lf 3522875))) (node (node (lf 2214846487) (lf 1117009263874179096) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 15301640250) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 1130525563669954602) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342703) (lf 101165808025632) (lf 3342703) (lf 3342703)))) (node (node (node (lf 7158066364012550996100) (lf 900819990360948790) (lf 999900283755282474) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 9150548916650155622428) (lf 7046750217) (lf 7046750217)) (node (lf 112713566560397) (lf 126457528238156) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 6272631650169745866760) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980775231620) (lf 14227767307) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 954857686116761644) (lf 16040583343) (lf 16040583343)) (node (lf 135804653084887) (lf 136354877866086) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293453) (lf 6272586616372495335436) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 94561892663320) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124077) (lf 1026920777310273590) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 1130514567479771162) (lf 14832803997) (lf 14832803997)) (node (lf 3227975) (lf 8191327228716233981974) (lf 3227975) (lf 3227975))) (node (node (lf 12819095703) (lf 1117018059967332376) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 9150539929242110165056) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047258185) (lf 138004682702958) (lf 7047258185) (lf 7047258185)) (node (lf 3391869) (lf 747687702794911780) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1613957) (lf 12214919222) (lf 999903583229689918) (lf 1613957)) (node (lf 90068884532267569981440010) (lf 10469851164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1958095) (lf 14227865684) (lf 1958095) (lf 1958095)) (node (lf 136905775325369) (lf 747672311913824264) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433759) (lf 136348502523994) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 125355869110316) (lf 1466531) (lf 1466531)) (node (lf 53332287348761) (lf 138001058430984) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244315) (lf 828755799320117260) (lf 3244315) (lf 3244315))) (node (node (lf 32437673631771) (lf 12214255640) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691372719) (lf 954868679756480570) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457348696) (lf 1130534359092019232) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473749) (lf 8781397861293667696666) (lf 3473749) (lf 3473749))) (node (node (lf 864779649745649808) (lf 774704904928591900) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412670172895966150788) (lf 918844281589432392) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693645) (lf 138004682096710) (lf 7315693645) (lf 7315693645)) (node (lf 109960223064088) (lf 7969849213937586257956) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 900799099506311300) (lf 954868683447631936) (lf 130854232637544) (lf 900799099506311300)) (node (lf 90673421238057828838834188) (lf 94564442914860) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107619411) (lf 125358687682646) (lf 6107619411) (lf 6107619411)) (node (lf 14020074998952721350716) (lf 909828288926007304) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 11879456905) (lf 1117018061242564708) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 12214288438) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103972048106303450790821912) (lf 138001058463756) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3195179) (lf 6125012669280108625942) (lf 3195179) (lf 3195179))) (node (node (lf 10478164998020239958042) (lf 918844280247222296) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115691389089) (lf 116554273030202) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731139018789) (lf 1130507971215212582) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440993) (lf 6494001599448057430048) (lf 3440993) (lf 3440993))) (node (node (lf 15235080355) (lf 85768349892636) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 13422559304) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958125) (lf 5682272789415183171592) (lf 1958125) (lf 1958125)) (node (lf 196619) (lf 7969786164642314584102) (lf 196619) (lf 196619))))) (node (node (node (node (lf 1335429) (lf 900814492802809900) (lf 909818391173873702) (lf 1335429)) (node (lf 127005875298467) (lf 7822338307344378200092) (lf 127005875298467) (lf 127005875298467)) (node (lf 113263389532298) (lf 1035940071327088716) (lf 113263389532298) (lf 113263389532298)) (node (lf 2056419) (lf 6051252706886319079432) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 112159514951756) (lf 1071975465952804952) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 109962706092076) (lf 4228243495) (lf 4228243495)) (node (lf 14564368581) (lf 15301640288) (lf 14564368581) (lf 14564368581)) (node (lf 3350935) (lf 1071931485487415304) (lf 3350935) (lf 3350935))) (node (node (lf 1286277) (lf 864776894657298456) (lf 1286277) (lf 1286277)) (node (lf 16711688377) (lf 8412670160794827784246) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 137998776467478) (lf 1810525) (lf 1810525)) (node (lf 3309887) (lf 7969786155846221561878) (lf 3309887) (lf 3309887))) (node (node (lf 4228112411) (lf 1026938369496236056) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 136347495776314) (lf 14161633475) (lf 14161633475)) (node (lf 130857387704486) (lf 1130507971886301232) (lf 130857387704486) (lf 130857387704486)) (node (lf 3539315) (lf 882793494874718240) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630585349) (lf 954863185889493046) (lf 1071950177185087530) (lf 4630585349)) (node (lf 7046832137) (lf 10469720092) (lf 7046832137) (lf 7046832137)) (node (lf 14832738445) (lf 963886874932985940) (lf 14832738445) (lf 14832738445)) (node (lf 16712130791) (lf 7453223270889304653832) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 1035945571099918422) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 9150548925446248644652) (lf 4362477585) (lf 4362477585)) (node (lf 999917878962176150) (lf 137999850315814) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3260687) (lf 7453178237092054122508) (lf 3260687) (lf 3260687))) (node (node (lf 963857191810515078) (lf 954857684640038936) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094009373) (lf 8486529194683838267446) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034775) (lf 1130534358689366042) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490121) (lf 828750302701420570) (lf 3490121) (lf 3490121))) (node (node (lf 1318945) (lf 868376) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 105559559454784) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930564976683) (lf 999903578733396030) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506557) (lf 747687705076613156) (lf 3506557) (lf 3506557)))) (node (node (node (lf 188423) (lf 112159514787898) (lf 972885284000301124) (lf 188423)) (node (lf 94569476931722) (lf 7527091331768779194412) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893214409) (lf 126458065109076) (lf 13893214409) (lf 13893214409)) (node (lf 1153058410315055288) (lf 765686708141637640) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1187857) (lf 737291) (lf 1187857) (lf 1187857)) (node (lf 1515699) (lf 1116987273641803820) (lf 1515699) (lf 1515699)) (node (lf 53332287332425) (lf 1130514566271811592) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440925) (lf 8191120057635816423436) (lf 3440925) (lf 3440925))) (node (node (lf 50031738740763) (lf 125351036928024) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935550622) (lf 1026926274868150330) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401323098144) (lf 138001058660388) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3424599) (lf 882806692369694746) (lf 3424599) (lf 3424599))) (node (node (lf 105563922088080) (lf 7084369465202851627036) (lf 105563922088080) (lf 105563922088080)) (node (lf 98530627489893313900199942) (lf 7896161336625625464904) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941709) (lf 1130534361910591562) (lf 1941709) (lf 1941709)) (node (lf 117656804573208) (lf 972867686445547556) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 1138699) (lf 1035933476472012864) (lf 972881980096708670) (lf 1138699)) (node (lf 95119232770189) (lf 1116987273641410604) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 14362165334) (lf 14295916691) (lf 14295916691)) (node (lf 2105581) (lf 1071957875511640072) (lf 2105581) (lf 2105581))) (node (node (lf 1450129) (lf 1117019160485757030) (lf 1450129) (lf 1450129)) (node (lf 105015777091735) (lf 7896071254737473241142) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762026697) (lf 1130514566540247052) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391789) (lf 828750302432985110) (lf 3391789) (lf 3391789))) (node (node (lf 10805813403) (lf 1026930672914726936) (lf 10805813403) (lf 10805813403)) (node (lf 141300197695665) (lf 117653784674362) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076771388835266596) (lf 1130522264866586662) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391845) (lf 747685506053357600) (lf 3391845) (lf 3391845))) (node (node (lf 1351717) (lf 1116978477548388380) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 125357748158536) (lf 14564270277) (lf 14564270277)) (node (lf 1958065) (lf 7010438362724686807048) (lf 1958065) (lf 1958065)) (node (lf 85771235573788) (lf 101166210400294) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 1335431) (lf 1026915282369413164) (lf 999890383721447462) (lf 1335431)) (node (lf 1035927981061849222) (lf 918820093004709916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 112157300359244) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 828750301493461000) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 116557561413716) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 8412634126500250615852) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 868448) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 999873891047030792) (lf 3211529) (lf 3211529))) (node (node (lf 116558702723204) (lf 963856087935844376) (lf 116558702723204) (lf 116558702723204)) (node (lf 33539064422427) (lf 963870382258569270) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869853) (lf 1130494776270176282) (lf 6241869853) (lf 6241869853)) (node (lf 3440961) (lf 999900282413105174) (lf 3440961) (lf 3440961))) (node (node (lf 6375858207) (lf 6443188248) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 900825485033406528) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 1130525564072607792) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424633) (lf 8191327234213792120864) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9463472261) (lf 100064618610742) (lf 101166881767472) (lf 9463472261)) (node (lf 1400875) (lf 1116978477548699676) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 116554675732564) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 6272640657369000624136) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433745) (lf 14362402902) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 1116987273641672748) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553951382) (lf 1130480481410842632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211543) (lf 6272631652368769122316) (lf 3211543) (lf 3211543))) (node (node (lf 48930482233367) (lf 1026915279751708696) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244511) (lf 1035927976967716918) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967029966) (lf 1130500274231050272) (lf 14967029966) (lf 14967029966)) (node (lf 3293515) (lf 6493992588950267789338) (lf 3293515) (lf 3293515))) (node (node (lf 35736342700049) (lf 7084324429206577840156) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907571875973) (lf 1035933474257371200) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261609034) (lf 138001863196740) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 126452897726475) (lf 7969759141945038684196) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1237127) (lf 125353654517818) (lf 12348883014) (lf 1237127)) (node (lf 26941055131661) (lf 9150404810258172526636) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758963857) (lf 117654858448982) (lf 13758963857) (lf 13758963857)) (node (lf 1007723) (lf 828759097586614280) (lf 1007723) (lf 1007723))) (node (node (lf 2214731785) (lf 126453166162016) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 900819985864540214) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 1130534357481406472) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211553) (lf 792710507210866700) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897477251082) (lf 954868679756480536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 12885426234) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1130514568150859812) (lf 7181492323) (lf 7181492323)) (node (lf 3391835) (lf 7453340374375221149722) (lf 3391835) (lf 3391835))) (node (node (lf 2885984291) (lf 819740900128636956) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 116561655005256) (lf 1646665) (lf 1646665)) (node (lf 15906480301) (lf 5534653800828964536328) (lf 15906480301) (lf 15906480301)) (node (lf 9328918552) (lf 7010528451209908797478) (lf 9328918552) (lf 9328918552)))) (node (node (node (lf 614411) (lf 12885426187) (lf 107759119417412) (lf 614411)) (node (lf 1062946280693907620) (lf 7822284272944942678060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 136347495694426) (lf 1744981) (lf 1744981)) (node (lf 2105593) (lf 7969849198544423469064) (lf 2105593) (lf 2105593))) (node (node (lf 1237139) (lf 15436177510) (lf 1237139) (lf 1237139)) (node (lf 135802102669463) (lf 900819987475267638) (lf 135802102669463) (lf 135802102669463)) (node (lf 1117012018962530504) (lf 1130488178931875862) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3309873) (lf 6493992586751244533782) (lf 3309873) (lf 3309873))) (node (node (lf 121506572230797) (lf 112156629106712) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119024) (lf 6443188282) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 125909249589412) (lf 1130534359494672422) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539301) (lf 828759099197227040) (lf 3539301) (lf 3539301))) (node (node (lf 125905692565667) (lf 7822284264148849655836) (lf 125905692565667) (lf 125905692565667)) (node (lf 118760746287240) (lf 13422641224) (lf 118760746287240) (lf 118760746287240)) (node (lf 1007735) (lf 7969669054559328321544) (lf 1007735) (lf 1007735)) (node (lf 85770967400476) (lf 101166210678822) (lf 85770967400476) (lf 85770967400476)))))))
set_option maxRecDepth 524288 in
private def p32353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8dc6d642b98d720ae434986fea2bb01ec03e8d20a23f02040c091309b5f1ea435e4007800e0aac030861b223e086a342c4a9025d103e6858dab00ae112405b40078ce60aac040917d04fe0d5c00b8029005a45446d780bd01a2062c0d981a50156029c20d841d02d6001c0d78684800f00a48a881db002e19cc155917d04fe018403e829522d6015c0038abd1a46367c6ce80fb089214342de840f22ba0572368c78b0da12af6118825d0d1201b466b4689852a01f422185bd157a093437786890d6602dc0718d1b0a1a352a003cd551a3a34e46b08d5f01f6038c0034daf855601841ae82f51b5e01b46ab8d950462333a8b5c673055645f413f914706ba0bd41818d0aa28f00a48a8802d01a206cc0d7841b1a12340c67f8d131a2a09742de850d15791a163428d06a23f0bd416e4daf8ce202f4073911e9ab7356c66383e51ab91a1669e8d811a42363c6c680e3051e01ec07d80078892143400343578ce6451c342808106ae45ac1558daf04fe45f60f582589b5f45ac8ba8daea2f716141ee517986be07128bbd1650db945d61b682f506a945ae1ab8d650d0a45ac6bf822719be00fc863513986be0b7c1aa43578d0a451c13c8da3009245ac1ab8d7f045644e21abc0610556078c1ab821aa2e70aac18551638302073a0bcc17902c945261158da2a273431c66f46858d0a030c8a4468599fa451c8b6915f1a9e036c15080790cea19cc3428d930506458c8a480c9036606bc0d58ddb1a3234dc0c4816d227204f48b9513981f6015c897913922aa02dc1488d7f04360b7c09486bf0d121b340ad8247149d45268a3916d054245228b9ccdf22e301348745163a28e45b41509163229345241ac516399fa451c8b6915f1a9e00a48a88d3702da1a146c986730506078c6bf829100b200b406d913900f203440d981af0836376c68c8dd7225e03ec2869162a2df1eac366468599fa451c8b6915f1a9e036c89c82a100f2096c13982591aca00a4016803922a234dc0b680970d4e1a14365916f06b203440d981af0836376c68c8dd701f614340ae516fa28e45248b6c67305020a1404282a722cd45ae8a38673017202f405f8359057e03ac1409169850a459e0f28258a2cb1ea4395516382ba02dc8b0c6cd0d1f1eac359400782ba1b3436886890d1e1acc39e80b7000e10328afc1a505420dcc1ac5147a28e36ba8aec6d10f161cf28aac0fb00ae455289ac0b7226a1b720b2c08302c944ce899816d010233f28adc61b0c1e017c030830b2259456605e82c6a2af06941b78358a2ab1ac435986b50d0a1a2434686dd0d9a1b040e3815d0a6e04aa8a9c22b1afd45460d5911aa29f03fc09a5147a2a645441889147227e364c1ac80bd058e453a8a9d147227e364c150914ea2a3451c89f8d9306aa0db48a7cda304ba0b6c6b25147a28e45446d78311225a0d7405f914ea2a3451c1ac80bf0196453e15582a11afe368c115822519be3594021806ca29b12d409d514b8f761e4a8a3c6190c1e06cc0d78ddb1a32451c6e7514986da36ba8a3c4bf09522ae289fc085227d45162168416a1b7021c86d5143807e01b23c1c7b10f05450617b8134a27f0a9c12a513d810644ee0bb8164a273062c0c6818f1a6e346489bc083020e05a289ac7a90d6144ce0b5816d19fa44c602380a6a25f11146e7512d8192032c1ae512ba24a3592894c0bd017e0d72893c061055644960f1821aa2470174039512180c20aac0f1821ca23f0e141ac511d808a42fa88dc08302d10d5e17a8dae86ab0d5c0678354876f0edc382c52d09351a6e34d8704a23313cc32b511783da07bc31140a18a620282325c4850ea2192c34cc6990f49445629281bb0aa11c6e38d8368a22718b42d2864682df05540b750fba1f61c1a888c63b0626195a390c7710d321c841b4510f8cfe194a886c1e7005d442e0f280490415442638d87018f761c02883c0d30a8d4416312864aa207049c17651018dae1d363d0874c8d8f1a6436350ff809a082a87ec7650ee61c323aec7bb0eb943ee3dd879aa1f31d243aac7bb0ea943de16282bd01a902860e680a1031143d631a84cf024e12aa879c64721e3153c3cf87a10edd43be2bd867b093543b600a802b079143ae04281e5054e094a874c05d01de01b2873c67903a607440d2837ea1cb02f40608544a1c7030406881d0a1c31cc486fc78b0d85437606380cd005d07a633787790f421eca0f3c1e703d2188a86dc4510835436631c853ea1af017407a806f87fa01ba86ac45501a9434e082847ca1a31134867c1a70a814336340865aa19718dc32c50c981da431e02e806c83b303fc08f41d383b202f40e944bd80ba03bc03844b7897a184c25b50c599ae143466d4543834e0742209c0870722104a29fc54301a214fa861c1a7218311342a250bf80ba03c41fc806e882710a42258412a17b19bc1b387af0f621c7285dc209040200ba85cc63109ce192a85bc5310cf942d628e86610812172c288866f0eba42ce3dd87aca16319842e584090b8142be31286490ae642b63ce87778f621dda855c26d0df719bc37d87910f6942a6330851d08121452853c6250c5e135432550a58c3a184c2cc8593055a086a851c6250b62138c32650a18c4a18c4325447788ea11dc017509f8cc60b2c19d832d064d427628c86610a6e11bc288509b842208e2323c6250c8d) (ReplayFast.packedGroup 6 0x46346935217810203a413c91a8a4271e7c38f520d83d60a9412c513587ca34aa348c6f3001e1da43484c77853e086a481c6490e0f19bc3ce87b10f5d1bae3c886ea8a731c1c5cc8903010644dc8f8810102ce446c0b58177031606b44db8a4f0a722d1c3078619024e31da29cc60f0c3233846808d15198201e406d80550a7231de25f8c768a7347fc5a38343191e14dc29c91350391481e3c586b692071c1c8ff9201067219c44818cff136e481c661805d008201b407780ed0705481e09e8d271a360dd46918231231b0b6c68e4a4f817a03248a349038e0e47fc90083390ce2017c07f81350272062c0d181b1070634cc48185f71a6d240e68d849d00be19d414d8449120e240c4db8c9f0376070452780b703121ad46968047228a1e648ea8d2f0e5e330c1c7806907ad192e312846b09c2146c32546998d321d426d2c29f224924261188d1c920b0db41aa47078e0e2e62039c0731ad11d7e3d8875e8e0f1c1c5e58905121236944db92071a520dbc894918d1a3604f48a38cc2a40f04048dd8167223648340bb8117017a350c036813d19a136969038da48e0f19741968b4705960ca438387bb0ed60d7c1aa8da5241a0484694860f0c320c649098535136e049c6478c77097213cc2608c59193e146c90ac1c30aad484e0418db9035a484608081688e371c1c3dd871a8f3f1e843cf520f8d7202da906cd29226e34328c6d18d241746ec67f5209a26e349a3a5c7b10e95481e8dd8d26a40b03bc8a35203883636d28ffc35f23fe2e62900cb5b23ff2d1c19d8bcaa3f7020c8fd51fd83560d728fdc25704aa00a4067911a82f306840bc51f98b3e42ba89bc1a9226d47c604191f0a3e7020c0198cf123e304040bd8166a23f039c88f51e1886a02aa346cd210b7a34ba15bc2b1056e001c34691e0856f1a3415b91e19ada08941158d57199e462602191d8a18b431466142b7855e0adc1ac835d0d1a0c0c33882b1070a183c30c90c3097e342c6d5918915710ade346913f056219c40c581ab035e06cc0d2915d070a0d5416f8a8b1b4e36ac22282b3056e342c69384a901f6473a8c1c44f01a944b622a85448d0b015c6c78d8b23060674342468da3e21a3417a91dd199208c416d8d508d1b47c4158807323c20abc8ab91f5236e44fc8ae912d06aa0d741af81b323e634146b3868d1af2015c14482b923ef11146b951f38436005c0f191d923e633741188d62a3eb06bc17b835ca3c30ac403982af035647828f9c233046e0b6c6635131817a030c89851f1a3ba47ba8ecc05d23b1450602f81af228147be16d91e2a3c347bc1ae51b7a36e33fc0c68d00a36b47848da8ceaa3df0c441ac51ed8896106a8f5c417237e10748f4c0330131479e0f0858d0425479607080dd197d478e112822b198d4786134825f1aa5477e0769146a3bb01748edc04123b303c403651d78dc247463cc86a0a39b017c8a7407380e6472e02f918d835e0bdc8a74073800e35dc3468d0500e6063c0ce91d11a7535de03b807b00fa347c6b381ab23191a3606b80e1199201748e64073800e341402b835723a60a3c05b86b50d1a1b0439780731a7606948ab836f07f702fc0eb407380ae474c8eb813d027e33246bb805d008201cc1fd90c71ae635c405e80c11afa0e248e5858707b9475e8e180570256127429f8d79095235ca8eac0e500d9474e2238d72a3a3430c6bc51cf80ae02dc8b5812ea39b038406e8cc9228633a28e1c0f901f6470a8e5c49d095215246bc51c98f761c1a8e3c5890b1a37328e2c0f503ad470e8a88d1ea38303441ae51bf810e105c2168cf4a37b038c0708cc4a37706ac8dcc101223546de0c781951a3546d612e8ce6a367186c30781a522ae0c2c1ae51b19aea16346e451af8f561aa28d6d14519d146ae68f858d1a5942ce306866f21661e4a8a5c5730c1a452c3ba51a98092029a8d3c7ab0ddd46960c6816d016e02648d1c6b10f521a9a8d0c081007e029a8a2c44b2289467e22184471b911a5e39a80b70d2e1aea8cec68d23371ad405b5199816e0f6435a91978f321cba8cac05900b635ca8c9cd9b0b1a0e3c1ee5145810245128c8c6710c36183c185838506a9463e1c784a907b9463688d82a7231700a412c4689888e366a207c5bd071e14342084007800e45b489f83570d12103c6c251878d8204a28c2c4492186363a8c1c0f901f64544690440f86ae001c34482ab00c219c403e9183230a0e141aa835905be0c0c05e818b036606ac6859147081d46168c18357000e1a248b682ab034a0d7416f8303230a33ba15cc2b9016d46166858061230a065407d805701ba097c14a807d230e03d406a843d016e1ad434686c1025e11346d591898952369a8c3c087104216f46d45185a27a349a8c1c357000e1a246ca5147808201b255ec44b01a91a268b6913f0556018433a82f522ae44a41ae821b018603440c581b30356005c01681db03c6062420d91470d1234fc6918ced1aaa36046cf8d9d02da143413189c68d13015c8c18abd0d12097412f8ce6957b015c55e8d5ea30719d40c48ceb1aa6348469e8d8d1b1e09a40b6850d138d451e0d780c3227e451c6835181a2d602da8bfc7990d8145ae36087990d69103e6678057051e03846a08d27081e04f407d86b721be04a2349c693199d001e155800703c601846d6c21d0dff185c30785928d27)) (q (ReplayFast.packedGroup 6 0x4a2606c8341016a498c0d5818b00aa025c35586a90f321eac36086b3025a02dc25486df852636ca1a0d245016a498c0d081ad0356062c05e80cf018601546dc8d4b1b1e037c09e807d05260d0405b86b10d6a1ea43cc86a70dba1b04930812906be0d9407c80031b3e059c163816b23e2096c04b8cf8868349140d68d8f00fa498c0d08d4b027a034406183411ba6106c6e5802b0722111c0b38dc31bb605ac01b83e5228a33e42fb923b04be367a1a0c43f1b9502d605a81ad05be49946bc927d1ac208d46ec40b5a4c649940d081ab0316034406780c300aa02d40bc8d6f1a7604f48fb927f224a359c8fd825904b600a401681e502ce106c6a8816b1aea01fc1a087ab0d52025c6748275046235a21a0c6b30dbe02dc1a081c4a24b49948fb81ab1ade05e40a6913b0316015403e8293016e1ad43cc872f224a35d42de8d7f1afa08dc2fb8d68a4ff00cc8f88ce8a4f7015401b83f100d5449693291f724c603440618055083635cc1c3839109520f5c1f28d70816b498c0d080d10186491489280b508821124222912f1b1637246e68d47082e106c8df813d085217dc01580331b7e366c0b383f104be05ac91d5125835649ec89282351b75449693d9245224a49fa941c29b1b25449693d91250e5e1e6435a814d227606840c5805500c601f414980b701be46f469f9283250b16f42fb8d4ea4f7449439787990d6a0b7c0d081ab0316015493e92871ab234e403e829301be02da892c2df24c6033c064927b250a449406880c300aa018c6af841b1aba0e1c1c884a91ab60f5a943d24524fa354a942d27b250545ee06880cf0192030c6da841b1b6600b41c384a922f6088a941c2df01a2033c06480c3043600b420d82351ba94a062548b7ca4ff08d46c8527d819e0324892527b85be49ec931512b85be033c064912aa4f7033c0648055043608840f18585231e49b66ae82351b99358e11882371ac5498e89b926305be345c93682371a1149de06880cf0192030c02a841b1a2200b41c383910446343c2c2926b87ca0f62933c5850439498e89b81ad1a2a498c0d58d0d24ca34149228d070526068468080df0316015403e80b70d6e1e2c38a92671a120d941a55267a26e06b468a9263035634349328d05248a341c14981a11a02037c0c5805500fa02dc35c87690f1a033c064926b1a06078c10e85850bce499a935d13724d549b689b92651a0a03246d28d0324d708d468b5265829a44ec0d081ad035644dc0c580cf0186015430d860f041a0c3c935926d1a02343468a80df052e498c93b926523e202dc67086b100661ea435382271a0609cc683810102ce05ac04b824315dd49de89b926d04563422936c1a100c649b493b927981be46f469f5277a4da49ac89b81ab0c36183c106830f029a44ec0d081ad0316034406780550456089c6cf8d3f24a249743c59273165949d6224912ea4db033c0d08227045e49b493591370356186c307820d061e053489d81ad0316034402a927124ba1e2c59681a1035a35346ec92738dc61b0c0c580c300aa04f4094812d01f214dc0b3816b038d49c66b182731b2149be69e82731a7149b606f8d4ca4c3062c0618055027a04a40e280f924c149ae0d5926b05ca08bc6dd526b835644dc935822b24bd49ae89b81ad1a2a498c0d58d0d052e068468080df029a44ec0c580d1019e030c02a9265016e1ac43d486a723e23384019810102ce05ac04c8097083a096c20b91fb1a2649a668385bd24cf17dc68c526580fa01e4683827519c1498e2228d10a4c305ac0b3525f9b2e0b946845179831602f40678673050634e48bc82c6a4bb0a440f0807d0d6e1b9c05b82130b0a178c2f6912f1bb5496e15091fca4b303ec0ca807d064a0b9492bc15b247245fc3675255a3fe2d6a89ec1a122791a3e00780b70d1e1a1a8a7c05f0346453a929c6b904961bce3b486f2a4a335546c09167810a459a927c2f7120912c607f84b0a49b493469b427383ca09ca258c05f036212c409b524d864a364a925c29d1acd1cd635d83db0e321cd213ac08104ea09528d1d1a3016d492635980b6a2c30c9405b916102b505e606f80d91a7605e467452479b020c946cb5245810a4832921d21306d549060b5816d242e33ba139c08504e6095a91fc2ad0bf948f6192815aa477015406c809700d647468e886aaa47303ec0945237864a092a91ac51908de14dc289522d81e648b2919c0611b4948c60d5922f85420d62916c1a12236007401491370106186c307915f061e0a7c10e86ff01a948ae03e824a8dff17a437f5229853e0b1c05e91b8a2fb0ccc15a836aa2774864041917d034244ea913c673050a0a0c905c29d04b145f629c917d0622482a384c7b10e11488e02a80df031e0714094917f0dc1482e90c91370a72186c30791bb061145f690c91370a72186c307917d06120c2c0d582ab06b145f690c8539136e44dc041861b0c1e19cc9119227027a482c8be8d08a44f44dc041861b0c1e19cc69f91bb22fb47c4080830f02d20a7c05e917d058e0b6c14152238462488c912c2db1a71488e09e82db1a05486629c92231a46486468d91dd198608ac6938d1f05f633fc09e89b6a433486466191df80ba477a8c6cd2304624632911d21f24430174902521f9986486690c8d348d5f1bcc3b486aea43b347490dc0e904f20b1a90cc235231b) (ReplayFast.packedGroup 6 0x36a20bcc0b5045605e46918d2706da09020bcc18b045604f406f805500f603ec91c92230d8605ac0b6878b04821adc373822702f20db467792171aad00c6096813d01be02d40c5805500621a8411586e11a52365c07d923924461af40b5816d0f524644678869d00d6485c01a8d588dc3062c01886a1025a04f40db80cf018601543388297044e08bc37082550de203ec91c92230d8205ac0b6879904821c4c1c18347064a33ac90b8d528de302d469a46e18d4200c40db867104820b041c146a1806206dc09080b5036a04b409e818b019e015468f8d6f01f648e435092230d8233a40b587990e2644c43708d6705260f4e1928346806306dc09080b5036a04b409e80cf0062347c6b786a119d21bc40b591310dc2359c192912507a62542892cd6d0ce60b6c13f46e184ea09dc37046f18d4233a405a8d1f027a062c06780c300aa0d041928d6704b209d40f286e19ad208c46a846a1816a347c03d812d027a037c0c580cf018601540b681c506821b8c192878b1ace1ab412a825b0066025a1e9c2c122610d0607d807b0d9e056a018c1b7016a04f406f818b019e015433a867105ca34a403d80fb006205ac0c48341038a011c1c186e10dc609d43cc878b1b0e1a8436086b7052204ac05b86f100d60f4c6d946f1817a030c01a80371ab236c413c91e080630b94018412d86be04b416f83550de20b941a08031a32202d469480fb036e04840da813d01be062c02a803100d61a743d486bd224900c605e80c3006200cc01b8cf1230e36c28c8c3df232236c41f28db2a32302d469480fb00f606dc09081b5027a037c0c580d1017a01546ad812b0d7a1ea4353919108ca107421a91e919e1464605e80c302da33c40239187886a02a21a0c675036e02d40c482df06aa0b9469480fb024206d409e818b01a202f402a853f093a04ac35e87a90d3a0d041ef8db307ca119421a8db0868319d40db80b5031205ac16f835505ca34a409081b50a6a04f406f805500d600d4115834124bd1b3e36787990d8244960958d5b893a14fa378c35f025a0b7c1aa813d1ade0ace19d895a825b0d7c09e80df016a062c02a812d0482347c03d92390d7a1b0c3d4878b0d4e1adc37880b70566354411a8d7c856702d468f807b06be037c05e80cf056635a490b82c719d2096c2f1c0330bc51bc606880cf0c2e183c8e98d7f0d4716642f64241816a09041178d348483062c115813d01be015403d92390d861e2c35b86e70482089c0bc42418482089c11792708bc705b404b442f9b2609cc6b2424180aa04f40c592390d861e2c37886e70d6e01ec06f80d1017a033c0f08291016e084c2c282c70bda096c126824b24ba178c19281b31b7905e60c580d1019e49440f08291016e084c34485850bda368a096c35f036e02d433a818902f2090403d8675036e02d40c48055027a062c1209239044e08ac36087990d9e03ec0b580cf025a05740ad850d068249446cf823f0366491a1a0c0cf04ea486c6b08d53036649646ac4241816a033c1158227085d04b609e80b503160154120878b0d8648e4096849d0a7e34b42548d32848319d40db80b5031205ac09e80df0242062c06780550d460d041158227085e090407d9256885f487469143418cea06dc05a8189228a00d40678d5f04560d02120c675016a0624067805500c601ac11582270482357c1a0d21b1b39090606880cf0186105c2178d5b014a486c12a82db2322491a0bcc675036e02d40c4816b027a037c090818b00aa347c03d80fb24721b0c360878b0f321adc367815b02ba05e48a28d7482f301ec0c5861b0c1e14346bc81b3061e35bc8ff833d081602da05ac18b01a2033c061861b0c1e44dc0d581ad0342499493180b504820c3c0bc8d6f1af234ec93f91251ace47ec12c825b005200b40b3841b02d635d403f834106ca2cb46b4927304ea1e2c67486ad012d0d0609e927f02f20714371878b0d5a47c404b8ce8848306840d580d1018619c433992450682461c1208441089211148978d8b1b9a351c6d98dc90bee105c8df914508520e0c1408d9b08ba36fc1b2825f07e229ea8c3c07d00f201fc6759179a28a3632120d245016a498c0d081ab031601541208d871a7a037c09e91f3016e1ad48bc87990006461a8f9d24505360a346c991818bee36028bcd2630342491469e813d01be06ac6c38341016a062c05e80cf0186015435886b50f521e6435386dd0d8204a493080f906be0d940b38d8102d60b1c946825b012d090693181a10356062c061805522f2090409e8d411a864a141498033020202dc0b386b102d61ea4353809704c64892120d179016a498c0d5818b00aa090400191f302520a4c8c04241a2f20d0405a92630356062c06880cf0192030c02a824102ce00a401580f9083604a4361878b0d6e1cc405b8293043a36d42c2918f1b6545e60d0806301be46f406c91791a7d09060d08063048249e40d58241251e05ac1a080b5029a44ec0c58055016e1adc946878b25121c5412f8243069a365a947c2930512365a120c3410356062c02a824122f24a3405b8293052a17dc6de528d816a498c0d086b70f164a1493989a2a50b47c46725179829a44ec0d080df19ca45149428d48848305ac922814d227606840d5818b00aa19c404480d92512096c1208263016e1ac43d486dd245245e4945c2db0701))) (q (q (ReplayFast.packedGroup 6 0x69c17480fb02b6147c171846f02594996922867324fa34e413f926384ba29e2174c03124ee344a171c2e905c642ca930c0d10186185c3398627197a2e3c93e841708360ecc2c05185a2ba062c30786191a7a34848c281a3034e02dc6838d8f0d6a03ec3cc86c11b1612a425f812f06762df292ed15d031648648ff82df24ba34f48c281a3034e341c6c780fb239e12a46c5525d864a2e6292cc447034e372a912d24522ba33be0bc8d431a5236f46c38db90346343407d8cef22f7062c03280b70d6a1e64397917b05be36cc25491cea40700c49228d87016a457406880c300aa00d40ef800f049a0e1c2de9202a3c304f4911519f827a48e26bbd19f1b9e10fc6eb46bd9b7206c468642b9a3c206dc15c922504ba35dc92c81b30d79494635880b69aef00c492881b11ac235dc6d552598ce206dc1c182b9244a02d411b82b51a6a36ec1928950a4af45146da5251827a340c16d8d0aa44b00c46c8d2451b210ae601892450572364611b8d90857319cc0189245244a0a048a281b7016a45740c5805505121af40d991f724a20d946968d2f087e0ae2928c2890ce219cc0189245244a0a048a281b7016a45740c58055070647dc1b2832505722d4c5ad840b248308dc6ea5225806206dc92280b50ce20adc1c191f7046e34d48f98d90a3ef08dc6dd51f386ca0c9453151e18a6a06dc35e4d7785f649f26b1d28f051a361a35ec031016a018c6b1869324fa0bec17a81b4806335dc35e85f7006144ce07085f71a7d35de018822b045e17dc6d04065888a36ca018c031035e01943cac79505320a6c6b747959afe0a5c6de40659aee00c40d181af0f2a033c06180651afe353c6de8ddb2266364c12c81e5044e3592899c0b51a6e01ec0c58055225e02dc35987ab0dde1b3406880bd01860c940f0824b04b644cc0ad815f000614346eb8417083a46942f1d14519f901966bb8031035e1e5405a80651af236e469985e31b1e0c948f084471b9547862f18d8f03c202d4699807b031603440618055016e1acc35a87ab0f321bbc397824f0b7a374c20d8dcb070e0e442c69155a4d6370a2f1c0cf018609640f282271ac101966bb8031034606bc0c580550ce211242f1838300ca478403d80b70d6a1e64397915523ee34ec6b78d7523e635a290ec365177547de067822b044e49428f9c3650a1a2eea8f4c50d1b39478605a91c280cb178c05a80652387347c1158d228bc711246bb80b50316034406180550bc644ec68f91c322ba1a3405b841b0d6a46ac696838707221e64695872f24d5470e05a8ce784e6089c68e45e38062068c03285e31a76089c93745e3889235dc0c5805500f602dc35a87990e5e01948aa86b10f521a9c01881a3016a033c06191c323c2339c2868d8d04aa09d412d85e319ed339e01881a31b1602d4067867504ea09cc0c48a3702da089c67351e18cea35d46b3850d04ea0624674816d146d470e2248d770316015403d80b70d6a1e64397806522aa1adc3c587670d661eac39d8031035e185c307865d0b3a470c65b8d6f1aea14341c78411170a14f429d8c8b0abe16cc191831d094e12942a590b2a38711240c5805500f602dc35887a90d4e033c061858d2352095413a827304b6089c2f18ce6a35336342868c8aa2ab034406780c300aa106c0168387072209646c48d672322362a032c4491aee062c02a807b016e1adc3c587150d6a1e6439786b10f521a9c01881a3035e03440619155082e106c20e8387072245148d491c300ca33d40b691eaa38701ec6b88ce9006e05b404c406580f601542c683d900ca0f948d28cf2a353015469d8d471a8a46462c6926aa2ab062c389915519de36d28aac65d064a0d245c2834d17320d8c286850b0a0a16ec2da8d75197a449617382e121651c4e3898d429aef00c40d181af0f2a02d406780df01c2036468d8d431a96353c69f8ce504ea451469e87139a920c942de850d170100c601887129aaf03842fb8d0899df14342de8c8e8f2b00c40d887139a0a08bc68b46e3888e351a0bcc1a70366350a018c6e302f200c409080cf044e08bc6dd91b3244a3502378c7b10f2a1832371c1790062048430d860f06720c3c37186f1045e3762378c1a7045e3532373cd33034e346a371c2e5024214d4596860f0c322cd429b84bf164905e60188121016a034406780c30c36183c30c8d1f1a7646cc0d3830f1ade35e40bc86e10a1a35d420d8d73097e00b425482591ace0c945be46e1965a0cec5c24179806234ec0d38d7923ee033c09091b31ade02d468f807b03160344061805502f2359c12c8255005a096c20d8d750a1a2eec1608d6901c20a3415c4179806234ec0678121236635bc05a8d1f064a2d7c0678121006234ec8d98d6f0526069c6bc91f7039605e46b483751ad905e605a8d1f00f6062c05e80c300aa038415c825b04be097467491a91aa104b625f8b7c806304b401881790dc21b8c16f89051ad91b8e370812d006205e40d98d7923ee470c6bb80b51a3e04f406f818b019e015491c92230d8605b43c58ce90d6e09d405b8d67052a17dc6bf46e1806204b40bc86bd9ad21ab611b8d7c8d43125c1e4417982f208ac120c22f1b4105e60bc82df036624146d58241044e355a120c0b51a4e01ec09e80df03160344061805504e649046c281c522aa0a4437180b70f16110422286ad23d6) (ReplayFast.packedGroup 6 0x324061841b1aee0e446d8517b83f233bc05a8031248a457402a860f0c3205540a89265036e068c0d281a71212343425f8d871b7a12a414a8c5f0b7a45ea932d131036633bc8988357035e00c4922860f0c3212fc6859203852a45566838d8f226b12a46314d0ba26206bc096803122ea353405a924522ba062c02a80b70d6a1e643608d411a160d042548daaa26305ac0fc8d4d19de04b405a8031248a45740c580551b0e36f46a1829502da02dc67886b3242e44c43d58d5904b61a1c3779202a257369416d83089aa735346778031016a034406780c90186496420d8d77072234aa371c4970a05152e20e84168683015409e812a83f302d4018924522ba35340c5805519de33cc05b86b70f161d9c35a87990d821acc3d5873b0d9a1ac43d486dd0cba1b8c92c92651b2632e46c6838f225634f489a81f90682363c28684110a762e140ae853d0b7216cc2a58323063a03f425390b283f30e3c35987ab0e761a1c35887a90e4e353409680b5006249148ae80bd018601540b592171aa6011c01a91550152362420e83e5081a0ea40a981f9001d499667786e324b202d4018924522ba35340c5805519e602dc35987ab0dde0c94933824b04b64992933ccef0062033c06481db1b59499667786e324b20c9405a8031248a45746a6818b00aa33cc05b86b70f161c5409680bd019e032430b860f0b26088416382df06be0d1a930c35f058d497630c85350c1e12fc5c28b7d0a1a12a468952598062491405a9225a276461e3468d36a30b16f42085155817a030c8c34341816a00c49228d21031601541a051358062491469e80b51a42062c02a867519d606240b6912f1b1e0d060d88d07027a48e41a0833b038944be2868a36a257062c0d181a71a0e363c2548da18a1a14f2679c29325051b8e6a68cef016a00c4922915d0316034406780c9018601542008417083610a48a2841d0dc6364c6c4829b1aee02da371c387003200ac0168d4d016a00c4922915d0316033c0648055052602dc3718d771a5633cc19280331b4246940d18d449b4314d43078619097e4a046874d778d6a1e643978387005a01541f2926707b11b8e05a8031248a45746a6818b00aa0a4c05b86b50f321cbc06780c91aee069c93386e29aef02d4018924522ba35340c58055052602dc35887a90e4e19d40c48d771a8a00dc1f283a708fe047a6bbc2931a9a02d4018924522ba01546bb81b11a66370c6d08cf89aef0a4c6a680b5006249148ae80551aee343c6708cff1b4300dc8d24d77816a00c4922915d1a9a062c02a8293016e1ad43cc86c10d621ea434e80cf019204f46bb8d2b006e0f940354d77a4720b7c10d4d4d99de00c492280b50316015422384451aee34dc6c983571bb645146de81a7036233f41928d4f1a3205b4684c13d068133be2fb812c93d3106c6c6490982f236e40d28d4a8e6b45d46d542b9a2ea342a096c031016a062c06880cf00aa04b469182b91b2e06940d781b3000e34fc6848d9f0bda04f407d85851b42366c1f58445095204ac87083da857300c4922812d1b0202d469180d1018619d419282b91b42366c1f58445087e367c6ce81a7082e451469f845d031233b40b689e8857304b415c8d9a86c316f45cc42b9816a00c4922915d025a3604149818b00aa02dc35b878b0e2a1ad43cc86c1016a04b46918031248a3604192818b01a2033c06480c300aa19cc15c8d3f06c2367c0d88d09027a03ec094834105be05ac0b68ced24fa09fc8984361a48a36041498325170a0d3428682df1b3a106c174c02d04350ae630786190346069c68484bf2502367a096c0b5006249148ae818b01a2033c0618055057204b42f6858505d20a3439a81a3034e0d8405b86b50f321cbc48482371bb2345c8c784a91baa0f741c3841a921308dc6e643618ce600c492280b501a2030c1b08d2d1b96362c6e68441064a372420b91bf228a104c22e825f050236fc1f88a6486c319cc0189245016a03440618445087e1b9c6c78dd91ba60c941f58417228a117467c828106c11cd615c82371a990d8612f8a6485d304b401880d1019e17b42c282b9016a49148ae818b00aa05e41748d3d1a8635346a38d4b051206bc1f584451a0202dc254873485d30ae40bc812d0062034406785ed0b0a02d4922915d031601540d181a51a1a358c6dd8db31b720fac25484450d2e0f6a096c2b9016a00c4922915d00aa001c6b18cef025a00c492280071ac60ae41b082e91211371e1928b5e921302d4018924522ba001c6b1818b00aa02dc35b878b0e2a04b41a582df069224241189286921302d4018832524fa24221b0c0b5006249148ae818b00aa353c92681a71bb644bc05b86b70f161c541a38231225504b60189245000e358c15c80b522ba062c06880c300aa48940968d371a9e49340d181a71a32376c07d912f016e1acc35a87ab0f321b3439781610a1a375c20d8dcf070e0e4425483d707ca371a096c055016a00c415c8007248a358c912836122ba062c06880c324ba46142da85bd0b760ba405b86b50f321cbc0968d1b0dce34bc0d1841b19fe34b41c38391095244d41eb46e381a2030c02a8dd30836372c1c3839122a90ba6371844924b104b61928b85057202d4018924522ba062c02a860f0cba186405b86b30d6a1adc3d587990f161b343978715069a0b7c93092650346)) (q (ReplayFast.packedGroup 6 0x19634880d3018a14340328cef082e10a422e8b651a8a36fc1f88dcc9a8b0fac1f28dc49a1b0154222919d1a19343e07080d919d9343602a872f07b20f946b8822b1b31342e6c08d098456359a677c2ad0546317e6ce868b845635d2122d15f1b3905e62fb868a816b021412c801f016905666ce8d8d067219c433980f501d635241c18cf7050204b612f91f2816b19cc042825504b203540f2812c80cb05540ac824500ca02d406582af02f236e205acd15006202d46dc835d06b20b7c1af91e11a96455c6d540b5864a05e46c7801f00360962032c15502ae01ec02a80b50d220a1c15182af05521b7c6c380651b2e0364019825f16ef468c04b4691889e00c43488b6b810e27a620b841b08c21aa601080d48d2317dc286868ba482367215cc25d056d02d62868325016a007c00d80210196033412c89e8848b017c12281791b720abc8fa8daa82f300c433983251b1e0214154825504b207942278178848b017c01880b5048a1a446d9424580be02d4286815902aa055c03d803100aa111415c844f0d221b7c6da80d90066021c20b841b083a0e1c04c86ab0d521e643d5868b0d66003c12280b68d23113c30b860f055e0d742f683030b310ae602f8031089e02c46c68d87010e105c157846101a902d62868325016a362c0908dc882f303542fb812d81d60a12090c085055209640168453083502d6192850d02aa055c03d803100aa111405a80f5089e02c46c682e9010e105c06c803301aa107404c8287234502d6222850d00f6015422780b11b1a34f41748087082e037c019841d234a0a348c040b1889e185c3078085241a0aa43514031816a048407080d90062348c67191450bee4962018c179170a04b40d280b11a1200c40588cee83f317dc6cd41798162034409080d9237e3724058812d034e14346e540b1825a069c0d281a3024203640189245057202c40fc89090c32183c25f8db91a1a36f467884a9228a05e462f41f98c32183c25f91548163186409681a70c1e068c25f81a5024203640708031248a0ba434886df064a2dac0fc850d0162367a5b5d2810e27451467c41f9a4ba374a058c031248a048406c812d034e0ba40d286df064a068c34880fb057202c405a915d019e0e3c2868ddb19f216f40fc8d61242e072c90d46df9b7233c428692568d23103c8a28ce085d3363c675850d22f10ae630c812d034e183c0d184bf034a04840708031248a355c15c85f7248e367c2548b7685730484070812d034e03642fb8ced1b3e45148f4412d8242038406f80311a7e04b48ba8d40825b048406f80d919ca45146a48031248a34f40968d4f0b7a350c15c832507162e046a28405086a2daa15cc12101be036467291451a9200c49228d3d025a353c2de80e11a7e02c405a915d0192186c3078d430e260c946a581b11a0203ec0fc912b1a7107e602a803503be1a44127412d8242037c8994121816a04846968121025a02d4018924522ba062c02a82e903f2068c0d281a70dbe0ae405b86b30f561b346888d8b1b6603ec19281609a130c946d94cf59b6624261928b848d771aec05b42e9824204b405a8031248a45740c580d1019e0324061805503f206940d38db30dbe0ae405b86b70f161c5417446cf864a0d82207cd150a1a344a174d2451b160c946e5850d1b920d3420d82df05d107e60fc840f036206cc09080b5006249148ae818b00aa351c688890901f604f436746df8dbe33be9228d8a921334446c58db301f648f2361c7990d151af66798d0e881f05ac090812d1a8e05b467a921724d907e60fc812d006202d40da91750242369a0fcc031025a048415c92451b1602d48ae818b00aa06bc6d98325052602dc0fc86b30f561b34377815b0016092c12d80b5006249148ae818b00aa02dc35b878b0e2a04b405e80cf24c20d2215cc5f724ea372a0fcc031248a04846c581af1b660a4c05a915d0316015405b86b70f161c546d98293064a0d246a381b912b5048605a8031248a45740c5805519de35340908d371a42354c14a80b682f316f46da41218d7a0ae45c286bd057204840fc818b00aa242420781b302f23424686440f8d7a04846a68cef016a00c4922915d031601540da8357081e02dc14a86c301f6341a207c9090d7a103a484c6bd024235346778153226206cc3618d0a8d7b04840fc8cef006249143078619036e06940d389091b0e36f49328d0d097e12a46da85bd0a1a317a15cd17b024207e46a68cef016a00c4922915d0316015435e82b9016e356c3078619097e06d49018356857304840fc812d016a00c4922915d03161acc3d586cd02ba03ec15c8d0c8d7b45ec09081f91a9a33bc05a8031248a45740c5805502b21af405b86c31ab706cc687cd87052a36f2361c031248a02d40c580d1018601540da8357052a34f46838d8f095214341a08d8d0d86106c3c5838707221cc41eb83e51b111af60fc818b0d6a1e64360840f0a6a06cc0bc86bd1ab60d02207c6b50f321b0435887a90dba04840968031016a062c02a81b522ea3504207813d038a44e491c440f8242353401880d1019e03240618d150a1a344c20d8d770722343a090c1f91a9a33bc05a8031248a45740c58055024206bc35e8d871b7a0a5405b86b30f561cec932840f1b69499605a8031248a45746a6818b00aa07e46778dbd1b0e0a5405b80d1019e) (q (ReplayFast.packedGroup 6 0x45ac0954005816e1ac435a87a90f321a74397806b000a0f5a351d0c31a851a4630b860f0d451a2e0a6818d236e350c181835c8d0b021c20d45e78b7a2baa2dac6170c1e16d22f1c031087a15122ddc2e5105116d615186a2885f11442174035806a152e226842f80621512202c0f701a9093e24e8153889a152206bcd93010a48346bf8227085d019621f8064816b0a3414b8d6881630aa405a40658162363201ac065006a035c0a981591b72084e127840482b3084c03d8197064a0562109c0d90e2505666ed82951b96111c0438055016e1ac43d486a702b2367c8a2844b0a9633e20acc5bb1bb6372c223829500aa02dc35a87990e5e1b942da8ddb052a372c223803100aa185c3078d790b3a07842c6821310c20f6c16f82e5093a04ec68a4153806a035c6c78087241a35e40ac81528b77372c1f284131b850566018829d0a15035e03280351bb6374c06b80df01c203646a58d9f19f2457c6dc827502b114162c38b90869b16345c84275853a09d206bc065006a374c06b8db9069a10166bc8735000d0d3601a824f82a600c4150869106b1035e03280351bb6035c92281598d9e363a06bc065006a376c221807b032e015414d80b70d661eac3778d7901ae363c2de832503c2093a06bc0351af201946ed844300f6065c02a829b016e035c0a9c22b1b3d035e04286b30f561a1c35887a90d4e00d403d8055053a09d412a825919f2096c0ed80330a0a025c2028153001d00d6032803102b200d406b834d0b76036436f82ab0a16001a2ddc03500ca056406b834d05d20a540439275033201ec02a80b70d621ea435385bb000e365c34286de8a97097c2a545bb82b2035c2dac031053e142a1a6c19900f60c942da829f0b76021c2da80d3083600b414f829324ea015405b85e30d6e1ae43c587690e2a1e341a685e705be01842c2821e8bc749d41498055016e1ac43d486a71b46021c2f1868584be112c2a5c54b0a09035e01a815900ca1a1406b868b01b21b7c15085ba8d1701940ac80350d0a035c174808701a6106c1c88387050e49d40cc807b00aa02dc35a87990e5e2dac150868b1a1a16343544b6b80ca0ba402a8db31ade46446d840d781a60a1c30786170b3a49d40cc807b00aa0c9406b80b701b246fc2f18b950b1a46b206bc2870c1e185c2ce81990d6e1e2c38a80d7069a2e541088abd9ae6219e2c38d7c81af1adc3c587150c1e185c2ce80d71afd1aa60398d6c8d1735cc1158d9a8a17021c285468582b216d6018844b16d5142e22580f706931aa420d40d7972a08441a6403580ca00c43078619006a035c9228d8b1b0e0aac1ae8359000e0b7c181835f22be341c25f8d3d01f612a48f0815516f9035e01a80d706920a9c14e8d6f0456365a1a4c0d702b2021c28542e986ae36f206bc03502b2019493a819900f601546c98d671b0e0a641a480d7233a0ba21a4c0351b0e0a8468542e98d8200c41ae82df0d0a341c8fa8d84806b0564043806524ea066403d80550ce600d40698287082e106c20e802d00320e1c1c88349248a0a7c6c58d891b0200dc1f280e105d202dc04486b105021ea4353872701360ea48da856d04150d260ac8087006a034c20d802d050e032c1a4829d04ae16d42ddd1451a1d16d612d80650c1e0564043841b005649d40cc807b0062015430c80b70d6e1e2c38a85b5228a16ec1a682df171214dc5be8135097d16ee03d8055016e1ac43d486a7010e105c20e8155013a47ac674858d048916d68a48d7e869301946c9834901b20ba201ac159010e019493a819900f6015406b803500c249146c58cf3016e104c2258d891aee106a06bc0870062035c06c82e904b2007c55e403580ca0ce43ca8159010e49d40cc807b00aa02dc35887a90d4e00d41a4850b84b200b48f645058066026a1a4c06524ea01ec0cc83390f2a015405b86b10f521a9c30781590c2e16740438d8b1ace16345ca815505d2112c019854b013100d6043807b1b26095412c825b005a079420c8d65083a10b401a809b19f905662868159069236d415582a118bd0d26286868b1b1a056414380bf00ca49d40cc807b006201541928505053e367407080b70d6e1e2c38a834906be0d940eb8d488a0b01942868dd70d1636341928159050e49d40cc807b00aa141405b806712b514162868d7503c20c945cc85bb0b6a32f4282850b033201ec32e86b30d6e1eac3c586ef0e2a092c1a6834906664492345c1590a1a0a746ce80c5241a1a2a122c0b70d721da43c685e682b301942868dd70a0a142c93a819900f600c402a8cef1b1a0a546ab81591b6a0d7416f8245016e1acc35a86b70f561e643c586ef0d821c546a68d44848b037c07082451a9105666c6832510d6219c06a80f702b1355e032850d1bae33bc6c6829524ea066403d80551aae02dc06f80e11a9236748af8db5064a372437f8dd50b0e2e526abc0650a1a33bc6ab8d8c9a9b35340034d578d721da43c68dd7052a49d46e48dd70bce161c6ea4d539bae185c3078d5299df14346774d538b3a46c45ca4d4d8606457c207919f1a9135160188d751a9a36d46a283589a9b35d40f08295197a066403d865d064a092c1278349069a173419985bb224933be0428cee9a8b08ac6d4836d1b3933be90682591aea07941138d5e93d3021c22989e880cb01942fb8d9f046e3762348c36d1b55) (ReplayFast.packedGroup 6 0x17c8a34357864a0d841ab8dda8bc7461c90c454b8062185c3078cc919a2335c66f83250b7a16741a68cd48a171434018890919a10d5e2868908849717dc12590c31a420b9e6c786170c1e362c2ce843d2351092e6c685f71b26110c6b380590062332c0778d2100be092c8ae8d3d05ce0d5c05b80db228633aa1abcd930886359c02c86b50f321cbc1ab85491b1612741c7843d07b90d5e6c98d671b1e14343898d8a85cf185c3078d8b089a10f46c7859d23510a4601f91d48497092c14982911add092e1ab8d8682f3092c00581e102c235d42868d78806b11542da403182f246ec0bc82e700620aac1ae82f5006a349a1d4d23124b60db418542e787520b9c0bc80350062186c30782a106b20d741b69209061511b621f8db28837152c68c44179b3a36042de8da282f300c48dc81788753020c018921082f305e401a918c85cf00d48e142e1a51e358c6c04179806a44ec01885f705c234a4174808302d200ac0bc85bd23da36d20bcc2e102f20a746c342e18bee00c41709245053e46e428542e185c200c48dc80351a590b862fb87950bc600d401880550d16152424e8689010e105c20d841d005a00ac1c38391223634ac69b8d1f235600dc1f2844707ba1cac39687330f521eac3b487270d0e1ba41d483a7241600d489d85c90aba32d402a865d22ba34840f091e7001e08bc11382e705c211b48a5468b8c1e17dc30b859d0f2a178c01a803100aa035c3448087083600ac1c38391223634ac69b91ab07ca111c1ec88fd0e5e1e6435a80b701b2451467146898bee178c01891b90c1e185c2ce8035006234dc68f868901ee1634042829d11f60352344c0352449178e2f180d3019a17dc922850b018e00c40b480291b59142e01a913b006234dc285868c8bc7034c018850b0bee031c0189211006a44ec69b8d1f19ce1a322a5c5bd1a0d10be2178d12887b364c2c68d66885f0b945a14357852e359a0fcd1650d3905e601a80311a52361c041918b02d1035e0cd819f1a2a44dc69940659ade0ba430b860f0b3a36cc2c68c86806b00d403280671345019606b81f900ca05e41ab8007016208ac8e941798a96019601a8065121205e2109c36516a505e60fc817924ea178c6dc417980ca07e4018821300c20ab44f481791b6610fc6da4179887a00c44f48035064a05e45c0885b080603542308b66852b097c53642418dc22eea032c1f901ae019493a80b10482111c2f18dca8483364c042920d22a502c63448da280cb07e406b80310162362c2228065085e363a058c43d016107e606b81f904821a2c00382948d1709042a5c1f90062018c157835d0a960bd4349454b83f2152c35642418d16090403d805503f2035c35192451ac602dc35987ab0dde1b346c891f7055a018401a807b00620c9442d81610016092c12f844f01aa03ac11b8cfa8d47084c345c0d70809152e11581f8842707e41098829045635ba109c44f03f2035c1098d088483065c0c686a3119107e606b81f90a96001c1208d688a9707e406b8031055e113c2f6835d0c2e183c2cc82f51b2907e606b81f9080b19c433985fc83f3035c2278035006207e214ac22b0d51084e01880b083f302c49238b8481af00d4018840500c20a7c06b843d1971035e202829f0062035c0cb868b22be430c46440d7880a0a7c9228061056200d40a680310cea035c2a5915f06b20d741af82df0606084c0fc8357052a03dc28580d5010223340c485bd100235240b68cf6852b00c469e8d0701ee04f407d80d5244602040b68cea842701ec02a8d8b04260a5405b86b50f321b04679454b81ae101492280350a9532e607b8cfc8a9733d46c54213889e373a06bc405053e00d401880d706ba0c0c68585f706ae152c65c85450425342e06b840500620a7c1ae8303006a113c1ab854b19721134109415982b202da65cc60f0c3214d425f91348a97035c2028031053e0d741819245006a01ec02a8d070a160a5468980b719de056665e86b281af101414f9245006a01ec01880550bee1af405b86b30f561cec2a5815900f6015420292450bee1af406b454b9b0e0ba42858cef1b69035e05b803512121adc3c587670d661eac39d8405053e491401a807b0062197406b8cb90a7a142c5c28c8f0a76129c2528d8d06460c742dc85b3071e103429190b282b31acc3d5873b080a49142a5803500f6376c6c7815919de374a67ec8d901a933ce688919f1a8d33be1c791849193065c0cc8db8905300d4484440590520a84018835906da456c01a8cef080a03dc28585f701aa35d41ab8085119a16f46b3440590520a84018835906da369c6778829054200c41ac836d22b600d430b860f0b6a0d5c2ce858d11921012677c829054200c41ac836d1b4e20a4150803106b20db46b6860f089e185c2ce882906ae00d43724829905200d42fb8db305d21c4c6b7486785ca2cb2414c035006220a443380f7170a235446c80d5064a492a433c8290bee219a575c16d225d219e01a80310c2e183c2ce8cef15d520a62278829006a185c307859d19e635fc4338c8a99e700d4677c6e5006a242406b47138c2e183c3894ce98e5a32f63d5873a98bf021c20b4b6b80d2268a575cb8511aa0c946c5829d010a0954430c2c301a920a601a8d73170a0c946c58273044e357239acd6704ea33a2389c59d0dcb163464546df816e))))) (q (q (q (ReplayFast.packedGroup 6 0x35e402e850d11a60a4405a424b863a0d7c02c80b50b6a092a05ac4430426021405a819700f619cc28580cb017e033c1a580d7050a026c12b434b8062431466d91e5016e1adc3c587150ece0d2c29e82df093a04ec1ab431d842600c466f82e781ae0d8a109c0850062333407680d704260b8e00b803f244e095a109c031218e33320edc1c9006a01bc30d860f0ce602f40d181cb061e10bc1ab80d704fe46820e4c035052a01bc05881c900de076c14a803505ce152c19285bd02f22e020edc03500de02c414a81e105cd0726018867319be364c9268ddb01ae143413f8d6504ba29b2058c6e71b0101be14a8035016a186c3078671070607240588d751b3a352402c836501c601bc6e981b1061e0f4c68940b18392033c0618671006a0e0c14a80b10a6a06c40ed82550a1609dc1098d3b1a7e089469c42138c36183c18782410a12143c32e821306ca48041b185b90b66102c65b8d0515fa0b8c18e8b5e8817089457e82e51a050d8e6bf82251ac9084e30d860f061e09042878d691976497c57e836323fe42d4577824102aa27940528b0e83b7186c307830f0ce20e0c05a81db042634ec69e8d4f1a020b942f342138482065c03d836501c64804205841b00ae02dc35b878b0e2a084c2de8d6707a70b9457e4213832e35fc6c982e507a5076e20b924724a902c6338803507060a5410981db1ad234fc0588d9f00b2141221ecb5316b614342de8dda839319c401a8383052a02d421e8d751b3a352402c836501c601bc8608dd280df00c466b805d1a92065c03d867524ea02dc5dd8b5f0d6205543d48a0f0dba01040c481c901ca15340378dd0887b00d414a843d0a7643040edc671006a0e0c0ed84b900623314862921c83b7142c06580bf0cea06248a38031198a076c66d453b8ce20e0c05a8d691a7e02c46d180590a0a367c3618059032e01ec67680db016e1ad43cc872f0a16034c2a4849d2325142e042867322d20952282c0b5032e01ec2868bbb1346070c0df853b016e481c3b3443da182084a14ac035052a0aa421e80d10d2110f633980850552095412c81e5050a007c00b843d23aa00c48f18cc8887b00c466680e5230510be01a842f03c21b9a217c6730502186c307830f0062332c6c08d671b1e341c28682e5085e296214ac29501a2033c348412d8ce60a040188ccb025a333214ac03500620a5466b8d8d064a10f42da8d8d1b3a19cc1408cf704be29e221ecd8d064a367433883831a920d945af4295806a1b8486186e50dce07842da829482f300fc19290c3016a065c0bc87ab0e22471486b805d218602d40cb860f0c320d7c1e982df229a1a320bcc07b0d9a1bbc2828178852b430c018850b19b507861928035016a065c03d867305020a5421e825f01ba29b44088a750a1a102c6bc80b703c2494a14ac031218a0a5465f46e7864a430c0188673199a367c28680d704fe35545368263223e33b2372c03123be332a370c44f0a8a084a361c03109723332356d0bf087504b60188cc5025a32fa354c6b7016d084e33880350706084c25c86750ce60a040c486a9064a1ab4361850d1a9604b467c46c396a629b41b2825f19c91ab669f8ced1b3e05b428689ec8d5336046758d3d1b1e05b41b2850d1405084e0188ccb199a33148628325042516d601f90c88a0b096c88f44b9807e01748ea443d8ce60a046768cf90a1a29b4217d1b501af010c86440358062186c3078619006a030c067818b01ae34a46978cc31a3e01fc02c82970bee178c69b827304ea095412c84431a3a338c12d8017007210bc03280db0dce346c29a81a321ae0c3c67f8d3109720b942508b24885f00c4661841f217e34aa1abc031199233048628866869b00c433a90c519b633144848ccb04ea06240edcaeb197d055e01890c51212332a06bc03501ae00c45278cd081af183c01a80d10b6a185c2ce861b01ae35d46eb91b1085e03442da8dd72362183c30b859d0cea068c6a98c8b064a05546c68a4b04ea062206bc03501a216d430786170b3a465403d80cf018619d430d80d7061e0d5c0d386a9069a08fc139827504aa09640c4825b03b610f42828d731a0a34ec39a8d51071e03ec0b6803901b6003c0ab80968a0b0b9468182291a2d10f621e8abd238e10f65748b2902aa278a1a6c60f0c2e167421e834d1ae6359c6be83250b7a1412354c60f0c2e167433a8d7f1a32373c1728ddd0b162ba4594924d02aa09d40c489e286af00d406885b5017a033c06480c306ae092c173809b04b110be187842e869b0b941a683251a0d10f621e85e7864a179a06bc03501a216d406780c30362092c1ab82e701ae096201ac035010a0a7412c801f0bee1aa4077809a8d53092c351c0f70d27113406a40d781de035a125c60f0c2e16740188cc919be335486286e482af1b0c35540d7803e026e00b806c80cb468c04d40358c2e183c12580350bc6065c6da8d6f1b0e0ba42de859d1b6601942c68157172100d63498d29006a035a349c03511911a36286840f05ca35e2125c03104961a2e9108cd08497183c2fb86170b3a1a2c2f1861b04960c3c192868d1aea344c6eb91b105ca2ba2346c68b0bee178c8608356869b0b946888d1908360d32345c5f70c36183c125830f1b0e359c68382e5087b185c3078d8b0b3a10f45a14689864a21aa125c24b0bee178c2a580ef06c3) (ReplayFast.packedGroup 6 0x1d0a25ec7910ef5103e3dd840e88e31eec3c0440b8e32102a236c7190eb5110e3c58766880b1eac202443d8f561ca2217c7b90cdd108e3db866e88431ebc337441b8f5a19ba20cc7b50cdd105e3d9866e882b1e5c306440f8f261832205c74708e1003e34a800e880b1a1c00743fb80c231da1e9c66124690ea631c9118815f020405740ab810202aa10dc06104350d8e043841486af021c20c422380c2088a10fc061043d0876030821c844301841104259810a0962129c08504a50956042825484af021412b413580be04d209dc05f027501d602e80748153020405440a78102029a056c081015904e602f8138826f017c09b407180ba01c20b1c08302c5059e041816680cb1004032434d810a482a1a5c637221d0c7602184bc85d300c466d42e780623362171c03119ad0b860188cd4852b00c466942918062333213ac031199509360188cc8849700c4663424180623312109c031198107860188cbe838f00c466841bf806233720bcc2af230505a60a181c682af0b6c815414d8bbe09fa096c0ff00be293c09a40b785b63ec2036c7690e2d019601a861b0c1e019489b83a880cb01b401a806522b64812058c7190e8101b60ed8065806a457c150807f06da493c1ac91b70186032405e81b300ca01b401a82a106da0d6405e80c90162450c01a82a106da0d6405e80b7058d02c6058803505420db41ac81b322be00c466490c5025a00c490d8cc704523372096c031198a486433a8189197e05b451940b180ca00d4150836d06b206cc05e80c90186457c92791b700fe02c4036c27304ea44fc905825b002e01b40188cc3198a43146638cbf01f600e40b680db012e057435380ed8f521b2a058c03505420db41ac80bd01620b1c0649143016f19cc8b88282816300c40764065806a0a841b683590366493c67f840f00ca49a46474065806200d49278cc105420db41ac81b319fe103c659915f1a02030c15883390cea197413a920b0312338400b816d0162280c4f68a1b065a108c21090bc806b00d403280b703b502c633a86730d59019601a913d006a00c40968065016249143388383006a02dc0188ccd198a0d940188ccb199a19cc8f88cbf0502097c545412d816e3342058c03500ca02c405bc101149e446a058c031199247bc666406580ca018401a8083016206840b48029245a31da058c065016200c40ab8cd0816301949228061006a44dc0a6861b0c1e19c433980b707020c2491485391b4a31dc14180b1025902de0328061006a053405b853918ee005c014911b017a01b4096c065248a04b205bc065016e055e0778156825300ac1e740b785be01949228035226e00c466b8cc51982332c03f819100ae0a4c2fb8cdf088616f418892291796096c2f287890f1a1e3c3cc87690e321b0435c86f5016e09340df800b0251019601a808300ca06840b48029241600d403291370c36183c1878083034205a400a801d029a05e429c41db8062333a0bcc0f300da04b60188cd701db332c2de85f719bd019603280310d15019601a91370c36183c187922100c901be02e914680cb053429c91370062332466b8cc51982016414b807f03220b942fb8cdf088616f466591fb04e609d412d8cc7197e036c01c806508122cb201ac06f006a00c466191891a4634741198d34806b01bc01a92450bee178a037c12d006a01bc0188cd101da055a096c06f025a03b401a815780c2451a096c06f006a491486181568137068c06a406f806a49148ae806f013636d42028d971a86038c0c6803119a2491417082ad08da36cc02d838f016e1ad43cc872f089e17b42c28dbb07b20f8c88e8db0813719c40378383006a491404d8d9d1a9236341b28dc6816b078c105409b806a01bc3388383013601848ed409ba48a00c46658ccd198a04b4192836516b62d4c66a8409169a337422e843516960f8c669406f806a491403080310c2e183c339829f0bee01bc6688db51b0e0ba42de8db30b2636ec10e8587002e078c85f8d590afa36c42b78ca280df17dc01a829f248a018401886170c1e19cc0378cd71b1a375c1928dc90b26375410e8587002e078c85f8d5f0afa37042b78b8a80df17dc0378035053e018430b860f0c32026c0778593043a005c01280710d460ff40bc409ba48a00c466f86cf199501be01a924522ba018401888c900de33446da8d871a8636e407784410a1a17dc17486bd0b7a232c6d98cef0e761eac35980b701b6450c678406f813600d49228d8d1a9200c466b86750ce601bc8b88cf703120a0c6af816d04c6274a04dc0350bee0d34077829f00c2185c307859301360872037c0ef00c2450a01ac06f1a3e00d4691822d1a6901be0378035016a35ba0e4c2a90bd905e629f81b1097502d66cb822d1b7502c600b91d480df01bc861806f006a00c40588cd7039200c466b80d703b502c605a806f006a00c4058817919b60726076805d010a035c171806c82f3186c307850d04820c3c0d1817901ce458a0bcc3fb0a1502c601a829500de02c405a824b0c36183c0ab81c91b1e0c942de81e1087a2e048ff821302f1072603780b50c36183c28682410392084e0d1830e8163084c058424b8062337c1738da2816b01bc01a8031016a335c6ba8d9d01ae08946af41db9abe36743398d8d04fe0c9493140b5806a0d7c03782950062076c18e824b1992)) (q (ReplayFast.packedGroup 6 0x3aaa193c2db017201bc2eb8087010a0c9c1b685d51132231c67488ec864f175c1c183390102020c1938243100e226c66b809519c23ab41138de0864f0b2c19783270e1a143c2ea8805118e0cbc04280830a3e05540b98ce319c133fe7dc8e2f04563e9a66bccd7100d1e2605c8013218e0314012821b065e198c06380c30036021c04187891a0614c405082db06ea0dbc1bc811b006a19f42e385db1a0a1e544208cff11b534160628025043620dc4518cff83f633fa3cac5210f291e2668285d3065e198c312811b0e0e1e543ef884109c21e2420b47958c4a136421184170a961e52383c6250faa20dc450870721713416293852302362282681c32f0cc618943e98833112e42e43cf8d01082e148408d88929a03173444d4cff810a338467e83251f5a38d41158fc499fb3eec77e82e51f4d33ee204851099f3136c67ac46b090933ce31a910299e311a4264848499df12ac87c848499db008c009811e99d3090c20490331e260b947f14ce78aba090c672c4090b85338e1348f5099c3020404280831d563cf412f8f3e99bf19ec0c44cdd8bb20a0266dc419097a15c266cc20505053316331832f1989335e0aa88cc8d3718c434d47038e121c0a34dc2ed220a1a6c3d34cd58b9a2122669c8a709b22382668c6990909333e31c8656999b008c06181348f531ea420b4ccb9052120a664c777084218142b9448f854a07ac10e437b81e6331c0f183fb0c7e0a7c10582c70baa15842bd8373059a0dec3118309091e060c0ec4cc7853e32fa662c5cd0486106c8e48326998707c40f9862299831d7c3b68550997f078c10e4411887e0e3c1ee8ce9082132ee0798375058d1b7e07d86de835708dc7ff41638356058a65cc1a501a932de0d380d4996b00ac5948477023d32ce85686489947017c25b45778aba15da643c0510dd11d6e31290a106661c1a352c75b07ad11b623686a498ef1434206415b832a03ec0ad4b9185420b1a5c5c2a106b52e062da842296cf0aac10d443988721764055410d821a446a36fc0570dbd2d4e028802e969b077c131922a9653159c575c63f0c452ba6223858707b1153e290854f0eda1dbc3a5879f091212141f186030c8d2af60c1867c94db0a841ae4a598ab615ca527c46909861212519c55b229527a631d89e38cfe1952484c49b0c3a15ea469c6910f090f4633f867c878f0f1c00c83d0919703ac05548c987220f22433c6530c2215f2430c61f0b0120a62a58422902314642a847718b921dc23ddc74b0eee15c430484828f73190425f47b78c820c223dac4190a12170a3d9c61d0afa15ec028839307911ec61e085808f5f143c21147ad877643ba3d5c565005d1ea63a684848f430a9c1ac47998d0619f23cbc76d0ede1d2c3cac79f090a180c88247938aca158c01741718a4a05c23c8c47108351e3e26c84848f1b0aec430478ba4260da23c4c79f21411b5e36b85e30f3e10bc2ff91048f0f1c1c323478189ee443a3bdc1e504a51dc603f807d0ee105c603d8079066a06f40b8477987a61d843b9c79f22091dc62ae85c2814314c405080d5010206223b4c04b01511d9e3b481950ecd1da63b48ef3033a3d823b4c19b032e067c77a47678332065c7914693834e03d4349434780ae12a435990e1025d01b61468365241e01b41a34765806e0f941ec875b83f201aa3abceeb0b1a3ba23a8c5df08751d1e0d4813487fb0ff403a47458366151a3a1c56b0c451cee297867c84f7447c0c0804704f61cea3a0c07d0526458221bc437030a02a239dc6e106f6074a39cc6c307910dee1bd867c8e6f11cc24d473586ee19f2399c2cd05b91cbe34183808e57474404c4729836204d2392c013218d026e02f809a8e47033c0e747198bf617e433e4717858e1c5606984648e2703cc23247118bae19f2387c52d0cf91bf62ec82828def175c85b46e783661b9a37ac11f02060b72377c4f108e60eda376c38907ad05e60d7805f02f11ba636183cc8dcf0abc86a46e5817e02f41ac46e181d6061c21b80a88dbb00b41e546db83ce082a36cc2df239d1b5616d8e368d9f010c86346cd835e473220ac69b08291b2e075843501551b2607a81d08d8b10bc32e83688d870e541c986228d8319fc32d46bd81ea1192186c30d026d1ae6235839f09050c363208306860b0c1430a830c8d6f01f491b46b580fe33ba359c441231d1ac603c923a8d5b14bc8734341831e0d02039c0312189001e003807280d7015403545c58cbe17122e0c65f0b81170e32f85c28b7f197c2df45118cc214422bac6270ae915de313857682b701ec0ad415d80f605720b0c07b02c10f6602d83d8812f01e404b43d780b60f5a1eec05b07b90f6e02d83da82bf01ec0af412f80ae04ba095c0570255103603f840c813301e404c409d80f20272244c6290911121e3148486890b18a4242441180fe1042324c6250c910c9e33183268a2b198428a45138cc2144a195c66306550ca633183288c9b189432644838c52120a2b8c6270ae115ce31385728d471e843ab46958f421b12348c7a10ef110863d884208d1b1ec437b468b8f621b52343c7a924a119be3d487388cbb1c94391460d8e4a1c3a2f3c7250df9179639286ec8bc71c9436d45b98e4a1b222dac7730ee116ce3b987648a971dcc3a8453d8ee61d1229dc7730e6d143e3b986d88a131e443c345058f22) (ReplayFast.packedGroup 6 0x184833905d1e3e3ff4251910f0c6e18ec45b8211107134a6738813f1be91bde37b8d1d819a03242a247f5892a19f237bc6f700ba0ba43fa80cd01761194415867f0e1d211609e8f8c9057033405d85d708c91bde3fa84fb0c72278c3fa805d05d2033405d801d0022194423286f7023d1fd63f680cd019202ec27a85470fea20ac694884490570c5c18980c9019a151c69580cb06b620ac68e8d2780be017470082e51d013476695805f1a6234561178f32908b017c02e8e291a623be23fac67f0fda032406684f50a8e34ac68e8d230fea349c2fb85ef108a0e14108882b1a29211602e82e9019202ec55e81d08feb0324066854700be21143fa88b69a63032405d813d062e075c68a4d2b819202ec030805f00ba3934786813d1ffa3dd4694c31703ad349e693908d0b12423a693c58b0b1a4262691c63713c5347606580c900c2017c182863b0e0e0d6241fc2251ccd20ae41f81c31055346e218867c9a3338641168e1c9a2f08bc11b8f6e9a2b018402e8f751c5208bc7d24d1380be017478d8e6d027a3e1a430c5dd040a218416e4d1180c2017c166830a9a1f0184686c5610b311dae3aa876a9a1744241b441f58c3a18840fa40e587120f841eb403f807e0392684cf8104563dda683c0d10182075a682c0c1017e17b2681d117043505862868160825f065407d812e9a030e64311416582f60592072c0e500e133fe3c5864c8ec714243b14cfd80c2087401280d499db1e743bb857099cf18b43234ce388e63386320862299bb01048914cd98746335e2ae857099ab15842bd48c98afa15ec02888c899a7190425a4cc5875e0efc0174129802a04a265dce431fea23a61f28ff691773f747fc85bd200122361088ffe90a7143c05048498c6e1c1a420d0311dca097c81f40a1814221aa3e4c52919e102863e480a1121d20de2be861f05b920ce2e390b70aa520be31487a89053172c67347c9811e1a043e486550c72230a3f8c4f5199d1f263e48853093a023c66680c7018a030c1ae8547010a020c7ad904f064a1fc40938f148feb049c78f47c991d214dc46c47c5818a1ef6012821a8e0f1a0432a434397021542133c82919f102864298ccd011e209c0508343101e231431280c50102021401280830a3e0554165832f0cc63d4c7598ef104ce10bc306832905ca086c7a2434382360d0a325c54b09050d0e45087df108218c432588c4841f175433e40a1904e083c1a180a1065e1894331811b10021f1428c90b90f3a10842e688068143203c05085210a32227a050c32f0cc6028438384d90f791c1e38385cd114d1ef60db8cbb0dbf16d42ab40a1865e198c06380c50186006c04180a11a06174c3ca87068aa7174c6804343865e18943318cd50fea046c41b85210846152c3e4852106850d162908556868733e441e420f811e083c41e815502d6030c05c80830f7a1f22107cccd011e209c4178525041e1894413832f0cc61744210879d21721fc2107c6310a4a0cbc3128663010e020403b8085010620cc21184210b6a1e7485c910509c6133410782cb0a4a090c6628f531e223b3c81583450686022c0b686df0882154a107c4c102d602040418cd3117622342398cd7076e083c7594833810e02042e385d30b9a340447988a70a5a0f0421d482f8a4a209c19786250cc6023c26c882f106618c4882879d08421744479483399aa1e52417c08509b214940b5832f0c4a198c0408083105e42843ce84210b9a335c7a982671d6520be042832f0c4a198c66a8849085e090c2f390310b62169c41788470baa15842be857b03ee0ee41378095106532ee19786250cc61e9421190a119a91ef60e881bb1e6d023e047850f104d1e262e588208ee7020404287258bba3362287c081010a0b0466e44078bb219f2201c67b0501023e047886a86f318f425d420f812a226a047c317121e33343c4808f05b6083c06280250436096c0428fa706f23ee41168fc086f3020c0428f3d018a009410d836d197633f2107c0c5004a086c12d8085041e0c9c1bc8e3f046a3f9a1bcc0c50102021411383791be637941b68cbb1caa386c172816d0fe90c9e05c8724841f02140418f4104523d520b9c5ad11e5023e0478ccd062e243c3c482430a2e0cbc3318625100e335c676852d1136174c04a842f0bc605ca049c773082d023e12d870d0026023c1ba90c9041e0c9c683809319c10c9e0628025043602140418f411ea208ac704420f802643241ba80c5004a086c042820f05b60c9c1bc8e3f04623f6a1bcc227044a3942193c0c5004a086c0428cfe841f0dbc1ba825b01020c9410780931a09083e131825d1db5024e1bc867d002600942ea820a811f333418b890f0f121c3416d8d0b0a1e342406280250436021c0408077010a1a0c33e85d70baa335c19381fb1f72338c7de8ebf1f4e3d9477e828b0fea1ef43fd8403080e023c049818f01f6083c3474d0b8a1e34240628025043602141bb836d0cfa175419381fb19fb33f467187f4864f0314012821b064e210a684c24319ad143e68482430a1e341c16d8ce08a1f096c0408013004a020c1bb867d0bae175444d88070416143c4764d09810202140418eaf05b63cf413487191ea1341e040808304c609747584d059d82097c7e24ce98aba15ca671c081010a3afc0b68f648e1b0314061808706ba00d2287c09503f6))) (q (q (ReplayFast.packedGroup 6 0x7048cd47c38a6a0334064805f00ba008400e86190c1e084c342911b097e12a403988b08d4301843508d1b07e240546a68d1b07e21a8401887c3114a3e6a3e1c3df1a9a346c1f886a10f9e351406680bb08ca00c402f8f2d027a1f0c32887cd8fea21e23e1c7dd1aa6140c3cc87cd037a1f0a6a9c4950a05353668d83f10d4208ac2fc90469a3715543508061201608bc2aa86a120fd33d63d1864c8d431a841f583e5006215541ef805f19ea04f47944cf590563e5c452cd1b1a991a862aa83e507d60184806822b208617dc2cb8cf5210515563e783df004200443508d530f9e12bc29a83df0042004424b8555079a0b6c2be84970c2e355c452865109fd3566121909e9aaf017c30e8611097d355629b88be9aa70f7c01080111aa60f2402e81db0f9e229433f85029aa7125c3e74d518c42185425f43ef9aa239b41f790529aa30fa41f08e6a9a9318bc88247cf8f9e19d433d83df019a02ec23286791a91346e06480bb1013060c0e847cf80be1f3c40483eb07d23cc42578809095214d468d4809895e14d4651806100be20248088d531e1120263e7805f10123cac1f98f2c901312bc4048535194635448228d53894222fa6a8c22b0f9d34fe824822b203934ee7fd822b20791f3e40484af0a6a328c1ef87cf00c2017469ace651c9608b474e4d1b994622fa1f6c3e707da3a1268acd1520f60fcc83f4d1587de0fc48454d0f87ca0fac1f490809013202438c4cf58b1a1f9247bce9507c23a32454c05d10120a42452c4970aaa21e215cc2b904e9155624b855490130334030805d00421f86342806580ca0b8a3b7c51b19e915560108011079a176c1e444af895e23922a7c79d0e961222257c76f1a6a1bdc25783df00c201742a785551d2220ac28184950f3220243f085970fca21de0e18876901301741ef882b1d22140c24a879900ba046c40485a51d291dbe37b84af00c2017426084e309ae132c68d88a9117a23dc68a86411096153c1088e488a9f1bdc69f8d0f095e1bdc2a7876f1a9634ec2c688a49a97178403085870b2e16c447b476f87be1bdc02e876f0dc6140c24a8d431a6a20ac3f04d439d420f8c7474d3b80c2017416d8e2c914b0a6422385e10dee12bc2aa83df00c2017c02e80531c063a742cb818f0dc614043f287bf1d1a12740e083891a75153e257805d0a9e39d23b7c05d05b638e234ac55d0b9215ca2a7c3df00ba12bc73880611c861bdc010801107c6162c735849709f20f346a188f70a9e22922aac5550ede1e7c34a814b21461faa687c4af0dee018402e8d0f0bee20fc1ef83e707c608a46a54d4f8ac215f26a5c06100ba392c3718e469a1f0f7c41580cd0176119468785fb1a6a19f46a4c52d10f1347630e86110975343e030859707be20ac37b805d0bfa343c3418d1d1a9223dc2d4883f907e393a6a4c06100ba138c74e82291c95347603086f70196032402f8501063219041668359061d343e030805d1c86089472f4879803a004485b811e901320240de88788b37156c2b844af8dee352c257859b1a1e354c68dc4e309ae132c45e88a90c7a3452687c3e91a3a42522cdc4af07be34d437b805f09821b8c28184950b360f946a4882b1aa1166e69a805f1e5a20ac6a744af80c2165c1ef86f700be0fcc1f883eb1a36354c371850120fa3c9c257813d1a1e166a6a9cd1d2111346e69a80cd0176355c83d8465105617cc68d4d4b87be34d406680c90176352c6a983f307e235546ab907b1f32119441581d708621e626abcd350dee1b8c7c98503105612546a64d5587e20f7c37b805f1aae1b8c6aa8f269aaf0fcc37b805f1e56355609e87eb0b4a1f926a9c3df0dee34fc415805f1e5a34d437b908b0a0612546a7cd4d1a9e3e6a6a5c3df1a6a1bdc06680bb00be0f941f583e91a92352c84084651056140c2968d519a9a3e5c6a7c13d0fd935363cc8d469a970fa41f583df1a6a1bdc06680c901761b8c232882b0862352c7d0879903ad352e1f486f707be1b8c1f580cd01761194218882b00c2407402f83e51a9234d409e87e50b1a1f8484b4d499e621b8c79447e18be619f22cdc7eb0b561f822cbc59b0c22165a6a3c0c90176075a6a2c0611fee08bc82f4d438c7a343a3e1c11b0f8534fe27184e50fd534f624e85469a771a5c1ee4d398386388a69ac0cd019201742a282e89a6717542bd4d3185820e12092c3a31cd5048e09281230d1d0c5631d83150e0d2216113822b110a0dd47e34d2b88d2120a693c63b062634423b2c3890ec922d611282271cc91bde68e86f6910b017c02e8f011c7204f47b4488180c2017c02e8e4b1e1604f47b947cf8f9e221445a84e51101221626784d311091f3e3ee87cf09961f5a68ac05f10e311cc25d46f78dee34544388d2700c2406c11790949a2b1bdc4388d2b1a4e017c0308d151e1934ae43884a30dee349c0309013045e4232693c05f00ba3a6c70084a31d2521c602f86f7096e34ac02e88b51a6234cc74d8d2710e21f5c06480bb00ba070c0eb8e289a4f017c02e8e01062a1f5c41c813f1a4e0dbc7144d338dee34ac698805f096e34cc18a883904220d2c45b4d3380be1bdc25b88b510e234cc3eb80c90176017c0e181d71df134ce02f86f7096e21c445a80c90176075c3eb81c302823e7a698c05f096e018402e901b1c9a3c340a087d69a571bdc68e805f096e) (ReplayFast.packedGroup 6 0x14143a74aafa1e2441254cca990ba6172c5574a999812173454c45a58b4a2b52755c46b215130fe00b802d0791300e61f85230a32300a61fcc050a3a30fa575c56115d52b1632f8eaa953b2b142e585cd15392b1660f85d315892f6e2d38bda97db136426e84e112e92f6e2d88bda97cb313c2718bde97c7313c273899097b30ad41b34bd797b22f945eb8ef497b32f645f18bec97b330dc62684d117b12f8e26384dd17c52fb65f684c518d13bd661d84cb17b93bce318862d16853bc631280929dd7139c26684e312e13ba677484d509d22f8a774c97509a2265257bc6310c5e2bda76dc1d70311361e62f8d87097d363e6c7843a84a70a741294ec19d82172c2e68aa69d832b642e98c3295af2b5c2e585cd15492b5e56b85d318613afe2ea83d08917184c24586529d6311cc279849a9adf176c6b74eab8cc2323a750c4210e3a0daa620c3990af5287e290851918811d862928523143d1a8e3b086a321e93a4e1c883569afb11cc6be4e8f8d461d82742c537164935f62798d7c9ccb18fc2b48622946b28d463f851f147d28d628c85251469398e034814a9c8f391c28c85231831391e611851d1901280e501851914091e1e31287869c6f126c70ec39d1965386e85686469beb0e446eec04f0795376e2ea8cd49bb318b464d4577873a15da6ebc63d0c4537566ea8a210a4628fa6eac52b0a4a308260dcc1b0a46149450e49fd93fa2e942958a0493fb148c29289fc9837306c2958a389ba7374c611852b1481374e29185251445374664b85231855373e15a90bc95572aac28c8aac996717246598cd69b9b17442104dcb99ae192e325877c9b9311a46304dc78896317a63ec51b0a4231f26e2c5cf074a332a38fc6910e3d370e02883cc9b830e943dd4dbf83f642ba6dec3330845305628d85270a4230526ddca611572049c4a24d9b9b361df26dcc5970ad20fea3d5c55b0c5a47e21e1c5830afa0f0c3d54db58c7e0c2a6d9c65d22f9332e3148cca9b631d4c2dc814a9153049c3dac7530b72051229ec5ab1151109e1d285cb0c52108c20b87b50a7a1a44213826319b134061cb8d009b5b131c26c8c64953f172454f4c2781ee0b1a565c69119b12a8e56585d10b9e2a8a565cacb0ba6309a54fc5cd0b962a7a6d5ca1b1b4e285c6d4c5231449369e292852b1809012602480a89b4b0ac413f4da38b96172460d4d9f8b9617246144d9d81d602a26cdc54b0911366631e85929b2f131c5164d9583d215ca4bbc4d112ed364e1ba90c703b5296652c84b69b2306f40dc89a49b1f112c3424d099a12281a6c6c4e309ce25da494c1bd1251362e029888e9b1343f41954d8781a204d2676c62f19d93616014802b04b2034c3424d75819e03446ba478f89b21e3c326445f88be03526c0c479005d35fe92191048f1f1e743a5878e9afb18e425a4d79890e35de2a5877c83e707cc0f2857c9aeb09646b9c02d0d0935c630e8611096935be1dc8cd49ad3131c0494d67884234de3ce864c9a6318dc2c94bd7899a138c5eb4d2f88f6188a696c47b02621ee2690c5c917790afe15f82849a3f033c0eb4d178f1642824b4c96107aa25a268ac3a30aed343e3ce86469a1306ec4b34cf98c4e1ed25f2c4d709b2130c5f24987899a261a3dac65f0b9215743da4ced899a024a36bc6250dad1d060cb87408fbb167c3ee488d9a2e34221a3c5a7111905a606f8168833b06741a34cd98b9233b20b7c33102dd293e6878d148333146c67c416183320582454c5c919b110e607584388d6f0a4c35b46b5887e1ad2359c05b0d651ac601986b08f8706b445247478d0634c236cc1a3026d15de2e485768b3b14845274549820e1d1a21bc0e7086d0a2e03d807f1a5e34b403e8d21248a347c0908d370c2e183c2ce401d803e032c12c801d0192446c8ae805f00ba084c90f80fb05c20084066868505c610fc4548061049a0a2c3e182e90a9212740ca8035236646f436c835c9acb189485c4d63835a043a3c4c5d30f113586331886a8dc3011c370459d8b1a167447e4d5f83c6086a52cccd3229d1a96278849a8013168c0fd85d114b1001614f82208003001400080090d4935760f1821e9ab7187c2cc4d578c420c2a056c0eb0159353622a8d4b836615126a2ca3106622df26a1c74b0909286e28d8a1a9a37419483785bd206133b61d28576943714a42938a1a970318fc2b0859291bb2fec1d08c2e82df147c0b748b78c461b0c458c569005d043e087911a914b11442a248798bb20b1a43bc0f303ad0bce07f82f3026920ae03d80fb032a1a3a3fac4c9099e135462647e58b9e15c23eec62d0ab633b432447cf8a3611ac24147bf8f3a146c23587be8f9b2e042ab47bf8e96120a350c22506d517ee83690630b7a40ba2aac19d095204aa257d1af012d0a66320830e8383107c04c405387be033405d84af0f9e155435084651056014c02e82e1114a389474a80611c9207042fd85f31d2e162414c45fb80ba0b843e6429980c2165c2fe88dd0fca1a0c43b41c180ba0b842fd87cc80a70f7c41580cd01761194030805f00ba1f0c0298e471bf23a34254858b045a398c2fd85f710f2165c6a188b709e6352a029c3df0f86111406680bb08ca20ac030805f00ba0e241f18e03095222940ce8e2b1c9e014c2f987cc80a7018402e85971a86014c14c858d11ba1f943df83dd232e)) (q (ReplayFast.packedGroup 6 0x1ae401a8718916f02e406282c68d73175435c88b70ac60ecc2bd48b7810e044485d83c28e2f02ec06582c68d730d8c2b188c88a9f0a7412a442581a6153a022c04522450086297909d0a6214bc28b86b90042109235cc5d50e2e14c48ac82090a5e19d433c87b321ae341405c80bb017e03c46ed8561221243b445b84f905b6429a010d15904121c5c298852f0cea19e42ea86b91bb6158487683c90f66435c0138021017e442445b84f90f7f0b6c83446b9863a19343ce874b0c4a2b14298852f0a2e1efc76086b9065a359a8acc7170baa353c33c85311a09455e05e8f329a0b435c68285fca2ab06a409b514d856a08f238bc31d0a621c5a855c0cf22b12e461968a7892671b945c8471781ee1c5a2a7c0c1058d0c7608d831c856f44fc15b825f04e90c763418ad30baa45342a7867d040a1a0c85581cb0a060c7406b82e705220784499825f04ea0d260f28256863b183c30c831d058a0af48af803505ce0d245eb8451096942ae0c491bb2515153e0c1909d0a9d334e12190aa8a9f14c428b8675229a1a0c16d8381070a0af416c811122aa0d4421282010a0608242ea87b315d608742a7857b0c22158c18590dd026e1514669454f8baa1ecc57582090a060e741e486c30c56153c8345155a29a1a0c16d8381070a0af429882c51e660d7238ac0bf0e2945363418ad30baa45248a6867d0c2e16048aa81cd0a0601d417381e1049624cc1348263052209d415e8254a2ab00740c48083228604048dd804f006a454e1c8802e884b316c2128ca0a2a3446415791c0a29b14c42ea857d0b06158c8a5c04f079145261608284a28f13644a944259962300461a842519210a9e1538258857344fc15c46b996ea2e145b286b916d9450e016802922364544068913b8d0a00d289cc39706c544d61858307035e04da899cce11e5b34bc7964bd986662f6269dcd3b1ce144c616d81daa25f0aac10e5119855e17b269fcd3f1d392b4e56991190102362c87e50b5a16a2b6a895cb9b06762d22569c5d515a616042b291190102362c86ac11721a944963128d66a23f0b341864ce1859a3382186c30d060944662ea8ad30ac615ea84cc503096d1efe84c87bea0870f8c7484dc9a086372462151138b4e2a4a86bd0d70bf9442630a82cd1a061662881c32f06662d7a87ec111217543e631f82d30c4543c62ea82051a9d3eb62d38bfa9dd72d7c1218bca9dd33bac7744f819f023eb2085c30b0216188a85accb104862e6a569d0b5009516962d28ad29a5f19046974ad38b522b4a873c57d0ac6159486ac111005d1b2e16782d1005d024e3128ef301250b4e16990d48097012c365508f896612b431149339266423a870cac9158214dc55c50d7889e119286ac2d5005d43262268464a16b081485a50c5a0823a0c1159008a17f0ab410e50b98a46155a85ac11b009602942ea83c90ac615f2212c5cb084942ce19d832d1a2d42a60f982589aab23946aa88d4a14f40f411b8e70a14739d481f822b1ffd2f6e320847b05aa188a2a7d1050a9e2f6a84ecbe5211d0a666a685450a7e06c414c509997462eac1cf8bb0a11f300462d84d719411efe5e68bc917462ec45dd87bf222542364d185371339000602d8000a11704cc3dc507b865a0caa081c103020a188a72fd07b1fd608bc72f50838a621d42840c90b0b4e23ea084c109097541f6317862d18e541ee11682371c852fb61e783fe92672fb426e84e112652fb654784e9126d2f965f68be49e3711ac28d8f1a898b41ec83e8979098a267283ec4df09922f9a83dcbdf187a134c4c8472989761ca425a481580a62052836c23f0802170a833c63f0b29418e1ce87dca08b0e948224f1b9e36106a677c51b08d218d40938ceea0a70c6416e504587462f4a821c46b08de30ea632c9a509aa31923b1c763215140ce26690329b7f36fc853503389ce265a61cc4cd187133b63128cec9b0f3c9c6c3502f8d0643dc1c2502b8c7a188c458c56711613996732802ea02713544d6501189c226b2806c63119e9402e02883cb1f7b00b410548b78c7a22da6dfc79d0e9633c267ac55d0b9236fa2b9ccf50ae53ee62e48fb88ef313343bc445f88de117a6dfc5ad1b7d3eee1d28d9b19b11f3e6bb87ce8cdf19bc3534cf5897a33d2674c1fb19d2193229dc6270cbe14ea7dcc64719d342b4674499589c2131c4ca4cd199a2191a22fc635024e14dc22f4fb18c6a31aa289cd7719b1117e22f8512884f197c2134fad9902146c6274349810e0d227c0c5210a3231127bac3a31819109e20484269edf19fc31d83130ca9330628c84cf198242727b2c63909ea443a7b0c04d01693d6e2988aa29ea313d432c4f3f8eda155a747c11b18892b2e2908aaa9547175c1e844ab8cbe07a466b445f9d1e12aa22bc45708bd16fe3b185be8efb049c0a4453b9596105a1fac77d0a760fd254fca9f15451a8e23785370d460f4a79ec3a51b953cde1568d028f6b070c3da4dbd8cbe17346de47798c5e1de2799c0d108c93cb623c90ba9e5718a46d9c333038636cc2174f2986261962793c45118bd3c8e23c86229e371d742894f158caa196c31c84fa9e2711bc29b90f49e1b078c2cc4f098cbe32c277cc5611b313bd6156821a8aff15842bf4d698c5e35a260ac63f0b3130262ea8d4e980717542c14505982a300a212c46b0812135c1cf8483084a) (q (ReplayFast.packedGroup 6 0x2362c28087004e004c0428083088a12a40468e131cb20c94149819b07ba0f6c1c483df1d0e0f346be88c28337021c0428e59010237ac39691a7169a1b52046c5850102020c359872d22de066c0468de1064a03ec0b0419b8d661cc422184a9088a066c04280831b423822046c5850d66465c222819b00b601dc0418293011a466c06e8e0b0f8a10462fb859682571614043808100ee02140418de91cfa383c72a81231bee02347404123818e030c2a2408d832a03ec1c7843f095214340ce86b308221cb4398916f197a437c0b0815d081a04ac1238249011a024409148b98c6e4652445c013231e143c05a47e79bca38bc1348e508b771f9c2dd890e90870c9473d45bb8c6e278c189808f018a009410d8e49010638440428e570186008c09a83531bf639ec19285ba8fcf1f9c45c85a311160314012821d1c92084418988429173168c477488b93c6031c06280250c7617b411188479d2e162472447e791f2211c74888eb0b5e222c7b288b911be133c3f3484791d6030c01185af11163d9409b88b90fce39b46fd81270c9e465442351e7818e03141a585ec8787176c1e151e58c2a0b728f1c5db0af547862ec83d0a3b7197c2e5852b0841386e70d8cd6a3af28a42908a3e93db475c5bf852513d9475e28f851913dd2ede51b85251901280e50185250a3e2eda074c28301d202a28eac3370a4a10828e9c3a519ad47468b88384881745943ac41f983f245ea007c40b001d1da607584350ed112ae2e484aa8f1718c43c551cf9892139c4c651c789b213844d3503d8bd640f28e1c5eb0bf9423684689ac92eb046c4c483a5074625fc22e8974a343468400285fc9b4b3ffc79082e520a108fe196833b213e0d9c11f8da48213042439441ed8556449c10d81ed05b94706183830b035e042c671813684db0cbc13647bb8f76343a36ec0170db946fe016821aa2c30b3c16e4ff18bba15f27dbc52d0782126a697cd2f005d38f61089160907f3edc41f8e3c9f6f3edc11582271f913ede7db82311fe143ce317853721e546f689d83910069424e027849a99f711bc67d50878bb6160a465c42d008e232a352c4730d49421604282a920793d5603e807b1ea940fe1548258a03318cc108912a9f873f0c7e6903f044a3ffa7e1cfc3046608a47f54fc39f8608b47d5501787421f92807c6290a5210822c6d00f202e42142c69092a01f421c80785872031421e2c58589210d1ef63de80d49e1708ac7854d299a52050c09e8f1c9e030b6c1c24df19be2050c7804df19c7204fc6f851b98442087417e9116a36f03ec09551b5831e04f40e2416382d6058a8d9c38f087e0f628d8c03300d525c6251897086530b2c1944a3b80fa01ec75743fd81e20ff2493ca3b124e070c50451ad83624302152c1eb054a086a8aac221019e04ea083c10722a925864b081c3037a247a4b0c961037628028d5d1ab178a25b40dd8a0ea35746ac52081b9135946ae0e181bd1259016602b805905dd46a633b827ea34b176413f51a381fe04e28d0c2ad0441467e0d7813a902314dc40846998d3235221a1c52506853d4631c8f50a33b14a424451958626278a8c9c5670b313cfe3a58f3e9b6336c42444aad955a24f426c893695632ac456384db12852ab627384e11559464623d84baa31f0c44399518d8582462e3418382a30f436c25a51858cc606ec19887cca30716342c4905e986332a42e78c30813b0e3c21f805b00fe065435d92490162469c8d7840d2456055404e5181a22e087a8bdc43f071e0f5a0b4c54d032605a2780c13d1e0145e67fd82e5209945ae2918420908b3c7c4228e72a2d3190445f43d382aa0f4a8b1c5190a4a1ffa8b0c2cb05d5071606f81c523ae01aa8aec3bb1a6507a60f487e48007000c095515b80c2017c8acc61f0c220c2a8a9c46919a144ae165833b05d5444e2ec8683058217f2884c63f1a2144062ea90d787763352841c0a52105335e2e48cd68f63176c3d841ff8bba07fa36cc0ff0db132d60168cb48247015c091406d832201b26e6c6271b9933263138cc8a14f147420b5089809e43b408f50438dc20a1281ec0f523051e2e3c58648857f147c2358485220205ba04fc09f057d3b0e04180811d8510ee040808708753a265278e8920863a72813c13109753efe098830a9e47425484483eb1d3534be1698d2e9dc7158c1da857a8fbf1f7c27184e70fa11f7e3ef84e9110d3b7630f8611061116462c8862295a706cc1ac41f388961192010cad3004208140f94ced8a4633b276dc357006907fe2b281ff0af93b562f582589a3f02fc68f4db3a2562f320f9c5d5050607cc40b4d058aca16921cdc479073530163208f2291933f5c74e82272039205e14182850576096240ac1890222205218ec2cd1651008608d909d00410ade2738c0484db090c13641e185220adc0f0402182360c740108bcd18b63284314852115b632847848cb10b9a36cc4dc4815810600ba2d2c5d50af9008656980210b4a0d2416d850320d240b481e8ee304be34122d2c5d51a9e15f42b18565022e140c464811119ba20542d2802f1d3a1f1c03488169d8702e40618eda9acf021c8a94d058b622a5a464c8c90af916962d291129193159412b87178e2e409c76e82631f8d1c5e38b825d04d23b5238bcec304be3efa35cc291006a0ae4125402180420c7449984250e2e) (ReplayFast.packedGroup 6 0x1dcc1588d6107b6022c31287910446021c04284090102057400980250036009c40a85310ee60ac40418cdf0b8615640ab857c858f428487d909e811b004c012808d10a5057611183db058e05741e882470886103440087f7100a1fec4038243065e102467c42478116143c123440d88860cfc23388c710be103447644678b5a022a221c08b0b5a207a1e8c2c702ba022c19f83d10446022c2d680870106231c42f87e311da05540dc84091e71103612183dc82bb0b1c111877302ba203c11180870106103455388210f8e204c20481551e7206ec40e440d8446021c040840d0886025423387cb10c6102475e81bb10b9119e1118081010605541218ea90fd206ec470444390ae090c44d440d810a020c1ee88570fa6055479a81bb112d0f760438081010a020c04a8ed31d5e10240aa886282bb020404287db1002225440d809502ba3ae40dd88c4858f022c22e82c7110616ac20688c6858f022c22e83dd0fbe175c11186450106110c3e887f910aa06ec0aa8f3b0a060dcc1634443811611741ee87df04460f6c3128087010a020c2d5840d100a217c3f1918502aa06ec4768f390b6e3cd2206c5d70046004c1b9811e87bb022c2d8888687b7006c04080270026009428b83db102a200428c880287b7149428f88c487a316b4402438f8fc6138445143738a5a0f0421d435d87761a921acc85b10ae1024431435386a6225c28c889486a7147429188c4867f022c2d68898864f020404286fc858f022c2d688888563154c3c48aa68447030c05c822303ad091e2d6887482e705cc045422390a6463c012850f0026082c111850f0172021c0408013218e1a0c2ea867d006a0dcc0f04223818602e440441618812172c2df851082bf0c5c424415186261c3406280b910f20f420a7c5df216d048e043808501063dec1928f3881bb185430f859281233e0c09e8f188117022c0488f6f0246037400d80c3018e02e406287bd045e053c1ad8087010a020c0a88f411fc63f7c286885b10e60cec41e415181ba006c06180c7017203143de822f029e3334041835b0ece0154043808100ee05447a58f491d5a3bbc7a3844107d6036425482930d2e45ea0a8cccd01ba0314061835b045e006c06380b90f7a021c34490051e0e400c28684a907d6220c7b288b2829f0314061835b010a020c7f290070d123d3206ec31510a502de1178237046a3ea2048c86501ba143c045822f120203740a7809111c608d411b808510461734121832f0622360c08d88ab0a4202da0a7c055018e0314061801b0172021c040808501061ef4666808f1ff23b1c7a28ff71fba3c1406c8033087e0e3c12482471055037643d80911202022c11b822f00aa031405c8087010201dc04280250162219406e82c71046090c7ed902520463b34810821d07d610fc1c780d9067e0cf42c2919881bb21ec432832d120208d43b988ef0b923b0c08d85170a6222ac29d889c816303140618358812321944058901011608d411b822f018a0094048821b0162202c48080c5018602e404288e301ba21ec0ea81bd0ee60b1c41182431ef1037629283311202037405b85cd0a1e208a06ec083062223440aa8d24816f2404331850f19a6208a058c0c5004a086c480808b046e23bc31385c911c602c4445887a816314941988663037a3a82048c80b0116024406e80b70162021416d8fa6816f021c05b40dd85b63eba058c08b0102020c0588ead02aa2342058c38f087e16f4124824700aa01dc04180d9006602c47a785f71e8502c60a781510d1d024602a8087010201dc04280831ff23b1c7a28ff71fba0364019814f02a210fc1c7824704921a3a045c0c7018a0214012808b012202c410e8f6f120223e443287731046090c2f680dc82bb216c12188cc81bb03742c485871fc1037681b858b1fd102c60458091170202c41588327018a02e404285d51bb630242fa839d03ee03741638315059a240441188650b9a090c13682750df219f4575874d0a2e12442338487115502c61938773010a3dbc48088651046090c72882b510f60c447294091812202c406ec773011502c606280b910a60b1a048c091018a030c4298352813b1f9c04e8de304ba379a04ec25f04c638c2048c08b010e020403b80850106057c19380b10f822134480887b199a21941ae833b1c1e39546f48e7d1cc237dc12382430492037421f838f032a03ec04e86a90d1e1024368809102b902c6045832702c223fc06280c70bda009411180b1108d058606285d502c10d7604280831cae210c70840b18b1602c20b0c5610c6e16646af8d4e82bf020404280a10bba0a02095c6151ab5022e193808a811b082c8c7408b811a022c0958f6f11f104ae2d188f2811b022c2dd808d016303140128223018602140418e3f1c0e0d743448e44811b162c47f408b818a030c045808d0c7e0d72046c08b018a030c1ae9195121d022e2dd805b010e020403b802700260214041890f1172333409581230ece02346f78ddf1be638046fe850d088a0e3c04586b5081a381420e841f23ce37e41fb83ca81170a4c28683250e7e1cf405886f30da21aec0b0815f0116002c35b408d9172348c666812b0b0a02040428083011a37b470a8e5d064a0a4c1ed872d234e2d3416d8e3a87b7021c74c838f087e009c00983dd07b2128c1ef83e31e463a2c0cdc4970799)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac64d285c913512ab62e48c32852f34845e04293852e0a4c7ee47bb8f762f0451e81b9135127ee4fd81c3142528ee1fb8d1c9413185430d86210da1279e3188b24937b14b438849958c5e318a450c5cf11410abe07a82ae82a30c5c0a8426d8b9a09b24c7c51d19f5261e0d381d6835708ac0d547f78c7a1fda13bc277221507868b681e092f703648d8497585824692494c63d232523fe2ec91489057060441548f980f228ea013c027196923ce1668f2c91df132467748ed8c5235a2085c2d5021523ae2ec88168533115414c48e38b923cf2470c5c91b9501b6071806c91bf01348864195832a46da122c6131aad067e0cf82448caf1a0432b48db855608823ddc7bb0376070c50547bb925225aa1d4c523074a13643dd42f389e60bcc1d448cd8c7213cc329473b8bb21cea463c33b114d1fe609387f8918b106c8e48328918718cc71e48b988621cd2459c52f0d490fd680b83a107e922ae31784d90a422aba38fc0090e3e45f2453c2cb19e5228e07f81369143149c6e0489f8c7a11cc25a42af889e0aba44dc5291b7d1f2e1e08dda8df71a0c3e54091812239a209ac30d026909c619b80950a561bec13848998ad2096244bc3b91a65109e61e84e11339066e027819a811302242138ea4912b15846eb4893897603fc394488d84220bbe09382ee91170c2418582ab0df122267b88f05027a390a443c3130e65195e18b82dd0c2a195a248c4910cf90bce239849b009e0f2c0158395072212d425d81b1228204d4179803519c5220e166913290f7198c16586f090f31a0418b87f0871f016c1c74875899a3522439c4c30f7921be6008bef099a2f9a436d0f7231521ae8dd818890c70b6c18545f18bea17c433e485f8772421a42ec85d137e0cb44de485d86660cbc4f3485b866e0cd45414859866e0cc453b40898112109c77e82691e1d215e00b8029023d1c8e05f872290ab00a40168c3f07860f32426c117022222c2276c04f0dd1102e222854d093e0f5c20584ec90930cec5d14847888231da421c4170c0a15c241fc1051b0120f6166831d1cc91f062e785cb19551ebe3c982050f8105be19887af02dd20ce0238d9c9057039c413c047015120862d68bf68d2f46ac0e98f8a888f13643c3438f871e111c34b481f8052005410540438086448a40ec66306623bc240dcf690ade3e5240ac39906ad203e2968aa290133ed41178e3a84731bac11c48078c6a16b42639152900b0e943f248038c0a42ba400c04d231d1fee0dc8cfe8ff319340a286c70f491fde2b385928feb414481883251eb91fa622e8c188fbf1fd43ef84e109ce30da3f3d1c7239d11460438451196d1cf629b8cc084bb1cf476f8ec504ba3b623f1c67706fd1f7e3fa8c690fea136c61d47db8fb626ac4c784c313351f6e3ed899513111f6e26c89868fab25ec4bf84d913051f4e309862106111f46067821c8f970b041bf470d80c21c322a5cd290a951f162398fb68f8317742c047bd88d20e9429384828f2b0ccc6e647918b5a325a3c4d1d70a52149462647678cc218a478d473f8c3e184418342af855e32e239ec73d2052098c7e4473d84d2097c7e0470d83c61aca37cd117043916462c785908dab037c0a1806a8da3330c12c46b583661ad20c8c191051a1a1a35dc07d0526466a35ac44f0a8d1ace3618b528d530b74347c04d023d1a262e88688857f291462a8b8f057e3212344c5cf154d195627084e7188d16fe11b82311fad16ee5e48b9506762d0a2dbcb3d178e0cec5c745ab9516154e530833b14f10ace4a782b312d9152e7c58e1f02823bda29dd0a1167914465d88bc509b22f32233c1d302ce06d2221c5a715a9109e213826304ba3a9a213cea304be3bfa206caad15610f6e16987b687a300b40f785a5079d0e3e1c48ae886e701441e7433f8b5a31c2158c00d07ad099e1338fcd1ffe089c73a426784ce08bc1148e3284cf3eac11a8e4284c3397c8514247911a3464715422385b619520aec3fd016d055e0ab8f63045e385a0abc2350452386205bc83f02ba02dc0ab883f02ba02dc718419996362dd419d8bb082e72df4592833b1769057641f8233046a08a47204157845a38b2091cba9012a2822046c66316c9022e2ed837280370234466808b02ba004c1118081004a006c0138815011a23842988d6102360f6c31281730ee6218c45387e9056220841978266811b057400982230102009400d8027102a14c433a86791ac2046c1ed808b02ae0984091825b10660cbc046819910e621b4437842710e9066619786251b7a10642a5850903320f441218087010a10244148f7b0fc6070c46d4199912a1f4c4498199112d048e0ab815d0026088c04080250036009c40a853107b6022c123833f0102046c00980250036009c40a853104c20cb46b085cb07a2172c040811b0026009400d8027102a14c41308409065a358408d86250842108c38e854b071e1f5445081c302460da21c7c11b08d61214243838f09c213644ba4247848e110a130c013004e0f3c6b08087010a21643e5885b10ae217c270846b074a173c7dd8409206a332c0fb8261064e204a0abc86b0ee6209c0ae801304460204012801b004e205429887730562358408d83db0116189419783d102ae1f4c4498267112d0f4644f87951189055e121832f02ba004c1118081004a006c01388150a62) (ReplayFast.packedGroup 6 0x44d2578c335201d20fe41f8dd6955f040408f409788ee025a532ce9d119216fc1fd90488e6f14bc39b4a219802279e5818631144202345fb8a1513ce2fbc2928a650b922ffa532c5ad1205288608d8b030c622d945fb8bdf059625e42708625011a2ffc2d6855d0c8e1e74378846b17d5284605285310311279e5b28331142925ce3a5876e909325cc578897310922d2a4b9cb6506762c0a479c24311e5242e661825691f7189c66d476383f61eaa237c15508de1d8a479c40908de05546c4851491cb169c5f847638ec620a222fc15508bd237e239888291ab123408a88850c45233e467852b0a4a2f3a467ca130a4628421b2ce6706ca38aa060c0c101a2073a45fc13d044e3d9a45ecbe912e613545f048b18676070c68588a68a6b14d45a5833314c922b63178902915707ec00482b50efe179451040118022279a3edc0110fb5223e00888de840f004410343db80220f6a157c011055d1ebe00887ae88a3004422848558022215241fc011107d221600888b091070044815484d8022213241ec011107921b6008886c8d6700443594881802243e23c9c0110f2521de008903c90eb0044842484f8022439a425c0111acd20ee00888f2906b004487e47ff8022220a365c0110d950b4e00882d288af004422b47fd802240ba1e1c01107851fe60088cc4804f0044013478d80221e32349c0110d251b9e00886e68fe7004487b47ed802242ea06ac01101a900be008802e88ef004423b47eb802242923f2c33503720daa3ecc1f70d29192e29383a507521804301864b0fc91f5e4508d0e8aaf13842ab47358ba2172454a47218bbe029414146f78c62240a357c8ff22ce0a022abc8a11a6d150619784168a6b0cbc1968a7a87632f748228bf484c720146bb87bc848b1c842ab409787621c1201cc03904c6077c04b86af0d6d032e00890d480a7085c83340118196004418b8053111e004437b80cb00221a043f88d54819b0e241d340c989aa1fe205dc5ff0c0e334204ec2050bba20da030c5cf0d31017e33c8384803b1a0c4de40119b161fb406480bb11ca007443a87a50b6a133424e8011019a018427e883b00be049c78e88770139018628b88e50a5e01843ff40cd90ea1e942da879b0eaa133429b846f222a43d445587f30a5e20d2064c0bb093a007400888e5019a032402f87eb1096133c09388cf0a8214dc797849509f902ee485801d002223943f688bf109e18c46b2879d0e9602ec29a8ca309e222b465c88d48177139c28b8aae80c306ec2ab401d81960c4468891691216017c065831100c2456c00e824519c2442400888e5099a032405d88fb2102339c3ce874b0b3a22b4297849503a21f5a02ec46910f5004639a87d900c2017400882668fb3032c00e87fc8faf017c02e854b0fd61f5c3ec9163099a43ca43ecfd51d36089c80d47fd8d06083a39ac06100ba1ff4065801d0bf21cd200fc719016d00460658683003a004400f840704150dc61b8867c8f33175c3cc48778196017c02e837506da220416d88851bfe0b9473f409d80be017404e8dfe9073060c3a3459b8b46166a3cbc5330cf90276030805f1e163c5a044c09d0e2e050404440cb8f2e032443b88390196018402e815782ae3db471582271eed20e643e87ed038623923fec2db016d1e5e3f6887d019202ec030805d11ca075c0e1824681970b6c0654507861e188425d400f8a0e003a34cc661214d18ae05285df05090ea62e783a88a8f131c34c85291a4107a62e7855b03d10da61968bc08197032c3f6435ba2f23c72065c35b115a01746a3887d00be152c47281c30a42130406587970aad032e065890a86b7032405d835b0236073a1adcd8b019621f406680c900be01742a58d1309e2046c47281c31dee0d6c45e84a90a8e21121adc05f11ca070c77b805d0a9613046898061111203341ad8839060a344419c862b220a1d143d388450cba12a41b483350ff920e667f91050f4a16d441c87f3095244521adc12705ca1ff419a8d168197349c43e80cb019202ec030805f00ba0d6c472884f0fda075c0e1888901220b9477b4d21898e34aa68cc2311c9533fe3178631107133ee2928786994b0cbc19889d097f333ec65285af17f133ee2d485a317e9037630f86150c3618842cc8f3701b92756529833713a924261dd84f70ca619dc33c8908980b46841088e4e9443168c84d47ad8c22184c27b87ac8bcf15940f1857c84db07ec2f3826c94330f341e485db1a9d285e03c807f1d6d279e32084bb1a3a186431087da8fbf18bc4f347db980a34ba3b3c7df0fb50e5e1988766863b0e5c18e48ed942e288450c8a1b11d912be257872c99f3124c8694c258cc62e52481c62512052f465e88c07074630925a9cb5313f133ce29b8be699df41bc8c18ffe99bf0cdc5344cd398b6136c650472f835e068c39790aa851301f4144919a840f177410381ff1989330629383a51b362012552caa51852174c5664aa58ba2173c55247a99f6e18743d8470397821c0c80c44ab8c4e12aa3b3c46b02aa198c3b387a90a9a05ba38dc33b0e362f0265ec4e51cc532e626c876e996f16b45224cb5843a123c14f827c840f15ec3c982070b0531de89c84ba87b7031416983da96a72d4c50743db8c8245cc1ed4c7186761b1261bc66322492f0619d832896a70cec4f242b789c20ada5a6d0c707fd)) (q (ReplayFast.packedGroup 6 0x8b41484d81a466470c10d4d77865a0ccc5384d6984860b1a593c51b164d17a62f48596959708142c14abb8ac2006c2bd8599042e0f12555cacb1556146c55d4d678766478a44dc48f113534b6081811e99ab11ec4d343c5876a0f12624c56308ea43ba603cc07183a149c6244c478ac60f2239fc6110c3e185c30e888b01fe04dc06781af0e7d226e10e829f04fd0f162b083c5107d1f362d38a4a8f6707fc5f8419d802a0f140ce87b285c7292c28f852b182d0676771801b0af6187430b8611111d04ae44d803481f304ac2ea80f9033a45742b2801b1dc62fc20cec12b01f2175400d8c470412080466a802b019604ac0ce80f9188e08141718cc508ba131c562885d23561f3266ac01b1a59311e00d812b0baa03e42c183bf109e11746828c47106623aa623cac5025603e40ce82e3188e41f400d85d50b060efc427845d198a131c42e8ec11de1311e09580f90baa160c2be8cd5147704c451d42e38baa006c4008311231e08041718c471a5b1fe43c9857a988f006c07f8c470609131e26385a7180d131e26385270b4e3072512c5a719351f363128ec10f9a289266ac5d50036160c68287f8998b169c3f34a259bb23bc239fc565043a1cfa263c5a7189109c631284d9098e28941388c0e833b191409580f90036175466a8c09075e1fb48c4845b2202067427e87670ac218fc662419d833a2e046968d4d2379165631f85eb0432165268bcc4f099a30f2512cd971449269e3209026924f249c0dc81bd134d331e02482808fc704543f647b38036160c2be83c50f2503e607c82988dcb010c022858288c31fb42b187fe879315945f842e98a6e326a157d113055e1bea171d12f217e331c3f142998b623eb207cc6450256175400d863f1bb630242b080510532140477480f91dc6166410b918905ce20fa07cc2990c8a04ac2ea80211bb630241718ee90a0203e4028863f0f66448c1738d0d15d60bc434b42e38532191468b812a8533191409580f91bb6302402885610c7e175400d8d2705320f247718473110246f43728464833b158400d87fe81f3376c60480510ac218fc2c285d505be006c2308d171ace3b8c2cc8217231220fc017853f1d261bfc8de82e301f20ba418182e1033a084a6b3cd171bb6302402885d500361ecc87684f917ae4624173883c9a2f376c60480510ac218fc00d83c1076613e45eb8599042e46240178cc585ce040a3f9c431041d11866ed8c0900a2158431f85d50036349c14c83c91dc611cc44091bd06a21fcc68980f101d607821e4c63f07921ecc28187f7198a12d214ccddb18120f04281909d0532010c17342998036376c604805107660b4c2b0863f1a4e2f6c3ed870d00a60a642f58d1708c203526b0c1370611356e199833513951b5e36b81749aaf46241ff4b57950a0cbc5ab4c078a42148c6034b59950e0cbc5ac4d5589ce13344cc43438a6e0d0a4c5c9a509b2262a67fc5cf22d50d0e19a834290bb217467f8331066e298a6a7c02d0032082a6a4cad5065e2e52095c12b1a6f16b469b4d4788e612fa69bc5a7194d34be36c83049927169c6494a5988e62962695c79109ce1242690c1cb070123962d685b111c91f8e34187e30bf921de18886fa825704ac43b835106221bec69048778256348400d911310ee0c443a34d278bd2164a692c8a30615348600d918f1002207c7b088851829345e09984b69a271a0c00d87f323860352685c7f30705339e5228acf012a30aa623c35118730d3c35444918b5a26c2095c2cd0256208431f801b09221174231811d022a046c41990c7110a30e41ff848d0b26188c2fb81e09873006c08e8115110a0eb45f08bf08923006c4108c470bde17cc22d845d059a04ac31f8c5f006a30e42488622988f006c31f812b188e085c6858592988f006c2ca8c398ad2342a44dc06503c120fe23b88808f2f0cd48ed46a988b6344a2c7c7c118550c062d68c54857f0afc2d68c39188d0afe2d68dac8257208422d812b0a7e0c02095c82102560864180863f0036117423180d5026606cc62f8035057e164c2f985ef107e1e5a15fcd1d098220fc15f412b8602165c09582988603208422d830088fb005c2c74301859a2084231845d0c8a0c0427e87670c7e006c44d8ce7042e04a423e8d211a2e1aa2690c62323ba0b9a23ec8210c8a0c0427e845d08c6339c44d8129059a18fc17a8c5f006a188c23e8d1780320e4c5a64ce791363052354c0cb0d5104a600a81291699226e00d83010ace15a4065889a8b1f080c233c04711d50c06410845b06010afe8d585ad057d0c0669088210c7e0c04692858f0036085c10c8d170c321f6c6968ce71a42086400d882108c603546938d17095a34b417a84671a42086400d88211a2e186441f4d298b5a2b3a180c621060212fa693c01b096e04cc6894d219042006c2cb8c150bd63482692c21900363664690c61d1a2f422c689c46301a9009e00c80269137226c6874d118b5a2f1a44dc5ad1135343e2d68c6e9a17159c5f8c11d17e133fe19a885c904316c44104b7f8a3614845bf4ce7822e1aa2668c61d097d33161bc8133225932e630e8c14884f109c26384d51321226e4d88c5511362912651cca318d6139c4ce4ca3899a404a5fac10102cd2fc608a802e907f0b3400d8117109a20fc5f0c21718292f7632f8caa978303fc185410b8216) (ReplayFast.packedGroup 6 0x2d3c51e8b5080bb189449b8a8100ba298a535c85d1436046c323879b0e021e74288866d06660cb449b8a6b147b11a46a14a1f86660cd448884d51389286e317863115ee0cb45724a0b94362d6c1988a0a94370cd419689f481470064051804f1b1d27ce83a8e8307ca41ca4f8c76720d11206361804f079d0dae1b5836713e20aca207c6250aba32cc240840e93e306e45a949df976e146428f8a409277147c49d49db8a3e240a4e5c9cb0a52146c4ef49cb9626147c4ed49a58dee2cba49bca7f14d22aa4463893692af2aac4ab8c7d04862dfa4abc95704862dbc28c8b7092af287c62549298a4a25fa3b0c761147a14ac60f48ed875a2fc244fc7df12051fae3f5849a8fef18f418047eb88ea2fc23c6d1d907fd1b9e06b91d08dbf1b7c4f8833714e11b7e197833113951abe49f832f12ad1a6e8198c648ccf26942928924898f2ea477a8ef8892331645ba8bb11ab22aca23ec11508ea1fb2224c56317e104ee09d919f03460e021e8c4f1113d06d650d8da70cce19b450d8da911d9024659084d512950196048811b00ca04a40da846308b61abc0da8b0b02510afe1dd8c02836b024408d812900ca116c07c801b057e0f443c6853f23462fd4160835503a606d215fc46308ba176466382a508fa02a414281fd1daa165a138c49907fd024622480910252019407c845b098e09c488981c91de644646628975220a463410287a5036e1b7c545427182522c1469b809180ca116c09490f10122176403280f90036118c13882c12226344c2f581cb13e6463419c81790dce349c5918d2b09220b2c34d81271a1e18f4668859884e304a4048806508c62c540fe820321e2006c13880d50bd646243f584c112520afa3f5c463003603542f5859701961fdc3f549298fee2fb23f5c20d01f21f7c882879b0e022c8c688912b1a5509c609490f1162a07f46c480f906aa09c407c80cf0436130415f8d270c7a06c43f584b484e303e409481fd019e086c0488645003609c4065904d125213f258ac0f90c8a037482943d18c7a0f42048c06508c60242585cb051a6d0246032845b01212c1607c8645013b0c6404e49f3854a086c0fe827e812304a407c8645012243c404e86af063102460488d368d5f006c4f99112812304a403280f90c8a0374357831905ba080c863811f01fe074c07c8645063236241aa809109211abe2ec82c1222617ac22e847d01521aba2cfc59f132d29ce5ac8333065a29ca4c5cc2513163bc244bcb27162d110e6bb8b56833b18b4585412980ca110c582819d112e3b042828ac5025203e466280930b4e35220cec5d5003645740ce811382261e4a561c5cd1859289630f82cf05a227363fc8d32912f2c1422180650036217c44b8563106925064a084e71585110e2218065139a2c124f9c5ed2232033c58a475b9ab61d6c50349cd80360f262ea915d1dc60f223e6c7cd139a0cc453947cd866e0cbc4f94443969a04a403287cd144a149422e844295432cc426c8b1888871f34550833708852a8676080f90126169c612498b95a22a8232ac65513152d360948cc496730cdc53c4b158d0607446854b05825234da56ec02b0032047a545c5ad192509c632280f9063104a6094811b04e1297631e84f1060311cc4494129860201946b78505025129562938af294a73bac54547918f222c1c2938b148f23148c2908b04860304a43c885210601042631081088d970b7408b86ca93b3440c5c88a8a91e706cc0d784b6825309c4032801b0252376c60483af106904a60948d29065e34aa2c9c1cb07050f462fb8db90b2504a65628449153e019431284210f3a03e42318b230c62441426082bf0c7a0f440948d6887a303e4231863d02521ca430e87eb0b32005c1e88b4c8a231444199832d14a5144656e832f14a9112622e806485332764292852b160d09c603282710532440422e85ad18350a66138806508ba36aa138c44910ba019414c8d6f1d8203e422488f3181207dc8808ac50fbe19142888ef1081a345c15a827088930a6403291011ade30246ed83bf0baa03e410086831b022ea403284630c8a431c3b3868309fa0b9c299820e833f11240cf45118c8a2bf431885111de1296e59c8a5b0b92297259cc5cd0ba22ce26c4c0f90b5a16da347c68f05b934ae2d68b8e996f17ac2cb4299996e3624032845d153e0a6459186311a563bc26c4c3371a511a3e40f868e9ad31ca430e8f0d0fd5349e26082bf0c7a34742cc4b2381f22c8a4ecc9d90a46278251ec761147931ee1d28baa975318f46864b238b5a2cf214cc5ad17b901960328298961718bc3188b2295a3174c2e58ad0954330b45508b0a96d314742918c7a95432a845d48d6916d1331e663827e97e7010c0ed40e781ce0a02548c52514292a160468bef142a475454b47358e6a2a442e68bf29043177c38747e3876a0b3c5f843e787ce39ea075d05b07d639c2024c0eb0091019603288210baa3b8c604801b0fc51d6e19b8a848a8f17343ad406580ca16c45ef406581f2208403288f31bb60e7432280210b62151a479cc090402376c00d85610c7a03746938355237a188c23d86b280cb16c45ef88210b62376c1ce8645004201942a345e9859623ca2a3cbe70a8e2852032c0f9104217546048683040236046ed911d0ac2006c31e89290bd203743f6868508f6188c12680651b07))) (q (q (ReplayFast.packedGroup 6 0x25ba164c91f09a22462163c5c90b962602091c2c7024618c403286490f3a1e0c322800f0982046c32f8767059219542e4855d196642bc1ce81f70f761f541d289890a461bdc1968952859308145319052858f048c032800f013a138408d8b74824725b4007811b09c22ec204ec6310c921e6c380832d05960cec176813f0f15003e0078b47001e26dc007809d193e070c8598b98813b2f2c007c00f129e0194163864d0f4e1974091809d056a2f643f28b52813b0194007809d02460b1c50b89bb0b561fea091c09d001e0b1c32281230b9a296c2e582c914ad048e32f80650c8a048c08d8511224a008422e87908247197c032811b14c20ccc091889722490b1e0078afc82471734674409d80ca048c04e800f0c8a0c640e98f8f0372244a091c00f0c8a0c64032809d13ae2be40e98122813b191404e82c68593117401042c780ca0b1c007811b0592172459e42c98cbe0b2444b9125065a2b9a164c64d0f3a1e0c3bb865f0aba15cc66b81f7073a1eec3c89125065a2b8c4508ae0858f003c322831900ca20b432682c70f3a2bec3a5811b10c220d457a839d0766295424442c78aba172432685730f3a07dc3bb87830236335c57a839d19820b1a161c1bb15050926281872882330cbc22341098c2a140c08440bb8236140a007c0650c62191c3d3865d0c8a0c64007811900ba02ec12483350586251415a836a85870cd431886470f4e19740dc87fb22fa154a124c0650c62191c3ce8709049235644fc424980ba274a05dc0650c8a0c64007811900ba02ec32283190492140c83442498c62197c3228319141e0b0c318864703a61e8c375865f0492173419b8529173e01a416489fd22490b2650383c103ee376c11d8211177d0926541812383763e3a05dc6450632003c08c805d00ca02ec32283190c62191c3ce865f03a63e3c0918249037206f449e89890b9a2bc2124c65f1482070c48e89110a42151a091c64506320afc8808d5d068e249a05dc00f0c8a0c6408c805d0c62197c0328123049202ec161ca1b1262173453540bb8c8a0c640e98f8f0c62191c3ce81bb10b62a0c5d685cd0175092632f8065140a26fc4ff85cd10ba111a091c2bf220211741048d5d015e0d1c7728123150d01763b9820510c20b743f1805c8233003c32280210c8a0c64007845d0236027431881130402019483484fd098e35741a38a73180e262a089c5d50c8a0c6441b40fd8232044a02ec85708ce1bd2007c00f00ca191418c83550b6e414202cc22b2075003e32f85c900ba019400780590c623ee442e86f713da42843d3865d0f361c04318833b225608941b3405d80b2003c2e486310cbe0194323879d0eee1a5442e80fd0a52017207ec1fb137d01760fd8a8280b3003c2e486310cbe01942ec805921423ee43ce87a703ee1c2432e823f13da1bdc19a89f880b3003c2e486310cbe191418c80650c8e1e743cd87a50eee1c04363869519ae07dc1ce82dd0c420b2416788eb0972011c37a81d300b202a43828a0306aa240c49b805d122a1bbc4f382eb197a06ec5a9405d8c8a117428040598bb202fc1618a0904fd003e32280650c6209247dc81f720a6186c30a8621064e242c850879d0592046c3bb805d093a003c02c853d08ba2882007c6311c3642843ce86250cbe1574378838d0f36172400787d7081e03f437b400fa1421e743c187710c62386c7dc803d0aba172432f89510dee003c0fd8a6880bb019432f85c90c8a0c6427e805d205a255c37b43278c8a01943188fb903ee414c168861f0c2a188418c8e1b073a046c850879d0f0628e419386cb20d213f46c3839a849318c4032864707521e743bb8695023609240fd8a7f0fae29f2124c11b0c8a10745d8853d049228821d4c0650c8a0c64318811b0aba1724323879d0eee1e0c34a8cd703ee0e7482987bb05920b3c47584b9030221ec4b2895d0752257a43dc3550c62191c3cd870105d606643eb8baa85d70bac17688bf1cd114a62929124892308c43f242c78f762bca05dc5290176403a124c45d175503f6196833314cd0166850879d0e121242007d0a10f361c043ce87090c6218941658369058e092443d805901fa003a535ccfb12c9298e30a81089473172451c484f8ee617744274a399f72157470d81f7073a1eea427c117109d285e19a83331375281e3d8808b188d244e48989d68f5f045408e87ae8f671dcc2ee8ee30f6524964928d911a122ef2401c619100522c619688b08e070cb4381464b89b2192a472c8e517f119962ff866490ab009442a43c393ea0f0a029c56900a50e4e1c98cf8930f03d44c349f58ac6359a4f5c07b142d210e33988169077189c421416f8cc605ba179c63905e5111e29084469007187441d46658cca200a42ac01710a90646071819082c314740b048e38a4e238a3d7c7730f5d20d641a86ca8f771c848369082852f1eec2e489251b22342414b4925940e24940e18a38922727840e189129387270c1988cde938727ac19789c2939f273c19b832f13e928f619889ba939f29d419889ce943f18c47dc495192a229fc1978b4e92a30ccc1968a68922b254419a832d1229280650f8a0109aa286e48b83371261216e42d8a0494032a0419b8a0092a3245c1988950926f28141988b54819306ec064405d9436191c3cd87010f3a144442e866d0aba046c535805d065e) (ReplayFast.packedGroup 6 0x250c55f8a5f14ee2b1c55b845f13a10d6e048868306b614041f782e7137a103c29e900b0aa71264107453d81220d6c28083ef05ce103c29e811d1bb602d423e851c86b7433434180910e0e183c40784950cfa17e41ad8547a1c61af229ec53d023a0b6410085531892151a2a9c73f21de184c23b91c1018a32fa2a3c85317e10fbe1f7886e876b0ed45f8453d89a6239429e83ef1d1114f643784670a7e4252207c7470df6069436443ef9dd2103a1cdc3ef073510c621885890b164182218cff70b0e40021adc3170d020e12048ccdd0122121c27f8bd708620b9c29e83c706b61e6229ec091090e13fc5eb918f0a3a10c6048848709fe2f5c17386830baa160c2d2820f0ac610c48a5452b9f423a7409e8f308a4723242d78129171a32a456689af048601a472d4487862e4794383445987f62d9c1c14437886e22d471c822b1f8d10de7f78d191f6510ae0278d2c86f7013c56e83cc86b710c48444203809e0f32048c04305b6080c27d84d317ae02442ea85d70d1e0f1c21b4091885603d4243820309f6134c5eb82e70d0619f436480cf034a455c3bd837f0862116410491e306f63b741ad8e8901222c0222ccbd70d1e10de166851c840710ac34182c103fa080c157831709fe2f5c1738407086e132c12c840288571a0c16d804d1e021d1c16c811f020a008c1c090eb09f63c5422c91270a460b14321842a8a471a0c16d838105b23c04026811f0046041422c9127082111663a3868f0d0613ec26282e707020d4457587fd0e7e34cc22c90888a3b3a2451042af8a1e0aba215c6c117ae0b9c38c842b1d1202445ff442b88621ce2048c7190bee07cc68d88bb045e02420f9c42b03e5146602681e70c46223c2b1820a8a23413c78f82e51ff913a60ce878689a70c5c86644d19f7a0f32266c81d066e24ba265c0bf019e0742243d1a3059a076223ec2cd0c7e0c1c1a882cd0c7e349223ac629072d119e5f58cf317dd111e52788f6811f0c44047440f881e1394265899a881f26ac2698c688787176c387439b8736415a0ecc2dd009a07621dbc76b1e250ece1dd82db0afd0ea683090010b1641ba1cdce7107ca416a1c6c11d11a90dae5b48c170a3230721b3c94509aa2ae21aec35d0a5614744e3435d9382147c54d43479652221444042ed8c921e743cf877710750bae33289028593198c37b42c78eee1d2c2b88609090d06d604280810505048e2398704813b19ac0da40919cde39dc2de8e5280bb27d43f683c2801f01744db800f09ce327c02ec05d129e017400784e11636048c00784e700ba1304032809115f202743e2865f13c20a6458383350b960b1a04ec4e709aa2c7a048c123001e139c27484d500ba13040328afd0122197c59789e1013a172419a8517058f240c31687f71661024626a89dd0122147c58e4091866a02442e4865f113d048e00784e10236017458d409d965e2c7c57f85c914ba1a948318b3080bb027402e863100ca048c32487a70cba25141598bd8824725b404ec065058e003c09184e1013a2dd2163c00f09c22ec4091c05d0c62197c00784c100ca189409182c702360bb41a386490f3a1e7c16487c505d60dac37b42eb8b9a172c49a42c98c620194324879d068e1304312835d0592476c175808b0f5211f47db435d8c620194324879d0f3e0d1c32f84c10c4a0eec1ae85cd0dee145c24d810508ea0dac04587ed0f510d7649c84cd12790bb608d812300ba18c432f80651262245c50d85cd13b6258a163c12300ba18c400784c100ca0b1c324879d0eee0bb4239811b06ba0d9c382435d868e18c432f8065153e0e3437b4347866a0ccc48842ed82460174318800f00ca046c500835d05920d1c176435d801e0174091811b1402019431886490f3a1ddc32f835d0b9a1bdc1c6839b03ee1a544d8439b801e13041db86210c8a414a1c6c6490f3e1e74312836b86d6248434c891a86bb197c488893f0b9224ec37b42ed92ee265a163c12300ba24c4806896682470174007806509aa13a427382c702460274032865f09822de43e28a9d16c20eec1ae88b30a2e1bdc19a833313910b1e007811b0c62019409186490f3a139c27484d500ba189416382ed0e6a2a12176c65f00ca1bbc54f82ed0eb6306c4d242ed8c6219243ce865f19660e7435285170f2a1bdc19a89c8858f197c0078ab50d3628b43ca851f18b9048e00784e709d2135402e863100ca1894324879d173e2ecc377811b174a216c8ed8a0480bb191409182c706320172163c2c705da048c1c6892d073617244d8439b8c620194324879d0cbe2bc44c8438d85da25b21b3c39d19ae26c21a3c65f0c8a1724481851f117a13444c942c78c8a0d1c17681230c62197c00784c100ca25b41b38473058e0e3419a839b0dee17246c68ab08737145c71b8666871b248c2718918858f18c4324879d0cbe189437782c7125a0cd4481836ba3b624a21b3c65f0d3617241b383351206149428f899e86cf248c266891e868f08143b987af0fc6414a176c00f05da13842738c4e85db003c27384e909aa048c31880650c4a0bb404e86490f3a0d1c1028a07064e2f3c3cb8a12868f2fbc318865f068e2de43778da30dee145c60d8e1d0d490d1e19a89ee85db003c27384e909aa048c318806517660bb45cf432787761eba176c6ef13fa2e942e5865f126e240a175c97d09a2)) (q (ReplayFast.packedGroup 6 0x11bc27485b30eea1a54004833f172629245a0845f191116ce38085b3165632245c18c61059618cc44645b388e21d542d98829161a3c4c60845b395da3c4c5bd44e9972e31d45a28a4d08be3232237cc69170e31fc64e8a3f08de30820ceca9f158a067409485db09d10dae6ea836b183511f6537881d1391108e08e88de872f1cd4506833116b90da61b48735072e2d721b4cf090f12105c217836908450e5e3c4873f14190da63a685b30c1a11f41cb874706d21ce43ad4397945228bc2ce8a3e86d31d1c3ad839702aa0da4599475b98c2167463f47479876310c1e98c4c88fb2dcc5bd859d170d05be28f816e876311f41d845e9985232a45c68a431676320c56685e918d91cfe5dc8baf0e730e5c5e14735866a0cb44fb46a3992a320c63689af0d462cea388c047023d025e08e809717e11c3e27e83fe8df713f44f846f78ba2270237ac115023a00bc36187ea8ccf198c3038b6d0cce2dd2364c1c30d911bc630083c28d9718b43188aa08d9306e44e444d196be0cc45074447888e2a2422384d08cd72ff45e9840917d1199e1d28d791009195e4c289910c9626b21b5c7ab06d5186619685271b8904f609e8f248b13125c1bd457d98f226e40938b488ae327cc2b88e7907d641c22b8c3f107c639ea2a9c503213a41da21bce1f086e3e122a3cb89178a0cec59a45318506061c33e44d1866a2742074c0e904fd11f623e84d118a5146637b8b3c89a30e7c1d18c2888fb0e841d18c0a88b3208c1218864888f0cdc1998a0c886f0f947c343c38c4e36521c2c9b51256266c4d08959135e260c237894286fb34bc1be4377865e20ba162c4f1075a0ffa129ccd3137109266508c910a6e31e20f0c4d509ce303a048c5371825023e7798648803b33740f0801d0236023c18a8252811f078400e808f1ede0082047c08f003a0784124918f10020b14341801d03c204440488641059a20048c7808f06ee333c05a8519095a0c2a1bbc1e10122190440082cd003a023c08d8111231e427428180b50a3232e42c442c5804a082a0f0c01d011e02440f0811b06ee094e281825283c3007404781e104931a0c41c840683c30074047809103c20ddc01041e1803a023c04881e10492045c26883770a0610da124c11b0039078600e808f0122046c16e81110c4218543838248803b023c0ed801d011e116200ec08f055e024400e8801231e07840478641059a11f4239811503ce1464045820a8213329442c89f6803b007404780910d0604241c290c3088d0426047801d02120b6404882c50d06140c1e18543070223cc53641098122042416e45238bb61e1a00ec01d03c3023c0f0845981220dde31c870683c3023c04881e105820b141bb918f10020b34320845908fb140c0ec8d1d1a59116632082cd08e6045428c80c708c9111e8a790988787140c0ec84b686ef078416287190122455c8e68d53219212da0f0c6830ae2023e0f0808f062e02ec129c11b213a0b9a0f0c08f03c214c43cc41e1811e078418b802083c3023c23e8317011e02ec223408f862e0c44048808f06da078430c860f006a094c1bb84290c2e19cc16d858086ef00d4510842906eb0b8414a83e3037d094e6c3802b06ad078604781e104a610cc45c425383c2023c1bb83170122094c1e191e30a0634748d68d7084a7023c160825303c2023c1bb8317137a140a129c2db011e1c6404781e106ee0dd418b83110a5a215c84e845904a6148c51041e1811e078418b8d530e3107862a3808f0622024438c867b05b607842be4547811e111c1e384990e31111e18b8311086f0fb4510408f85b6023a1f6ce89149e0fb4223436f843e02da0f0c61d0c22224a047c683011d029e01583cc811f0c5c0478503213a0c4421b408f85ae151c04783110122045408e80a706de132c8718657137a053612585530521029e2a3811d07060c444de824b22520a440f080a7029a0a942a9c2250499151e34185470aa5195e10d8221005a44ec46f45bd893619ec2c0455390660c5c2a98503023a0454048847307060b5c04781e1110616f405b4553862e0c442a9909d086f215c32b84368c3717542c045539066047408a809108e60e0c8e582d7011e0c440f088830aa634742d245bd855646e22a9c4730aa6126c36e8657016d154e33d91a1016d024666e80908a3b158439f435b8aca158c065409181221124269835a88fb046c1e3435b812211f408d809100420d6c3418bd7078e0b9c388447d86b60244297853100420f1a1adc35b0122112608d84fa86b702441ad84d302362f5c157844900423a2451084d317ae3d8423e858888930244269811b17ae00848c7851c86b70244269811b17ae0084188851c812333741ad82db01220d6c18884490d060c5c28083ef05ce154c30d820f0cfa195c17385ef0e32165c47285bc8caf1164265821a8c37024424c844986b60b6c1ad831707de0d6c18b850106b60244188808f08920c5c28e45f9937a0f2a2edc9cf1f721b7a224c5db0891154e34189bd0aa61b722edc5d50aca1602224c5d5089216022ded0490b7e3a72172ce0305ca393a1adccdd06b50abe15787468b570fbc834458991ca41a229ec71904c10d6e048835b05ba186c34189bd0a7a126438c85718a8e0e1229ec35b05ba02448c7861f0c4214f432b849b07de19ec2c0851c8a7b121c280440f946a) (q (ReplayFast.packedGroup 6 0x44942f184c1194611cc24d81750cea107c67188151f390e86520892d13f2139c61b438f8b9e0dac07c8dab05da03241d2865f1456313c29484e70cad0e1619a832d13f10db604a84d086d7025400742ed8c4a0bb430085ff19b50da6302866686cf0b3406e435d859a298a1adc205109d0cfe3d68908833f0a6c0cf42eb87c60e3a0f0c0130e85032664f864b18b102568c78095058225d447f84b9054a02da050c6650de2240a04ad18f00ca025405680a1003a045408d8a5d02721f7c0f08a9f1946191c3ce80c9067e0d6c6e9835d13ca0bac496435d866e07ec664435b8c4a28c40fd866523a90cfe59a89ad18d60bae09382ea81932b2453089d3128a032455c42eb83f63c0a0f0c0ad03c102860568a9f0a0a0bac050865703f6199419f8c4f09ce44941978b74867f138419f8c23161e35942b9879d0c12350a19fc64b0fae18c459a42eb8a0a02b454f8625159e1954326879f171e198c2a040a195922a9c3258ab2813b0e941d08bde812b027432280a1023602520f0cdd3153e325c56789b1148a339c27381bb066e1b5a04ec0ad1a6e02b454f8645013a103432a409d8a0a02b454f8ef3013a2b3c3518b8e813b191c3ce8777013a078461742e3865e2b3a168c131111509660238258859f00d41b681da81df03bc14242c982e621241ea85ba83eb136480840ad83ea213c05641f5815a17740fa885711d61da42c1425981d2209c05f825883eb1ecc05640af86b61692056cc09180602bc32280ad231e045c08880210b4a341423788b70e861e4a056c0af015a003c00e83bf02221e4c2d240af9812300c16781f5231e217416483b905a22b143f38dab1d8218b405742d1859e0ee416842cf85922f9432282e30c36185c308861d121607d48c7885d0592019416781d30a0646ac34b864d1a3a3df43d382fb14a6197435042cf99ba0b3a168c1f5231e0b2403282d085c7011416481f5231e191442b804f04ae047c08282cf0dc6269a167cbe510ba191427f907d03a646ac1678a531ef90b46562885d1b563b0489242cf83a646ac7b48e27046235fa164cc0903ea463c5038ec1158a217403286252356374c892890308421cd4316871d22fa2f22155cbab037226120fac0ad0c8a0254007885f003902b6050800e813b1f5c32390ad06b9025604a809d001e01940898a9f015a0aac0fa411382262ce44fc42ab803a145c6d586a5073a29743ee82e283eb07d433189030c0218c41e181fb14c107d65778a790c6207ec17540ad953e1b7c60d8b8f05922cf204ec095013a02b433181131b56215c2638ef31d8202ba089c32f0662274a057c903198a3bc2056cdab16ea2bbc4fc8b6d14f218c419b85d312b613840fa409d812a11cc089801d022a0eec278811d0f2616f204ac0af013a0b3c12b80ad234602520f0c009154d02be05780dd013902be04e80af158a0b3c1688139043e0b5c54f81e10bb61b7c3e687ab042207ec6dd8f0483c31f7c6e981e08253099c8748fc2815f02740898a2500390276094809d01fe0054057802904ae025214cc809046a08a4726409594a230d456d857d216a0254752409d8556414c19f809d0fbe2a7c14c842703e90d7662b875b18a90cfe0328ac50fbe16943418617041e300c28b839d0ece191c3ce874b0912270c54c85b285570454094c129023e010402790530e1e00720fad1051de21e743a581f48533270c2ed86df100e35120fac6630c0e06762428b74825304e40b3812903ea2e6c5288c910afa06740aa8eec83eb04a454f87df03ea19b436f89cf19ea0d9c53c881d13a507d63ef8ac5153e078414c835d183640343b041e192063bc42d6869a825304a4829801d07660b720ceccad03f62b6a094c1f5033a04a4207838503c2133c63c419d953e0dac0ce87df00ca191c3cd87a50eaa16d426a84cb21c211f20fac64303ea0aac00e885709fa047c3fc804107fd0aae29f8355001e2b5c6d982491b6e0da20fac11d20a61e4c00e83bb0b0219cc33b8623055611dc0fa82550a9e44fc19f475b80122aca3a6c111059a07f406586b3063a420a3a3c22f1fdd1d0e06180b9018a031c67e90c7016d1cfe361871a8e730204475436b98360dac0fd835c8e6b240c31689408d433dcc3508f6885cb0b9474143b18762415a38dc1e70e850c7e3af878308420c7c755440d8fce1d8c20646cb89ce451a18fc31f21611a8e331832f0c1918ce196871a8c1b1834892462f9b3e30c2306c6cb120517a627089548bb727541978a3c8b67189420b87870e9a180c3178631090a2c42291c1fb078511f656280650a4607ec23e459b88d2130c4714551843e35748b0445f8b36117c3ba41e9874a07a2274c2dd03fa2fc2266c20108dd132e03286470f3a1ddc0fd80090bb6199434a8a470a523262207c6a319062e340aa8a42833b103c26581fb033904a6094869b03f60d9a23ec47d0aa23bc423e84cd0376271c4dd8f1313891336266891089ab019456286df18364492112d01d1fae2324112922120910aae002822105560cfa265c109183617a2238c0f708c911be3c989cc88bf1c044614343837a0d0a19fc4cb070507862378ac682532a7c094869b03c21eac6aa41e1867e1a543ba847103c2255449e897f1052267a0f0c1e109aa2ad45bc882918b90cfe63384d51351067654f836b033a042420783850bd2) (ReplayFast.packedGroup 6 0x9e43598fdd1fd63fd465d804b051100ce6b680ff026e423c25686411e8a3ff406f803302da3d1416e813500363ffa09acd6d03ce223c35983991fea090c7fc410780c606dc0a18ffb096211f401c888901fe037c0d4813502ca3b1c0b18107095a152407f80630066127432080831fee35b416e81e7009a118435986db1fea32ec12d84af0dd900e616680388097465c376403980963b1c03181b71112037c24686cd0a92033c7a2816d1e8a3fcc16c8fab007228247ee41219e8a3fcc01980791ffa015412186ed1ff2465c35d919b1fba0a6c09090008097187c30a8063036e050c7fd84b11ffa064c44480ff01be015407b8d6d008e13ec0d781a91e8a0b348d1804b01520b6469687b1092e13c46be8cbb1441012e23e8ff7093a01ec7f98047010235b40b58187001607c4017838700960f5c8cb919b051a0a6c7f585f12001012e07b83df197610d4799400b9fee01ec7ee82930e821aec907800d0016465c37986b707ae096c0258cba89f70b3424644e1824e275a26ac7c31e8912c6258888881ef03c472180f7035706ac7f5448da39a22221fdc5e71de90df64c481bd12390dd61898887069b46240ed42ab8c2e08147f842a79aea446a0f2d245059a0c448c781e504e60aac153864106f90c9643c801c85c31c5c56d42438716107c423866f0131086e3c991e2839b21b40e680d480330064891821b04860064015802d10960dd2121c4d10069086e00c912303b60064891802d0436093412184e10919090e00c9123005a135410d824d0c2e183c1fd8905069a071c13a82e110920c942cc858b058214e41218a9287f7135400c91231b05086e338867307f648fc10d44e18c2e183c106859889ab006489181be89a300741aa448d95be08445b14453803a003a224c20501591116189801280b33fcc02c8e6887e303e460043e39cd23fcc117905084a707d412942f18baa0d5c2098c40855b43141568237045e3fb2156ce61045a391206ec2ad2372164417880dc87ab1904283438d8d86223a1b7c3331b9d0b5e7378e730a1a38320a0c0f9014104fe09f81411c550ac61b783e307e23892118c3550069089e6d79165095211141588554803f133c2648c4e8027007418c801f0c6e004c30b8355006a34c42cc8453055a46fc342415182a23f4482082311d0505460a88e61046a3f12009c0130892089a0a8c233046e38d2009ccdd05b6007c00e831905ae00940098023018a047c10d834b092a054405b42d785ae007418c801f0c6e089c1c684fa86df3e4c1f58e22844f007418c834b003f007400f8cdd06aa071c16482e0803f0b6c66e801d0632089c327801f07a9089e00e83d506321344407822709321b741b7422787da089a1b7c71906dd101e68386bc87ab1344203801d06323d6c66e8227078e00741aa85710b7606640b985b707aa0e8c2d0907e880f089c2688cdd06f613ec1f6429999ba0fb213ec5d900e9089e113801d063219fc246840719ba0a640c384c509f614fc233827d10f90a6666e822709a2215c27d8bf7098a2fec2d18a64844f007418c867f091a101c233853f0a5e20842ec8cdd023a03a415282991fb23a7c113901e891b007418c84d50c9e337427d801f891a12548c0801e89ab135408d8cdd003a138226ac4d1003a468c66e8a970a7e119c0e984d489c3131427d84e084fb0a94002827c814f005405345059a020d8a03ac4b901de01d2270c355109241dc7e782351cfd135626a892512f207ec6f844d59ed638a411a8fa489a3134426a801d063219fc2ea82db10cd135624b84fa89a30b6c601448193f606ec0dc8b9e80b7015402d8e6c80bf1ab402f410b8c26042a23ecff7088a3ff222cc45912010b46026820105a21ffa22bc4ad08ae12043c6440f840a1cca169c2cd0c76103c08a847d0e6503f61dd80fd0af50b4630e86170ac6190416982d1005d039e0738cc6876719041d943438cc20d0a148c2910495108e08a842289970abc7b0440d881a0074166864118720c1a242c5a3195d109e3138cfe866318ec19884f30cb10cc618a863b0661103e1668427081e07f439944779996182447d4427859a11dc213447da26a448465f8309019e04da23bc2cd0e66045c08880b52269109e42b840f881e44bc5e09134881f0c2418387d1114510361a8813306090ee6014801500562f6c41f84fa87670b547df43a18266069c3e987b8871f0d44690410b8c3a1884085409d813a3dd21c2ccc301d10db63138a3286d746240df4331859a008c06180b11ac10aae1539245060d05d600780c980ca012408d81f50092046c0ba809503ee195c0648a1f05550ae616d854a83eb07d45f1429185720a4215bc645056e1f52176c6cb0bd22dc2064c0c918650aae587855716350a062e8852280930124007417588ba0072024c01d08ba16b40ba804914460cc45b6417582de07dc0ba8aad009316b4322804903a646ac18c8f8e82eb374c050404982de05d416085d903fa444c024903f050105d62e7816f03ee374c089c113014105be056817518560aac17680ad02ea189452289b1190a2e3c0dc816e85db02b43e042ab812a02b45e3817582ea0e141b6817484b3096440b417585da05d404a862514462db4155816f18310bb62e48c3302eb374c1b5838f0b9e03e4176839d012a03e48d581d3059a189456283a1085e))))) (q (q (q (ReplayFast.packedGroup 6 0x9842fb8d1a807700e48ee849d07be078c01d8585098e0b7c02d804101060214040808700363b9473a903120ca417c7ae80d9236610fc398919721be04bc790830320a2065c35d40418076158401c81e3098e47740ed87fe807700e48ee8d5d197e03140ed82d080730afc8ee885f180630241d78f81015a3d9478485a50aca32c461a8c5b0b9618a401c821f016e116c1b1803b05760af456d8bcd1b660dba01dc21f196232bc2f6858d0812324201ccc030b4a0efc0568f65121e28ec3c94033a1ca12da006d1830751002e33e867f09f1000600580f7020e0f7c0008ff5007200cc0b5800d083a10b4763803b0082390c1fe83611ff63fdc78284a3008e026435586a722fe089c0ca84d51ff9011e083800b07be00cc0b5800d083a00e42168ec700023fd401d80411c863fdc1fe8ffb01ee0d8478284a30166036c0728f710e6205dc86f80e0808325ec06c872a801b3ffc0208ec7006605ac0008ff5020e0f7c0058ff7071200347fd83fd1c8625ec358869d04b6459457490010bee01b47f5400d8002041c01c80f709820ffc3608361001a3c9c25b400d801a1d9a020c03300023fd46b680470dc206040bd84391ee219f438c8f45031a3ffc2f98feb00f64004071828f05d63fda019c0f700660104083802b0072112c22e83628083018c006804a8073003407b803901fe0d84020804b8096047a020c0011fea03dc01c83611c8600dc7fc810707be002c0b580411d8e25ec06c841f0e55010601c8ff91fee10fc7ff80f706c2390c0008ff5001606047b880df0eca01bc21840399e0a3fe401c8ffb02160104025c04d04cd00e608383df00160ff47218ff7007203348bd8ec70e62098413390df020a485a01cc1071fee10fc1fe8e431ffe015c03f80011fea0f7c24e84a91ffa113401c816b0096433c7b8404b889a00dc7fb801b00ae002c07b80df031e46d493d87650d3a10c407686870d6a0a1c7f980d5067a06b40ad8f448073041c7fb843f07fa3ffc03f83df01ee00e434e9165236610c435a8ff30a863dc40c8804a82173c14085849d0269042e7828ff900023fd408383df00163fdc8bd872d0e6246bc86f81951e8a042c0b5817702f63dc4763803b01b60702085c00b020e0f7c7fb917b0e62437c0ca8f45001a2aba01cce43001625ec1308267242e3b1a000c10707be0034005804f07ee0fe47fd8e431fee000478284a300723fe4066917b1d8e1cc43b490df020b05ec07040399c863fdc7fd8f050946041401c4001809e0034000842900730e4417883ce800335b407b800d020e3ffc00d810b1ee23fdc1fc8e4307ee3fec1ef800b1ff200040d4812102d605ec01c8ec71ffa093c06641218352002c3b48ec7019a127424f81531ff9000600680ff009e047c6b680f7001a041c7ff801b02163dc47a2818d1fee3fe421f83f91c86037c1fb8ffb07be002c0b580391ffa11340d880d5050e34f40004039893e00e40b4410b81fe013c0d1914f0db2075c32082cd0e660c3423086c3111e0d3c22b4107801a041c33f8f14820f041c0068502820f3fec006909d020e19fc66741079ff600342624105801610d42148ec7020a3fe201cd17722f5003600580f7001a00e47fa810b1ff20e2c08390c902420ff465d897882433ff47fb847f00163fec1f0849f08162f9c52c8f70820f00e40858ff9020e0f7c7fa838b08fe127435286e11d8e00ec20f83a70e4e45948bd8ff6820f002c29f8106821700346e3403982163ffc1fc8e43093235b411b80388217003407b849708ca113c7ff86c10b2e10c40328cae820b0fa406640e1832a3d12066c1f912f500360068d6d1379003633b852d083a35b40708f71019a003488e853c801b3fec296800b1ada3fd421d87050c2618742398105021604e47828121001a390c020821b1ffe19647fb8599094626642cf899a801b0f7c7fd841d08fe00dc36a869d0d3e36bc21e83a7001a0d0409ac4a10a7e3ff2090cffb001633747fb839b12e1033623f83fd092e390c7fa88e901be00dc005806b1fee1a7c21e80cc81c30384377800b21a2041e8468ffc81c314b466e8d6d0a79012e2fb8fea8017038400540398e323faa005d0011ffe006c01c8ec70096390c06c805500f2002c7b8843104c2457c7f9819f1ffa261c15e869281c3012c72185f7035501be2fb826080db097c1348fdd06923eaa025c00b23be3dc201cc00b1ee206040058f7101ee074425c8e4300aa1da47fa800b1ee235b40c581a1034e06947a28ffd1fe601ec13d882b1fd6107421680e1051a3fe41c5844102b2211a005c0f7001600ce0378e42801700e403181b702863fec2588ffd11123fdc23e81070066002c0ec847f092e3fd465d8037035e3fcc7a2807b032603fc06f805505ba07dc02592170e5e09cc763825b052605b45bb404b871200dc03d819301be01540318d6b1fd60a340c8919b0e4e465c72f80cd07560f5c1ec85cf093a1294253813906da0b7c191806c801706bc06780c31ffa064c07f80df1ada05ac16e811b009612b4259838d0015012e09c84fd0c760c1a005c06319763fd47f98f4508fa3fdc02a8d6d093a12b425981211d8e1b440054033820e018c0db81431ff612c423e80391ffa064c44480ff01be01546b6848d026e190424e84ad211e00cc7638081008e1e4c0408ff71ada0b740f382770db6) (ReplayFast.packedGroup 6 0x3aca068c8c111ce14dc46b40bd81e2436408680bd01a206b40d381b113d628440c4853f18ee13d40f9410d81e2229486c807f00f233dc4f5911b021a358c01486230a8a01e403f807d1da6034c22a889911fa1d5c10e8ec881f705f48f040f182f60a2c0c391e081df235c8e4875d00f601fc03e851510d221fc305907a814744dc31c8d51097e1414068810e81433614153406d921a1a0418b815f062a097c47e806d10a1021e65190688047008c01584e9103d017e01e819280b3021c050817500be01642e8825b0ada07ec3d58a4b0c7e028c42e89df0281028e166918f003a04541888f610dde44d2050c5d104b6021c024816f1ba603e40fb8112810f046c02fcf810ba205d407c8087231e07dc02f832f05da19342b9879d0c121d2c0ce408782ea440c02fc0f91f0217440fd80a080b307ec0b583370ba2012407c80a10a4a147c64040578d06164c0e6403f807e013608d81d2807f00f418c804d023600f401f404d823600cc01e804d00ae2fdc0248c0080af00cc6fa844b08ca03c421b404d9f12013475d811b006600f466e8e1f00ae12647c28437083e2fdc0248bd280af350438c8f7f046e3e3a026c11b106500fe0378049124900ce08d803309e200f4239876906ba00fc16e81150e5218e447f8318807f13c40fe8033007a11cc44988ed10a6003c01f403389e200f435288b314ba19e4026808700be015c18c87af0aa200cc1aa8059048636ca019c6cf025a00ca02fc6a5010e013433c82db1e0203d402f4087858200f43528679009a015c18c91710dde07f41aa82c504f62fc202bc2db0fe1013602686390f01013601e804d063213c41ae82dc809b0b04352867b208500fe31c890e807b11cc166818d007a00fc37784f1009a0eb402b8357006a028c320912110c6190404340a38c820de4043c1312312057202bc03d059a063401f804d0c8211cc0f384f10e7e0de40988051075a43741e881330a890136278864108e61a9433a804d03ce021c02b871a810f13c4239837907a22ca4098813321ba1512038c6830e7500fe08d803f031a01c400e808703a623948d58f8e810f0b6c01e403f88e6190401e80a3059a2ca401f852d03ce0b6c5f8801d016209ea01fc2cd014600f400e803f08460b6c040808701621d4413d403f8c8211cc24b803f0975028e13e803d823600f48c784f10dde0b3423980a30936424c1d6873301f6338c07781430ad21ce207dc6410ce609640748e9304a200d456982f7097d03be377818d059a19042398ce30bb20a02051c03d0dde1904239867b0cea03ba02bc163007f46b425a403d8bb204740da864108e600f401f8057222e2fc202bc0a30c820b34187803d19c6456401f81b508e612ec6a38495036619f41b88bf1198648bc8d4403f859a00f467180a3007e19040b1849500ae45641878371023646ac0e9815680af00f41668ce30ace00b444d403d814600fc14382df093a092c14a8213007a015c144802d070e205c8f8828b243e04bc07d86bf080a07740ef824d248a09d2144c28921b600d42268d4a851319046a342878c8211cc24b84ba828711cc0a18346814706d40c682cd0c8211cc09880a3092e013c01f815d0d860f2c0178cc30e421da4141415d850e0e448c340a3831a01c408d815d0cea0a2400b80a304b10a2630b803f03b606fc17d8c1511c9057608d864108e603bc29687050e660bec38c815c81df03bc12c428783b6450401a418d859a0aac67185dd040a06d4623407180e20b34279864106ea0c4c4438331031901c624c8070850315ac38d80ef802e0e12038c4f31d6219e4888403f807e03bc0384143826219048c883f7028509f616d8bf2828700ac13e8115040504fe295813f028509f600a912308f604c416a802b0c8209f41ed83b303b6225437c427d826219048c883130dc5020e00d8081010a020c3fa8841102509ee00d8087010a020c3fa835920c904f609e8ba91df233540b6800d0ff20bec061912d096d09e62ad85a3050109de06486548287380c0a18efa84d33374173425f91b600141bf424f84c62612121c0490b6d089e00c913a8437046c7c041f992c206ec27041f1840a0b720f4c4f309ee11120ecc663065a31c20e2c1550c6507060e081c483a30c4c3c084f3002507164888931037a24f20e0c6c9058626fa0d7c37d12bd06ae1af801d07be07120d4c5cf0a4e0e9416341a381f219220d0c1fd0509065e2819094832b0c5c383419386260b4a076c2b101d9064616885610ffd063623981e70de9001e482800682ef06941d0416d8ad22f820b4c65f063d059631381e882c711e425d415b8c7e2aea0acc51b08e9054e10484cc827b355c2bf413589b620141d287ce8243006476d4007a2a2001a085c04304f9041e8d08e4e820b172c67240fd8bbe18ac388828481ef0c4c31d82cd008a076c27640ed9f363e5c1f28e2a81cb0edc40840e38baa03f2070c2a5224e09fa06dc1b91b61036606c83f307d241d206cc3e71d0503368d58fa0816710c4677409980ba0f3203ad047202a08ac74a406f979a32840de8a5080db084400040638c763ca202dc5f91b85012e2a88000808f010c03a40419d0604f47c8403b8622003437d403980ca22b2006c03b175200e48ee81db05a2477401d8ba90082000400680c7018a00ec5d485ec8083021c00d808511ea)) (q (ReplayFast.packedGroup 6 0x1b0c0658bf10ed2080c5eb8cb5015a0b8202ec2db00470114166801d03b6017431f8db50612085c05882dd0e1a021c01180a70af20ee48654087842e18fc02281db059a1c3401180a703222f5c27f80eb20d1008e16683c50045017602282cd003a040418487b7060a18ec8f28051197e078c06280bf01a603dc05a805d0056032c39180fb0a9626e407c808682030b34080863b061644844434101859a040416e410387d241a2080c2cd22420c2c3208045003a03dc499826081f7125c27f40f7808a07c4472905f1cea0fa4280906880bb017423240998052005c04c8c3e81df316c6508a5102b22e6a071cbc718f62ec2068c6810dce121a049c51310e5017e0ff85d5215240fc15d85fc8013017c6488f6f13462cb40498bbb00be32440048beb1eca318c0818c8080bf236402f86310c5a26545968c8b01f20b340688ac100b232140568ef91752200c1b5859081a3017c3188b2d01f226543018c8100122fac0198c451f021e3a02fcc810c8a017c0fb80ad190a16b40ba8649231e1e943d38bbb0d8e197407d89a3188a139c0e1811b0296124451b405f80be32142d686490f3a32142d687770d2a323a02fcc810c4a00245f588d908922b045628c8f00ca1734324879d23aa28dc0718c4502322e12004c00907be00745dd8c910b62043432687a50d8e268c034805f146e06e40a5405f8012017c64283df003a2eec07d8e8e80bf002464885b1021a19343d186eb07be268c03480ad003a11240fb8bbb229a2b02004c3df003a002402f90f101a22b0202fcc8507be043c0048d23069618dc08081d1188900265b5867f00122b040918c8b0b520f7c02f8b2d0422042c083405f80122b040778c8507be017c18980f719ba0494622400981de321464585a907be07ec004877f0bca08f415a810e8247322c0778c850ab616a408685d707ea3062087c01d177503be4d18069191616a41ef867f0baa1b9407782df180904364d184e5190104060808beb074603c464084d7134601a40e18db082030404087810c820303ec7b78b2d02463d946318469020203c42b784830ea616e411a8c811346070c3be410d81e203ec7b28c6308d20434091c0fb1eca318c26489a2821b23846474101820203ee07d8c90820311fc2b6810d17d60e8c2d78101146e2fac33f89a300d2044c1e38fd300863a32089c5d7216e33740df410f874a1fa2086cf6f165a3d946318c811346040e4588b8482030e8c08081030e9e12f468a8c8e820713041d1919c820316bc33f834b2222322c596855b042215d43bf85e516d608ea07dcc8102ea03e426c864d0f4a16d40789215134503c623f8f8081df3dbc59640d9869607a469140d19776348c1a581e913462b146478c811f0231142e68f2a81270b7c0498c9102be02f41088c8a8127007416f80c9190a11240568209158207dc06c80d11aba322c2d389a308ba118c60c8c811c8e35ec05585d31aca139c0498ecb0f4609ac11c40d185be032464280ad040200746b784c701a1036616f80c9190a00741068211191635bc5d480d198c62e142248ac11832174c331832f19da320205ec31702be012a051c0a3045608dc80e40a38e8e4122050d06b0b164172045c1c3189d01fe193811b0792022c411880b11a2227422c83dc80fb0ccc13c407b866e09e203cc4670a7e425484880650cd501de124853f1e4501d609f8d3f00ea25e406c83e906ca25a2036c90700f201dc03680650ee202843c281f70f3e1a440b7864d19ae1304651839d0e6e01ea03cc07700da019448387710f0a1e7c348864d19ae1304651839d024601e203dc06d00f322bc26c88e680ef241c036807706be003c03280790f0a1e7c0d1864d11e218b465188fd00fa13040368d6f0f8a224426e88ae80f301b403b835f001e01e447e807b11e201f6036807706be003c2b08c090b2a01b4032807f00fa459c178903880f701b403b835f001e01e447e807b00fe01f405e86010c12068c3ce875f11e21f2c0518f810bc214542e085cd00da112440c40bd80da01dc1af800f00f223f403f807d0b8a178447880a380da01dc1af8b81001d01e6036807700fe01f4316855f0346170c478879d0b9a1a2c41288e706b605c4406407790fe01e40368077017a03248c783110996103405140bd80f223c2051c06d00f6235c4738779118101e643f80bd10a201e403687ef1aca239a03cc87f014601b4068807b00f201f418881e51d9e47c47a940d1819223c205ec0bd00d9028e036879d014602f607c801d100211248c7820100ee11bc08083491ea9028e03684490e121a34434806d003a02b40fb882500f601e403e832f065609bc16585d308ba20c2017c63f02060c7401740a18d2a234c3b8406d91ce0284406852500da21fc0b880ef0da50286486806d01460c4c050807b00fe01e4770817b1eb1028e43480a110fe0d54118807b00fe01e4196885106760ca47af8ee70e1605fc284867f041e23c43b889068143028405e80a300f201f4412817b01f63b4407880d081f721fc03c807d24620ad476640f186263b3a050c0a10179034643f88690676214205ec0a3017a095412b80d31ae502f647c88cb014703c405189eb00f201fc67b80fa8147043403c80f100fa02f476b88f919d603447ad80a2821b35d43d080a101e201ec03c8eb510fe21a419d88510626) (q (ReplayFast.packedGroup 6 0x7645b2400784362fbc0038a15037a149402d86370696348c26081d11e7e2f7c3b78008803308c400c86ff0d09001e5fd801d00ee019c0058b03004601d42c2806d00b60234108804b008e014c33f811b000e2fdc85b8bdf0b4605945ea4023942a01f419a802280fb2ffc2af807700ea01b4046800b160601e45fb86270b92108420d871d2392168c1e181f7003a2e8c11f8b6480f3014c02d407780b6014c03a8bf70046023403e8a9680eb3e045f7811b1521001e0038849038d01b6036805b0ce619ec8f0406d8cf619cc02d8aa300ea00745fb86270a6a171c0468f6f10920d5403c841900ee12f4040806d01060ad45468a9523a608cc66c408394f62e745d081fb19b1020602d867b0ce62a8c00e867705e6046c4bc84450902074c7c140798436233a03bc07517ee189c00e85350b8e023485e842f14f62e841368b4a80eb19ec3398ebf00b501b654782b51761019e00e8ba3065a2d9202ec01d0016003a02dc00b08a6300202ac6610a3e1082029c053062a19fc2ea8487032a214c30880670af5014e7b7867f0baa015402d805321562e2c212867f0baa46f4036886700ba1fcc238406d8cfe016c02988b700cf080416d83b50cb60fdc78a405f9a0e026a02ec5d507ee160a02dc5d50cfe016c43382db0cb5016e2ea867f0bfa3dbc1fd83fd005e02da02ac5830af6184411140538cfe177402f8773040a02bc56587690e490146013808e809f331c81f80170152068200ac01d002a08144ba4015a226113c2878207002a118c16086830bba0444154845d0152142c33e853321ae17b2022d0790a9a3e42021c0a31a6900d6013879d0c4a2b14210402781f2193465181a30c5a03e432680271936139c4d9402781f219342608027027a002a013c027007a03e432684c1034618b402184e300aa00d456a8059194d010e64b8059159100d623983d106f201d409986a9018e1512013c0f903ea1932011c01d1745002e0058023004e010c07c80348087002c7b78c00806b007416d804e805f0b6c13040279ede008c021800b005e002c7b7802117ee014408d8023008a239407c801b0176427431f82cd190e0b6c3a683b08047016c4438cdd00a6009c2ec803502360084281909d11ca0894011848f212e09fc2fa8530806b016c2ec802719ba221c005801d00ba226c0ff885711ca00d202ec97903a612040ab405399ba221c005802f87e206fa013c05b0bb206d400590f117ee0b3466e88870e6625e400e802f03a612041208157004e0bec10b8bf10406140c84e805c805f3374017821700a617dc05b402f80b643c431f82cd0236221c84e850304d213b42ec81b5109a045c00587db005e420c03c405d903604fa028c00b00a2300202dc00b110e3004056805597ee014602c8a96809f25e40e984811f1d011605d87bf02364272011c00b059a007416e888712f200d4281909d004608942c282fb091e04fc0e981810df900d60058979059a221c16e801d007a046c28083ef03a6089417d813e804701b40058979003a140c84e8e9d044a16fc02a806705f60bd4824813f0aa603cc0eb81a7033e065a008c1fb1959002e00580110531002e0058313002200742808503023600f40e982db19ba03b403780ad0045002e008801d006a076c1cd8045086e471468381d30d7a05dc2eb811b0306002a022c0450236004401a839b13d2140a022c01d235500d602187328023004400e8045009e18fc01a805105f63432028c5610c7e0b340ed8aeb059a1b0c2078493085620d405888b7010500d6027863f008a0b340b6805103b61b0c02d801b00690146027801105f6165c60a83950c2e01142fb85f300a202da02dd05f1cea066c081404f809e011400882cd1ede016c47281bf00ba046c374864105fe1bea02ec0111ede016c2c482cd00ba190417f85aa80bb00740e9837b092601142c481bf0c4646b46b883ef0199016e07f804f00421b8c08f84930782455c09b8641218212d2028c05100b500d63618bf109d9008e03781c100b22492008c05d008a0b34008863f02da008c0df86c3006a011400e804f1432046c24b8bf1010a020405c80c3116e073c12e813f0f8d00d636190f109da37745f885df0369008e008816d00ba008c166801b00ee43c4027803506f60454249876910860d1a01ac04f21e205b431f82cd0236044442686e9078e212c60a803522ea03f203bc01b002218fc02e8023008a0b3403b811b022e286442683910d86305401a9175052101de00d804f002205b402e8045059a007460480750b120dec04b81150926309c6fa86b9068d01d610c8cb68023004424b801100460c4c281401180ba008c1898045059a007403a80b105f20bd4043885500222f5c04c80ad00ed026602282e709d900460278010810f026443880868133046c00e80b10c3a185c1ca804f022a2fc46618793072a1da400e80451bba10cc1418933016d021e08d8769008a104c09583930c4501d602e802306260b34043830f07aa183c3088075008a02645eb85a511ca232204cc11b0932026438c81e08133011400e83b5012e23940b789b9027e030438980b680eb009401680990236169424c8045003a23940e9871900e9021e01182cd05fa021c10e8025005a07bc04c84930c46104c01a4087891e008c17e804f00ba0c4c16680c501a60a7c10a91bd0022) (ReplayFast.packedGroup 6 0x6c41e8098807f19d401a85770d4900be36d82db069900a61ba86db110d004600880248043008406c804c8043013400d911d007e11741de83ad08b60d9c08d802109d20b6c2ec876901d20a1424c8bf103d61f8438c4021809a008401f83bd223a00a405a85970bee00ba014c04d007e006c1fb88ed02da104c014811b0ed2447424c8a5d0a7e002409c809d02ce01cc38c80b7054a0224012403f804202940064021809a440400e804d22020f0438a91570baa0084604911d003600fc037824102b6357c2088246809b013404d8099014e0eec006404d815601342d18c9a809b02ac03183f709a601342d18bc8809b02b4055804d0b4626cc4588b94815b02ac33f88cd0b4631ca055c0531362018c1fb84d3009a19fc466805318de2f1c64b88b1171d018e02980a7014a329a026cf6f00a6013426984f70155013633f848b119a014c03180b1015602b405783f70f021b0430780bb009a02e205dc5a3129502e626781c31f32161c2c58fa301ba3dca058c0530b462cba057c5a315f502b62d18b2080c72d0c03184f7001502ae05380a5166d02a60238537009101ae1ef806a80b70f7c02d405987be0162003c3eb000d01a60348006814f16a400340a58b5e001a051c4df000d017e68f805e811b014c010407f867e01fa043c6631189020e005806080af011c2928038809f41dc2518f24804f0ffc013403f81ea1aa401081d4802b007401a845d2226005416086830bb2116c88c918d007e0724073403f810619f42c9818510ea100a00ac015001a157428782c10d06176402b911308ba118c22d85e10bd60354027803f0b2605e46a680870c7a12fc30e80e10b31021e0048087011a0584028404f8bb2118c88982c108ba013a02bc5d908c6444c2f5850f08b60354160845d06a2015c027400d801a32b203ec00d00f9008e006802280230034008409f801a03ba03fc00d00fd027600689b880df0034037409b801a32ba04cc00d0909025e006862e812b00341cb408f801a111a046c00d1b91021e006824880e300340844065801a2a92030c00d1b6501760068f0880b700342754059801a13ba02ac00d179901460068c34809700345cd4049801a31e2023c00d194100ee0068c5a807300345284035801a32c2015c00d169100960068ada801f00ac0a98d4e801b00e401a800f004a0174188915d001a147201cc025006a01740078853079100d6012803500721914056803b00ca0b6c37d403b898e078c5d44039811e2b1401a8f81001e009403280ad1aba017400a8463069200e401d80470b9a18341978aef009208440558fe704ca3b2a023cf81158a3bcc5cc8065065e3b04481403b958a019456c8f8114f22a9c2e5860d0abe01443cd87010f3a1e0c00481050636230c530403995aa2b147c0806500723524306403995a22b0a01ac00f004a0194322803b00b9003e0078025089200e428b808f1d82276401a403980ba117401c802508920174023885d0892003c7608034808f0d4c02540399d860094056805d0222054a013c3ed000d009601280650072325c52289b10376139c32687a50b6a00e464b805d08ba42e4615402580ba11740128039012a2e3c007804700722f1c013879d00722f74312832d0b1e1082023c0391ba1009601280470012009c3ce874b0072015408d876f18a9015601c811b0ca9011e007803f04ee003c3418009007e3e04041814f03ee00e429d879d0eee011c00780390c4a30ac6558b8f18aa05a42f09112808f020c341814f00ca011a012c05d00aa009401c8bdd00ca046c7c0851900720b8c5c7402582360164013879d0c8a00e45ee86251f02195421084430d5e1a0c8c78801062204447b0820b071e1b9c88f8025081a13f409b8d3b22be0ae202cc05d00ab117454f404b87923e02024c209015900e6025817501f2009c3ce8777011e01240b781f70d2a1e7c00480390c4a282c030404b80aa05d2024c11b00b100fe04180708073016408d8049011e012c01c805b175500e601c808f16d900e6196866306be023c02c856d0c8a012c01f8c331826172401c811b012d01660ba808f00aa009c3ce874b0f3e03e43128f8106d201640d482b7091215b40718b6d065a2ab420b4059811e03e402a8f8106d2009c3ce8bb1189e2dd419684271819015602d804b8096016456c404b80960324013879d0eee03e434a81f7231d012e0258059023605d44ec80550012021c55940558b92174456c404b8092276402e845d00961a24013879d0c4a0154004404b80ba11742b6808d0b9e012a046c62513b20124013879f00ba11740468a22812f05d4013879d0eee03e40b787d90ec1023e22e805c811b1a6400440878a3600d2042c39f000d020e042867301060a1425c80850ce6020c13f92450299020e3398085013e020c40b8087002e364a041c0a50972020c8f88009228a01ca043c6750ce6205c8a18188810b44c48b886750ce2035c1c184b910d5020e79382ce81031f2426488a880fb2f34040807d19410206004811b04a6328462d89730eda0d1203ec1c3137101e682c90550a1a3d5a03bc63505dd01d604e80068027002c009406d8746001a033c2110179016e2878877069e0d44354800a80971bdc50e40478f8230ac34a8c32804701fc0054007801600745d18bef160601e45fb8627000e2ffc4bc85c90386)))) (q (q (ReplayFast.packedGroup 6 0xc1e3405f8006017a038c003131901ae001899080b7000c4a3404f80063142022c00318ad01060018c0c806b000c58d402f80063152016c003187900ae0018b74804f00a4637402580061304262807100f5005e00180b7043e005c01683cf004d008600e86cc801f000c007401380063e0459e8c6f192e012462a812709921ed46784011800630f45ba88b11635000e00e802b0006004429f4003805e01ac0018059002600840018011013a14dc0044021805e000c02c8021011600bc02c8003002201ac8d18021013a133c7cf8f2f0386046c054402180d6004e012806700ee004c30980210935004e02290768007027c0088013009e0164035802500ce004423f80770c26126c8d1802b00420fe402090771e4a3a0c7c8805b01be063c3ac80351b5e000a027c059002200bc8d1806b004a019c03b8613093600840279074810740240028d5d02a101fe0348e8280870ab4021803b8116022426d809e800f00742684001803a000403e805700fe06940568083015600ec22e80a1000e17bc55e400780de001a056c083044e003405640a198be0282059c44f000f001c2cb40b180d6313a007c00f145502be044806d011d017602f806d010a0172015c11b00ad002e005802a8047002c011401980160062056c00b080d02ae0058d1e8153002c0fc40a1801608c204fc00b0a8d027600581728137002c48a409980160a5a04bc00b124902560058b52811f002c2db408d801616ea045c00b056502260058198810f002c8d540838016341a006cf5b001901fe00591c480fb0d2c006407ba21e003203cc4f5001901de329800c80e718ec00640718c720032037c637001901ae27b800c80cf19fc006406580162eaa031c00b141d01860058bb480bf002c5d8405d80162e9a02cc00b06a9015e00581d280a7002c4b34051801625aa026c00b12d9012e0058afc8093002c5e3404780162f2a01fc00b179100f60058bc4807719440064039801e289a01bc00b01e6017a01ac06b08da0162017c0110027004c00040299eca0032007c00b003a2c6c5d88c4f001e26444588b74803b3dbc006400f989e002c5d881bd001a002c0008313187a3d940e9899119ba134403481991c41002e00683170001001e00682211a0618746984001801a3dbc006801d000e00bc33f80531eca348c36089e3233e13dc30786150002116c3a2803510a6121c23182af0dce0354007868f23fa062c0d2816b1eb61a14004837305ae01e401480371f1a21140d540078016134482584d100163374734800720a100a60148038803b00bc0f6803505420074130403586aa00be005800120a20834114822d07c63f2c8b8903a800300042a88d23001900a61088028803b0344006400b801a002c192815f0d020ce41c081b7005e0074200837f01e600ec0048035007a00e405080bc807b31cc4a6873d166100e67428b34806b003400583250d020ce41c0837f01e6007401d8009005e04ec0af825f0a22019c0144033985e0844587401d801a002c00e84d30066005427b8857090e43fc157800a80670024006800b064a00d4019868106720dfc151829d005e04ec0af825f016600a428885fb167d00d6006800b0d020ce41c081cb005e214c354801c805f0c54006400b801a3dbc0068053001a00e4006802f19ba076c2db867f001600446678199056601b40348e6b078e175c85b858880171614005802f801a3d440b98547067200bc01a811b0566468c0cc84c90b3a1d243a987010b7200fc01e8afd03863e3c577913d0fe900fe0938f111e4205140a381c3045e2d7c1908076807b00fc0064035801a2d4c2a3803d006a00fe01180399a4616ea01ac1d31f1d00be2a38339054a00040178b53007209848ef812d007e369401a403f8a8e08b47bf803d83760aca01cc2732442099a01ac2a504c2477c7c781bd15f900be1528117025209cc8ec826080173374005801d05920acc0348e6c80572ec404581ae804b003433c865b0022004c8ee82708047168c2db401580a600360068035004a01fc011801500220c641f7802e801b009408d804b0056014401c8015004a0034313809500ae017401f841b0eba0044024804707a60022015c04b009a1174005802b0072005404a800d0c4e00f402b808700ab0554004404d802a1174041402f802a00940088501005d00ee0198450806b046c0124015804a007422e8035002a01fc08d8057001a189c02e809700e2106c3ae80110092002401280110152263c0284033819e441a012c03b008e013404e84db0a420054019802500120174025846b06ed013603e8009013e00ce0198051007f172c01a40338066003401ec5c9006900ce019845d003a002c0048055007201bc01581c5009500ce22e808c805f074c0378f8a80530ba4639401b814a12aa008c0290022006c00e835500c2027418c8cdd00d239a2008c07f007a00a4019800d0136046c0088669005d00460148033002200a408d8057001a026c2ad845d0066019400486610b460f0a01ec4f100361fda017c057004a01ec01c402989e6006c31c83008037006c014833f001500a6011801b8c8200f4239811d005200bc8c7800d007a046c2398641023a00a40478473007a190408e802900220024313800b023611cc01e8641023a00a402b845d00ca045433084170d2200fc67085590786) (ReplayFast.packedGroup 5 0xc01b8e210a9a3a040d891cc8007000400e80070042130403e802922aa000a012c0010052001c00dc0b918d613244d64019813e2e241658415114d001e00080150032001c03c801b003a004a00dc0010032001c03c801b00be018401e801d0096002429b88ee8037006c00e80010032001c05880790021006e00086270032001c05b8079003631ac0e1801d164a008e0058c130b9e07645be401b80320074005801b0f7a1d243a9874b0e0216e43b68023166a070c40880088047006409388c70292070c5c4401b961e308c4588b6c8033000400a8007009a01e44ce806b08d226c422e8985158a18644ad400b88ba0002003c00700f601cc03e8059011a39fa003c01500f601cc74e8007004639fa003c07b00e60162000c00b009a001c66e80010032071c00a801b001a01dc02e80691cf1006e000804f0033005466e801d011a008c04580af00d23a3403b80670169000600a8cdd003a000400c808f011602bc04f80a500d238ac74681bb008201da00cc01d0032005402f801b00da017402985d7013a013a00dc01d003200540038cdd0036003403b8e7920e601a40528052803702dc00a804f00a6014404d801a8017001c00e802b0002002c090801500ee009438a804308e2001c66e801d02a2357c156402599ba007404580af013e01a469c400b8056000400e80150bae006405b8025013a002c017808b015e025403480da805f00540058629158a009405b804f013600bc04b809900da029423b402f958a009405b86c5048a2ac2005c007003a02240058039014a3e42015c00719ba0074015802f011a071c2eb809d1366013e00a800719ba01a40388057014a025c710402f805e005400e80a700de01b402780a70bae001c66e801d038e0274038895b125a253c02a870280e3001c66e807e80df001c66e801d011e01fc4d8404f811601a405180f101b601060338094805f001c66e801d0112071c2eb809d001d00ae027806f002a0074044802f006a00ac02080750b9e117a037c04f19ba007400a807700de008c04580af00d23a32037c01500ee001c053806f00da41ca037c0a7000e337400e806f0422020a037c077000e337400e894b161201a40428e78809f0074046800719ba01bc038801500d2013c03b88dd1cf101be00e808d000e337400a807700de39e403489b280df0214055404380de02ca001c003008500ee001803a8073000c01c40af800602ba02ec00300b9002e001800a803f000c00f4075800601d2033c067022502e60018c4e816f000c7c040b580060dea056c003139502ae0018bd08153000c42b408980060222050c0672341027603390b680ef)) (q (ReplayFast.packedGroup 4 0x7403e84c1005201ac01680350172070c007c0e50011001e00e8001002a00a400989b0800b005400e8005167a26c40088001002a009c0248009192e070c072400580020074003800f000a01340258063005201840438080800b001c00285a3003a007c4a780170bb20844050801a803f00040028007001e0074054821f003e27940568029002206e459287c91e7e2cd200fc5a30422006e04380571eed005e00e894f11562512003c00700230004014801b003e01ac261899c800f000400285a30ab6000c0188011000e017c014800d00c2098c0324011800201ac014800d049e2672003c005000600c400380b9001a168c2ad8001005231ac1318c22800f168c2ad81c30e3e000400e8029001a00440008029000e176400480a10a7e04d40488033203d001e55c8263154d001600a8001000600c400e8b4313660114653803f000e00a4002800d18e630bc3de87490e02231c5ca40078002011401f89b3003a2d0c52581b9010200a46394005800200a463984c100fa01142618c9a8007000400a8007098201f400e80050042117400b8d5d0005008600e8058800b007402c8007098201f400e80050007000400a8003004a007400384c100fa00a400f89b11366168c17289490986016a00fc01f09b600b2001c025003a001c0108ccd0076) (q (ReplayFast.packedGroup 2 0x31ac64f8fb108d2197c2ae8018800b00040088005003a001c313807d098200a4001803100162d1c59285c9001e2c3c006800906862792007c0070026000a005c0010022001c0148003001e26744db800b130a004e2cd82350125003e00080070c4e02dc01481c30046070c002807d0982003a008c001000a) (ReplayFast.packedGroup 1 0x11dd000200a40018031003a001402f804d00960184023803d001e01942eb809d010e020403140058002007400386270052004400289ad166a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32353 : (runProg 6 (evenMask 217) (s32353,get4 s32353 0) p32353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h93 h94 h99 h104 h109 h112 h116 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s32353 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4092 u109 109),(R Z7596 u28 28),(R u1 Z4 1)⟩,⟨(R u90 Z899 90),Z4982,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1871,(R (R Z5707 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2939 57),Z6761,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4478,(R Z7813 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),Z5238,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2141,(R (R (R (R Z5822 u63 63) u109 109) u112 112) u127 127),Z2141,Z2141⟩,⟨(R u126 Z3303 126),Z6853,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4716 u117 117),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1381,(R Z5450 u117 117),Z1381,Z1381⟩,⟨(R (R Z2293 u76 76) u112 112),Z6176,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3572,Z7211,Z3572,Z3572⟩⟩,⟨⟨(R u74 Z689 74),(R Z4853 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1655 u94 94),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2611 u122 122),Z6452,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3801,(R Z7442 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4240 u117 117),Z7634,(R u65 Z27 65)⟩,⟨(R Z968 u84 84),Z5010,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1933,(R Z5736 u112 112),Z1933,Z1933⟩,⟨(R u121 Z2963 121),Z6784,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z288,(R Z4564 u112 112),Z288,Z288⟩,⟨(R u71 Z1163 71),Z5263,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,(R (R (R Z5852 u63 63) u112 112) u127 127),Z2196,Z2196⟩,⟨Z3353,(R Z6883 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z493,(R (R Z4743 u76 76) u109 109),Z493,Z493⟩,⟨Z1458,Z5475,Z1458,Z1458⟩,⟨(R u62 Z2360 62),Z6248,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3618,(R (R Z7255 u28 28) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4881 u76 76) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R Z5594 u117 117),Z1724,Z1724⟩,⟨Z2669,(R Z6528 u116 116),Z2669,Z2669⟩,⟨Z3861,(R Z7484 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4344 u112 112),(R Z7703 u116 116),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1027,(R (R (R Z5041 u63 63) u112 112) u127 127),Z1027,Z1027⟩,⟨(R u7 Z1992 7),(R (R Z5764 u109 109) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3060 121),Z6807,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4619 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2242,Z5964,Z2242,Z2242⟩,⟨Z3425,Z6950,Z3425,Z3425⟩⟩,⟨⟨Z555,(R Z4779 u76 76),Z555,Z555⟩,⟨Z1558,Z5501,Z1558,Z1558⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6312 u28 28),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3670,Z7320,Z3670,Z3670⟩⟩,⟨⟨Z776,Z4926,Z776,Z776⟩,⟨Z1755,(R (R Z5634 u112 112) u117 117),Z1755,Z1755⟩,⟨Z2743,Z6608,Z2743,Z2743⟩,⟨Z3966,(R Z7510 u116 116),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4402 u93 93),(R (R Z7753 u28 28) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1081,(R (R Z5221 u63 63) u127 127),Z1081,Z1081⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5794 u109 109),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6830,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4660 u112 112) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1352,(R Z5420 u93 93),Z1352,Z1352⟩,⟨Z2258,Z6036,Z2258,Z2258⟩,⟨Z3471,(R Z6995 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z625,(R Z4829 u76 76),Z625,Z625⟩,⟨Z1608,(R (R Z5525 u93 93) u112 112),Z1608,Z1608⟩,⟨(R u121 Z2535 121),Z6392,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3737,Z7367,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z823 1),(R Z4959 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R Z5672 u109 109),Z1820,Z1820⟩,⟨Z2825,Z6715,Z2825,Z2825⟩,⟨(R Z4026 u76 76),(R Z7571 u99 99),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4114,(R Z7603 u116 116),(R u1 Z14 1)⟩,⟨(R u90 Z910 90),Z4986,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1879,(R Z5713 u117 117),Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z6767,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,Z4492,(R Z7827 u99 99),Z247⟩,⟨(R u7 Z1132 7),Z5245,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u10 10),(R Z5830 u109 109),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3320,Z6859,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z5458,Z1390,Z1390⟩,⟨Z2304,Z6192,Z2304,Z2304⟩,⟨Z3591,(R Z7220 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4861 u76 76) u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5571 u63 63) u93 93) u112 112) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6464,Z2620,Z2620⟩,⟨Z3821,(R Z7447 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4316 u93 93),(R Z7641 u116 116),(R u65 Z31 65)⟩,⟨(R u20 Z974 20),Z5019,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 Z1951 104),Z5741,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6790,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z295,Z4582,Z295,Z295⟩,⟨(R u71 Z1171 71),Z5268,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R Z5858 u117 117),Z2207,Z2207⟩,⟨Z3373,Z6917,Z3373,Z3373⟩⟩,⟨⟨Z514,(R (R Z4747 u76 76) u117 117),Z514,Z514⟩,⟨Z1470,(R Z5483 u109 109),Z1470,Z1470⟩,⟨(R u62 Z2367 62),Z6260,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3633,(R Z7270 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4885 u76 76) u112 112) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,Z5603,Z1735,Z1735⟩,⟨(R u20 Z2676 20),(R Z6548 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3866,Z7490,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4356 u117 117),(R Z7728 u116 116),(R u65 Z67 65)⟩,⟨Z1041,Z5049,Z1041,Z1041⟩,⟨(R u7 Z1997 7),(R Z5769 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6811 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4632 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R (R Z5297 u63 63) u112 112) u127 127),Z1235,Z1235⟩,⟨Z2246,Z5980,Z2246,Z2246⟩,⟨Z3439,Z6965,Z3439,Z3439⟩⟩,⟨⟨(R Z571 u28 28),(R Z4804 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1577 u63 63),(R (R Z5508 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6328,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3707,(R Z7325 u99 99),Z3707,Z3707⟩⟩,⟨⟨Z782,(R Z4930 u112 112),Z782,Z782⟩,⟨Z1760,(R (R Z5646 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u62 Z2777 62),(R Z6632 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z3992 u76 76),(R Z7520 u116 116),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R Z7764 u28 28) u116 116),(R u20 Z161 20)⟩,⟨Z1088,(R Z5225 u93 93),Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z5800 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3183 62),(R Z6839 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4672 u63 63) u112 112) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1360,(R Z5426 u93 93),Z1360,Z1360⟩,⟨Z2262,Z6052,Z2262,Z2262⟩,⟨Z3505,(R Z7016 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4833 u76 76),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5537 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2548 121),Z6408,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,Z7407,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z847 65),(R Z4967 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,(R Z5685 u109 109),Z1827,Z1827⟩,⟨(R u120 Z2857 120),Z6722,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R (R Z4036 u76 76) u117 117),Z7577,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4197 u93 93),(R Z7614 u99 99),(R u65 Z19 65)⟩,⟨(R u20 Z926 20),Z4991,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1897,Z5723,Z1897,Z1897⟩,⟨(R u121 Z2955 121),(R Z6772 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z265,(R (R Z4511 u63 63) u127 127),Z7837,Z265⟩,⟨(R u7 Z1141 7),Z5252,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u74 Z2169 74),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3325,(R Z6865 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4734 u76 76),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u90 Z1421 90),Z5464,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2316,(R Z6208 u99 99),Z2316,Z2316⟩,⟨Z3608,(R Z7228 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,(R Z6488 u116 116),Z2657,Z2657⟩,⟨Z3830,(R Z7459 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z35,Z4327,(R (R Z7650 u28 28) u116 116),Z35⟩,⟨(R u20 Z982 20),(R (R Z5028 u63 63) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 Z1961 104),(R Z5748 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3022 57),Z6795,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4590 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,Z5275,Z1182,Z1182⟩,⟨Z2222,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2222,Z2222⟩,⟨Z3382,Z6921,Z3382,Z3382⟩⟩,⟨⟨Z535,(R Z4771 u76 76),Z535,Z535⟩,⟨(R u62 Z1510 62),(R Z5489 u112 112),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2394 126),Z6280,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3647,(R Z7288 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R (R Z5616 u63 63) u127 127),Z1743,Z1743⟩,⟨(R u20 Z2686 20),Z6572,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3875,Z7495,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4367 u63 63) u127 127),(R (R Z7739 u28 28) u116 116),(R u65 Z71 65)⟩,⟨Z1050,(R (R Z5056 u63 63) u127 127),Z1050,Z1050⟩,⟨(R u71 Z2018 71),Z5774,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3116,Z6818,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z331 71),(R Z4644 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5303 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2250,Z5996,Z2250,Z2250⟩,⟨Z3446,Z6973,Z3446,Z3446⟩⟩,⟨⟨Z605,(R (R Z4813 u76 76) u93 93),Z605,Z605⟩,⟨Z1585,(R Z5512 u93 93),Z1585,Z1585⟩,⟨(R Z2477 u64 64),Z6352,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3713,Z7332,Z3713,Z3713⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4935,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1764,Z5658,Z1764,Z1764⟩,⟨(R u62 Z2790 62),Z6660,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z4004 u76 76),(R Z7537 u116 116),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4434,(R Z7769 u99 99),(R Z190 u84 84)⟩,⟨Z1102,(R Z5229 u93 93),Z1102,Z1102⟩,⟨Z2105,Z5809,Z2105,Z2105⟩,⟨(R u126 Z3195 126),(R Z6844 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4691 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1369,Z5431,Z1369,Z1369⟩,⟨Z2270,Z6068,Z2270,Z2270⟩,⟨Z3522,(R Z7178 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z676,(R Z4840 u76 76),Z676,Z676⟩,⟨Z1639,(R (R Z5544 u93 93) u112 112),Z1639,Z1639⟩,⟨Z2581,Z6420,Z2581,Z2581⟩,⟨Z3762,(R Z7413 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z854 65),(R Z4973 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,Z5693,Z1834,Z1834⟩,⟨(R u120 Z2908 120),Z6750,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7586 u116 116),(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4223 u109 109),Z7622,(R u65 Z23 65)⟩,⟨Z961,Z5003,Z961,Z961⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2959 121),Z6780,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,Z4532,(R Z7852 u116 116),Z269⟩,⟨(R u7 Z1148 7),Z5258,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u74 Z2180 74),(R (R Z5843 u112 112) u117 117),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3337,Z6871,Z3337,Z3337⟩⟩,⟨⟨(R u74 Z484 74),(R Z4739 u76 76),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5468,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2351 62),Z6232,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3613,(R Z7248 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),(R Z4871 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6504,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3854,(R Z7470 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4334,(R Z7676 u116 116),(R u1 Z41 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5036 u112 112),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u104 Z1966 104),Z5755,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3047 121),Z6802,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4604,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R (R Z5284 u63 63) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2238,Z5906,Z2238,Z2238⟩,⟨Z3388,Z6934,Z3388,Z3388⟩⟩,⟨⟨(R Z543 u76 76),(R Z4775 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1553,(R Z5495 u117 117),Z1553,Z1553⟩,⟨Z2412,Z6296,Z2412,Z2412⟩,⟨Z3661,Z7301,Z3661,Z3661⟩⟩,⟨⟨Z770,(R (R (R Z4903 u63 63) u76 76) u127 127),Z770,Z770⟩,⟨Z1750,(R Z5630 u109 109),Z1750,Z1750⟩,⟨Z2731,Z6592,Z2731,Z2731⟩,⟨Z3879,Z7501,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4384 u93 93),(R Z7745 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5214 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6823,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2254,Z6016,Z2254,Z2254⟩,⟨Z3456,(R Z6980 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z618,(R (R Z4824 u76 76) u93 93),Z618,Z618⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5516 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2507,Z6368,Z2507,Z2507⟩,⟨Z3725,(R Z7356 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4955,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1788,(R Z5665 u112 112),Z1788,Z1788⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6704 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R (R Z4018 u76 76) u109 109),(R Z7564 u116 116),(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4462,(R Z7794 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1114,Z1114⟩,⟨(R u121 Z2123 121),(R (R Z5816 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3202 126),Z6848,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z387,Z4704,Z387,Z387⟩,⟨Z1374,(R Z5436 u112 112),Z1374,Z1374⟩,⟨(R Z2289 u112 112),Z6092,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3530,Z7199,Z3530,Z3530⟩⟩,⟨⟨Z680,(R (R (R Z4848 u63 63) u76 76) u127 127),Z680,Z680⟩,⟨Z1651,(R (R Z5552 u93 93) u112 112),Z1651,Z1651⟩,⟨Z2596,Z6440,Z2596,Z2596⟩,⟨Z3778,Z7423,Z3778,Z3778⟩⟩,⟨⟨(R u20 Z868 20),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u104 Z1857 104),Z5700,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6756,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z4076,(R Z7591 u28 28),Z4076,Z4076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4096 u112 112),(R Z7598 u99 99),(R u1 Z5 1)⟩,⟨(R u90 Z907 90),(R Z4983 u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1874,(R Z5709 u109 109),Z1874,Z1874⟩,⟨(R u57 Z2940 57),(R Z6762 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4484 u109 109),(R Z7817 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5240 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2157,(R Z5826 u109 109),Z2157,Z2157⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6854 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1384,(R (R Z5453 u63 63) u127 127),Z1384,Z1384⟩,⟨(R (R Z2294 u76 76) u112 112),Z6180,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3574,(R Z7213 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u74 Z691 74),(R Z4857 u76 76),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R Z1656 u94 94),(R (R Z5564 u93 93) u109 109),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6453 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3803,(R Z7444 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,(R Z7636 u99 99),(R u65 Z28 65)⟩,⟨Z969,(R (R Z5011 u63 63) u127 127),Z969,Z969⟩,⟨Z1934,(R (R (R Z5737 u63 63) u112 112) u127 127),Z1934,Z1934⟩,⟨(R (R u121 Z2964 121) u122 122),Z6785,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z292,Z4568,Z292,Z292⟩,⟨(R u71 Z1165 71),(R Z5264 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,(R Z5853 u117 117),Z2198,Z2198⟩,⟨Z3355,Z6903,Z3355,Z3355⟩⟩,⟨⟨Z496,(R (R Z4744 u76 76) u112 112),Z496,Z496⟩,⟨Z1459,Z5476,Z1459,Z1459⟩,⟨(R u62 Z2362 62),Z6252,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3619,Z7262,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R (R Z5597 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u20 Z2670 20),Z6532,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3862,Z7485,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4348,(R Z7710 u116 116),(R u65 Z64 65)⟩,⟨Z1032,Z5045,Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z5766 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3069 u127 127),(R Z6808 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4620 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),(R Z5293 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2243,Z5968,Z2243,Z2243⟩,⟨Z3427,Z6955,Z3427,Z3427⟩⟩,⟨⟨Z564,(R Z4782 u76 76),Z564,Z564⟩,⟨Z1564,(R (R Z5502 u63 63) u127 127),Z1564,Z1564⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6316,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3675,Z7321,Z3675,Z3675⟩⟩,⟨⟨Z777,Z4927,Z777,Z777⟩,⟨Z1757,(R Z5636 u112 112),Z1757,Z1757⟩,⟨Z2744,Z6620,Z2744,Z2744⟩,⟨(R Z3974 u76 76),(R Z7512 u28 28),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4408 u93 93) u117 117),(R Z7756 u28 28),Z141⟩,⟨Z1082,(R Z5222 u93 93),Z1082,Z1082⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6831,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4668 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1353,(R Z5421 u93 93),Z1353,Z1353⟩,⟨Z2259,Z6040,Z2259,Z2259⟩,⟨Z3472,(R Z6997 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4830 u76 76) u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1609,(R Z5527 u93 93),Z1609,Z1609⟩,⟨(R u121 Z2541 121),(R Z6396 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3738,Z7398,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z840 65),Z4961,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,(R Z5673 u112 112),Z1821,Z1821⟩,⟨Z2837,Z6717,Z2837,Z2837⟩,⟨(R Z4028 u76 76),Z7572,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4116,(R Z7605 u99 99),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R Z4987 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1885,Z5715,Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z6768,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z261,Z4496,(R (R Z7828 u99 99) u116 116),Z261⟩,⟨(R u7 Z1135 7),(R (R Z5246 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2164,Z2164⟩,⟨Z3321,Z6860,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4730 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5459,Z1391,Z1391⟩,⟨Z2308,(R Z6196 u28 28),Z2308,Z2308⟩,⟨Z3594,Z7223,Z3594,Z3594⟩⟩,⟨⟨Z705,(R Z4862 u76 76),Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z5572 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R Z6468 u99 99),Z2623,Z2623⟩,⟨Z3823,(R Z7449 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4318,(R Z7646 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z976 20),(R (R Z5020 u63 63) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 Z1952 104),(R (R Z5742 u63 63) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3018,(R Z6791 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z296,Z4584,Z296,Z296⟩,⟨(R u71 Z1172 71),(R Z5269 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2212,Z2212⟩,⟨Z3375,Z6918,Z3375,Z3375⟩⟩,⟨⟨Z515,(R Z4749 u76 76),Z515,Z515⟩,⟨Z1472,(R Z5486 u109 109),Z1472,Z1472⟩,⟨(R u62 Z2368 62),Z6264,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3642,(R Z7274 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4887 u76 76) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1736,(R (R Z5607 u63 63) u127 127),Z1736,Z1736⟩,⟨Z2680,(R Z6560 u28 28),Z2680,Z2680⟩,⟨Z3868,(R Z7491 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4362,(R (R Z7734 u28 28) u99 99),(R u65 Z68 65)⟩,⟨Z1044,(R (R Z5050 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5770 u112 112) u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6814,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4633 u109 109) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5299 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,Z5984,Z2247,Z2247⟩,⟨Z3441,(R Z6969 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4807 u76 76),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R Z1578 u63 63),(R Z5509 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2458,Z6340,Z2458,Z2458⟩,⟨Z3708,Z7326,Z3708,Z3708⟩⟩,⟨⟨Z787,Z4931,Z787,Z787⟩,⟨Z1761,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1761,Z1761⟩,⟨(R u62 Z2780 62),(R Z6644 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7522 u28 28),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4420 u63 63) u93 93) u127 127),(R (R Z7766 u28 28) u116 116),Z163⟩,⟨Z1090,(R Z5226 u93 93),Z1090,Z1090⟩,⟨(R u57 Z2089 57),(R (R (R Z5801 u63 63) u112 112) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),(R Z6840 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4676,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1363 u28 28),(R (R Z5427 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2263,Z6056,Z2263,Z2263⟩,⟨Z3512,Z7026,Z3512,Z3512⟩⟩,⟨⟨Z652,(R (R Z4834 u76 76) u117 117),Z652,Z652⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5538 u93 93) u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2556 u117 117),(R Z6411 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3758,Z7408,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z849 65),(R Z4969 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1828,Z1828⟩,⟨(R u120 Z2858 120),Z6725,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z4042 u76 76),(R Z7578 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4200 u93 93),(R Z7615 u99 99),(R u65 Z20 65)⟩,⟨Z943,(R Z4995 u112 112),Z943,Z943⟩,⟨(R Z1919 u109 109),(R (R Z5724 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2956 121),Z6773,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z266,Z4516,(R Z7842 u116 116),Z266⟩,⟨(R u7 Z1143 7),Z5253,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u74 Z2171 74),(R Z5838 u112 112),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3326,(R Z6866 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u74 Z473 74),(R Z4736 u76 76),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u90 Z1424 90),(R Z5465 u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2318,Z6212,Z2318,Z2318⟩,⟨Z3609,Z7232,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4868 u76 76) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z5579 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6492,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3833,(R Z7461 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4328,Z7654,(R u1 Z36 1)⟩,⟨(R u20 Z983 20),(R (R Z5032 u109 109) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 Z1962 104),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3033 57),(R Z6796 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4592 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u20 Z1187 20),(R (R Z5276 u63 63) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2225,Z5886,Z2225,Z2225⟩,⟨Z3384,(R Z6922 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z538,(R Z4772 u76 76),Z538,Z538⟩,⟨(R u62 Z1515 62),(R Z5492 u112 112),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2396 u109 109) u112 112),Z6284,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3649,(R Z7290 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R Z5618 u112 112),Z1744,Z1744⟩,⟨Z2722,(R Z6576 u99 99),Z2722,Z2722⟩,⟨Z3876,Z7497,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4368 u63 63) u127 127),(R (R Z7741 u28 28) u99 99),Z88⟩,⟨(R Z1072 u117 117),(R Z5208 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),Z5777,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6819 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z5305,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2251,Z6000,Z2251,Z2251⟩,⟨Z3451,Z6976,Z3451,Z3451⟩⟩,⟨⟨Z606,(R (R Z4816 u76 76) u93 93),Z606,Z606⟩,⟨(R Z1600 u93 93),(R (R Z5513 u93 93) u109 109),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6356,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3715,(R Z7333 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z4936 u63 63) u127 127),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1770,Z5661,Z1770,Z1770⟩,⟨(R u62 Z2792 62),Z6664,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R Z4008 u76 76),(R Z7544 u116 116),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4440 u109 109),(R Z7774 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1103,(R Z5230 u93 93),Z1103,Z1103⟩,⟨(R u121 Z2112 121),(R (R Z5810 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3197 126),(R Z6845 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4692 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,Z5432,Z1370,Z1370⟩,⟨Z2271,Z6072,Z2271,Z2271⟩,⟨Z3524,Z7179,Z3524,Z3524⟩⟩,⟨⟨(R Z677 u10 10),(R (R Z4841 u76 76) u109 109),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1640,(R Z5549 u93 93),Z1640,Z1640⟩,⟨Z2582,(R Z6424 u99 99),Z2582,Z2582⟩,⟨Z3763,Z7419,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z856 65),(R Z4974 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,(R Z5694 u117 117),Z1838,Z1838⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6752,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,⟨Z4062,(R Z7588 u28 28),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4224 u109 109),Z7627,(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R Z5004 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5732 u112 112),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2960 121),Z6781,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,(R Z4540 u117 117),Z270,Z270⟩,⟨(R u7 Z1149 7),(R Z5260 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2183 u122 122),(R (R (R Z5846 u63 63) u112 112) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3339,Z6878,Z3339,Z3339⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4740 u76 76),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1449,(R (R Z5472 u63 63) u127 127),Z1449,Z1449⟩,⟨(R u62 Z2354 62),Z6236,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3614,(R (R Z7250 u28 28) u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z722 7),(R Z4874 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1706 u99 99),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6508 u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3858,(R (R Z7472 u99 99) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4338 u109 109),(R Z7688 u28 28),(R u1 Z42 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5037 u112 112),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1975,Z5759,Z1975,Z1975⟩,⟨(R u121 Z3048 121),Z6803,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4608 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),(R (R Z5285 u109 109) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2239 u99 99),Z5910,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3390,(R Z6936 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4776 u76 76) u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1554,Z5497,Z1554,Z1554⟩,⟨(R Z2425 u63 63),Z6300,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3663,Z7303,Z3663,Z3663⟩⟩,⟨⟨Z771,Z4922,Z771,Z771⟩,⟨Z1752,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1752,Z1752⟩,⟨Z2732,(R Z6596 u116 116),Z2732,Z2732⟩,⟨Z3881,Z7503,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4392 u93 93) u109 109),(R (R Z7750 u28 28) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5216,Z1076,Z1076⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5788 u63 63) u127 127),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6825,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4652 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R Z5312 u63 63) u127 127),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2255,Z6020,Z2255,Z2255⟩,⟨Z3458,Z6983,Z3458,Z3458⟩⟩,⟨⟨Z620,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),Z620,Z620⟩,⟨(R Z1604 u127 127),(R (R Z5517 u93 93) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2509 57),Z6372,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3732,(R Z7359 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z811,Z4956,Z811,Z811⟩,⟨Z1790,Z5667,Z1790,Z1790⟩,⟨(R u126 Z2815 126),Z6708,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4020 u76 76) u109 109),Z7567,(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4464,(R Z7799 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,Z5235,Z1118,Z1118⟩,⟨(R u121 Z2125 121),(R (R Z5818 u109 109) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3207 126),(R Z6849 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4706 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,Z5437,Z1375,Z1375⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6096 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3531,(R Z7200 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u74 Z683 74),(R Z4849 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1652,(R Z5557 u93 93),Z1652,Z1652⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6443 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3780,Z7428,Z3780,Z3780⟩⟩,⟨⟨(R u20 Z877 20),Z4979,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1859,(R (R Z5701 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6757 u99 99),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,⟨Z4080,(R Z7593 u28 28),Z4080,Z4080⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4100,Z7599,(R u1 Z7 1)⟩,⟨(R u90 Z908 90),(R Z4984 u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1876,(R Z5710 u112 112),Z1876,Z1876⟩,⟨(R u57 Z2942 57),Z6763,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4486 u112 112),(R (R Z7821 u99 99) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),Z5241,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2159 u10 10),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3318,(R Z6856 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1388,Z5454,Z1388,Z1388⟩,⟨Z2299,Z6184,Z2299,Z2299⟩,⟨Z3579,(R Z7217 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z693,(R (R (R Z4858 u63 63) u76 76) u127 127),Z693,Z693⟩,⟨(R Z1658 u94 94),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2613,(R Z6456 u28 28),Z2613,Z2613⟩,⟨Z3805,(R Z7445 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4251 u63 63) u127 127),Z7637,(R u65 Z29 65)⟩,⟨(R u20 Z971 20),(R Z5014 u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1945 u40 40),Z5738,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6786 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z293,Z4570,Z293,Z293⟩,⟨(R u71 Z1167 71),Z5266,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,Z5855,Z2200,Z2200⟩,⟨Z3359,Z6905,Z3359,Z3359⟩⟩,⟨⟨Z499,(R Z4745 u76 76),Z499,Z499⟩,⟨Z1461,(R (R Z5480 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u62 Z2364 62),(R Z6253 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3620,(R Z7263 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4883 u76 76) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R Z5601 u112 112),Z1729,Z1729⟩,⟨Z2674,(R Z6536 u28 28),Z2674,Z2674⟩,⟨Z3863,(R Z7486 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4350,(R Z7714 u99 99),(R u65 Z65 65)⟩,⟨Z1034,(R (R Z5046 u63 63) u127 127),Z1034,Z1034⟩,⟨(R u7 Z1995 7),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z6809,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4624 u109 109) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1228 120),(R (R Z5294 u112 112) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2244,Z5972,Z2244,Z2244⟩,⟨Z3434,(R Z6957 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R (R Z4783 u63 63) u76 76) u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1565,(R Z5504 u117 117),Z1565,Z1565⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z6320,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3677,(R Z7322 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z779,Z4928,Z779,Z779⟩,⟨Z1758,(R (R (R Z5637 u63 63) u112 112) u127 127),Z1758,Z1758⟩,⟨Z2745,(R Z6624 u116 116),Z2745,Z2745⟩,⟨(R Z3976 u76 76),Z7513,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4416 u93 93),(R (R Z7757 u28 28) u116 116),(R u20 Z157 20)⟩,⟨Z1084,(R Z5223 u93 93),Z1084,Z1084⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z5796 u112 112),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u62 Z3181 62),Z6835,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4670 u63 63) u112 112) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,(R Z5422 u93 93),Z1358,Z1358⟩,⟨Z2260,Z6044,Z2260,Z2260⟩,⟨Z3501,(R (R Z6999 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4831 u76 76) u112 112),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1614,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z6400,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3739,Z7399,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4965 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z5678,Z1822,Z1822⟩,⟨(R (R Z2849 u56 56) u63 63),Z6719,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨(R Z4030 u76 76),Z7575,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4119 u63 63) u127 127),(R Z7610 u116 116),(R u1 Z16 1)⟩,⟨Z917,Z4989,Z917,Z917⟩,⟨Z1893,(R (R Z5716 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u57 Z2948 57),(R Z6769 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z262,(R Z4500 u117 117),(R (R Z7830 u99 99) u116 116),Z262⟩,⟨(R u7 Z1137 7),Z5247,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u74 Z2166 74),(R (R Z5833 u109 109) u117 117),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3322,(R Z6861 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4731 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z5462,Z1392,Z1392⟩,⟨Z2310,Z6200,Z2310,Z2310⟩,⟨Z3595,Z7224,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z707 7),(R Z4863 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1668 1),(R Z5575 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,Z6472,Z2632,Z2632⟩,⟨Z3824,(R Z7450 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4320,(R Z7648 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z977 20),(R Z5022 u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 Z1954 104),(R Z5743 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3020 57),Z6793,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z297,(R (R Z4586 u63 63) u127 127),Z297,Z297⟩,⟨(R u71 Z1174 71),(R Z5270 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2219,(R (R Z5862 u63 63) u127 127),Z2219,Z2219⟩,⟨Z3376,Z6919,Z3376,Z3376⟩⟩,⟨⟨Z518,(R (R (R Z4750 u63 63) u76 76) u127 127),Z518,Z518⟩,⟨(R u62 Z1504 62),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2391 126),(R Z6268 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3644,(R (R Z7276 u99 99) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4888 u63 63) u76 76) u112 112) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,(R Z5610 u112 112),Z1740,Z1740⟩,⟨(R u20 Z2681 20),(R (R Z6564 u28 28) u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3873,Z7492,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4364,(R Z7737 u28 28),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1046,(R Z5052 u117 117),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5772 u112 112),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6815,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4636 u109 109) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5301,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2248,Z5988,Z2248,Z2248⟩,⟨Z3443,Z6971,Z3443,Z3443⟩⟩,⟨⟨Z599,(R Z4808 u76 76),Z599,Z599⟩,⟨(R Z1579 u63 63),(R Z5510 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2461,(R Z6344 u116 116),Z2461,Z2461⟩,⟨Z3710,Z7329,Z3710,Z3710⟩⟩,⟨⟨Z798,Z4932,Z798,Z798⟩,⟨Z1762,(R (R Z5652 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u62 Z2781 62),(R (R Z6648 u99 99) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z3998 u76 76),(R (R Z7529 u28 28) u116 116),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4428,(R Z7767 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1098,(R (R Z5227 u93 93) u109 109),Z1098,Z1098⟩,⟨(R u57 Z2093 57),Z5805,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3193 62),(R (R Z6841 u28 28) u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4680 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),(R Z5429 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2264,Z6060,Z2264,Z2264⟩,⟨Z3515,Z7174,Z3515,Z3515⟩⟩,⟨⟨Z654,(R (R (R Z4837 u63 63) u76 76) u127 127),Z654,Z654⟩,⟨Z1637,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1637,Z1637⟩,⟨Z2560,(R Z6412 u28 28),Z2560,Z2560⟩,⟨Z3759,(R Z7409 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4971 u93 93) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,(R Z5691 u112 112),Z1832,Z1832⟩,⟨(R (R Z2877 u117 117) u127 127),Z6728,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R (R Z4046 u63 63) u76 76) u127 127),Z7579,(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4206,(R (R Z7616 u99 99) u116 116),(R u65 Z21 65)⟩,⟨Z954,(R (R Z5001 u63 63) u127 127),Z954,Z954⟩,⟨(R Z1920 u117 117),(R (R Z5725 u109 109) u112 112),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2957 121),Z6776,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,(R Z4524 u109 109),(R Z7849 u116 116),Z267⟩,⟨(R u7 Z1145 7),(R Z5254 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u74 Z2175 74),(R Z5841 u112 112),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3327,(R (R Z6867 u99 99) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4737 u76 76) u93 93),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1427,(R Z5466 u112 112),Z1427,Z1427⟩,⟨Z2320,Z6224,Z2320,Z2320⟩,⟨Z3610,Z7235,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4869 u76 76) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2661 u116 116),(R Z6496 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3835,Z7464,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4330,Z7661,(R u1 Z38 1)⟩,⟨(R u20 Z986 20),(R Z5034 u109 109),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z1963 104),(R (R Z5752 u63 63) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3034 57),Z6797,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4594 u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u20 Z1193 20),(R Z5278 u112 112),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2236 u99 99),Z5890,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3385,Z6923,Z3385,Z3385⟩⟩,⟨⟨(R Z540 u76 76),(R Z4773 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1516 62),(R (R (R Z5493 u63 63) u112 112) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2401,(R Z6288 u116 116),Z2401,Z2401⟩,⟨Z3651,Z7295,Z3651,Z3651⟩⟩,⟨⟨Z754,(R (R Z4899 u76 76) u117 117),Z754,Z754⟩,⟨Z1746,(R (R Z5624 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2723,Z6580,Z2723,Z2723⟩,⟨Z3877,Z7498,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4376 u93 93),(R Z7742 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5209,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5778 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6820,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),(R (R Z5306 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2252,(R Z6004 u99 99),Z2252,Z2252⟩,⟨Z3452,Z6978,Z3452,Z3452⟩⟩,⟨⟨Z609,(R (R (R Z4819 u76 76) u93 93) u112 112),Z609,Z609⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5514 u93 93) u112 112),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6360,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3716,(R Z7341 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R Z808 u112 112),(R Z4952 u93 93),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1773,(R (R Z5662 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6668 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R Z4012 u76 76),Z7561,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4448,(R (R Z7780 u99 99) u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1105,(R (R Z5231 u93 93) u117 117),Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R Z5812 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),(R (R Z6846 u28 28) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4696 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1372,Z5433,Z1372,Z1372⟩,⟨Z2276,(R Z6076 u99 99),Z2276,Z2276⟩,⟨Z3525,Z7185,Z3525,Z3525⟩⟩,⟨⟨(R Z678 u10 10),(R (R Z4842 u76 76) u112 112),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1649,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1649,Z1649⟩,⟨Z2584,Z6428,Z2584,Z2584⟩,⟨Z3775,Z7420,Z3775,Z3775⟩⟩,⟨⟨Z859,(R (R Z4975 u93 93) u117 117),Z859,Z859⟩,⟨(R Z1844 u40 40),Z5696,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u120 Z2913 120),(R Z6754 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z4064,(R Z7589 u28 28),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4228 u112 112),(R Z7628 u116 116),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z5006,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R Z5733 u112 112),Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z6782,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z271,Z4548,Z271,Z271⟩,⟨(R u71 Z1158 71),(R Z5261 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R (R Z5848 u112 112) u117 117),Z2189,Z2189⟩,⟨Z3351,(R Z6879 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4741 u76 76),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1450,(R Z5473 u109 109),Z1450,Z1450⟩,⟨(R u62 Z2356 62),Z6240,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3615,(R Z7253 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨(R Z2665 u99 99),Z6512,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3859,(R Z7477 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4340 u109 109),(R Z7693 u28 28),(R u1 Z45 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5038 u112 112) u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1977,(R (R Z5760 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u121 Z3058 121),(R Z6804 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4614,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1217 120),(R (R Z5288 u109 109) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2240 u99 99),Z5930,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3422,Z6940,Z3422,Z3422⟩⟩,⟨⟨Z551,(R (R Z4777 u76 76) u112 112),Z551,Z551⟩,⟨Z1555,(R (R Z5498 u63 63) u127 127),Z1555,Z1555⟩,⟨(R Z2427 u63 63),Z6304,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3666,Z7308,Z3666,Z3666⟩⟩,⟨⟨Z774,(R Z4923 u93 93),Z774,Z774⟩,⟨Z1753,(R Z5632 u112 112),Z1753,Z1753⟩,⟨Z2735,Z6600,Z2735,Z2735⟩,⟨Z3898,Z7506,Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4396 u93 93) u112 112),(R (R Z7751 u28 28) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5218 u117 117),Z1077,Z1077⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z5789 u109 109) u112 112),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3124,Z6826,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z337 7),(R Z4654 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5418 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2256,(R Z6024 u116 116),Z2256,Z2256⟩,⟨Z3469,Z6988,Z3469,Z3469⟩⟩,⟨⟨Z621,(R Z4827 u76 76),Z621,Z621⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5519 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6376 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3733,(R (R Z7360 u28 28) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z814 1),Z4957,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z5670,Z1791,Z1791⟩,⟨(R u126 Z2816 126),(R Z6712 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4022 u76 76) u112 112),(R Z7568 u28 28),(R (R Z4022 u76 76) u112 112),(R (R Z4022 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4466 u63 63) u127 127),(R Z7800 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),Z5236,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2131 u109 109),(R (R (R Z5819 u109 109) u112 112) u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6850,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4707 u63 63) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1376,(R (R Z5442 u63 63) u127 127),Z1376,Z1376⟩,⟨(R (R Z2291 u76 76) u112 112),Z6100,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3534,Z7203,Z3534,Z3534⟩⟩,⟨⟨(R u74 Z685 74),(R Z4850 u76 76),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R Z1653 u94 94),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6444 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3782,Z7430,Z3782,Z3782⟩⟩,⟨⟨(R u90 Z895 90),Z4980,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u104 Z1862 104),(R Z5703 u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6758,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,⟨Z4086,(R Z7594 u28 28),Z4086,Z4086⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4108 u117 117),Z7602,(R u1 Z11 1)⟩,⟨Z909,Z4985,Z909,Z909⟩,⟨Z1877,Z5712,Z1877,Z1877⟩,⟨(R u57 Z2943 57),Z6766,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4488 u112 112),(R Z7822 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5242,Z1129,Z1129⟩,⟨(R Z2161 u10 10),(R (R Z5828 u109 109) u117 117),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3319,Z6857,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5457 u112 112),Z1389,Z1389⟩,⟨Z2302,Z6188,Z2302,Z2302⟩,⟨Z3589,Z7218,Z3589,Z3589⟩⟩,⟨⟨(R u74 Z696 74),(R Z4859 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1659,(R (R Z5570 u93 93) u112 112),Z1659,Z1659⟩,⟨Z2619,Z6460,Z2619,Z2619⟩,⟨Z3806,(R (R Z7446 u28 28) u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4252 u63 63) u127 127),Z7639,(R u65 Z30 65)⟩,⟨(R u20 Z973 20),Z5015,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1949,(R Z5739 u117 117),Z1949,Z1949⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6789,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z294,(R Z4576 u117 117),Z294,Z294⟩,⟨(R u71 Z1169 71),(R (R Z5267 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2206,(R (R Z5856 u63 63) u127 127),Z2206,Z2206⟩,⟨Z3372,Z6906,Z3372,Z3372⟩⟩,⟨⟨Z503,(R Z4746 u76 76),Z503,Z503⟩,⟨Z1469,(R Z5482 u109 109),Z1469,Z1469⟩,⟨(R u62 Z2365 62),(R Z6256 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3632,(R Z7265 u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4884 u76 76) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,Z5602,Z1734,Z1734⟩,⟨(R u20 Z2675 20),(R (R Z6544 u28 28) u99 99),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3864,Z7489,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4352,(R (R Z7716 u99 99) u116 116),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1038,(R Z5047 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1996 7),(R Z5768 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3092 u64 64),Z6810,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4628 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R Z5296 u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2245,Z5976,Z2245,Z2245⟩,⟨Z3437,(R Z6961 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z4803 u76 76),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1574,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1574,Z1574⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6324 u99 99),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3706,Z7323,Z3706,Z3706⟩⟩,⟨⟨Z780,(R Z4929 u109 109),Z780,Z780⟩,⟨Z1759,(R (R Z5642 u63 63) u127 127),Z1759,Z1759⟩,⟨Z2772,Z6628,Z2772,Z2772⟩,⟨(R Z3984 u76 76),Z7518,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7763 u28 28),(R u20 Z158 20)⟩,⟨Z1086,(R Z5224 u93 93),Z1086,Z1086⟩,⟨Z2083,(R (R Z5798 u112 112) u117 117),Z2083,Z2083⟩,⟨(R u62 Z3182 62),(R Z6837 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4671 u63 63) u112 112) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1359,(R Z5425 u93 93),Z1359,Z1359⟩,⟨Z2261,Z6048,Z2261,Z2261⟩,⟨Z3503,Z7003,Z3503,Z3503⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4832 u76 76),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5534 u93 93) u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z6404,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,(R Z7401 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z845 65),(R Z4966 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1826,(R (R Z5679 u63 63) u127 127),Z1826,Z1826⟩,⟨(R (R Z2850 u56 56) u63 63),Z6720,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨(R Z4032 u76 76),(R Z7576 u116 116),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4120 u63 63) u127 127),(R Z7612 u99 99),(R u1 Z18 1)⟩,⟨(R u20 Z919 20),(R (R Z4990 u63 63) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1895,(R Z5718 u112 112),Z1895,Z1895⟩,⟨(R u121 Z2954 121),Z6770,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z263,(R (R Z4510 u63 63) u127 127),(R Z7831 u99 99),Z263⟩,⟨(R u7 Z1139 7),Z5248,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2167,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2167,Z2167⟩,⟨Z3324,Z6862,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4732 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R (R Z5463 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2313,Z6204,Z2313,Z2313⟩,⟨Z3596,Z7227,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z710 7),(R Z4866 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,Z6484,Z2652,Z2652⟩,⟨Z3825,(R (R Z7451 u28 28) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4324,(R Z7649 u28 28),(R u65 Z34 65)⟩,⟨(R u20 Z980 20),Z5027,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1957,(R (R Z5746 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u57 Z3021 57),Z6794,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z298,(R (R Z4587 u63 63) u127 127),Z298,Z298⟩,⟨(R u71 Z1175 71),(R Z5273 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2221,(R (R Z5868 u63 63) u127 127),Z2221,Z2221⟩,⟨Z3378,Z6920,Z3378,Z3378⟩⟩,⟨⟨Z519,(R (R Z4770 u76 76) u93 93),Z519,Z519⟩,⟨(R u62 Z1509 62),(R Z5488 u112 112),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),Z6272,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3645,Z7287,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z748 71),(R Z4892 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,Z5615,Z1741,Z1741⟩,⟨(R u20 Z2682 20),(R Z6568 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3874,(R Z7494 u99 99),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4366 u63 63) u127 127),(R Z7738 u28 28),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1049,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1049,Z1049⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R (R Z5773 u63 63) u112 112) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3107,(R Z6816 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z330 71),(R Z4642 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5302 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2249,(R Z5992 u28 28),Z2249,Z2249⟩,⟨Z3445,(R Z6972 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z602,(R (R (R Z4812 u63 63) u76 76) u127 127),Z602,Z602⟩,⟨Z1584,(R Z5511 u93 93),Z1584,Z1584⟩,⟨(R (R Z2475 u40 40) u64 64),Z6348,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3712,Z7331,Z3712,Z3712⟩⟩,⟨⟨(R Z805 u76 76),(R Z4933 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1763,(R Z5656 u112 112),Z1763,Z1763⟩,⟨(R u62 Z2789 62),(R Z6652 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R Z4002 u76 76),Z7535,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4432,(R (R Z7768 u28 28) u116 116),(R Z189 u76 76)⟩,⟨Z1101,(R (R Z5228 u93 93) u112 112),Z1101,Z1101⟩,⟨(R u57 Z2095 57),(R (R Z5806 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6842 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4688,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2266,(R Z6064 u28 28),Z2266,Z2266⟩,⟨Z3519,Z7175,Z3519,Z3519⟩⟩,⟨⟨(R Z675 u10 10),(R Z4838 u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1638,(R (R Z5543 u93 93) u109 109),Z1638,Z1638⟩,⟨Z2576,Z6416,Z2576,Z2576⟩,⟨Z3760,Z7412,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4972 u93 93) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R (R (R Z5692 u63 63) u112 112) u127 127),Z1833,Z1833⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6748,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨(R (R (R Z4047 u63 63) u76 76) u127 127),Z7584,(R (R (R Z4047 u63 63) u76 76) u127 127),(R (R (R Z4047 u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4208,(R Z7621 u116 116),(R u65 Z22 65)⟩,⟨Z958,Z5002,Z958,Z958⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5727 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2958 121),Z6779,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,(R Z4528 u112 112),(R Z7851 u116 116),Z268⟩,⟨(R u7 Z1146 7),(R (R Z5257 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u74 Z2177 74),(R (R (R Z5842 u63 63) u112 112) u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3328,(R Z6868 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4738 u76 76),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u90 Z1433 90),Z5467,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2348,(R Z6228 u116 116),Z2348,Z2348⟩,⟨Z3611,Z7244,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z719 7),(R Z4870 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R Z5582 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6500,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3841,(R Z7466 u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4332,(R Z7672 u99 99),(R u1 Z39 1)⟩,⟨(R u20 Z989 20),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 Z1965 104),(R Z5754 u112 112),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z3046 121),Z6800,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4602,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1199 20),Z5283,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2237 u99 99),Z5902,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3386,Z6926,Z3386,Z3386⟩⟩,⟨⟨(R Z541 u76 76),(R Z4774 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 Z1520 62),Z5494,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2402,Z6292,Z2402,Z2402⟩,⟨Z3658,(R Z7297 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z758,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z758,Z758⟩,⟨Z1749,(R (R Z5625 u109 109) u112 112),Z1749,Z1749⟩,⟨Z2729,Z6589,Z2729,Z2729⟩,⟨Z3878,(R Z7499 u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4380 u93 93),(R Z7744 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5211,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 Z2057 104),(R (R Z5782 u63 63) u127 127),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z3120 u122 122),(R Z6822 u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z334,(R (R (R Z4647 u63 63) u109 109) u127 127),Z334,Z334⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5308 u117 117),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2253,Z6008,Z2253,Z2253⟩,⟨Z3454,Z6979,Z3454,Z3454⟩⟩,⟨⟨Z615,(R (R Z4820 u76 76) u93 93),Z615,Z615⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5515 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6364 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3719,(R Z7354 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z4953,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1787,Z5663,Z1787,Z1787⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6672,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨(R Z4014 u76 76),(R Z7562 u116 116),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨Z194,Z4450,(R Z7792 u116 116),Z194⟩,⟨Z1108,(R Z5233 u93 93),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3201 126),(R Z6847 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4702,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1373,Z5434,Z1373,Z1373⟩,⟨Z2282,Z6080,Z2282,Z2282⟩,⟨Z3528,(R Z7192 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u74 Z679 74),(R Z4843 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1650,(R (R Z5551 u93 93) u109 109),Z1650,Z1650⟩,⟨Z2585,Z6436,Z2585,Z2585⟩,⟨Z3776,(R Z7421 u116 116),Z3776,Z3776⟩⟩,⟨⟨Z864,(R Z4977 u93 93),Z864,Z864⟩,⟨(R u104 Z1855 104),(R (R Z5697 u63 63) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6755,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R Z4068 u93 93),(R (R Z7590 u28 28) u99 99),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4232,(R Z7630 u116 116),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5008 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R (R Z5734 u112 112) u117 117),Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z6783 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,(R Z4560 u109 109),Z287,Z287⟩,⟨(R u71 Z1161 71),Z5262,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,(R (R (R (R Z5849 u63 63) u112 112) u117 117) u127 127),Z2194,Z2194⟩,⟨Z3352,(R Z6881 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4742 u76 76),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1455,(R Z5474 u112 112),Z1455,Z1455⟩,⟨(R u62 Z2358 62),Z6244,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3616,(R Z7254 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4876 u76 76) u109 109) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5591 u112 112),Z1723,Z1723⟩,⟨Z2668,Z6524,Z2668,Z2668⟩,⟨Z3860,Z7483,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4342 u112 112),(R (R Z7695 u28 28) u116 116),(R u65 Z62 65)⟩,⟨Z1023,(R Z5040 u112 112),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R (R Z5761 u109 109) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z6806,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4618 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R Z5290 u109 109),Z1222,Z1222⟩,⟨(R Z2241 u99 99),Z5956,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3424,Z6947,Z3424,Z3424⟩⟩,⟨⟨Z553,(R Z4778 u76 76),Z553,Z553⟩,⟨Z1556,(R Z5499 u117 117),Z1556,Z1556⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6308,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3668,Z7309,Z3668,Z3668⟩⟩,⟨⟨Z775,Z4924,Z775,Z775⟩,⟨Z1754,(R Z5633 u112 112),Z1754,Z1754⟩,⟨Z2740,(R Z6604 u99 99),Z2740,Z2740⟩,⟨Z3955,Z7508,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4400 u93 93),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z5220,Z1079,Z1079⟩,⟨(R u104 Z2069 104),(R (R Z5792 u109 109) u117 117),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6829 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4656 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R Z5419 u93 93),Z1341,Z1341⟩,⟨Z2257,Z6028,Z2257,Z2257⟩,⟨Z3470,(R Z6990 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z623,(R Z4828 u76 76),Z623,Z623⟩,⟨Z1606,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6380,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3735,Z7364,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z817 1),(R Z4958 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R (R Z5671 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u126 Z2818 126),Z6714,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4024 u76 76) u112 112),Z7569,(R (R Z4024 u76 76) u112 112),(R (R Z4024 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4467 u63 63) u127 127),(R (R Z7801 u99 99) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),Z5237,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,(R (R Z5821 u109 109) u112 112),Z2136,Z2136⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6852,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4708 u63 63) u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1377,(R Z5447 u112 112),Z1377,Z1377⟩,⟨(R Z2292 u76 76),Z6172,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3550,Z7204,Z3550,Z3550⟩⟩,⟨⟨Z687,(R (R Z4852 u76 76) u112 112),Z687,Z687⟩,⟨(R Z1654 u94 94),(R (R (R Z5559 u93 93) u109 109) u112 112),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6448,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3783,(R Z7434 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z897,Z4981,Z897,Z897⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u57 Z2938 57),Z6760,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4090 u109 109),(R (R Z7595 u28 28) u116 116),(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32353 ok32353)
