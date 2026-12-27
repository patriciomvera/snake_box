import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s19789 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150503900445091135552) (lf 155653) (lf 155653)) (node (lf 1499315) (lf 972870983906312228) (lf 1499315) (lf 1499315)) (lf 778327) (lf 3424613)) (node (node (lf 2214731785) (lf 1130485979774369812) (lf 2214731785) (lf 2214731785)) (lf 14161633475) (lf 2040009) (lf 109963377180726)) (node (node (lf 121506840682637) (lf 138000521101360) (lf 121506840682637) (lf 121506840682637)) (lf 1679437) (lf 1728691) (lf 100066027552796)) (node (node (lf 1035927981531652258) (lf 7453367386077380771848) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 990909030104334484) (lf 3244301) (lf 8486511174787770613804))) (node (node (node (lf 4630585349) (lf 9150539935839179931724) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669479) (lf 7969786164642314584102) (lf 135802102669479) (lf 135802102669479)) (lf 12986944727638820388896) (lf 3408249)) (node (node (lf 1812127763) (lf 137998776270870) (lf 1812127763) (lf 1812127763)) (lf 117111478853765) (lf 9224435015574619766954) (lf 1917034)) (node (node (lf 6375596055) (lf 1130534361507938372) (lf 6375596055) (lf 6375596055)) (lf 1062970472097415308) (lf 16577781975) (lf 7822320292945868685340)) (node (node (lf 1053937981860438178) (lf 7010456379322219577356) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 66526963769431) (lf 3277083) (lf 136351656640566))) (node (node (node (lf 109960827576452) (lf 16845283364) (lf 109960827576452) (lf 109960827576452)) (node (lf 4362592287) (lf 8191327239711350259754) (lf 4362592287) (lf 4362592287)) (lf 15369789635) (lf 3408255)) (node (node (lf 954848892909928580) (lf 1130494776672829472) (lf 954848892909928580) (lf 954848892909928580)) (lf 117661570236610) (lf 15906676909) (lf 117661435084876)) (node (node (lf 10625756950164884652048) (lf 7453115184498247565320) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12396576851988690042896) (lf 1711431637323710524) (lf 9150620974244193681436)) (node (node (lf 1433647) (lf 101164465651724) (lf 1433647) (lf 1433647)) (lf 1117015867454570708) (lf 3277119) (lf 126456722931776))) (node (node (node (lf 918828892453732493) (lf 1130514566271811592) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 141300197695665) (lf 8191327250706466537534) (lf 141300197695665) (lf 141300197695665)) (lf 1892455) (lf 128653330300956)) (node (node (lf 10470252690) (lf 1130496976098770982) (lf 10470252690) (lf 10470252690)) (lf 1646729) (lf 1958065) (lf 136353804124246)) (node (node (lf 3422904355) (lf 6272640657369000624136) (lf 3422904355) (lf 3422904355)) (lf 48933972254741) (lf 2105569) (lf 123156845821996)) (node (node (lf 12819226795) (lf 882787995705966614) (lf 12819226795) (lf 12819226795)) (lf 6510321741) (lf 3391829) (lf 125358553464916)))) (node (node (node (node (lf 1161964990027153412) (lf 8633995070778330677320) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12282388627) (lf 104465953177636) (lf 12282388627) (lf 12282388627)) (lf 123160269340830) (lf 3457383)) (node (node (lf 5436088337) (lf 1130514567077117972) (lf 5436088337) (lf 5436088337)) (lf 55530505183301) (lf 59930564976683) (lf 123157516910646)) (node (node (lf 990879889489084556) (lf 138002266783818) (lf 990879889489084556) (lf 990879889489084556)) (lf 44535388872717) (lf 958549) (lf 8633895967397272535068)) (node (node (lf 3288637449) (lf 7969903241739952013320) (lf 3288637449) (lf 3288637449)) (lf 14967054551) (lf 3244303) (lf 8634112148975479734316))) (node (node (node (lf 4630814725) (lf 8634085144969901506636) (lf 4630814725) (lf 4630814725)) (node (lf 9076653868811560468630) (lf 101166210482214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1153045214564942040) (lf 3506553)) (node (node (lf 14161191059) (lf 1130491477735243802) (lf 14161191059) (lf 14161191059)) (lf 125907840311429) (lf 7315742765) (lf 117660629778496)) (node (node (lf 12819112095) (lf 1130534361910591562) (lf 12819112095) (lf 12819112095)) (lf 7449747535) (lf 2039929) (lf 8486421093999130017820)) (node (node (lf 1417261) (lf 720652911562194956) (lf 1417261) (lf 1417261)) (lf 66526426865737) (lf 3277089) (lf 8412634131997808754742))) (node (node (node (lf 1155085) (lf 1130480481410842632) (lf 1155085) (lf 1155085)) (node (lf 105565935485086) (lf 7969849220534656024624) (lf 105565935485086) (lf 105565935485086)) (lf 15504007331) (lf 3539327)) (node (node (lf 1252047979033059346) (lf 1130514567882424352) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 126458200178882) (lf 61030076833871) (lf 128656551526476)) (node (node (lf 123708011454623) (lf 5903624711100845686792) (lf 123708011454623) (lf 123708011454623)) (lf 1728595) (lf 2105581) (lf 7379517379178834346028)) (node (node (lf 7449485359) (lf 8191327223218675843084) (lf 7449485359) (lf 7449485359)) (lf 6241738779) (lf 3522881) (lf 116561655005256))) (node (node (node (lf 1302673) (lf 1130534357481406472) (lf 1302673) (lf 1302673)) (node (lf 1153027620231119008) (lf 999910174259544138) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1892579) (lf 105564659515436)) (node (node (lf 18143888236557) (lf 1130514568285077542) (lf 18143888236557) (lf 18143888236557)) (lf 1663051) (lf 974947) (lf 136354475212896)) (node (node (lf 15235080355) (lf 747672310303211528) (lf 15235080355) (lf 15235080355)) (lf 102762974726246480931749908) (lf 3187075) (lf 136350985551916)) (node (node (lf 16040583343) (lf 7969714100451206758426) (lf 16040583343) (lf 16040583343)) (lf 6241755165) (lf 3359063) (lf 125358687682646)))) (node (node (node (node (lf 1335443) (lf 8265105225299742343240) (lf 1335443) (lf 1335443)) (node (lf 1458324) (lf 130854232637476) (lf 1458324) (lf 1458324)) (lf 53332690051161) (lf 3285391)) (node (node (lf 11879456909) (lf 1130491477466808342) (lf 11879456909) (lf 11879456909)) (lf 117111478853827) (lf 13355938164705535475786) (lf 1572928)) (node (node (lf 2214846491) (lf 1130511271360757822) (lf 2214846491) (lf 2214846491)) (lf 121509793849541) (lf 8121147479) (lf 116558702215196)) (node (node (lf 58827026571307) (lf 6124985642184786214924) (lf 58827026571307) (lf 58827026571307)) (lf 14967038163) (lf 3178773) (lf 109963377180726))) (node (node (node (lf 10000375941) (lf 9150621000632472748108) (lf 10000375941) (lf 10000375941)) (node (lf 136352328261814) (lf 7969876236634862157862) (lf 136352328261814) (lf 136352328261814)) (lf 1153045214564909216) (lf 3375485)) (node (node (lf 7748434236364146507923) (lf 1130500273828397082) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8412634141899923931268) (lf 1941739) (lf 112163608428616)) (node (node (lf 14966579355) (lf 1130534363252768862) (lf 14966579355) (lf 14966579355)) (lf 1695947) (lf 206716307144792) (lf 8412670146501176623132)) (node (node (lf 26941055082509) (lf 828753600296828940) (lf 26941055082509) (lf 26941055082509)) (lf 136903762043093) (lf 3309863) (lf 8486466144289054965814))) (node (node (node (lf 9887797112474236461060) (lf 1130491476527284232) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 35738356162593) (lf 882809992917844030) (lf 35738356162593) (lf 35738356162593)) (lf 1876069) (lf 105563585773596)) (node (node (lf 100066162565266) (lf 137999849668644) (lf 100066162565266) (lf 100066162565266)) (lf 48933166948361) (lf 16040943847) (lf 125358553464916)) (node (node (lf 864779649745649808) (lf 6125012661583527231496) (lf 864779649745649808) (lf 864779649745649808)) (lf 14430150867) (lf 7986864191) (lf 8412535047308448284716)) (node (node (lf 4228243495) (lf 7969687075554907602964) (lf 4228243495) (lf 4228243495)) (lf 1558297154291384346) (lf 3457353) (lf 128656283091016))) (node (node (node (lf 1695903) (lf 1130494775330652172) (lf 1695903) (lf 1695903)) (lf 5033730115) (lf 1892519) (lf 117659287601196)) (node (node (lf 18143888187405) (lf 1130500274902138922) (lf 18143888187405) (lf 18143888187405)) (lf 7181262915) (lf 2056439) (lf 6715389547731715719196)) (node (node (lf 6778363941) (lf 7969759126551875895304) (lf 6778363941) (lf 6778363941)) (lf 117112149942421) (lf 3260675) (lf 7896125292435443646508)) (node (node (lf 11215908654132681342992) (lf 972878685319921696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14832804045) (lf 3318163) (lf 128657893703776)))) (node (node (node (node (lf 1089541) (lf 8265096220299510841420) (lf 1089541) (lf 1089541)) (node (lf 34638307581975) (lf 999917870841004068) (lf 34638307581975) (lf 34638307581975)) (lf 53332287299617) (lf 3391859)) (node (node (lf 792721505079361672) (lf 1130500273559961622) (lf 792721505079361672) (lf 792721505079361672)) (lf 125908377182403) (lf 131407411765419) (lf 1753174)) (node (node (lf 2080595991) (lf 999903578733396030) (lf 2080595991) (lf 2080595991)) (lf 990904631520952460) (lf 974903) (lf 128653330300956)) (node (node (lf 1342130966160039970) (lf 7453160222693544607756) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 53332287348821) (lf 3277079) (lf 123157516910646))) (node (node (node (lf 1122313) (lf 9150593983432754987092) (lf 1122313) (lf 1122313)) (node (lf 1564735) (lf 7010555475006696325162) (lf 1564735) (lf 1564735)) (lf 7181475939) (lf 3473789)) (node (node (lf 14295408787) (lf 137999044706330) (lf 14295408787) (lf 14295408787)) (lf 15503909065) (lf 1941733) (lf 125357748158536)) (node (node (lf 8191210140627843104918) (lf 630578717038575624) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1958095) (lf 2056427) (lf 8412724189696705167388)) (node (node (lf 129754184655018) (lf 7010555458514021908492) (lf 129754184655018) (lf 129754184655018)) (lf 123709622493385) (lf 3260715) (lf 116561118134336))) (node (node (node (lf 112711552966797) (lf 1130500272620437512) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115691389105) (lf 972885284000301124) (lf 106115691389105) (lf 106115691389105)) (lf 13134604257418382180388) (lf 117658213859356)) (node (node (lf 1946378259) (lf 138001460477988) (lf 1946378259) (lf 1946378259)) (lf 14564270277) (lf 16040911023) (lf 123159664394326)) (node (node (lf 1008911880453062800) (lf 828750301493461000) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 14430134419) (lf 210014640521278) (lf 109962706092076)) (node (node (lf 11879702695) (lf 7010456384819777716246) (lf 11879702695) (lf 11879702695)) (lf 761941) (lf 3490125) (lf 126457528238156))) (node (node (node (lf 1140957193) (lf 1130514566540247052) (lf 1140957193) (lf 1140957193)) (lf 15235326147) (lf 2040039) (lf 128654404042796)) (node (node (lf 86322065875085) (lf 1130525563669954602) (lf 86322065875085) (lf 86322065875085)) (lf 113263389532354) (lf 2056403) (lf 7822194192156302082076)) (node (node (lf 100067236438178) (lf 909828288926007304) (lf 100067236438178) (lf 100067236438178)) (lf 121510330671253) (lf 3178761) (lf 8265096202707324796972)) (node (node (lf 11879686289) (lf 101166210138148) (lf 11879686289) (lf 11879686289)) (lf 1826911) (lf 3473761) (lf 136354743648356))))) (node (node (node (node (node (lf 286725) (lf 8265096213702441074752) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 101166881308708) (lf 1466531) (lf 1466531)) (lf 123710025162959) (lf 3457381)) (node (node (lf 3288473609) (lf 1130491477332590612) (lf 3288473609) (lf 3288473609)) (lf 15235375299) (lf 136354878750920) (lf 112162400469046)) (node (node (lf 121506572181645) (lf 1130525564072607792) (lf 121506572181645) (lf 121506572181645)) (lf 44535388921925) (lf 1126035161941164210) (lf 7527091322972686172188)) (node (node (lf 3288653861) (lf 882780299124572168) (lf 3288653861) (lf 3288653861)) (lf 1761367) (lf 3260685) (lf 9150593961442522431532))) (node (node (node (lf 1409392645) (lf 8412679180088710447180) (lf 1409392645) (lf 1409392645)) (node (lf 105015642742935) (lf 855785095410728998) (lf 105015642742935) (lf 105015642742935)) (lf 123710025212121) (lf 3424633)) (node (node (lf 10134659219) (lf 1130522263792844822) (lf 10134659219) (lf 10134659219)) (lf 125907571875973) (lf 1941613) (lf 2031736)) (node (node (lf 6375858207) (lf 138002265931850) (lf 6375858207) (lf 6375858207)) (lf 1695823) (lf 16577781943) (lf 7822338307344378200092)) (node (node (lf 128654538801323) (lf 7969687071156861091852) (lf 128654538801323) (lf 128654538801323)) (lf 66526426882121) (lf 3178785) (lf 7822320307239519846454))) (node (node (node (lf 109960827576452) (lf 138002266234954) (lf 109960827576452) (lf 109960827576452)) (node (lf 11732417495893667069982) (lf 909828291610361904) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15369789603) (lf 3441023)) (node (node (lf 1237015) (lf 1130496975696117792) (lf 1237015) (lf 1237015)) (lf 126457663258818) (lf 15906480301) (lf 123158993305676)) (node (node (lf 87046201075363972919820304) (lf 630578719991365640) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12396644407632502292496) (lf 2105595) (lf 9150638988642703196188)) (node (node (lf 3288719403) (lf 7969849200743446724620) (lf 3288719403) (lf 3288719403)) (lf 1117012018962530504) (lf 3350935) (lf 128655746220096))) (node (node (node (lf 918828892453707908) (lf 137997836746760) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 141300197695649) (lf 1071964470836330564) (lf 141300197695649) (lf 141300197695649)) (lf 1612353545167495266) (lf 136349911810076)) (node (node (lf 10604470418) (lf 1130500274633703462) (lf 10604470418) (lf 10604470418)) (lf 119310502109321) (lf 1941681) (lf 125359358771296)) (node (node (lf 6644129827) (lf 828753600028393480) (lf 6644129827) (lf 6644129827)) (lf 102762974726248130400632900) (lf 2105537) (lf 125355869110316)) (node (node (lf 16040452267) (lf 909809593470238742) (lf 16040452267) (lf 16040452267)) (lf 6510321693) (lf 3424597) (lf 126458065109076)))) (node (node (node (node (lf 1204357) (lf 7896161336625625464904) (lf 1204357) (lf 1204357)) (node (lf 12416606357) (lf 107764488110116) (lf 12416606357) (lf 12416606357)) (lf 123160269275294) (lf 3391851)) (node (node (lf 5436219409) (lf 1130525562193559572) (lf 5436219409) (lf 5436219409)) (lf 55531042054213) (lf 61030076801067) (lf 125356540198966)) (node (node (lf 990878240020267148) (lf 138003206307928) (lf 990878240020267148) (lf 990878240020267148)) (lf 51132458639373) (lf 2023543) (lf 9150404801462079504412)) (node (node (lf 162730942447624) (lf 8191327221019652587528) (lf 162730942447624) (lf 162730942447624)) (lf 122610110881943) (lf 3260687) (lf 9150620983040286703660))) (node (node (node (lf 9463472261) (lf 9150593979034708475980) (lf 9463472261) (lf 9463472261)) (node (lf 12953526455) (lf 1071957877524906022) (lf 12953526455) (lf 12953526455)) (lf 1013431976714764448) (lf 3539321)) (node (node (lf 10403111059) (lf 137999044345882) (lf 10403111059) (lf 10403111059)) (lf 125908377182341) (lf 7315693645) (lf 123158187999296)) (node (node (lf 14966595743) (lf 138003608223824) (lf 14966595743) (lf 14966595743)) (lf 6375989323) (lf 1693419988264583256) (lf 8633995046589074866204)) (node (node (lf 26941055131685) (lf 7969714092754625363980) (lf 26941055131685) (lf 26941055131685)) (lf 66526963769417) (lf 3293473) (lf 8486421108292781178934))) (node (node (node (lf 24740152582149) (lf 1130484879457419272) (lf 24740152582149) (lf 24740152582149)) (node (lf 105015575691422) (lf 7969876242132420296752) (lf 105015575691422) (lf 105015575691422)) (lf 15772442819) (lf 94568469331996)) (node (node (lf 1252047979033116695) (lf 137999447359520) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1646665) (lf 7449960527) (lf 136353133035596)) (node (node (lf 106113677893777) (lf 7969660047360073564168) (lf 106113677893777) (lf 106113677893777)) (lf 5839167571) (lf 2105565) (lf 7822239236948668891180)) (node (node (lf 3154468903) (lf 8781623033578455236620) (lf 3154468903) (lf 3154468903)) (lf 6375956507) (lf 3547567) (lf 123158724870216))) (node (node (node (lf 1433745) (lf 1130485979237498892) (lf 1433745) (lf 1433745)) (node (lf 1153027620231053472) (lf 8781623067663315697738) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1958119) (lf 109962706092076)) (node (node (lf 33537319477275) (lf 137999850012710) (lf 33537319477275) (lf 33537319477275)) (lf 5167996995) (lf 974931) (lf 128658162139236)) (node (node (lf 12013887651) (lf 7969741112153366380552) (lf 12013887651) (lf 12013887651)) (lf 102762974726248130400518164) (lf 3195139) (lf 7527172396562072010796)) (node (node (lf 8781505959783715651750) (lf 882790193923653658) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101305045) (lf 3359067) (lf 136353804124246)))) (node (node (node (node (lf 1597587) (lf 9150548940839411433544) (lf 1597587) (lf 1597587)) (node (lf 1507476) (lf 972881979022753828) (lf 1507476) (lf 1507476)) (lf 53332690051105) (lf 3342703)) (node (node (lf 10805715081) (lf 137998775910422) (lf 10805715081) (lf 10805715081)) (lf 125907571876035) (lf 13355938164705535475754) (lf 1638472)) (node (node (lf 2214846487) (lf 1130514569895690302) (lf 2214846487) (lf 2214846487)) (lf 112713566560397) (lf 8121147447) (lf 123155772080156)) (node (node (lf 1342097980676988962) (lf 7969660049559096819724) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14967038103) (lf 3162391) (lf 112162400469046))) (node (node (node (lf 13221601413) (lf 9150639015030982262860) (lf 13221601413) (lf 13221601413)) (node (lf 4362575917) (lf 972868784883367974) (lf 4362575917) (lf 4362575917)) (lf 1153045214430691488) (lf 3391869)) (node (node (lf 1220629) (lf 138001058578458) (lf 1220629) (lf 1220629)) (lf 8412670170696942895236) (lf 15906726117) (lf 116561655005256)) (node (node (lf 12819095703) (lf 5460866824533992112136) (lf 12819095703) (lf 12819095703)) (lf 14966972619) (lf 16712130745) (lf 8486457122796149047324)) (node (node (lf 90673421238059478307602444) (lf 7010528436916257636364) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 123709622509769) (lf 3457321) (lf 8486511180285328752694))) (node (node (node (lf 9887797121270329483268) (lf 137997836386312) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1441187619047702576) (lf 972881985465417790) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 13134604257418382426180) (lf 109961632350236)) (node (node (lf 117658348609682) (lf 138000118136868) (lf 117658348609682) (lf 117658348609682)) (lf 48933703852041) (lf 16040943823) (lf 126458065109076)) (node (node (lf 1008894837821505680) (lf 7231817306008113594376) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14295916739) (lf 7449862207) (lf 8633895976193365557292)) (node (node (lf 7449468967) (lf 720657306655916052) (lf 7449468967) (lf 7449468967)) (lf 1558296054108602394) (lf 3490121) (lf 136352864600136))) (node (node (node (lf 1695919) (lf 1130496974353940492) (lf 1695919) (lf 1695919)) (lf 1614019) (lf 16040911015) (lf 123156845821996)) (node (node (lf 51129505521677) (lf 1130507971483648042) (lf 51129505521677) (lf 51129505521677)) (lf 12175328513094859710530) (lf 2023651) (lf 94568469331996)) (node (node (lf 3691372583) (lf 828759097586614280) (lf 3691372583) (lf 3691372583)) (lf 121510599237829) (lf 3318163) (lf 8412634126500250615852)) (node (node (lf 11879702701) (lf 8781532972581023940640) (lf 11879702701) (lf 11879702701)) (lf 14832803997) (lf 3375457) (lf 136354475212896)))) (node (node (node (node (lf 872488965) (lf 8412670172889455689804) (lf 872488965) (lf 872488965)) (node (lf 65425170161687) (lf 1071975465952673828) (lf 65425170161687) (lf 65425170161687)) (lf 12986944728738600517712) (lf 3506547)) (node (node (lf 1204243) (lf 138001058545686) (lf 1204243) (lf 1204243)) (lf 117111747322053) (lf 9224444023324234498250) (lf 1835104)) (node (node (lf 4228112411) (lf 1130525565012131902) (lf 4228112411) (lf 4228112411)) (lf 1062962225558880396) (lf 7986798647) (lf 136349911810076)) (node (node (lf 129204361732267) (lf 675616915288408076) (lf 129204361732267) (lf 129204361732267)) (lf 48934106603593) (lf 3293463) (lf 125356540198966))) (node (node (node (lf 4899086345) (lf 8486511197877514797142) (lf 4899086345) (lf 4899086345)) (node (lf 35738356211759) (lf 7969786166841337839658) (lf 35738356211759) (lf 35738356211759)) (lf 7181492323) (lf 3506557)) (node (node (lf 10537312389) (lf 1130525562596212762) (lf 10537312389) (lf 10537312389)) (lf 14430101699) (lf 1941709) (lf 128656283091016)) (node (node (lf 1318945) (lf 6124949611188743929864) (lf 1318945) (lf 1318945)) (lf 16040845519) (lf 893021) (lf 8486511165991677591580)) (node (node (lf 1062946280693907596) (lf 7969786150348663422988) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 136904298930389) (lf 3391789) (lf 117660629778496))) (node (node (node (lf 774704907479523460) (lf 138001058430984) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 106115691389089) (lf 111063023091786) (lf 106115691389089) (lf 106115691389089)) (lf 15369789637) (lf 123155772080156)) (node (node (lf 1270031589472165906) (lf 138002265882660) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1646789) (lf 1076488969238724782) (lf 125358687682646)) (node (node (lf 1335331) (lf 7969714090555602108424) (lf 1335331) (lf 1335331)) (lf 963886882651390098) (lf 2105593) (lf 112161729380396)) (node (node (lf 12819243183) (lf 8191048005539336503318) (lf 12819243183) (lf 12819243183)) (lf 761933) (lf 3178833) (lf 128656551526476))) (node (node (node (lf 2214731789) (lf 137998105182220) (lf 2214731789) (lf 2214731789)) (lf 1663171) (lf 1892553) (lf 136350985551916)) (node (node (lf 121506572230797) (lf 1130534359763107882) (lf 121506572230797) (lf 121506572230797)) (lf 128656686547147) (lf 2056371) (lf 8264916049926136627228)) (node (node (lf 126455515504802) (lf 972878683709308936) (lf 126455515504802) (lf 126455515504802)) (lf 990910679573217476) (lf 3227913) (lf 8412670155297269645356)) (node (node (lf 12953460881) (lf 972868784883023908) (lf 12953460881) (lf 12953460881)) (lf 6510338135) (lf 3490145) (lf 7822320312737077985344))))) (node (node (node (node (node (lf 286739) (lf 9150539929242110165056) (lf 286739) (lf 286739)) (node (lf 1466515) (lf 855780690384781348) (lf 1466515) (lf 1466515)) (lf 123710025162911) (lf 3506533)) (node (node (lf 5435957257) (lf 1130494775867523092) (lf 5435957257) (lf 5435957257)) (lf 1613893) (lf 1925227) (lf 116560447045686)) (node (node (lf 720662262378037388) (lf 1130534360165761072) (lf 720662262378037388) (lf 720662262378037388)) (lf 44535388921869) (lf 991349) (lf 8264961085922410414108)) (node (node (lf 2617548809) (lf 7969876220142187741192) (lf 2617548809) (lf 2617548809)) (lf 103367511432038939215151126) (lf 3162383) (lf 8634103141776224976940))) (node (node (node (lf 2483134469) (lf 8412724216084984234060) (lf 2483134469) (lf 2483134469)) (node (lf 9076653869361651925158) (lf 882806693175001126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709890961569) (lf 3449251)) (node (node (lf 10403094675) (lf 1130525562327777302) (lf 10403094675) (lf 10403094675)) (lf 125908377247941) (lf 7315742821) (lf 109964048269376)) (node (node (lf 10805829787) (lf 1130522267282505802) (lf 10805829787) (lf 10805829787)) (lf 5436465227) (lf 16577650871) (lf 7896125283639350624284)) (node (node (lf 128654404575394) (lf 720652908609404940) (lf 128654404575394) (lf 128654404575394)) (lf 53332287332425) (lf 3211553) (lf 9150485880549023481910))) (node (node (node (lf 13422895236) (lf 138003608412254) (lf 13422895236) (lf 13422895236)) (node (lf 105565935550638) (lf 972878686393663536) (lf 105565935550638) (lf 105565935550638)) (lf 15772475619) (lf 3473791)) (node (node (lf 1252030385236402194) (lf 1130500274231050272) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 126458200129730) (lf 1957999) (lf 125358016593996)) (node (node (lf 10625756967207516225552) (lf 7969624018563054534664) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 12396644407632502259728) (lf 2056429) (lf 100067101294636)) (node (node (lf 3288719399) (lf 7453367388276404027404) (lf 3288719399) (lf 3288719399)) (lf 1117015867454570696) (lf 3375425) (lf 136352327729216))) (node (node (node (lf 647215) (lf 1130522262853320712) (lf 647215) (lf 647215)) (node (lf 141300197630113) (lf 8191327254005001420868) (lf 141300197630113) (lf 141300197630113)) (lf 13208400242012121219110) (lf 100067101294636)) (node (node (lf 1286173) (lf 138001058676774) (lf 1286173) (lf 1286173)) (lf 13490495625) (lf 2105521) (lf 126458870415456)) (node (node (lf 11476983971) (lf 7231871349203642138632) (lf 11476983971) (lf 11476983971)) (lf 102762974726248130400632852) (lf 17248821441) (lf 126455380754476)) (node (node (lf 12819226791) (lf 720660605190799386) (lf 12819226791) (lf 12819226791)) (lf 6241820749) (lf 3473749) (lf 128657088397396)))) (node (node (node (node (lf 1335429) (lf 8265096218100487585864) (lf 1335429) (lf 1335429)) (node (lf 1507506) (lf 111063023042596) (lf 1507506) (lf 1507506)) (lf 122609909481630) (lf 3441003)) (node (node (lf 9731940489) (lf 1130534358286712852) (lf 9731940489) (lf 9731940489)) (lf 55531042086981) (lf 61030076604459) (lf 128655075131446)) (node (node (lf 990879889489035404) (lf 138003608961118) (lf 990879889489035404) (lf 990879889489035404)) (lf 100344827939109294114947140) (lf 991351) (lf 105563585773596)) (node (node (lf 162730942431240) (lf 8781623031379431981064) (lf 162730942431240) (lf 162730942431240)) (lf 16577667287) (lf 3293455) (lf 9150638997438796218412))) (node (node (node (lf 10000343173) (lf 8486529206778466173004) (lf 10000343173) (lf 10000343173)) (node (lf 16711622839) (lf 855775194034716710) (lf 16711622839) (lf 16711622839)) (lf 9445746397716005191840) (lf 3187075)) (node (node (lf 12013723795) (lf 1130494776270176282) (lf 12013723795) (lf 12013723795)) (lf 8412670172896167502018) (lf 7315693613) (lf 125357211287616)) (node (node (lf 10671579287) (lf 138004682096720) (lf 10671579287) (lf 10671579287)) (lf 7449731147) (lf 206716307161204) (lf 9150503880653881835548)) (node (node (lf 26941055131661) (lf 855760899175383052) (lf 26941055131661) (lf 26941055131661)) (lf 123709622509781) (lf 3326241) (lf 9150503894947532996662))) (node (node (node (lf 42334217805837) (lf 1130485978969063432) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581121) (lf 8191327243009885143088) (lf 1581121) (lf 1581121)) (lf 15772442787) (lf 100066027552796)) (node (node (lf 10256777044239291965458) (lf 1130525562998865952) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 48933703852101) (lf 7449927759) (lf 117661971955796)) (node (node (lf 123708011454621) (lf 7969669054559328321544) (lf 123708011454621) (lf 123708011454621)) (lf 696403) (lf 1941725) (lf 7896026213243641315372)) (node (node (lf 4228243499) (lf 693635708891643924) (lf 4228243499) (lf 4228243499)) (lf 5570650139) (lf 3195205) (lf 125357748158536))) (node (node (node (lf 1695889) (lf 1130488178260787212) (lf 1695889) (lf 1695889)) (node (lf 1153027619828400288) (lf 999917870841004112) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 16040911015) (lf 112161729380396)) (node (node (lf 15944730714125) (lf 1130525563401519142) (lf 15944730714125) (lf 15944730714125)) (lf 7181279307) (lf 811091) (lf 136354743648356)) (node (node (lf 15235113123) (lf 8781397851398063046664) (lf 15235113123) (lf 15235113123)) (lf 119311307530389) (lf 3227907) (lf 8633977040986658373676)) (node (node (lf 1450033) (lf 7231871359099246788634) (lf 1450033) (lf 1450033)) (lf 15101305037) (lf 3391835) (lf 125359358771296)))) (node (node (node (node (lf 1597603) (lf 9150593976835685220424) (lf 1597603) (lf 1597603)) (node (lf 1499191) (lf 972885277557686308) (lf 1499191) (lf 1499191)) (lf 53332689952801) (lf 3482023)) (node (node (lf 11879456905) (lf 1130494776001740822) (lf 11879456905) (lf 11879456905)) (lf 117111747289283) (lf 13355929156955920744490) (lf 1671244)) (node (node (lf 4228128799) (lf 138001460625470) (lf 4228128799) (lf 4228128799)) (lf 121509793800333) (lf 974951) (lf 125354795368476)) (node (node (lf 10994736874783114616866) (lf 5682272791614206427148) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9076798002144061571222) (lf 3211543) (lf 116560447045686))) (node (node (node (lf 13221666949) (lf 8265105231896812109908) (lf 13221666949) (lf 13221666949)) (node (lf 4362575901) (lf 8191327237512327004198) (lf 4362575901) (lf 4362575901)) (lf 1859683) (lf 3416479)) (node (node (lf 10182981046450943836164) (lf 1130507970409906202) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8412670172896167501956) (lf 15906726093) (lf 117661166649416)) (node (node (lf 14966579351) (lf 5682227753418909384712) (lf 14966579351) (lf 14966579351)) (lf 16040714443) (lf 16711884985) (lf 8634031075386093895708)) (node (node (lf 97318390292621) (lf 7231889365801174908940) (lf 97318390292621) (lf 97318390292621)) (lf 136904298930391) (lf 3195179) (lf 8634103147273783115830))) (node (node (node (lf 95118293082253) (lf 1130494775062216712) (lf 95118293082253) (lf 95118293082253)) (node (lf 1441187619047702560) (lf 909834889216999492) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 13134604257418382426148) (lf 112160655638556)) (node (node (lf 117659959222418) (lf 138000520839204) (lf 117659959222418) (lf 117659959222418)) (lf 1477229061658452036) (lf 16040943791) (lf 128657088397396)) (node (node (lf 1008911880453079196) (lf 7969687068957837836296) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 14295916691) (lf 210014640652382) (lf 9150404810258172526636)) (node (node (lf 7449600047) (lf 6125039689778361270292) (lf 7449600047) (lf 7449600047)) (lf 1810525) (lf 3195211) (lf 116561923440716))) (node (node (node (lf 113261375897744) (lf 1130500272888872972) (lf 113261375897744) (lf 113261375897744)) (lf 13624713411) (lf 1892581) (lf 125355869110316)) (node (node (lf 88521223397525) (lf 1130514568553513002) (lf 88521223397525) (lf 88521223397525)) (lf 113813212455107) (lf 2023603) (lf 7084324429206577840156)) (node (node (lf 6912663591) (lf 7969786148149640167432) (lf 6912663591) (lf 6912663591)) (lf 121510599237781) (lf 3514795) (lf 8633995055385167888428)) (node (node (lf 12953460911) (lf 909815091028377632) (lf 12953460911) (lf 12953460911)) (lf 14832738461) (lf 3408225) (lf 126459138850916)))) (node (node (node (node (lf 1409359877) (lf 8486457149184428113996) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091751) (lf 828755801064947750) (lf 105015777091751) (lf 105015777091751)) (lf 12986944728738600517664) (lf 3252619)) (node (node (lf 1543675923) (lf 1130507970141470742) (lf 1543675923) (lf 1543675923)) (lf 125907840344261) (lf 9224444023324234498218) (lf 1867876)) (node (node (lf 6375596059) (lf 1130534361105285182) (lf 6375596059) (lf 6375596059)) (lf 1062970472097464460) (lf 16712130775) (lf 8265006121918684200988)) (node (node (lf 129204227498147) (lf 693631310845132812) (lf 129204227498147) (lf 129204227498147)) (lf 66526426882133) (lf 3195163) (lf 126456051843126))) (node (node (node (lf 1188989885118226436) (lf 9150593984532266614870) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 4362592311) (lf 972878685991010346) (lf 4362592311) (lf 4362592311)) (lf 15504023779) (lf 3359103)) (node (node (lf 14295474325) (lf 1130534358689366042) (lf 14295474325) (lf 14295474325)) (lf 15503909059) (lf 1941677) (lf 136352864600136)) (node (node (lf 53330676293661) (lf 828739306377019400) (lf 53330676293661) (lf 53330676293661)) (lf 44535523156041) (lf 892989) (lf 9150593952646429409308)) (node (node (lf 129753983303820) (lf 882806691430170636) (lf 129753983303820) (lf 129753983303820)) (lf 136904298930377) (lf 3309873) (lf 123158187999296))) (node (node (node (lf 918820095555379332) (lf 1130507969201946632) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106115691323553) (lf 118759604551760) (lf 106115691323553) (lf 106115691323553)) (lf 15906676933) (lf 125354795368476)) (node (node (lf 86871888846994) (lf 138003608223780) (lf 86871888846994) (lf 86871888846994)) (lf 13490495625) (lf 1958125) (lf 126458199326806)) (node (node (lf 2885984291) (lf 101164196855816) (lf 2885984291) (lf 2885984291)) (lf 51132995625029) (lf 17249018081) (lf 116559775957036)) (node (node (lf 16040468655) (lf 8191210135125922136086) (lf 16040468655) (lf 16040468655)) (lf 761885) (lf 3211601) (lf 136353133035596))) (node (node (node (lf 3288473613) (lf 1130525561656688652) (lf 3288473613) (lf 3288473613)) (lf 1728707) (lf 2040037) (lf 1490998)) (node (node (lf 88521223348365) (lf 1130507971886301232) (lf 88521223348365) (lf 88521223348365)) (lf 128656552321218) (lf 1859795) (lf 8412490002516081475612)) (node (node (lf 126456052375714) (lf 1071957875511640072) (lf 126456052375714) (lf 126456052375714)) (lf 990910679573217428) (lf 3178765) (lf 8634031084182186917932)) (node (node (lf 864788446912544912) (lf 101166478606372) (lf 864788446912544912) (lf 864788446912544912)) (lf 794719) (lf 3514795) (lf 8265042170506912530496))))) (node (node (node (node (node (lf 548899) (lf 9150593972437638709312) (lf 548899) (lf 548899)) (node (lf 12282388643) (lf 972874282441244708) (lf 12282388643) (lf 12282388643)) (lf 123160269340878) (lf 3424615)) (node (node (lf 3288604689) (lf 1130507970007253012) (lf 3288604689) (lf 3288604689)) (lf 46734412161093) (lf 61030211084331) (lf 117659958689846)) (node (node (lf 990879889489084564) (lf 138001461477438) (lf 990879889489084564) (lf 990879889489084564)) (lf 42336231399437) (lf 958565) (lf 8486322014807327686684)) (node (node (lf 3288653833) (lf 909801896888844296) (lf 3288653833) (lf 3288653833)) (lf 14564384979) (lf 3211535) (lf 9150611975841031946284))) (node (node (node (lf 4630683653) (lf 8486511192379956658252) (lf 4630683653) (lf 4630683653)) (node (lf 9076626847213796245654) (lf 909828290939273254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 141302345441441) (lf 3473785)) (node (node (lf 12013707411) (lf 1130534358420930582) (lf 12013707411) (lf 12013707411)) (lf 117111747289221) (lf 7315742797) (lf 116561118134336)) (node (node (lf 10805829783) (lf 1130525565817438282) (lf 10805829783) (lf 10805829783)) (lf 6376005711) (lf 1117028512710705334) (lf 8412634117704157593628)) (node (node (lf 128654538793122) (lf 6125039685380314759180) (lf 128654538793122) (lf 128654538793122)) (lf 66526963769429) (lf 3244321) (lf 7822338321638029361206))) (node (node (node (lf 13422952585) (lf 138004682154094) (lf 13422952585) (lf 13422952585)) (node (lf 105565935550622) (lf 1071957878195994672) (lf 105565935550622) (lf 105565935550622)) (lf 15504007363) (lf 3506559)) (node (node (lf 1252047977422446610) (lf 1130507970812559392) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 126458200178888) (lf 7449960551) (lf 126457528238156)) (node (node (lf 106113677910173) (lf 5682263782215928414216) (lf 106113677910173) (lf 106113677910173)) (lf 12396644407632368042000) (lf 2056413) (lf 7084369473998944649260)) (node (node (lf 4228259887) (lf 8781532961585907662860) (lf 4228259887) (lf 4228259887)) (lf 1117015867454554312) (lf 3440961) (lf 112163608428616))) (node (node (node (lf 1216014783430770704) (lf 1130525561388253192) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1153027620231119024) (lf 8781650085962545086532) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1612353544697692198) (lf 1409068)) (node (node (lf 18143888236565) (lf 1130507971215212582) (lf 18143888236565) (lf 18143888236565)) (lf 14564270217) (lf 140753462198448) (lf 128657893703776)) (node (node (lf 12013854883) (lf 7453232278088559411208) (lf 12013854883) (lf 12013854883)) (lf 102762974708232082422267924) (lf 3162371) (lf 128654404042796)) (node (node (lf 16040452263) (lf 6125039693076896153626) (lf 16040452263) (lf 16040452263)) (lf 6241820701) (lf 3490133) (lf 136353669906516)))) (node (node (node (node (lf 1597573) (lf 9150539933640156676168) (lf 1597573) (lf 1597573)) (node (lf 12349489300) (lf 118759604551716) (lf 12349489300) (lf 12349489300)) (lf 1843297) (lf 3457387)) (node (node (lf 10805715085) (lf 1130488178931875862) (lf 10805715085) (lf 10805715085)) (lf 97926681079912863791333380) (lf 58830516477995) (lf 136351656640566)) (node (node (lf 1302559) (lf 138004682702958) (lf 1302559) (lf 1302559)) (lf 100344827939109294114897932) (lf 8121147495) (lf 112160655638556)) (node (node (lf 1400875) (lf 666609713080860684) (lf 1400875) (lf 1400875)) (lf 14564384919) (lf 3326223) (lf 105565330604086))) (node (node (node (lf 13221568645) (lf 8634103159368411021388) (lf 13221568645) (lf 13221568645)) (node (lf 16711688377) (lf 882796791798988838) (lf 16711688377) (lf 16711688377)) (lf 1153045214564941984) (lf 3219847)) (node (node (lf 12013756563) (lf 1130496975293464602) (lf 12013756563) (lf 12013756563)) (lf 7822338331541218279556) (lf 7315497005) (lf 128655746220096)) (node (node (lf 12819095707) (lf 1130534362850115672) (lf 12819095707) (lf 12819095707)) (lf 7449862223) (lf 1693419988264583256) (lf 8265096193911231774748)) (node (node (lf 24741897609229) (lf 972854491231846412) (lf 24741897609229) (lf 24741897609229)) (lf 119311441764553) (lf 3260711) (lf 8412670160794827784246))) (node (node (node (lf 9887652997286160605188) (lf 1130488177992351752) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 35738356260897) (lf 8781623053369664536624) (lf 35738356260897) (lf 35738356260897)) (lf 8634112179769926238370) (lf 1277980)) (node (node (lf 118209782145171) (lf 1130534359092019232) (lf 118209782145171) (lf 118209782145171)) (lf 44535120437257) (lf 13503516619794991923246) (lf 123159530176596)) (node (node (lf 123708011454609) (lf 5903651732698609958920) (lf 123708011454609) (lf 123708011454609)) (lf 712787) (lf 140754267504860) (lf 8264961094718503436332)) (node (node (lf 7449468971) (lf 6125012668180596998164) (lf 7449468971) (lf 7449468971)) (lf 1558297154291384394) (lf 3408201) (lf 126457259802696))) (node (node (node (lf 1433759) (lf 1130491476795719692) (lf 1433759) (lf 1433759)) (lf 1597507) (lf 2023655) (lf 116559775957036)) (node (node (lf 33537051025421) (lf 1130534359494672422) (lf 33537051025421) (lf 33537051025421)) (lf 7181295691) (lf 13651122103079349665842) (lf 136355146301546)) (node (node (lf 1017911383730471075) (lf 828755799051681800) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 121510330785941) (lf 3252619) (lf 7822338316140471222316)) (node (node (lf 4362477613) (lf 8191210137324945391642) (lf 4362477613) (lf 4362477613)) (lf 15101304989) (lf 3440987) (lf 126458870415456)))) (node (node (node (node (lf 106663500726404) (lf 9150620998433449492552) (lf 106663500726404) (lf 106663500726404)) (node (lf 34638307680279) (lf 118753162035236) (lf 34638307680279) (lf 34638307680279)) (lf 53332555800609) (lf 3359091)) (node (node (lf 11879587985) (lf 1130496975025029142) (lf 11879587985) (lf 11879587985)) (lf 125907840311491) (lf 131407411962027) (lf 1736788)) (node (node (lf 6375612447) (lf 1130522266477199422) (lf 6375612447) (lf 6375612447)) (lf 1062970472097464516) (lf 974935) (lf 126454307012636)) (node (node (lf 1342130966160048171) (lf 7231799293808627335180) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 1777753) (lf 3227927) (lf 117659958689846))) (node (node (node (lf 882786900221427845) (lf 9150548947436481200212) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 4094009373) (lf 828759099868315690) (lf 4094009373) (lf 4094009373)) (lf 6913040483) (lf 3441021)) (node (node (lf 10537312403) (lf 1130514567479771162) (lf 10537312403) (lf 10537312403)) (lf 14430052547) (lf 15906726061) (lf 123158724870216)) (node (node (lf 14966841503) (lf 5903588682303826657288) (lf 14966841503) (lf 14966841503)) (lf 1827023) (lf 1153058410315055288) (lf 9150539909450900865052)) (node (node (lf 130304007577741) (lf 7969759128750899150860) (lf 130304007577741) (lf 130304007577741)) (lf 136903762043081) (lf 3244331) (lf 112163071557696))) (node (node (node (lf 112710479093893) (lf 1130496974085505032) (lf 112710479093893) (lf 112710479093893)) (node (lf 1441187618913386528) (lf 107764488208452) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 13134604253569890156580) (lf 116558702215196)) (node (node (lf 1269787) (lf 16845832228) (lf 1269787) (lf 1269787)) (lf 1477229061188648968) (lf 16040911055) (lf 136353669906516)) (node (node (lf 1008911880453079184) (lf 6125039683181291503624) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14430134467) (lf 210014640652350) (lf 105564659515436)) (node (node (lf 11879702699) (lf 7969714097152671875092) (lf 11879702699) (lf 11879702699)) (lf 794717) (lf 3457357) (lf 123158993305676))) (node (node (node (lf 1187857) (lf 1130507969470382092) (lf 1187857) (lf 1187857)) (lf 14161584323) (lf 15504023753) (lf 126455380754476)) (node (node (lf 88521223397517) (lf 138000118448170) (lf 88521223397517) (lf 88521223397517)) (lf 129206375243971) (lf 2056419) (lf 7527046286976412385308)) (node (node (lf 10847144912193109418018) (lf 855785093397463048) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 119311307415701) (lf 3383707) (lf 9150503889449974857772)) (node (node (lf 12953460909) (lf 8191327234213792120864) (lf 12953460909) (lf 12953460909)) (lf 1008927826794610844) (lf 3440993) (lf 128658162139236)))) (node (node (node (node (lf 2483101701) (lf 8634031101774372962380) (lf 2483101701) (lf 2483101701)) (node (lf 105015777091735) (lf 828759099599880230) (lf 105015777091735) (lf 105015777091735)) (lf 12986944728738600452128) (lf 3375481)) (node (node (lf 1812111379) (lf 1130514567211335702) (lf 1812111379) (lf 1812111379)) (lf 125908377215173) (lf 9224444023324234301610) (lf 1884262)) (node (node (lf 4228112407) (lf 1130514570298343492) (lf 4228112407) (lf 4228112407)) (lf 8707854107422429315212) (lf 16712130743) (lf 8486367050803601473564)) (node (node (lf 95669055742114) (lf 6125012663782550487052) (lf 95669055742114) (lf 95669055742114)) (lf 53332287348809) (lf 3244315) (lf 128655075131446))) (node (node (node (lf 9664798852) (lf 9150612004428334268512) (lf 9664798852) (lf 9664798852)) (node (lf 4362592303) (lf 8781505956480817807402) (lf 4362592303) (lf 4362592303)) (lf 15772459235) (lf 3383707)) (node (node (lf 14295408773) (lf 137999446999072) (lf 14295408773) (lf 14295408773)) (lf 15503909071) (lf 15906676941) (lf 116561923440716)) (node (node (lf 10625612834976808796176) (lf 7231754255613330292744) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 53331750395977) (lf 761917) (lf 8634103132980131954716)) (node (node (lf 129754184654988) (lf 909828289194442764) (lf 129754184654988) (lf 129754184654988)) (lf 1008925627905638600) (lf 3244351) (lf 125357211287616))) (node (node (node (lf 918828891648401540) (lf 1130511267736879112) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106115288670369) (lf 122058139484240) (lf 106115288670369) (lf 106115288670369)) (lf 129757741859012) (lf 126454307012636)) (node (node (lf 10604478619) (lf 138004682096676) (lf 10604478619) (lf 10604478619)) (lf 1777865) (lf 2105583) (lf 128657222615126)) (node (node (lf 2886000675) (lf 972852292208590856) (lf 2886000675) (lf 2886000675)) (lf 51133264076869) (lf 17249018049) (lf 117659287601196)) (node (node (lf 11745452199) (lf 7453367393773962166294) (lf 11745452199) (lf 11745452199)) (lf 6510321749) (lf 3342673) (lf 123159530176596))) (node (node (node (lf 5435957261) (lf 1130534357749841932) (lf 5435957261) (lf 5435957261)) (lf 1859779) (lf 1876169) (lf 105565330604086)) (node (node (lf 121506840682645) (lf 1130514568956166192) (lf 121506840682645) (lf 121506840682645)) (lf 128656686538946) (lf 1859763) (lf 8633850931400998748188)) (node (node (lf 126456052433063) (lf 7969849198544423469064) (lf 126456052433063) (lf 126456052433063)) (lf 972894631594852500) (lf 3195149) (lf 8412679162496524402732)) (node (node (lf 1466419) (lf 855777391849848868) (lf 1466419) (lf 1466419)) (lf 6510338135) (lf 3391845) (lf 9150485886046581620800))))))
set_option maxRecDepth 524288 in
private def p19789 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x161c2d28067047604fa5f0cbc3170a01c40378539166a23a424688ef17bf11ac26d4bdd8036007443880f911092d5e29c8b5695c70cbc5ea8ae297b7075447d4bd98a722abc46d4bd7842a01bc5be4b93815604c4452812f113a2f0c44a8b9317ab01c40378bd38a7211b623684da97a3020459988c497872f0c0c38bcf830a23525e6c32f15c52f2e55788c8979316a42cc810f018a032c04d83fb01c203940a04bc3830a04c45e188dd0aa62f1e27088de978b020404288ca977b043c5de4bc3825e23625dec0c5027e026c5de4ae780ce2b9c0a24bc1835207f25dfc18511252ef607280e097770cac0334bb991fa086444c4b09821e01a40378545037a22fc58481fc96cf076c5b3421f843e2e0a193c415064d028e0518aea976707045db88e1039e2eca5dbc539036a068a5dacb3f176713844774a8b964e019a1a2c62f0b0e019a193c32700ce0d145458584825b020403c88c1025a21c25d8c09f013a22b40558894975f01e4027803d168b2d142c04bad814203125d5c3d7069e0fec1e84ba9825e076c1244b7f8a0a2dfa5d3c23303de095a5d2c5450a722e8e0df81bd1743075c0d34b9f8a722e52587c081022604fc0628b0f0b4d2e7630885b8973706144554b9984ba22c22e3c6230b8d2e5e2a3810b16422d025cac16503be069a5c9c553114d2e460ec8178971f14b45c6c5410c4218d431945b38c2a16ca5c5c00b00562e2608680e0970f01a458945758aea179a5c2c5390d412e0e12c8244970313ec1084b7f8a1a14b25b0c4fb16c12df6238817e8bdb18d42f646238c4a188a2c6c58d00cd2dee45a80ab11392de644d8b77815622ca297c5050a1a14bc1a683d90c420d942f0c6350bc12dd604a8b1296e7069c4794b6d8a722db25b8c55311752dbe12c88b296db08f43cf4b6b829a09aa28bc51707fe15625b4c913065a24725b2c53916c92d9e097824a96cb06940d1801100de038a096c12501ed02ae09680aa96c7006c00e8877110e03e605280f901c12d865a9820e96bf22bc24688b696bb151427344098812213a5adc1c3038a23825acc18911a12d5e1958b3c96ab039c3254b53814a2bd2572c06915c92bae0998aea96a32324089889e96632cc4447811111212d3e08788c30222044c45780ab112d13362c585af00ce13340bb4aff832a019c57f85b4969b14e455788f49697031444b4b49810601f44244b478306061c4294b458c3a15ea5a1c539155e21825a0c08d007d2cfe29c832d167b2abc4744b3b80ce2a9c0664b398116019a59bc07104952cd629c8aae9667021c04188509663044c08c88a88adf13ec27881290ade089c1254b178a722c5a318c4ef0a8218c430b4b2f872624aa596c39310f92cae0a6826c87270cdc1c94b29822203a40338051164f1614316857c964b00ac02d4b2380822c862a3802b005a042a58fc011034d2c760f081a6963703dc46243938726103258cc59701892c5e55788b68b7b02842de4b158a8a150c2734b13805a00fa588caa700cd16f62de8066961f18742cb4aa78b2e18742c445bd8b162a9c06245738ae616f2586cb0d117604844474b0d823204744524b0b891a227a584c24d027d2c1e12c821d04892c161268215048903de07b80de960715140de4b018a8a06fa57fc62f0b0d097609481db04ba092257ec5a302812bee1248075049a0c8c09f806715cf2b9c2d14af980d207f22b7c12904b609222b4c0a100ce16142c485690ade168c2cb814115ef0fec0634af5825e038a578c0a301a1243e5788af7121e08ac57a824a95ef2bc41248af583ca076c47789050306237a579c53915d12bc629c8137025e24c445e8aef87962b82576c02b007d182e31a860a95d7087c0684ae983c2068a171c2e3008902ae05580e295cf18b42c24ae58062016a571c53906562b86557892895bf01a456ec06b049529e6286855714f214aa123c273048d2b6e2a384f9053e0dea56cc337081929ee2868a7a848f13e427882c3058a0cdc1ca4245848e01bc1224ad78a7207a426d807104912b5614d8ad387e20dea568c3b10a6d18f60b381690a0515d62ba86288aef187c2bb863d0a1a1562566c201041d147e28f8acc959f147c2ad8acd845a14da2e2c5c5159715dc31e8ac8958b0d441d88ac4959314642ac4ac786a20fcc562c0bd06f92b0e20d85e10c6a17d2560c4bb0a9d178e31285e28bd717ac31f861e957f025c0fe45e98c7e17a255ec1fb03ea01d255dc0110026113a55cc1e1033d2ade2958ab58836188c31285f69567002c00982ae9563152c1f6815502a604a41334a8984f62a22557c33104f60bfa556c4690a052aae036807102a52aa6161852105812a9e3088598954b0cc4551c2c308d22a8623785028c03150430086250c6d2a7e19882c0953b14e44338a9b86660bfa54cc535078d2a5e19d8074952b02a41ad4a9387da0c72548c4f309fa0e521a1c3250685107e1fe841e951f024c01f415987da0c820aac15900d20552546c2e500852a2e31685da95130cc417c440990c20f2c4334407881201c42034a8787ea153a318c63f0c612a16282852d08aa2a0e31085ff8c6a17fa540c4f914ff130c53ec3ed0a9d29ee296855714f3187c53bc63f0c7929d628283ab0a6129ce28285130a5d0d561a98355002d29c61eb83fb069e0f3a537c39f067e0b52295c5050a55) (ReplayFast.packedGroup 6 0x161c31785b511a22e0c498888b919a2abc07380e9124e222c43e848d15ca06a40cb4b838c322dce1e5855315c314e457046198a72246c557861896c72d345acc3cb11f12d5e47981cf12392c1609f8b051759237e0c9819702ba237c2468bd8967b239447d489386ee0f1a096c89710d6224c572815d02592c660bf81fd042a09341214b1782c605842578630962300e45cf800116132e145af88bc960f000401c8b9f115e043c09a8141112d2bbe0e68bda91bb08540bc42d9960e2432003c1cd000e0bc40cc421b865a14e416c832f11b9085e10d82170c612b8e14b845e91cb154c47c48dd82562f8a46bc58500cd234e128875691a32f5401c48bf97d2071c479488f8a722f7a442c4e1116100e6038853900de2f7c01c45838b06074c0ea88e68b0723bc0e8891c807300e4477818511bd133629c8aee8073160c01c84cd11d9220e2468be2809322b40c388b08073000402480391159012629c804902662abc2a986198796244a2dfc2c905860b7c1ca40498092160c4528001111e2cd42d2c3cb113d160e0248135177e225216cc539065a2f2a11dc12b026e231a024c2d904760124061806f030a23642b788be8b0302f41c045678c6a186427742d98476030c27d84f1047208a416c44cd830a2372239c8bb025622a216cc2190cf908ee02488c1025623b400088ad0a720f2c59e404984760b640248473099a08545c188e4899b08ec16c8049026e23b400088ad0102043c5d685930c5a168c0a2841511d511ce038806f0a722f7c58a4049826e012423984cd0b5218442c58081021e061c0b9890300ce0cac59a88fe899b11cc040810f028a04dc0c38903082a2402239c049042a2e0c0c288d68093061c024818511aa096446b42d98102000408782d908e622d45d685930c5a13242bc8567007911ce08782d908e6061c11d81d1099a16045d685970c3a16fc1214581800214e403781a3170a22c445784e1117a123458b44cd88e60b6409d8543009207dc135447385b204ec0618001027208ec087806f115a239c5d684cd0b2e21c430e85bf0b0623840e6824285b304ec0618001027208ec040806f05b222b426688710b020394073888515ca160c2d284730d2116962a281b88b072edc5ac88e28b0300044568081021e0502266c001115a020408780e9028111ce087814101ce22140fb8ae4828302840a080da8477093411d8215048a11cc16cc2190992133416c8567803e236216cc001116a028409d80c30272020408780710a8e150c29c803d0af218b42b385930012031c137838305fe101c489843304e2244416c82c0899b01bc29c815b02be2dca264c13b0186000409c891505a613241658071059e244413982c089930e2448b41418b3e167430e862f0b2e169406381410706103c2034473849a08ec10a8245047a239a11dc24d01020004087806900de01244568bad0b26166431686110afa162c11d806711a2007c0c488e303fa2ecc0d484c910e108ee5ab88ed026e239c1288bb511c501260008b9b030e2f3c0878bad0b3218442c9862d0afa012411d808100d201bc0c281fd0352133423981d3178d1336037853902b6000c0d38873099303a40274473821e16bc038806f0a7205dc23084db099a237a11dc10f175a166430885b900d201bc0af81cb03fa04b60d4819280930204087806900de00e45d685990c22162c2d785b9030e061446a8bb703fa06a4469815f039613840ca806702ee132446f403997360006087806f0a7204bc098812517862e4c11d8001025a239c47688c117ba2f844708b65034e06a400880e101ca00e412888e317922edc30888710b06013a01ccbdd025a04fc58785a917621844442858301f2013c438400197ca2b8c5cf823b17260494097810f007223cc461808108e6019c2c480490c3a000458c4473973e01c4037853903aa11b447d4049972604945cf88c3010204bc4798be50476043c034806f0b0a1624316861d0afa168c2cb80c5177a026c126825101c223c407281fd110606a40274039961208ec5c9812f021e00e40008b63018a07345884039961208ec5c9812f021e01bc01c80e10022026c06285990c22162c03381cd039e05ec239891c8073049401c804917a204bc0248be901ca2f9411d8b93024a043c03385850b12220c316861d0b02168c2cb81ad01962f9c4624be9839a070c47e404981ca2f94097810f00e201bc29c80491612220c03381cd039e11b448e488384762e4c092810f0b0a1624316861d0b46165c06280cb013a220c5f3c3ff0281220e43780f911052c260928bc4809303945cf8b85024a043c02480790b0206440d780670b0a18b42d18b088b0301e411d8b93025e043c038804f175e16042bf82cb0c3a18bc2cb85870196019c1c181cd039e247423982c697cb2e7c11d8b93024a04c4097810f00d201bc48d88cd11f202040e68be500ce16142c4862d0c3a15f42d18597177a031412682510136000404e890301c2222c0fe80e501f206a4027887c97cb04c429c8bd797ae2f8e557892697af01c40378539065a11b4498423b847604c410a8bc311da2e7c47c8b8500e201bc29c8179002a2f5417f8931091a249a11dcbc3024a04bc087806f0a722f5c09688e711822d5c5ee8be111c22d940d381a90022038446880e5047618bc2bf804f10e22edc0c488e28477)) (q (ReplayFast.packedGroup 6 0x401c8077010601e4042890101960cdc0ad8b3502c50bce10c848d0f3d058e11c83f909f613c429c8923165e05844758229043213843cf848d1259056e0ec8074819721ec09688f6800b16742da85d5000900e629c8aaf0196046c06c800100720c8c206838302b60e4c44f80a1018e166430885b902c6065c49483291245058e0e688e902be066426581871252138447f415b80720bbc5c240398196073408d80d90002019c2c385890c5e18742ce85b50baa165c0ad800507260cdc01c889e82b7032c0e6811b00ce162430e859701b2000419b840d0706056c0cb888302c6001c1c9889e832f14e42bd415b80020cdc206838302b60284063416381b2000419b840b081e10341c180cb039a046c03385890c3a165c2c3862f0b6a161431685db07f2220c0af819905da001c1a18161965e22820adc393114d001e08d815a800b073408d83cd0792001c24682f30332065c257800502ba058c0b0855101b608dc420863085b319042aa41d5867624b2065cb3505b2032c194832d1245032e16c81d50236036400080670b1218742cb80cb173e0e4c19b8039112d032e16c80d90afa211406c811b03aa019c2c4861d0b2e032c441c00107260cdc44a8039881a028401c40cb83aa019c2c4861d0b2e08e4000888300e610341c18393030e2ee40658898910700042a385430a8a14e40d181bf066e103420580750712023c219484581b200040eb85a58a8e150c19b840d081601d41c48097086515f60ea811b000223841c983370afa225a16cc0d905b224a409c88fb173e23bc11c8583023600041c98337114e15f620680a104320e0c59d42d98a720cec16c857b83ce11b216cc33b09c20b642b5c8e1030e23c2264c1c703a2238a175c33b081a0e0c08d839305b223840ad889685b314e40f18bde82b7028410c8b3a81b314e4557857b01b20214495412d83ae2eda06cc4c90af6249c06c891b025a23b416c8b14825b15ec0ad800103b6211412440d9899215ec498832d0236075403385870c5e16742da85d501b22e7c47c848d025a066400280da81b313242bd8931065a046c0ea80670b0e18bc2da88ed01b223e4246815f033103662bd88ed099224c4196811b03aa019c06c815b830e240a06cc5870c5e15ac2c2862d0afa15ec29c81d7176e068c0d3887d0352056c00d85a5009e0bac06c800890df02040418085122a240412e88ca908f09d404883208af714e4557857a9087243c48e45a58036014a2bdc3cb0b4a210c48981e503b615ea421c3cb0992211a2d2c4c9079624a42d288f5039e2f3408e884300ce020404188c911fe0974441484389920f2c08e80010b1218742cb88471226092c124821510de210c47448838aa6244a437c1871212096447f48478aa624a22d2c3cb173e23a40c288da8993169426481dd03ce240c0c388ec908b0964486484384462eb403245b7810601e443a45a58992079c0ee83cb0a722abc2bd458f8c5a176c1a0457b91fe15e60c388e88ad321e40dd84cd835a234a264c53906722f7a247c1ab0ccd00e61c180c68003234401c812b025200040428915091724b42a9892a828305044944039978a000601c807100de14e40008aaf17a62c42244cb3d11e5086e2c78066800300e45cf810f00e201bc29c8001024e04a40958619042e2d8c5c980670b0e18bc2ce85b50baa2344557800300ca086c11dc0a101b5086e09681418aa6249a096c3dd091a0f2c1e68007032e066417988450aa208dc58b40658b4a2292001c4cd1261000601c810f00e201bc29c8001026e04d4001821700ca2abc5e9821b028204b210dc8a7065a227a10bc217039a073c5e9891c842f2e7c4798bd315dd01960018001026a00e4087807100de14e403385870c5e16742da8aaf17a6019406d80050142066458588a680cb00e45cf8b071185000e000813500062344032812d8436233a032c039173e04b403280d901ca043c03880e701d2085c1968b35113e222443c8ae511b606a400f815d032616dc30e856d0af6165c004803d018e09bc16583830581085e5708139864a24b2096cb4d065a23ea001c001026e00e45cf88d1000603ae5778b568007000409a88d101ca043c034853900ce16142c385890c5a18bc30e85790b4616d42ea859702722abc00188cf04762324003848d05e6065c180804d03520184437400381b20f740728135026e00e45cf810f01d6039c074812d018e2eb41c1834f042a101c20781450912000c243848b091a244c4218216800706645b68003099200f2244c215108e24745708b6d091e122410b412d825a220209cc039173e043c03385890c3a165c0378897175a08545be4001800200e45cf810f16c62e4c441813911a2243c0e780670b0a1624316861d0b46165c4458569114a2c144664569911600e45cf8b630002220c09c88d1121e073c5c9810f0a720f2c55788c90ad2227a445c00100722e7c5c9810f16c6220c09c88d1121e073c03385870c5e16d429c80e5111603940008039173e2e4c0878b63110604e4468890f039e019c2c3862f0b6a14e41e58aaf1192039c074888910f22b940d488de910700e45c98b9f16c6043c29c81330c3207340338b830b0e18bc2ce85b511a2036c002819916e6220c4984b9380e201bc29c8bd3179a2f5a5c1c0e500722e7c5b181330c320734087853900ce) (ReplayFast.packedGroup 6 0xe4c244401f80562d0200ec01d039a072c473401d90de23ca000c001003a00e400f81e50492092c126821504460124042825d16620204199848a8093007400f800103ca092c10e8b61003a007c00081e50496088c5cf8039161a065c0ea401f8a722abc00e80010a7201240718011163a012400080ab003e00745c2809b121e045406280f71602199c064848d035a21e2064c01f0ad5031601c8b85169e12345a8409b803a000405581e90492092c2b7824d042a020419d857a81030004071809b01be0394055803901022c3c09088cc8103224408b88a480732cd4422801d010200040f2824b04462e7c0628039010b2c542a8801c807300e400080e30136037c072801d04960854124824d170a0974042819103ee199a01cc01d0002092401c81d5115e070c45883391579031600e808100020794125821d0492150c06480df01c6026c0ad826d029601d41918067003a00040f2824b042a162430e8597018a007400081e50496087401c8b7882b70004071809b0022037c072801d03ca092c111825d091601b41918afb00ce164444840c9803a020400081e50496087401c88b28103007427d84f101920204055815b01072ea45b38259044d02060418081003a00e45cc88a88193007400084fb09e214e406481c10492092c1268215038a02ac06f80e30ade089c0728011013609640d383c90109071600e80010382092401c88ad038a2dbc45840c9819200745c283cd0996243a1e6c0c9064615ec00e40c9970a007c00e8049019207840f48115121e15ac246857881930004071809b01be0394055801d0492092c2b7824d042a019c2c285890c5a18742d18597027e031444840498092007e00e8039000213ec27881db0492092c12c8b77044d007629c801d019200e400e8b7b116a0004071809b0022007c0ad8b85079a239c5cf88f3016a123442181e70b2616bc090891b032f0cec0cb45af8b22019a2c9c323032d16462c4861d0b2e237406243cd803e0f3400ec539155e007209cc32d02710d8645d88a6822b23fc478848d1209007600e801f1629007619c81970672007c01c8001009202ac06f80e301ca029444781e306c2047c09181150baa22644408897112210341c4801d01ee228c4358161035a0b4c5d74361803e0ce402480ab0002056c071809b09920d8420683830b26225447480c70b3218442c5859100cd164e19c800106c210341c1801f009202ac0ad80e3013613240c388ff1772226459d83251201164600f83250bb50d8600f8339009202ac00080e3002611ac27884f90b7d012601c804882b700040408083163616da05acbe9117e23c200fcb850a72138400f8843016a1234064caaf122502d600f863103ae23ca00fc4e10002151c2a28539003e02d45cf81d90916075417d82ff108e056a05ac539155e13842c1801f170a000444180ab01be038c24580e50026026c05281d7108210341c1888d11861234474889f1112057c1c48219003a249406485930b3218b430885910b5e02d40bb836108c2234c48f48c3815623d444b811f11852236000840d114e223447d88ef023e086400e815f0712234449785930b3218b430885910b5e02d40bb836108c22484469c2db058521060eb80390baa21042ce88c38002038c04d80ab170a0cb424688e1112e086406285990c22162c033808100f2230c07b8872908300e42ea800101c6026c055893111a22f342cc86110b16210403348838072000445e81d503ae16945b84841810201e4441448b8a8e21020eac0391611021644b8b0f1185007e00f808500e600e45c280010a72075419988b91246038c2468011034e23da042c4e10916007e03984e10072000419b85d5010a2e7c577801f119f038c008888b88e205ea2cec5530b39021601c83370baa13842c1808500e6000429c801f0156038c008809b034e2abc1918b85119e019c2c4861d0b2e234424688e91116227a468c8a7111623ba467c32311c2225c10c8067154e2d2a00fc085064601cc01c8b850a7222f45578b5f116e04b40d188ab10da06a4033801f060a2c9c02948bb891a225a445c2190189220e46780f710fd21be0e888e09083037c07180a5108201d2422c0390002020403c8085119621ec07b88b89083024404b810c8c6300e40008539116a23cc58f80e28bab047c09188a5015622ea2c7c0670b1e16122cec53917c5154619c857a88db0ce40cb40cb8b06032c48743c996b6072c4714217881a167420541638236047448d40d98a0a29ea01cc03910de14e40b185d501b215440f2846d1629036610b80d90002058c205840d00720f242a385430b39175610b85d50bb723ac0c389008bab176c06c800102c617522edc631098a00e429c85db155e2da2318c1630072210c2bd85518072245410bc1630aa2065c58a816301b20004206840b0aa2151c2a181d9042e09742cec3890865085e01c81630aa2065c4218329042e16722a8c0d90002058c01c85430a8a154442183290bb6175427345db8b0616722eac40b081a151c27d84f10a86076c12e8249049610cc12c838b044d167606c800102c610341c18039072622742bec0a10232019c55380c68aa3058c27085510af714e40f48bde8aa300e447383cd830e23f21e4c25d12290d0e29c82fe82c70cdc06c40cb8392074c47140778fb6131c3ec403981b2))) (q (q (ReplayFast.packedGroup 6 0x14c04a81d90b0e162c31786110b6a17040c980411781014e5cf88f502ba236a002c00309c2014c0024041812a046c0ec824d03ee090c58c8215008200345c8405383b2014c445400582362e7c075800110d2215c1968005000f18bc2c3804900cd000e0038003115a22c40c188aa800f000c00388e711fa060c46c407d8002026a003c5430006001c5ae4039867201d2003c003000e23a447f818311b5001e0018539000e078c0d3800d007201a403884db00fa010400c407d801a000402088588073151429c81e30346069c0df800d000200e419d8075011a019600c8858807304b45a0801980022d1c42a40078236000c29c800700de01c426d8461003223a447a8039024e04ac44f8065124d00e600088610a7201c403784db00d2150c13588c9019a00e200cc539000e01c403784db00d20064095807d019a021203ec0030281006629c800700e201bc26d8069000613ec278854304d6006409a822900fa0334000885510b22144426825104321e3a066c02b008101f627d84f1000e006409a80cc808311ec02140078006132408d8001000e218447488f502be01040ad88f511fe000443085470a8a06ec43c81ad00fa064c2da862f0b0e019c491831d0eb60cf4184875905ba247a020c00110c223fc2a3854304d623241288039011a00ac08a800110c2151c2a1892708020ff43dd87bd008210b201cc8f511fe15142b440198a86000c1358085003e15140dd8b59025a0f2c46684cd10f9001e0018019000e00e40ad88e311c223ac2a3854503760c744388305035a1d6a01cc007000600642a385430072023401583cb022a23b2003c0030032034c0b0815b000d058e1928b38800f0cec206838307f213242a385450a7206ec18e8163000e240443d81ad0ece0bb43ad4007864a05dc43a808b000e2cb44354177860a1d6c0d681af11a9058e26488f110e623dc03e832505d505860a0815b80562a3a0a0c5470a8a06ec18e8b5902b605041e5892a82b70f2c43e4141860a1d6c0d6812d8796240a069c003003213242a385430072023401580d3022b0cec205840d086601061d9804081a7046c5ac815f022a161c31785b5032606a40694115822a2404465892b010e2eea08ac32500ce022c04488c481a700ac04685470a8a2c9402f8b2305ba0c5a01cc5430a8e13ec2788545063a042401c833b08161034219838b019b08a406940398796045200cc4c90236000442a886310ae2164045832502be019c2c3862f0b6a064c0d58852800714e400c806f021e000c45a88b7115a074401c8b09117a04b40d1832d115621b40d48025019a007403d855308e5033618288b8807307b444240038032000c01c40c9922a244c2a385450a7221dc18e8109060a012e074872a8073000442e84fb170e0842001c01900de000427d84f10a7213842c1800310c223a40a08229113e086401c80cd11e900e64748929021e14e40af879f0aa6132c263892702ee04ac2d885f101021632001c4e10b060064037854709f613c429c81410452000c0958039025a069c0848053000214e442a884d10d22144429884904320cb401280e900f61c241768b288073006400184fb09e2050411484e1007204ac0348aed01a5000e27d84f1028208a4270801900de14e400181a700a60322001cb3d009614e43cf848d0005050600c813509c2032403482e1008d019610c80a103a2057c0bb840100ca16c2069c5470a8a0c7408480c30282086447588c101a621c20a0c8911142034c435411590fa233449580d381d20c1438740c38a721e7c17687928073000406188568033006400080d3109d006600c800101a6217200cc4e1003214e40eb81a3035204b408d80d3000200e443040d3803214e40eb80cd80a6069a01cc00110d20cb401c4053812a014a064c00110d2026e2a9886680a7003401f403980022154431885310920744012830500fe00765458052803300642708b09023604640b183931139006600085470a8600e42708b090136006442e8907003a032410b861881930cdc064401d812a097c0698150803313ec2788229003a14e400c88e9113e24a40af80a104321e7c2a984c7124e05dc19b840d0b620e0c032c5f10b36033200cc4fb09e208a400e80c3012a006403280c3012a0064025840b081a0e0c1c4811511de225459f8005014218bc2ca80c6822b151c2a1853904320d8444d8b6d0f86097c2194065866e012e1e58065043223b200cc5390f3e0bbc1e58361091a0bc405088ef12620cdc0af840d0706001c06685990b2e184430e85710b72167c004819301b6006402581a901ca016c43f40c58e0208f438640c3800214e442a884d05e621a204dc4e1161200e400e88f311ea238444b88fb065a239419b840d0706001c19b840d0712102c0008857012a151c2a1854511ee10cc03f88730056026c5468316813700ac04a805d01fa2e5a042c001081100e62a38543018a02541c98039013602141c7842902ad00e601c84e116120e4c00e861907262c2408a859d0726030c19683cb000a2334317858700ce02240b041158726000a042c4fb09e20212069cb21007d03260648323003a0f2c48d8931119a24ac0448345000903260a08912818b00041c98408810b097c112808501a1026e069808580162a3a040c92301122322024c00110a20224431403989c2) (ReplayFast.packedGroup 6 0x5b428145d594e20e841fd85ed0bea10722e9c27311a5174609480748b9b025c09580748b9729641678a5c8b93075c0d084b10229170e54182ee8477046411d45c183b607f22dfc1e100e916ee5578a890b7312d409f45b783ca05e22dac0af01c516c629185028b5f117c25f84c100c516a619b82c68b170cc42c541b7836e024402f45a783b6092a2d2ca770aa9168e38882350f71168621b82dc8b3b0d2c1cc82f08b37107411186468b33157c2a7459787d6153a2cac3eb06f5164e0fb826c81bb029406e459189e2153a2c6c4b10a9d162e13d82c2856b12f42a742ad855a003c15a45898ab6153a2c3c033062609d4157458589fe117a0c9c21f0325160e2ae854e8aff0ff41eb841c8af718845bf45798bc217fc17084ed05cd15c625c854e8adf1594214456d8ac210ca2b5c35106f915a6152845e8aa315842a74541887e045224ec565029a09a2147c49d0bed065614781950bb914c6310852a8a5b158c2a744ef854a1602266c4430882005a265c5c704a9132605e821089432e34295449f975617bc24ec6230a55126e2b2854e8247023c03a41218066017208fc2fb05fe09d40ac411b8236046424d411b8236276409089ee8237047c08d812313b5126e08e811b13b9122e222811488630fbc086431f89860c7a215c4310a9610aa244c0af01b911ce04a802f1519014e226805284ff0fcc2a7427d84fe09f4281446d87da0c5a132c2650a9d1166130854e88af0d341e7445584020832229c56304d1109e099807480a32d14028441989ca153a206c4b502690e2e258838a881301bc0a843cd87e2153a1c9c13707250f2e06080a704190f261d7835115a90ece13b82b2872707a454b438b887e04d21b5c4b102690da6035806904910d9e13982ae86cb00541584227844e2bf21b1c33904e60b0a056c0ad01a109e625a854e815b02b4107427784f209dc281436181da027c00341cd84f62a92003c1cd000d0d161fa8ab0867b141c22b433b8a120d9a195c50906d50bce284836885e314241b242ef8a0a14b2175c5050a610b9e284836285cb141c22c42e18a0e114a16ec50708a9090e3128606832318d40c842298c6a16ea004c61d0011089e31688d6844b172c2e442238bfa17ea10fc5fd0bcd08762fe85d8842f17f42e941d58c2a183a0e3c6150c11071630a85d6838718542e841c18c2a180a0adc63f02b506662e18612832f170c2ef41958c5e17320c9c63b0a810646319854082ef18e42a041638c6e15020b0c61b09dd056e30b84ee801315b4004414587e62b120a0c51d15a104fe29c849c826b14e4250412d8a72127a08ac53909350016174800481f300045a140f784f62a7a07ac00110d103ae000886481b7000443140d380022182066c00110bd03260008858818f000442b40c38002215205ac00110a50276000885081070004426407d80022122033c001109d01960938af080a7112c00b404f8aca29f2020c12701a100fe26181b8800f046c00380da80471094213854e800f06645ce85a0800b000c27d84f1000a02ac0414005800e001404a84fb1626083a003c09b000b000c0ed8259049201a409b80230006076c12c824900d20014576800303b609641248069160607f2002c0050006076c12c8249026e01a412e821f1662000442a886710ae0cac0e5815f03fa06a40ca80070b69001600181db04b2092409b8069000a008e061800d007e0212002c00303b609641248069000a07f45768b02800b00040644003800a000c0008041024a038c0058a8f10c2217409280df01ea039407b80ab000221644268b491092212c0e3811f0046014c027857f0c5e161c0b1886280a700040d481ad16ca215a020c003000201f4001800100ca00140208b9f016a150c135800300a602ac000885916662134428811f04a20334425809d018e04c4433832b00ce16142c4862d0c3a168c2cb8af70289031e00080ab109a037c072813f0b4e16a430e86110b2e162c063806707060c8c195840d10cd0336000885710b2151407c8849037606b43ab407d80a62172032c05310c1010600180050082014e032807d0a8e00fc5a0806900a501960528b8701c501060008064800b01040ec8003000a049446740c990ae13842468868818714e45d040418006001409280e30016025c05584fb09e208a40008041007e2172020c12501c6002c07b80ab0081026e000885a8083025c01f80010a8e151442a8861109a086418e80c2800b000c00280010082217203ec02d0a8e2e2a029c10d01bd00160018005008302542a3803f15da002c0168b88800b2e14000853910c21384434848d10ae075c0d3801101c604c404d400380062e7c002846d161100160298003000a010447e800110ba024c5cf88f31226151c2a2803f11b206e4016802b164200bc0d5888710ee01f448840418002010442e4053800a014c049808189f600fc016821080a7014c0018b150002065c204407d863e03b418386f680a7001400184e100a6010604b81d9008200340bd847b008d014e0ec800110d201f409585a48083025c01f4005800a2c542368002800b00144898003173e23cc2708843091a000442e8095118e151c2a185450a722454064802b00860b9c172891708660c5c4888419060620a2002c0050002218400184e112522e7c47a811b01d6248c040832900ce)) (q (ReplayFast.packedGroup 6 0x190a1c2c3850c3d0c36119830c923b1294303449f8742127a48dc3af0ad5179e2f382ea8c0f14ac541860692270e7436c42f18bc2244c17849178462083a48ac23d04a5181620088a0842f085c302459b8b361562489c0b3042124461fa89108be717cc20e491189761622249c4390925243e300884691c3024c086446582ea1192468c01506b520be468882e91770a3443e88bb05c9102e1ca8337081522ae45586b28d6f238435b449f8a22127a45bc3d9069a084422f80b3116d243619982fa92130d5c281490785d20a1418b48e187361b62455c39f0d99204e05d821090070a1c19f83a5158621f2324c8130066042a186c1ef0c910b660c882d885cf0f6440141c5869a0bb41d28287067e0b9c18681c50bc920f614388e0906f20dc25784a70ef920de40f84a90edd204e083810b011e017a408c00d002a0aba401c3d707b620622d8c43d0b610f461a683d08aeb0e9c1d486b680af0fd425f805711550cee2ba833a8ff71fec401480f83de094a3fdc3ab0ff5203637486bd074a1b5a405c80d1026202c407480d901a204441b480d906a20e41d1880c90230e741d48810906f20541cd883c901f20dc1cf880e920b0e841d586b492071adc1d186d89203041c085808f02ad1e363c684a709521dda3c6c78d095e20ca1e9c3ff0742169206bc0d707a51cfe13a82fc8dff1cfc25686fe91ff08f428b48fd8062024402d48fb88020ff441e48f9867e106a47bc3db10491c761eb871c91eb0dec14288ee91e72a0c29548b38a0a17f239cc5210a051bf625284a90df9104e209872d07c21cf2209c3e907c620aa208c23d0826105c20885c58b8a0952209c23d14e622cc30f84131595183630683e107c61c9a306c82507d21ce2121c60d048611920d0c8e5034122b625e88ac8e5f0f5c1ee872e8c27131430948f1956a0baa477c4a50b86211a476c4ad032123ae14588490c3b187430248e9918a14aa473c8cf05f52396221845e91c7131c28a855491c30d340c948df851a15e246ec1711509236e1f68428843f087c30248d9886e143c54248d78876131c2314409812e10240fe41938a12064a46ac4c509cd0236140808c91a3129446848cf80e601b446748d38876131c248482f905e12b42558774905f1e14257882e91a312a42538772919f07f419a48cd88be11fc15748cb847a095210fc21f06550cd619a84e6919309ec17e48c783d2139a35cc3a30d71231631085ed14e1230e1d586b8918304f4330428f851e1072459c23d1165219e14e8866917f0d5c00b45578a3208f42ab48bd89d214aa45dc21f0c0922e619a81e3034e005417f48af915e190a45bc28505e5202e1d083ab101517ae1a682a30a1a17aa41dca950a050d661ac85028b1f100441d408b8116163a2e5c5cb12f517ae2f582ee916b01bc0ab48b3899629ca458c2a908bd22be3118b7e915b07dc44648ab85520c82454c1910af5204e1d283a70732204a453c3a507321ad2452c3a10d99228e26387ee90931294424441f87ae107a30cc3eb0c312226098888890cf0fd443345938ac6164a450c23d159116761ef859c8003000454e489f81c2004c29c80df00e20bfc09780028a8312cc2a046258aba189244ec3b90851226e0a688448b4305c425685a090f307640bf45db90f2176c4f4489987d60df244bc3dd0cad22561c88ad880ff1bdc37e828d0df1007603f8329003922462818277111f112400b45a58a1a1692446c56309cd222e235885891130ccc2054887896a112c17b8114910b0fbc2b082b4910700cc02d488189560b82427c50f086e213c177487f87e20e0243ec3d9069a0b9a43dc35b0a0521e607880e7134521de1f982ae90eb13f41c048738ac210ba2bac57505d515de2bb8b7e891f123c0634005800a034a438c987060e250a437c3d90bdd169629585a50c3d21b621c84a505b921ae50b8185146521a6286855490cf130c02c83208b030fcc2c0486590ca252449980e9128d2196432893701da253a432c0f101ce24d2318c4ad0c61218e1a582e690c3060c0c289748be716942f94649847a2b2412982250c91217e0c3818514052176260885b8b0a0832021c4fd0a0205ba015c02b00850b8e01782e290b30ce4161485780e201b40ab485580da01ac26d485384ea0be2428c63d02f10236141850280870234021484f8c4217fc170484d86a21494281484189562102425c02d00892126145884788720b82422c3ef085d210614482e08b7f04a42df4759851615e2384c54d0c8f0424083803100bd087610e8604879f081405c821085470f5c1fe83ce85270a4c15180168c7f00cc031463b898e119231cca1d144e123451545e9943a26c40d789f8870b17a41c2463787da159413c463582e2282a319c30514ad18c60b882e48c5f18bc4cd8303132d18be182830713c118b6280820e8c4b0ed42ef44a18a2212820b0c1610c3b087c173461b87ea0c7230cc3b906f506ee2a681ba89430e74250461787d60eb42b5461593a603a44c7461383da139a308c995133e08644d046098c1206bc0d589b88c1f158c2c64609935a06b4502460788720b72301c24b04d517f60b185fb8c460baa2f8c2ed079d17be1a682f087a30ff41e845e78aea0bc22efc51d0a6d064e0c982e68bbb141425045db81da26aa2ecc1df02ca05ea2ebc03300bd150e2a1816b82d6) (q (ReplayFast.packedGroup 6 0xd9c22f433b89720cec4664573820a16d4108436986d21702277c43f0972117c2708541027e09d40eb82f9044301b40fe407780aa12e42b1807707de05342b940778ac6015425c807707e6153c11081f7160108862b184b907e6153c29c84f90ae6052c023807d0f9e03243e9800309de08823e9caf30cce06b406347cf84ba03e607c80028ae7153c27b857308bd1f2e55780028ddf1ba40e2c6ef0dae1af40e286ca8f8712e421f84e1027d01de2b18055097205bc03b854f0a7213dc22f857302960f1c02380eb00fa02d44b981b1035e032406381f5034515ce084810d0f8602945a980350006028e13a801680ef12e42b183d507ea01dc0a380ff078e0844109850109ea13fc102820104be117c02082850816202c2b980a30dd115ce17586210bc2139c26285a510fa20d219ac275066a0be203bc3f50972015403b885b0426116c05d8273119901de25c816f072611d42b1822b0ae60f1c25c83f50b560f5423a80770f93203420dc41b0f960ea43ef441b874e1f2203bc0770fae228c49a87f080ef028c17586290446187c53b83fd115e106c03b833f0fa2238c3e745ab85fa11042c3c27508bd0e4e1fa84b9087e091c22f82751566233417c80bb0725091e12385408ae71384135838b03d22cda1c9c07112e9091e25c843f135a07c60068015119905be0fb81be80ab05bc2b1805509720fcc05e8b810a9d041e34d83a70d2d01560b7805509720fd4081821109fe117c0198366819728c44c281871495028e1fe87d2810b158c0fb81b9163a09aa02ac4b908ea158c126802b01ca153c27b809b016a117c2c3800304b2096c064809d16661ff4083806701460444123840f028616ac2b98085091e06a402a81b903e20e4c2ec80ca891f14e4574848e848f224c12347fd8b0e000c29c8af50f862acc02c81a5091d1f0e00a801101c62bd403887a18686000a140c28105f1094627282508c7b1e0c11982e71056205441c84af1079105e119880e81f30ba407c438b83d2136a127c337058505be127816f0972117c27f833b8886204c4038210849f05bc25c844108bd088619a82fa82df11d40b742098f421f120b7c209035200cc01584b902de0244272805f03fa0c4c0ec8005150d05be25c899b0b0e05bc1f785611362139a0b7c99b04121f0c12787c50ff6116c019828500562dfc31085e1131e0f1c05980b713b603ac118820b0716005c0b782210c7a0d2419d86a687170a1414b87fc849f08243e186a30466161c1c5850516fe18ac112824f0d7612a44548ba7082e1a6a482c273002d093e2c3838b08b600cc142802b131e0f1c05980b713b603ac118820b049e005c0b782210c7a0d2419d8696849f2dfc31085e1050a0a5c13b824f0a4a0b9c4ca485f84e626e23e1c58708b608240d480330972217c00a82af07ea26c42a081a300e60b0a3cfc79f0f8522ae4c388aa90bf12e40d289ad0a81060e0c1895d10be27e2481c90512051f261d587c893b7291450781ab147926561958834841300ac4ca80330412024402f831303fa076400284b909ca2a1a4ecc52506b126b609a84d5033d201e05b8016841300cc10489970b0d08264038995006612e44cb89ad07ea26c427385610411272e49489b98406081400b420980560f1c10449a3934616924d6c5d710aa139c2b089ac932f0a644cb49ad8bae2154015898f017a224c104c9731359081e10382089363137c4d0854e935b268c50d8a4f031226324d5c0710585268e3b284c70ecd201e22d8995097214e42a0813509be1354543880692e7251c4064807833e005401988068307060c4b942098412005a0f3c1e702f5268656b8002932b26544cdc2990066265e05e8962932b00cc02c8366906b0ff441a424f96fe1694314822300ee228c1f0841b049e10724b1c3cf0422080c00b47c38b4a1f0c26387c08f3f2dfc2bb861f047a29dc3cf88e30f39228e45187f0849f14342bb824f0bba01dc19f84a70fa1071625381c4830706240c1896290ef02f4109480790ee153a402c8050aa915461f7855090030b9c4008806931f084c1088201046120162ab83fd0f3118ce3198a548fff016430d47fd931e0cac3dc47fb8ff61ffc40283a5100d1fee3fd83a9074e1ff24c3c98705d520064ca880091571ee417586210bc221f2128ca53148a09444f84835880220d236cc3fd08021b62453c8a7115525ce50f885f12e51f7601a87dd055d1e8611e87a08fbb080413b47d38fce1f743f988030fa526561fe8806931f0f6c3db4987929e25ee31085e110fa1e522c1c3ef0b05029e05380a90a050c7e1fa831e92eb038c08248019002201440187fe915f22bc434494f847a29e24a4c3ef09350d7e286850711de0d7c454494392861b5a08fc11f15250bd618e811f823e0bd454d49478cde0ea433546bb8daa0ea435d46cd87521b324a1c6bd07361b8249bc439108112560c78494926b0bb4535449585d21252499c9fd14221234506493184e60b12248c4390921181e2868606925f0fe4450492d87f210aa495ca4f139606c450d492984620832493c22f04d12496145863092470a24318492188f603da48fc3a10db523761d386d090530f6c414488f8a42140c223c447111d0a6e25d829b062d190e28985fa8b5b0a541c04197832e16b2303c4a502e2181a2fdc439094a237228bc5170bf6) (ReplayFast.packedGroup 6 0xb6e16d888a8e1312ec38448b98cae196c1d38662916b19d425786c4915712ac33648a38f7e08f43cd438d871a0e1c28146ef8dde1d5a322c6450cf50d061818340903b08f43cc473987ce0fa440e45db86a21ce22cbc5610b2d03a62ed80e88adb0ee42b6489d8772226230ac615139903b64d289e501da274a44dc0ed134d22264b0848d12d921d625e8588854b0fc415288750635218e25383e90321215e1f183e70fbd1cf647984ca8e6f1cdc1ef873c908f0f741eb87128e3b0f7438e482987ae20a241ec1bd01220172187c23707c60642172c28d09950876255830f043a0b92415c4a5121d1076289841c8dcb0e9c37244658a3611920b3c1e502f2059c106482182e221b240ac1e510a115e62bc853086cb00341b248138062018a407cb9104060832406c3f1054a0dea0d8c1b1002d202e2a281b9091d201e1fe88688f431e8413a8002900321241d488f28c2f185c1f583ad0ffb00d41bd45f1869e17c20e2c44503891fee1f983808fe3134424547dd81e2039c4cf47db83c6069a3ebc50907ce06421b0c361132103a64c989d101d2275a1b0c9cf01d227520afc15f06c11f4e0b5819e8f9f05ac55c403d913e019a00dc01b0079077e0058013056105960b281df02f11e7e198827b059116ae25985aa8ef312f40dc4341864a0d0228bc3a10a2d1da61f585611139179e1a5839d0bcd1cbe11a88ca8d7f140427a83948c8b19cc1d3866e8c7b134c09f461b838e1912304c22b159907561158454831f07540c745fd83ee17562b1826a8b8314141f482350bf915a61ce856905d509960a9815107da09920b6c1a3033e05b408a45ab887e04fa2c3c2e9022915d61f385dc892707fc0ad418f8926063c0dc436d8a060db410845698c42178443144ef87ae17520e2c4b103890c7e02c831e892312942484493894a124a14dc3f1053513962b2889a89bf0f6439744d5898622c224cc4991171132e2528846863712fc2b443198636153418c445b8a0e23b2218c3db02c510b601a8ab301810abe01a82ae883b132c177433b827a0f8c20e420787fa2b220f9c0cf049e0e520d8c20713b1049612e800280ef0534218405787f210b202ac05500ae12e423a858b0c35015e02a805703e601dc19d82ab132d01de02a805703e612e40df807707e6138422d81b117461504092898e86b3288c0c2897685f70bec001433b83e612e40df845b09ca06c45d2854e85eb110c0d841f3897206f40df845f03e6110c21f81a683fb149448441ad90aa139a02bc47500ae0e5c0fe84b9035a02f41be84f90aa20cea0d6c057072e07f402a84b9035a0bd41ac880c85eb15842a8853905ea10a21acc41b00ad06b602b807700aa12e40d6880d0ac2154429c84fb1026239c022800300fa0da43e980c8835b07f403b84b906b215842a8853903590d6602b80770ff60b9c28289730aea08cc45484af0d7d056626a81dd09cd015e23a84b900ae158403b805506b205645498297119e0d0c543435986b212e402b856103fa01dc0d6c8e70359106606487d300f906b625c8561136206b4273435980ae12e429c855080af015c23a833b83fa02f41238055021a01dc42b82c2848f0a641a9838083e312bc25487da838b134409f41ad89ca0da4001854e82af14841ac405783fa015425c8157064201dc02b81ad0389055e0d680570ed2055c14b81fd00ee015425c831d05fe01cc11083c7034606aa0e2c1f11002071431e415780aa01dc0fe8057035a1da4559845b036206940ab83c70355055e1b380e302ad06b602b84b9087e11d422f81fd00ee015433d82470b1606b2123c33b055e09d4123433b89de12e429c854f006a204c12382130216080426f8889153209142c341f183e220e41f0882083e30f7c1f2882a836312e40f841ad89720c72092c4b908be00d40d6410982160434051c12501c5015e02b81fd00aa12e418e84750f9e106403b80550972028c27f82030402117c0d282450f3e0a1445585c10aa6182451c89b3036227fa051c4b900ee11d402b87cf0832015440983c7042208344258231091e028c22f84410675028e05982850fba149417586210bc20b9c2e08407065620d43bc40578b5612e408484ff0406081422f8057014504262d587cf00ee07f402a84b9042202dc190827505fe01c442b80e3021116ae3e784b90b551f3e23a81fd097214e42a784df0b1615022c3c7791256154c5098a490362270a0d6c4b90b0e23320d5c1ab147626ec0d78a06835706b40d581b1136d06b64d781ad14011de650c89c903622932377c23d0e89170617586210bc2268c43e83fd0ef1123e0648003091e02d220cc1fd00ee015425c85c106d2088437780030831055e084809702ad1bbe25c84e50a9e0d0c17d82970641075e0eb81a2844301cc11041dd83ae077409f45c183fa13be29c84b908310e4e0eb819e83fb11d403b854b07de0e4c27784b903fa215c2738855116a136a277c3ef03fa01dc04b836702ad0e4e1fa83f30a9601dc277843f0972091c19a845e805f00bc02241fd83fa0fcc02a84b9072617041f983ef0f9117061f783f507e60f54377854b07de139c26285a50b6b0ff434d45738462294a1b3c06f15f107f61f983f5097207f442d8213006a0d9a0fec05500ee16d40fe80690ae516d602a806f0ae715cc10580bb07e612e41fa833b0882))))) (q (q (q (ReplayFast.packedGroup 6 0x9a40a38abc8ea30f643d747318ea21cc2287c50f0f61163e1fe858e923702f448d473193ca1cc2399c7390e651c5e3b282370e2d2536009800f12990376229812f01ba083a3dac2a1052226e22eac20d042602ec4dc406d80d601a4036814b049617523d0c68507ce1932208c53f08211d4e3d085708ea30f9c1f287268dff1bfc3a884a50ea51bfe25484ad0f691bf637e86fe8a63080c2984a0d801e016a3d8c5110a261ec23b6c2ab0532005a3b5ca0d0ed6129c3b64a0d895212bc4044a058532080c4eb4a03880a26fa30bc2bd0c2d28061ed872693ff07bc48a49fd87d60f124fcc307085505ee2ec817a814f029c06049f5898206fa4f6c44113d905ee0bd81d9037127ce183842e93c3278400141e78bb2079a4f7c137081507ce29281f293db110c4eb436788820d9a4f5c58b063126a655d80a68da31b4436d472987ca1ca236ec3a10db9237646e86e28e1b1c344d489e9846e1d5a416c305105927961f4881a93c705b409649e1800a1062434c83510d1277e006821113bb00c445d49d7817e275a4d4c2350e19185e30b89a88ffb1ff41be49db957e10ca4ecc50d07ae0ff455b49a9856226a2052c0a501c1275e05c80168da30e7436846138aae184c48a49d5846a1f5a1abc357111d274e0948add02a526fe1f589be93930a144e0c3ad135126fe1d68428937b0f442bf80e710dd26ae29c82b4928315844a049a3895622a24a0c3ed086515e62bc837c927f15945b54917829a268a02cc3f500b11c861ec83dd0e41122e07b848a86130d44447430780da01c40a841b7821a00cc0db4305860e0c24182830313790c2652a8309137d21c649f887106060c244a043079382296c1838a5691030fcc4e4461d93562bc22bcc0bd0a02245a298c987042113a6048806082170f94146857909d213ac30e888081af237c298405980b20c7c08582e901ad274626180590379260628989ac91a30044468405380a6140a49fc981127d013e25f804e939f158c4cd49cd8aca2caa4dbc9b704211fee05e84c90a021fea4e4c0bd099214041be49c3897614b244cc899042126ee28683e91359253606082108433253410c897e9133140444c49b78a020e024d9c4c10b0515e625585788c5b02f431687fa933b02cc437499987d610a20c4c18912d515b61f5856c93270f8c2ee4135822a04d40f187d28c2b1d1411b8700867b10dc19e40ed81da1852078c48d148503b607680f101ce2672196c33105010ca6194832f065a29a2392c56109cd06c60fe81b08c5f18bc4c989990612278a250c7230e5a1c941ec84a0936310cc0958428867b07040e181c7067a0b5c0c28466935f0c54090444d896e11340ce813e935b14145c74453825e12221b3c24f152104ce11b875c81170ca404541278266049c2298366820b2bd408248c788e205f235ec9030d79220e1f2828d043e21fa18bc31d11060c5a420c4371081203640684fd06350f7e1fe83de8ab314541fe855881bf038406f8013135520ae283882a84930e9c43741db8492076c46345c784aa171c5bf45c5847a17124d4c3510b29015e09d8056882b299c4f9841514c5269e37184a50dcd17de2fb86e682d713d427d850102d502be05780e093370fc456048df8956237a31dc5150c7517c61ed85f08b5b0fc42d6441996021062236c4bb08d9006e03c801a8ef307dc3bc416f897a05ba4b6c0fd12d91fc625887f08c2f0d4430b435f894a0d7a042c4bd0109128628484a082c314240b04943896226b245dc4bd1745200e25588ba87bf0f7c401415989620562359c6b312850f461ec83d091b7023c0904387866203dc1c38aa289e713cc27f84f7125523062b088da917b157c4cd45f791821aba2bcc3e1051a0e9c2bc45f5875623e42fa85f70bfe188c45e8840842f085c537427f897a09fa0c5c1750315269626288ae934715941f78432870b0e1429548df87ca237a454c5051151267e21b846492bb14d42c946018a0e10dc25586011081229e2b083ed085d1b362b1895c8c7710ec31d46b588fe0152359c6b307461b32359c6b3073a1ad235bc8a70d6e1b3a0c0c1e50301266e117820d09ea14da465c4b30a02232c1b882108ad70d442b5837b006a265e13982b0932b12cc46545d5957a175247cc3e111f1260e2b1858c84cb025c13249278abe249a386c6f304661c32372c3330dc926064c183051301264e31789de932309f41604987801a00440604447817602dc22343b3806a0eca4b9c30912e5261617f8318917f02a445f49778ab605024bac4cd121d25ce4fa8307135125b6047805d80620172495c27d058916162a6892b0b0a08424b0c5610b1917ce1fe85f2922700540cf81a503c6221a384c4bd0e110a0e14182fc91a712ec2b08a7c8b1b14e42c648a59372084243fc28d11010a9e153887e8dcb09d417f46d38dca1b4a36bc54904cd0e6645286e90dae0e6437048a5914a244c36748a5874e22920f3c1e7027d090e469843b048525760fb826692a7262c4c6855312fd24d61a8880c92570a64155837912c5243e260845e921308f420b4839817e084239bc73707ce0f8c41c47ff89861ffa479c95313da06144f545d183d21742476c3130e7d239e33e823d0d21233e2a5810c919b2abc18c48cb887e117a16dc27305b50c9e08b832682d705ac0d3433986720b2201cc1e90071) (ReplayFast.packedGroup 6 0x894150823506ba128c208435d846a144c177862113aa225c4d642a18a260bbc310894f0cad05ae2ba80570a261a9c35684a50ca20f9c0b541f98a5222e446e84a503f208d442b898083f31a9c1d386aa80af01fc1cb852903f2184c0fc83eb0aea144c03f839706ba0bbc310861f0c5617fc53b82250542270414284cb0cba2284397856100ad0a861ae85750a2601fc1508579046a0f8616486b90db50b2625286c28543144c1ae82ef0c4207e403f83970a0a0b2411a886305421b1456a856115010b260fc85750a2614a4164865c86bb07e428986ad0ace01fc1ae86a5054307e42898529059107e629481f90f9e0a6415589ca83f315d4289807f072e0f8c30c835103f2094c11a82a11302129446189a685430f5447a881e84a7196c1d5865283f3144c17786210a0a0f2412981f9046a26b443182a083f30f24129865b0caa0f840fc46198dc6129430c82350d85186632d83a10cb10f8e32886ab0d5a0f8c25281f88c2722643e78a0512510b2616481ff1251181e36083a30d6115e632c83a30ca5094e25282528aeb15d429481028aeb14a403f83970ada106c1cc898f125202ec4f2456d87e602f42bc4567939223ba164c2ef0c42141421c88ef0ace0a14164407f80fe1a82208c5610c2501fe282807f0cfe0bac310856d0cca08cc254860711661a2c208864d0f42218c1528682882301fc33f856d0a5208c4208456d80fe19fc29482310ada193411a857504a21a2a2bac64d097a0bac31085ff094a132c4598a01050a0f543d089ed0d1115b603f8529046215b435a868a8adb0bac310860b0bfe129421c84cb050a21dc18f868511be1a0a208c52908221ad437f44118a521ad443b87450466181c3a888b28693219c02a42e3887a176a164c3490c31056e023802b1096238203fc5130a5618ac112861f14ee14a4118807f05c6056c1648411046a158425c8612882314a420842c982b60b24294823100fe0b8c12885130a5618840aa85750c760f1c2b689f08c77144c29586210a0a08d4431862b044a27fc152866c8aeb0b8c0ad8529046201fc208c2510a2614ac31582251212192a0adc529046201fc17182510a2614ac31381c70c76056c38686690d4e12a42ba415b8a5208c403f82e304a2104425c815a8c77170423a871e8b8305d431d44118a261044328456d827a19cc36784a913a9104624986690952264a128c98f10ba0834502825085e30a644dc42e380fe14a402a82c988fe01fa129c4a70d8909464c7853113ba0f2a0adc3eb0b2e27b4171890a80ff01fc34e4103910a13ec494407f8a261294081815b04a229cc39e891d0c4218ac142860b044a1c344c082c909be158403f84bb08da0ba424884c509ce07b4129407f82e201fc4ea85c10edd0b2608185130e7a0a1417889c1059203dc20842c9938215b430c830706a611ec164441194e618842ff8693126e1a52178c4a50206056c386884713010ade0b8875a84a3056c081825081ef03dc23642518a2614ac31085ff10da1294386825107ba22ca128c1710de9056e08184a50a5208c44c7820d09f6080c0ad88bb00ba234c42381f98ebe26020b5c75f1359056e25e806b03f205ac0dc4103894a144c2948231141e29cc39e861f050a18b449484fb03fe040c15b88d302b60944289873d050a18b439c82bd0ba9056e539861f0a26247425282f11302056c0b8866e856f14a42898a0f02061cf45398621131e02cc11882850c5a178443784a50f2e260420887de84a3035c0ad89e91301040e2948513141e24a410184fb131e08c439e82850c5a29cc310860b097a274444288bb0d52175407e81030d26153c1228251056e0f02507c5130a5208c429586210bc2263c059887710de1ee2171c2e3013528061f188b293db165c27c809b07021864425492f8ac224bc4df49a9935203024f4c2330eb5279e0b582108e731ce43f1499393261aaa4f2c2b71371185e1d6861693a3129421c873d12eb0a1418f494f8c9e1a7425289d4863708d4380430f89520c3a152c2a50635246e0f88766854b27b415247cf879e25d448784ff10710a9e28082a686cf10f41b3410b874e042a31bc5390c6d0e1e13d83868487131c12145f387ae17ca045c1c90115125657987ce863f274424a831e8e2300d41e544eb89d61a4a099c1330e2120063b382370e3113ae29f880109d623aa3ddc2330ccd1e5e3dc82330eb91d7e34882350c9d124e4f4865085e31e5c295861f0c421c3429f85050e7a10e414287fb09261ee417887ba89271c343cb873d050a1fec21c852b0c3e188429f8505046619bc3af82f18696124c17848f7846608d432547978a22144c3cb48a3857a26e22d6c501041616b2414c82909960f5c47b489d87461b6c47786de855f140c13b8371055d1f5645184ad0ddd0a4614886188f4f0a2c3d346a985160a243ea435d87461aa2129c8e704a5056e282843911de0d740ad47b58ff61ed426446c387ba26b22d6c5ad054f080c4eb82a713710a861f186c285230a8414889d706aa22720b0c34d02c1016614280588ec71c5411b87628dc7247c371489b87e6246a40fc6e307c619723eec29f0ff51ce6263894e8e670f7450044a187ba1282394c7330e721ca239ac7dd0e6a0f9439547dd87ce0fa440f44a18a7e0f6c25047b191ce294a1b0c3610fba226c4f347af84ce)) (q (ReplayFast.packedGroup 6 0x13d40ea8565101e2054133435d8aca144c219433781320754106821309f60cdc1bc852d0ac6138c19a4337866e22f434982cd0b950cde04c8213041a13ec2b181d5078a0dd42cc84e30ace062219ac56704d90b3635e8903073d086615685ca83a307444b482d1145d074616982cd12c9026604c80938ac6011c0ea806b00d207ec0498602813302642b1858d096214e40ea8531043212241ae822f066e13442418527087e265406581d112860c4419a435d83aa158c106826709fe0d72244c2190a62026425881f704be13842c488bd0911086629881d50ac602640c38219045e0f0c35980e1013214c410c822f03ee1384244c393062908662b184b10b2609b410684e1072608621aec12902b2092a19bc4b111190c560e285ab0905086627f813e83d312c4268888c83a30d7446d89f483571e9c3d44189845e157c1364099813200ac0b78531094e212c023822f042201a40fd809307861acc24481a50355026604c853103aa062445e86b303a2097c46380e083a3062445e86b30326172c3494189813207541e1822f08f2162427181d10dad061e5c885b704d50386070886112be061c50340e1944206244fd40cb806a029a04cc09908ea12e449884f308bd0266332822f07861acc07586530a6207542b18483043209ac2db80cb055a0cdc25d854f111a0c5426b809903d1032e2b1826b045e0f0c35980eb03aa11ac237888d0976124416089910026003c070820b00c6032a10cc665045e0f0c35980eb03f6138c22c83d504320a144d78337042202bc07486630cae15a432c4337841600d44a682b284331994117825909c60f0c35980eb08b20f5429881d517221384349865306520cdc108820501aa0b241678218866f120c1e1846f0d660ca4075820b13220cdc4a982cf90d606141678a14835703a40d5864a8ccb07542b1826904260f2c00784910581194e29887790fb622b2289c2c10a262aaa326caab02a6136a164c68f0d1a193416486648b130f0c1df8425041a13ec2c441e9847213140f48075025e03a406c8662859308dc164432992d628c41678a3283f325f449e832900f5012e18c81f90aea255c49d895110e2012a0fcca25059e28a203dc07b15cd074624882c681e303c40c381f881e328dc0788a468397072c0e981d1147d194628785dc8c77200445946198daa1bac40186c88c27004c00780c0850f08dc33340cb81d2032c3298657050e1952303c2cf14d9054e035806f02a518164da89c5091a271a13ec46f04fa005a2bcc971131a12344c445759112259a2b6c0350425159e4e982668a77212c01789b68a270cdc2b7450987d6117414c82ab0936258c1bb80ea873f1ba41cf86e0894f212c10944a1909600bc249c2110a020dfa10fc28b043e2122248c073166d11de1828808838321740c9c711042505de284817703820a2c17084ed0325119614682f2886310dc441441d88da0bfc54d8307114d105e1ed83d7104d094629f825107ba1c8a1f1c3eb0b2a15843b489b111290f861ed83dd0ded0e8e1ed83dd0e1d0e762ff860b0996241c248435f87ba1c1218dc31b0f1d0bce2ff85e105c213b417940d7873a035a02cc86f10fa02cc02c435d898608441ae84ff15c50d7610888a509fe135218fc43912ea23ba164c4a911650a86263846484a3129c21842478a761282113c247136e0aac4b141f992f225f4246896e82d700ac23981be8207283418c407f850a1fea02bc0570d1a015c03f83970a261abc177861f0c5629dc112816b0daa0e9c37381030cc21cbc450813b1259040e02b807f02d61b541d385130d5e0bbc31582250c3e29dc072823d0aae22841978103122a107404381c9022e089a081c05700fe05ac36a83a70dce1abc2948233020619e20b5c16b0a26015c35782ef0c3e29dc03f83970a5215b449786af0cc2144c177862b044a17dc397416b8a26015c35782ef0c3e29dc30286de80af01fc02b816b04a21a2c34283a903f1094602b807f02d61a1433f82510c9a08d41af425180ae01fc0b586850cfe143421c84a511de0bbc1af8285051a188411986830c160c7c332416b80ae19fc03f839702d60a8449a8683094e0944326823513750a860b5805700fe1a1c1d181f988fe1a020b5c0570cfe01fc1cb868b03f2193411a850d0591015e0b580570a2601fc34882ef0c3e18ac53b822505420d74473841686bb251c2ab84c708ee19da150c07f00ae1a44150835d046612a41ec898086bb19d43dd835e85431a5c0b5c0570a2601fc1cb850502d60a841ae88f705de188c1f0893509260f8c4c0449389521046253866c87c3144c177862111ee0e5c28283e10af2218c406860687c3144c177862311ee0e5c2828adb07c212a44c0880d07c50f8628982ef0c4223dc282864b0ce2218c1d0866d11a619ca1aec2a100ae144c3348651092612a4361416b80ae144c03f839702d60bbc31085ff06ba0d441f0841115a60a14265869c882323dc289882f082226021f0c397158d0d7602b851300fe0a84386835d07c215e21aec07f00ae05ac150870d0a2618641cb835d095226042088ad509f2234a208c2ef0c4614141f1c3dd086219521aec64b0cea12941ee8980854301fc128c39703f314a42b6416b80ae19a432186ac80af14a42ba80570462094202bc0570aea144c03f81f902d60bbc30f862b14ee) (ReplayFast.packedGroup 6 0x12e404a821109fe117c16d888c812b12e41d6842d08be1104445888c809b010400685650456002423a84b901de013422f4041801a08bc02088d301ee2c52020c0410a62003404a81c3042213ec2b2822f0012120c0f481af04b6053c0a48425056a11ac23882bf02c907ae235888c8387082c04a80410a6200341178009090607a40e1825b029e05244b6842502de25340d282fd0006126c26e82bf00ea11c40f541c3801a02540d7c22f0012159407b84e70a9a06061c4842e812b0104298800d0aca08ac00480950a9a12f425884dd0ade26c4219840304b6053c4638165834a07ac03a4095812a0032082c3a90d2d025611784830aca0252020c00d0aca00244df83ad07d627042c686e50082234c4a0825b000501060068009045e185c241400d801a01042b184bf045e0a941e3822b001211d407780cd08bd03be27f844106ce187410840cd8976013616d84e68083158c117800d09760332006c22f001a08442808041072e0f1c03b8693009a04ec13180ef050a236c1b9816f0b1a20bc082869b067e1b2c53a86210bfe20a4459863b09961d8a082c39705aa173c0e181050bfe17e4414842081ef11ac241404d845e003402083c700ee158c02640778b0a089a026c00d042209ac229822b040601341178041078e0e5c27d80090d2603dc1428373090601dc15a803302ca0b5416b80ed02f3195419f865a82cb0e5c0e185f90c4e041453a86cb07fa23e2082c5cf0bfe0414365883f12461e0a082c1c30c4e2dfa07bc22f00820f1c00682110a0203be1c0854d019b120c04ac46b09cd01de4518210808300341088203045e08ac02087c90ac60332020c22b0012003410884f5040a14041be854b00ee09ac02086bf0256102a03bc4f50a022bac4f786be801b08bc004820b0ac601dc12d8095078e224c1ba80bf001a0f3c24183090b1a1f2a04ac563045608bc077856300ee2aac12d800906a20f3c05f8095099a03dc1bc875281ef0dec2a6845e812b02fc1e78009041608bc24180858612151c2b54077845609ac04a822f010a0f1c05f83cf00120d44135820b00ed0216117822b010a03be3e48531019b013407040c98972117a042c26b0456021404acadf00b9021605f83cf00120d44135820b045e01de20c888f008f120c2b88379001901160ea824a801301dc004884b008a011c015800b02960254467810504d501de04280c900ee11f40428009019201dc117856d08f203341df82ad0566273424e8911002a09d400281d503010336117887680ef00241e183c5017a01dc02a8033132e02f414a89628193021400480cd019103561f983f5055903362b1822f0a6e11f427884f51222083c05e82ac8193002406488810012015404285630d660ab40758ac08193021400483f307ea0154156408580120214064822f08f218b42d484e5077d032600487fb078502162b1808500121fec45e86b300aa03ac2a784e30143120c23880e0810b00241f983ef077e021204cc47d00a9021600483f307de1adc34986d9080e2994303898a8013026419b822f001212844fe853a809b061c0a981788053200448e87628013002434940198b8618c2006c06306c1002604c83cf0ac60cdc117822b001200341cb82cd07d6226405f820b06e200a40fb8779056a03240b280188053158c16683eb0b1a0e5c02685710052120a026c04d04ea1cfc54d88c0809b123c12c800280530a144cd88910c7e142c44e867b0dda198c365817107d2013449c82d304390036004828501320cdc2b1822f001a0f141bb83730a1208442c684fb0b5a135c15a84a30d46143429586210bfe00a41f088a90c7623bc3b140298c621ccc3b188a8801b00242b1833704560264075899b001a00a40fb816f11b6048456f826a801b158c4cd800d002a0d944b183790ae100a60048099079e1db404c835300120f3c01487fd120900a619b822f0132158c075899b001218fc1f58379042202bc13982c1155603a436c865b0caa19742fa866280130cdc1178099001200540148397059a0fac1ae402981320cdc004800d002a258c2b1822f045600a41e2837501ee1634042816f056a0bf402e8adf000502162b18099066e0024006801512c600a41ba858d045e0f1407b80630906021417e8471000a123a042c00901320cdc014822f0406018c241844908de0db2014c0090052018e25c88e48053002400680990ac603ac19b801512c6080c115822f00520dbc29684e30a260b04248826a8053120c22480eb1541002619b822f01320d4c00483970b2a0b32004c337045e02641b0848306a60f3c2b1800902de00a41e283eb01ee16344db896d0109002619b822f01320d842418353079e00241e2802986fe03ac05f820b04f9002619b822f01320d841e7856304560fac2c689b7017e082c4eb80f700c600242798597016a033403e81a5018e06bc3bb82890f0d0026286826f0ac60fac2c680d5105e018c2798597113e019c05a80cd00fa020c0d280a10052031c0d7815d07c200242ee859f01de08ea279c4830a8a09f21b0c4b908be13fc22084a681db03b40c2836089af0cdc1178099078a0dcc24d43538a020d4c253c9d704210cde2538336891712c4268848a85f318f417c44898b26274c366439f919616c219bc39f0306026419b820d07d613ec271849a873f0cdc106850109f6))) (q (q (ReplayFast.packedGroup 6 0x20c23b404b8066001c0048877042608342ea80b30176140427a84ff04060e4c2b181f503f6013c03b82bb057a09ec03a87af084e0dac0a38137071604bc35f8709072e2a1c02f804b0cd611dc49981710f99012e173804b00c21054032807b0f0a131c416407b80f6181410f86330edd01ee3c4877d08621dd2032c635105a131c3fb406180c20194182877280cb0a24145876e80c31aa4416806102ea17a2030c3050355012e0238045141605c4339404786320c14412404585120a2c40c4033800e00cc27d820c806707540198565000e01141338167030501160198565001201140a48abd0806001c01b8625041a1afc21282bf00c101160048007006607dc023856504d2234c0fa8625081e0934109820d008a0374248850109ea13fc0878127080a013c24a86bf00f601dc1cb836b0796003c43982c307aa11d434984e909c2012c499861880970b240258173030a07e44ac40478aca00e61d683eb086500ce003809b000e115401c8033000e122400489c30abe0504023819308f201940c4815f0689019623c81fb00ca0b0c5578102808f002428e820d09fe140423c84bb0b1604d201cc1d50066001c2b184bb008e03341368267025202542c5808f0072139a047c08f063102560198563000e011c13384bb04da04a412584d909cd020e0788638808f011c01984bb000e083427f807708be120a023c1f703ea158c04180070012148415f8abd024e025410780470a0209a41e385cd0729025600381f7006623f400482bd057e14840fb81f5041a140403b87d3038a2612042c0290bb9020e4e7803280cb12445558926806707540194047826e0f1c35f4033808e00cc1fb806480f70a0413d806715521252019c0470ac6001c01980711556169c1344033800e00cc10940778ada217a033c8c9038a162a019c047000e07dc0fa81fb00ea049c0048563006609a42e680670d7e0832019c0b9017e011c00381f703ea07ec03a8127101e00241a884e9026e2a24019806786ea0196271852c80671afc1ca888f0d262aa413980650b96019c019887080cf1a0c0ba86c680cb074419440618ae2120a023c1d50ac6001c19a403780ca02b2019c2d105a6295a006c1110226019c0558082800f001c006822f0a722abc00182590a8a01540a74007801a001c1fa89c2800f003411780550066097c006800701aa0ab422c80bd036d001e019800d0012001c00bc04709c9001e019822b045e00240068061078e1f240fa81f704b2097c00b82110d26140427a88510fa60ca424184e309c20c5422c88a3119200dc07d82cf000d005e1058009001a08bc01981f703ea02ec05b848309c61384223888f002e0cb4238816d008500ce0068033045e0152019c00d0066035415681df017a08ac2b182b50c9201dc051826a80ef096c086806d0bad00ce0068033045e002403083c70aca05341f7818080c30d442c04033845e00240068ac7122e1f24050400d801a09640198b350005013e0ec8850808f10142018abc80771c9c39586f70e5a190c3814033801a08bc1158009006600ec108807700c2013c1e3804680c308bc115800d04be00cc01d8077042207fc1018261030e018403d845d08b20f540578285072e07b423a81f709c218fc1c983150e7e021407682c90cbe195c330851b08760582042c865010a143429586270b660b240c5865e810b1d043a180e90e1501ee27f80c880c30034115803b042200cc0048047840a11d404282730ba6093c03880d10d7d00ee019800d04c208bc11580090166082c0238531007612fc0278459078e1f2423a81f709c2021407782850622032c2e4812d0a16137c35185050a5618842f0832b0daa195c337830f0d9d00ee0068259001208bc13080330416011c04f83c7072e10b44ca822b04be14c40c380b303da093423a81f703ea138c270857103f6068422f83d50846018405284fd086a110414180f700761dac3e387d100f6205c3d2851b02ea025203dc50d0a56188431385e1038e01ec15085ef0f4501ee38b88b280770f1c207839707062a8c1c78323023600ec16486a30a1a14ac31381c702ae1a54317857d0c2223cc03d897282af072c233869e81ef265422f8283072e21c407b850d0a56189c16486c70b66062a07bc8310f5a20cc074c1750ae9027e0198009045e0034130820b008e10b4115808588ea138c077845e808f0b8c0234033801a0964130825f045e08ac00484830a4207dc0fa84e309c214b40fd83d5010a084428084ff04060e4c3498851038a228c15f8abd01ee234c4cd83c70f9202bc2dd8007013e00cc07486fd0cae1984331865d09d605da04fc2cf0651001e4a5895512fe15e44b8895f12b6027c0ae80e7000d03de24181c500c2232401b82ad14060dcc057815702ca03b407b416581d205e4435415790ca03dc2bc8156810b003411781f7090600242908261041602144cd8531076625340b288bf00620afc4c2839303890216006822f0416138c29684830012097c042846907190216105808502ca0fdc1c8842a82cb1484556408584160f3c05f808482bf023c4f54157929625544b58971128a057c4bf414f83d6120a07bc2530cc502561768242802f055c1ab8016809b162c42c8540808314e422285da801b0034020804d0c6e013c1528531155e000c58e880a809b0104006804d0012) (ReplayFast.packedGroup 6 0x5c1e186b301d600ec01480b3130e0694469815505d6187c53b86210bc2101c26f88a9065620d443489f71482121c2fb403b8a520754016c42d131d00662b083ed055212e402d80e30639004600b8013040214a429c843f09660044359841b03fa158400c8159102203bc06a40118a5200bc00b801303aa263c259843f0a7204a44c3852503ce00441e180e0803312cc29c8397083615844a083ed118226c413283f9134a1c9200bc0130402005c10880bf01721334064401780260a7c01782a503aa0804294802d0a4610f400b82010a720e7a00bc73f002e0062016c01303aa1c34152802d074622a2016c03b054a00b201dc29f05320132014c01303aa14a44c74019855e263a00bc00306d2123a009c10f0a52002c02b8995053a0a1415280130f2a005c1d48790802f25ec5bf40138a52002c152870d00ae10fc5bf86210bc2005c06e84bf116e2dfc31582250f7227fc3ae400b80160064009802900762dfc31085ff000e0ae438b85a10ccd00ee014850d00960e8c4d640298a1a1d8c39988b51359004e014873300260914118812d141100a6014870d115100660878018805b246c0f884108033006402b801301b213144ca82f50085006602b84b3132a10fc005810300820a7c04140138e1a1bbc0628065095e01da005c00b0d4500461c987c28017002c0088019002601cc27f802d0076013c39488d902e20282027c50d135a0214099403b8ec61cc436888b2805b158c41784a302b203f409f84c500961b442d2840101fe1dfa009c01300e60062009c00b00220064003850104060a4401480130ec61c5c46c817101f5004e28680128053012c34e40198022002c102820309fe015c00c8045131e2484014401980ae1c34008850d001613ec2588597005a027c0258013811e26b2008c00b021e0814101824500ae08c44ca810305260f0c35987b08017006403d803b0016004c00882111252001c0878563009e11ec293817d0dda02344d480b5018605c4089408d8a4e14e405384b1023500ee494800708f600ea027cb87151e2c4c5ba806b0c0500ee03d8019042202a4494810f0166091c286803b0a4e143429c8503086a013c45481330ec6021638b884f11b20a3415b404f809e0bbc2f3862101fe17fc3bf887f0ee101ee1e7801880770bbc310882f135a04cc3b184650075006600c892900e711ec00340438b5615040cf807310a500b654487f0805309140608987046200b40be80290412010a014c17d04620914386802900870d6450440298faa01ea00cc52704220064021802907ee02141e08399018200b4075860f014502160148019048a239c1e083990ae500a602180190422149c05f89290ac6023401480e90d4500a6417808f0052143404280f6811b16341b780538a72014a021c019042202cc2938043014a043c203824500ae1e3410488fb123202ba021c0bf12521334003829f132a117c2a285490a0603c41aa80430346075c57480ec803308444098527026a24a400c85310182184c0be802d011a028c17e89e0811b14c42b285270a7212c4046811b823612c424b839309cd00664948007026a0ee41f182850d46143400c4135821e24a2052c53901490236281835b11a2023402240a5896610fc052412f8a220e12047c60d011e04b60b883e0825310fc0658994824f18244c7411b8f3e0ce409641138f1605d43aa41118b421912084c1090d3500ee01d82370eb503f6298819e810b02140b880fc821f11fc003410d84620702084c3a10d31027e28787ed123e14ac3f4862904460fec04f410380ce265207fc4ad095e208a014c67b0ff205c401440e981d21b8c0b88673074219c207ec5dd01f70a1c32540f78ec6183445940f190f205fc0f280ec8033199c00c869c81df0bd40cf40ed82a609aa074c82f0dc61a6c46c86dc805320bc04786a3105e143c0148650811f104c047860c8147184c4c380a2815f03a405787c481d31cdc0748162814b029422f40e98bc61f9c3f5859d0fe5038e17f8a9b13e5037625f84ff116226e206ac2f90089034627e844b05620e02066c19d00c102de4b68432815f08d438d40ad8a0a1774295873507b2188c12840ab8532275a052c27710f5016e02d80910125028e227883a81431bcc1f3875c813f1fb438a833b0f7d0266437866e80f701ec4544095903a1ef2049c8550e4901d61f58074811f236420b40838b160d8c08a407b87ba031203bc9bb00c901d64d881510865019e15582f080cb1e4c11e87b6806f091401b405f8212017c03480e2802f112c4898016809f013c25584ad0edd018641e81b8809f1dec257881a809712b445540478a7209e2019c9b9122600ca022c4b11286045201bc8e7080e1b64530403389fe26e400bc2f7081900264258210800f024c0ea8033001200dc0038017139900de01b84fb000e083201bc033000e00dc2b182b503ee164c36681010376051c0f0824a806f00cc04c804b000e00cc01b89110426001c2b1826704da00cc0a580090922174444684b1028a11e42ef8147049607942df813b047203f405982ad072e0e24033804f05ce011417383fd14be166c19f85190a2a1eaa022c047008a282c0b8807a806f001c019804b0ac609b40a3803700121a4c030820f0a0213d443b83c70815018600380330ac609b405e80ff0f920f1c4e18218809f)) (q (ReplayFast.packedGroup 6 0x13940058007081e0b2c12683010976234c08f801f01b60274024800d0286065c1a34017800e004c3da81070026002c00383f5138601b404082df01d5004e01d801700ae14e400988d3005211842688887089a11ec349801700762dfc310861f14ee00c429e853f00961ef41d587590b460a9c253403196fe18ac112861f14ee143400b8057090a00c44028045047a22840338914808b14345bf861f14ee201431482230f320eac022870080632dfc30f8a77002e1e3c3de88e7040d00a6018850d05de187c53b801700ae14e401d88d30052012e18d8235047a081c38940318a1a0bbc31582250c3e29dc00b8057007601741658029009608f42ab891504aa131403088a1022e021c2ab81c9065e015c24282450062013c26740318aae0724450823d02ea00c4516404b8596143402b853911a60c043ce82ef0c3e29dc402804b0ab21e62025c62b044a18a411180c50482025409e82570116107a014c01700ae14e401d88d30f82005c3de88e70ab1004e009847b002e1c34014850d05de18ac112861f14ee018c02588a1122a07bc02683fd0f01013611e85590ec1012e009802900c614341778629044618842f685e10076016c026874f0de20a6c1e4813d05d213bc3a64029802e00ec01480568027005c02b803b00ba004c03288f708c2005c02b848516fe188430f86290c5629dc11182250096245411e88a10aae019e0e48255065e045c2678087009f066410d404b809e116c0254065802e1c34031c0170e3a22a42568756802707143f8844509a212d429c83ed0ac20564273819f0026080c1c3406182fa17640b485b880bb1144294848280b71434177862b044a18842ff85a1174e1c1c09e87b2808b01142a9833a80971d3c37887490e8e0eac1fe833a80530fb44b040178076012c0148b7f0c4e130c0fb80168053012c014803b00b6001c45684c508f6036411c864d0bf9016e2b28b8514fd012e014805b000e2dfc31381c70096200411b86150b8211ec3b2405b8052143438c85fb0de5012e5bf862107ba116c45484a50ecd00a6003803b0c6e2dfc30f8a770c4e071c23d805b009600ec29c84b50ac60f34003847b0c6e14f45bf861f14ee18842f685e10a52017411b8673005213fc108864501660262014c029069a04ca02ec61f14ee18842f685ff00ba201c262888d03ea018415182e913c50186276834d05ba05c437c405d8df6168439d4029900e00a4151404f87ae0d7a025c04b0a722dfc30f8a770c4e071c310803b1386001c1ea845b08f6013c02dc8ad098a016c403899f0fdd016e5bf861f14ee201c344404f807614e44e183f10cde2dfc31482230c4217b42f08673074e09241e88b550afd0136378874f0e960e9c12483d101ce15fa025c6370075011609e85c6807700ec00c401d803a2e8a01dc03b00161d7a021c51101ad00ee34a83db134500d605982f280630224193402d823216f200bc8ad098a063a005c019001612f42b181f7002e139c0b78779098a078c06c82390bfa25b44f34017801600c40ea85390ac609fc00b8779033a0d4c003816f033600b40fb84bd16fe189c0e3850d111a131426888af01b208e42fe896d06fe0ebc2c7843708c500c60fb8563097a139c0b78779033600b44c184c501b208e42fe810107ed00b645684c509a6036411c85fd0292048a00cc0110d39002e0ea800708f6006429480070f6a002a00ccb7f0c4217fc00c80110a5200b446e81110da500b65bf8621005a00c42ff87e30b421d72018cb7f0c42237c2ff87d90b421d6a016c0110fc22dfc31085e1133a00640088b7f0c4e071c10887f509fe080c3cd87ed0b821fdc02282e90bd5006601683ef029a21cc1fc8577047224fc0fd801902622af4199800309c62522016c529001500a62628586803b00c40144019829a0fbc32340178ac607dc0b787790336048446d80690c0500560e9801c802715840ee89da802314a435a85290026080400884ff121e019c23f80070219004e0088211021e11d42948015054a11fc00c89df00ae184c06080a9002e0044108801913be0054152810f00ae030405485311176130423a817b08fe212c30985290026243c27b88d3078e07cc162401396fe18842f080b3050a0c4c01a84df0656004a00cc01508fe0a940088211021e02cc23a84c10a5214e421f899511a613541428893125214c420d884b02f606c417584df080e18842f0832b106a286451a8185131500560088211021e11d4260801913be015c03085d9008600544c3844300c611fc1bc837106ee212c39f803b0096240c292884d0a8600b2025c21110960ddc075884d0589010e01488ba8077165c2b08005016e06fa00cc0110422265423f8019085900d62b088d3005b268400284e68053018402e806b034d00664ca803509820a9406680aa802f0e5c0f986b28023004429486b4802311d423f801080270bac31381c70a1a1f9446b87e28023004c0ea870d002e00444ca80190d76251c25488a9020a1c8200cc5290022032422084fd132a005c00981d5003200b420e83c703e600a40608031119900b600880c908820b1200cc01303aa005c3868011132a14a417586210bc214340568837133a049a008c03b0026075400880170a5200b414b82a90052030405481f300320f1a016c529005900ee00981d50e1a0044294802f050a) (q (ReplayFast.packedGroup 6 0x26003869f000a131434a84c70d42000c29a847d0d3a221c2408693072e002434b89770589002628a828b10fa0cf42f240078d3e000434d800500121a4c23e869d00621a64001800507621a5c000869b076e0f7c349400380021a6c00280030c9e001c348875f027a156c28f867d07fa1712001c0050036002c0018667000a1a441868acf0cf9002e00085b48007000434d800307ea0fcc34a869707be1a4c004c4810009000e0028481000a056c43a869300021a6c00280eb01360e9400481450d2d0006002855d0002001c348875f0f760fbc4d586a1001a147c33e8003001500360038691000200142ae875f07de1eec4d586a10a7e0eec1de83b50d2e1a4c0ad8699001200a404d89b30d39001e00d8004800300142408693000a000434e80070d2a0a2400684b10d4220ac1f283e90d2e0134327400d8d2a0a2400680050b06193c1f486010015003629c86a107b620aa003c007000a0fb446985390a8a003404d822d155e003a008c01b0ebd002e23c869e800b001434c86a30016000434d801907a61a84262854105d200aa005c69d0016075434e800b000a1a8c009869b02121a4435180050d32145c11f83ff042a00443148223118a0d3c2bf849f13b20c9409780890059004e34e80110c4217fc00986a1002a208433340158d46004431080150a1a002c47782850ac2187c53b85ed000a1a6425e854f040213e420088e30be21a7c34a847b004611b2009c005002611ec2454013896214e42b0869d002218842ff869f0b42199c00286990d46153c53f83eb0d2a010c34b400b8022187c53b80050d321a8c022867d0026002c29c84b10d2223fc2a8869a80232dfc3514005800a1a7400886a2800b1a8c012801f002e080426486a3003e00945bf86210c16143400286670042007435040218a72007c01280050cce1a5c3518b7f0c4217b42f083d90042221408340058d2e1a8c00f8017004a0fd45bf86210bc217fc4108171124a1a8400280470d22159430481071339007e01286a316fe18842ff8695004e007c33389230c621a4c146889b0d2d009e3518b7f0c4217fc28686a105ca23bc03f8696803f1a5401286a316fe187c53b8621096e007c33e800b0d2208c447382450aae175443b84c508961a5c08a828d04ea294200fc5390d2a08040138697017a0fcc41c889b003e2132013c4ab07ca0a3401a8210804b1a8c01d86a3002600940ea875e804b193c3518b7f0c52088c31085ed0bc2009434b87d7094a1a8429c88d30d36041c4de40258d46004c327850d0d860f241a88525040212943508539008220e442680530172033c06f804e803300942528018804b15ec30580190bfe14340128027063e10e417082850ff61a540858696804f121400c857b008a14140ea83d70ebe0642012c57b0cce1414187840f0c9e12a41fe850d0a0a17fc2f085ed07ae06441198691000e0b2c410869d0fba041c34b88f10a5e0a3c43e80250112009c025400584660012015c511006d00961ec8456804709ec19883430399007e21f80d0803b129418f400d805600bc19040058c4207bc006845a8007131c2e0861b0aad000600f847508fe000c0008005006612e42b08023108a00944c38613000e0b0c00e8220804b11fc23e8007131d008e01184b90e49008e23f847509720d8c02b401f800600141f588728007000c087847d08ea11fc2d480050ac200e420184b90aa211d423f898f0c260b0a001c47f000200cc48684b90ac2000c09b800703b5000623e86b5000a229c1f680330972158423a854f0b2213e427b84fb0002016c3728024800b11f400f800504be025c25c8561131e097435a830702a21024095803d084a008c000805c807b00cc25c85611182266417a801c800b007c04b84b90ac2043c4c7820d10b615b435a83cb09f6001403a401f88fe001c2b084b909ce11d423f80330972015400f4033887e11d425c845f08fe020a012c4bb063a0c5c04881ac80430d3402c401b8902001a006c4ad0c42189c31585ff045200cc2d982250c6206cc0c68ba7004203cc006401587da0fbc01d400d803601e4028400589fe13d41bb80ca800314e40068b9500be13ec27b84f109f20c0426081a900b60a7414b816b007a02d4061803f037e01f400280250932000406d80f5023a005201fc1b511aa222c07a400d89ee135429c805f098206a40de85af007e23b423981250006031c06980b50092003411c84e102ba04e4421848d039e2bfa006c00d0139017e23e834880bb163417d854e80b7117c2a2850280af117c220888a803f007c0498150809f13f427f80b0809b0eec4404009845a0022025c303068209c40ca40458016015a01bc3a111d100ce28384af0bfe08a40c88631061606ca007c24500050026003823108f2001c00784fb0012091407c400f800e08c429a8007001e08c402289310925003e00786b7077e001c01b400f8096001c1188535110a0fbc488855b000e00cc102820b001d012e003804b0d6e0efc01b404b800e08c429a85a913f20b1a022c20b0065003e2d482c7058a10a4038800f00be2402019c533125500c61448217108100a61a5839b11d5007e037807109b5005e00980170016015c29487ff05ee007a00bc00b0a52004c02b8231002d007e11885d4802f24a410980bb0065002e00980e50ac6005c1f7814d0b1a) (ReplayFast.packedGroup 2 0x108f20012000c0050d3e0024003864f00220004006869c8003002c28a850700060e5c000869b000a0ff42f982d9027604f4256869112ba199a003c69f000e1a5400484bb000a156c28a80010d360fd41fe85550c82003434e839d0b1a1a82006c47d0009002e00083d70d35))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19789 : (runProg 6 (evenMask 217) (s19789,get4 s19789 0) p19789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h29 h63 h64 h76 h82 h84 h90 h93 h94 h99 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3993 u12 12) u29 29) u76 76) u93 93)
  have u67 := (R (R (R (R Z3994 u12 12) u29 29) u76 76) u93 93)
  have u5 := (R (R (R (R Z3995 u12 12) u29 29) u76 76) u93 93)
  have u69 := (R (R (R (R Z3996 u12 12) u29 29) u76 76) u93 93)
  have u20 := (R (R (R (R (R Z4754 u12 12) u29 29) u76 76) u84 84) u93 93)
  have u45 := (R (R (R (R (R Z4818 u12 12) u29 29) u76 76) u93 93) u109 109)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s19789 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5606,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z7508 u82 82),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u63 (R u45 Z2413 45) 63),Z3778⟩,⟨⟨(R u7 Z339 7),Z6104,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1703 65),(R u120 (R u116 Z2709 116) 120),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨Z693,(R Z6516 u104 104),Z693,Z693⟩,Z1924,(R u121 Z2963 121),(R (R Z4952 u29 29) u93 93)⟩,⟨⟨(R Z969 u67 67),Z6857,(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z2187 u122 122),Z3375,Z5293⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1376,Z7584,Z1376,Z1376⟩,(R Z2480 u64 64),Z3859⟩,⟨⟨(R u1 Z398 1),(R Z6216 u104 104),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1753,Z2770,(R (R (R (R Z4822 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R u7 Z723 7),Z6628,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1976 u104 104),(R u121 Z3058 121),Z4992⟩,⟨⟨(R Z1072 u69 69),Z6923,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2248,Z3446,(R (R Z5429 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z5898 u82 82),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u63 Z1563 63),Z7682,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u121 Z2541 121),Z3882⟩,⟨⟨(R Z488 u76 76),Z6300,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u99 (R Z1813 u67 67) 99),(R u126 Z2816 126),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),Z6725,(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z2053 u56 56),(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5049⟩,⟨⟨Z1129,(R (R Z6996 u28 28) u104 104),Z1129,Z1129⟩,(R Z2291 u76 76),Z3610,(R (R Z5516 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6008,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1650,Z7791,Z1650,Z1650⟩,Z2613,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z6404,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,(R u116 (R u99 Z1854 99) 116),(R u120 (R u116 Z2911 116) 120),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨(R u1 Z828 1),Z6806,(R u1 Z828 1),(R u1 Z828 1)⟩,Z2151,(R u126 (R u120 Z3304 120) 126),(R (R Z5228 u29 29) u93 93)⟩,⟨⟨(R u71 Z1169 71),(R Z7267 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 Z2362 62),Z3708,(R (R Z5545 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5659,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 Z1277 121),(R (R Z7522 u28 28) u82 82),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2450 u109 109) u127 127),Z3789⟩,⟨⟨(R u7 Z343 7),Z6148,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1724,Z2729,(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R Z702 u94 94),(R Z6548 u28 28),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1937,(R u62 (R u57 Z2971 57) 62),Z4962⟩,⟨⟨(R u20 Z982 20),Z6870,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u99 Z2220 99),Z3385,Z5303⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5734,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1393,(R (R Z7592 u28 28) u104 104),Z1393,Z1393⟩,(R Z2501 u104 104),Z3863⟩,⟨⟨(R u65 Z422 65),Z6236,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1757,(R u62 Z2781 62),(R (R Z4829 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),Z6672,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1987 7),Z3071,Z5007⟩,⟨⟨Z1076,(R Z6941 u104 104),Z1076,Z1076⟩,Z2256,Z3472,Z5458⟩⟩,⟨⟨⟨Z247,Z5956,Z247,Z247⟩,⟨(R (R Z1603 u93 93) u127 127),Z7701,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u121 Z2548 121),Z3886⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z6328,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,(R u99 (R Z1817 u67 67) 99),Z2837,(R (R Z4855 u12 12) u76 76)⟩,⟨⟨Z794,Z6733,Z794,Z794⟩,Z2083,(R u126 Z3201 126),Z5210⟩,⟨⟨(R u7 Z1139 7),Z7031,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u45 Z2304 45),Z3619,(R (R Z5522 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6028,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1655 u94 94),(R Z7834 u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u116 (R u99 Z2642 99) 116),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z654,Z6428,Z654,Z654⟩,Z1871,(R u57 Z2939 57),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z6813 u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2161,Z3318,(R (R Z5233 u29 29) u93 93)⟩,⟨⟨(R u71 Z1175 71),Z7303,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 Z2368 62),Z3716,(R (R Z5553 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5673,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z7530 u28 28) u82 82),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,Z2455,Z3823⟩,⟨⟨(R u71 Z363 71),Z6176,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1740,(R Z2740 u61 61),(R (R (R (R Z4813 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R u7 Z707 7),Z6572,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1955,(R u57 Z3021 57),(R (R Z4969 u29 29) u93 93)⟩,⟨⟨Z1027,Z6888,Z1027,Z1027⟩,(R u99 Z2226 99),Z3412,(R (R Z5419 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5745,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7608,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2505 u104 104),Z3873⟩,⟨⟨Z436,Z6252,Z436,Z436⟩,Z1761,(R u126 (R u120 Z2800 120) 126),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),Z6708,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u99 (R u71 Z2016 71) 99),(R (R (R Z3097 u28 28) u52 52) u64 64),Z5015⟩,⟨⟨Z1088,(R Z6961 u28 28),Z1088,Z1088⟩,Z2271,Z3505,Z5476⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5972,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1614,(R Z7733 u28 28),Z1614,Z1614⟩,Z2560,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z6352 u82 82),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1833,(R u120 Z2852 120),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),Z6766,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u121 Z2112 121),(R u63 Z3229 63),Z5216⟩,⟨⟨(R u7 Z1146 7),Z7064,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R u45 Z2318 45) u61 61),Z3656,(R (R Z5528 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6052,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u1 Z1666 1),(R u116 (R u99 Z2649 99) 116),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z663,Z6452,Z663,Z663⟩,(R u45 Z1888 45),(R u121 Z2954 121),Z4922⟩,⟨⟨(R u20 Z877 20),Z6825,(R u20 Z877 20),(R u20 Z877 20)⟩,Z2171,Z3323,Z5259⟩,⟨⟨(R Z1206 u56 56),(R Z7449 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u126 Z2391 126),Z3756,(R (R Z5568 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5710,Z35,Z35⟩,⟨Z1358,(R Z7561 u82 82),Z1358,Z1358⟩,Z2472,Z3835⟩,⟨⟨(R Z386 u104 104),Z6192,(R Z386 u104 104),(R Z386 u104 104)⟩,Z1746,Z2761,(R (R (R (R Z4817 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R u7 Z716 7),Z6589,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1972 u104 104),(R u63 (R u57 Z3031 57) 63),(R (R Z4975 u29 29) u93 93)⟩,⟨⟨(R (R Z1049 u5 5) u29 29),Z6911,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,Z2243,Z3427,(R (R Z5424 u29 29) u93 93)⟩⟩,⟨⟨⟨Z141,Z5772,Z141,Z141⟩,⟨Z1553,Z7634,Z1553,Z1553⟩,(R u57 Z2512 57),Z3877⟩,⟨⟨(R u90 Z476 90),(R Z6276 u104 104),(R u90 Z476 90),(R u90 Z476 90)⟩,(R u99 Z1799 99),(R u126 (R u120 Z2809 120) 126),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨Z754,(R Z6717 u82 82),Z754,Z754⟩,(R u99 (R u71 Z2022 71) 99),(R u126 (R u121 Z3155 121) 126),Z5036⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z6983,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,Z2279,Z3522,(R (R Z5511 u29 29) u93 93)⟩⟩,⟨⟨⟨Z293,Z5988,Z293,Z293⟩,⟨Z1637,(R Z7744 u28 28),Z1637,Z1637⟩,(R Z2586 u52 52),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R u45 Z606 45),(R Z6368 u82 82),(R u45 Z606 45),(R u45 Z606 45)⟩,(R u99 Z1846 99),(R u120 Z2858 120),(R (R Z4869 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z6783 u28 28),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u121 Z2125 121),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5223 u29 29) u93 93)⟩,⟨⟨(R u71 Z1161 71),Z7179,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 (R u45 Z2354 45) 62),Z3677,(R (R Z5537 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6080,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1695 65),(R u120 (R u116 Z2697 116) 120),(R (R Z4780 u12 12) u76 76)⟩,⟨⟨Z683,Z6484,Z683,Z683⟩,(R (R Z1919 u69 69) u109 109),(R u121 Z2959 121),Z4927⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6842 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2180,Z3351,Z5270⟩,⟨⟨(R u120 Z1224 120),(R (R Z7491 u28 28) u82 82),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2401,Z3761,(R (R Z5575 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5610,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z7512 u28 28) u82 82),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2432,Z3780⟩,⟨⟨(R u7 Z340 7),Z6112,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1704 65),(R u116 (R Z2716 u84 84) 116),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨Z696,Z6524,Z696,Z696⟩,Z1925,(R (R u121 Z2964 121) u122 122),Z4955⟩,⟨⟨(R u20 Z971 20),(R Z6858 u104 104),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2189,Z3376,Z5296⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1384,(R Z7588 u28 28),Z1384,Z1384⟩,Z2481,Z3860⟩,⟨⟨(R u65 Z415 65),Z6220,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1754,Z2772,(R (R (R (R Z4824 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R u7 Z725 7),(R Z6656 u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1977,(R u121 Z3059 121),Z5002⟩,⟨⟨(R (R Z1073 u69 69) u93 93),Z6928,(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,Z2250,Z3469,Z5444⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5930,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1574 u29 29),(R Z7691 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u121 Z2542 121),Z3883⟩,⟨⟨Z493,Z6304,Z493,Z493⟩,(R u99 (R Z1814 u67 67) 99),(R u126 Z2818 126),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨Z782,(R Z6726 u104 104),Z782,Z782⟩,(R Z2054 u56 56),(R u126 Z3195 126),Z5052⟩,⟨⟨(R u7 Z1132 7),Z7005,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2292 u76 76),Z3613,(R (R Z5517 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6012 u104 104),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1651,(R Z7811 u104 104),Z1651,Z1651⟩,(R (R Z2634 u35 35) u52 52),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z6408,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,Z1859,(R u120 (R u116 Z2917 116) 120),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u1 Z830 1),(R Z6808 u28 28),(R u1 Z830 1),(R u1 Z830 1)⟩,Z2157,(R u126 (R u120 Z3305 120) 126),(R (R Z5229 u29 29) u93 93)⟩,⟨⟨(R u71 Z1171 71),(R Z7278 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 Z2364 62),Z3710,(R (R Z5546 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1317 90),(R (R Z7523 u28 28) u82 82),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R (R Z2451 u109 109) u127 127),Z3803⟩,⟨⟨(R u7 Z344 7),Z6160,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1726,Z2732,(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R Z703 u94 94),(R Z6556 u28 28),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1942,Z3018,Z4964⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z6878,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,Z2222,Z3386,Z5305⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5736,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1421 90),(R Z7596 u28 28),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R Z2502 u104 104),Z3864⟩,⟨⟨(R u65 Z424 65),(R Z6240 u82 82),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1758,(R u62 Z2789 62),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),(R Z6680 u104 104),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1992 7),(R (R Z3092 u52 52) u64 64),Z5008⟩,⟨⟨Z1077,Z6942,Z1077,Z1077⟩,Z2259,Z3473,Z5459⟩⟩,⟨⟨⟨Z259,Z5960,Z259,Z259⟩,⟨(R (R Z1605 u93 93) u127 127),Z7708,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u121 Z2550 121),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z6332 u104 104),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,Z1818,(R u63 Z2839 63),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z798,Z6744,Z798,Z798⟩,(R u57 Z2086 57),(R u126 Z3202 126),Z5212⟩,⟨⟨(R u7 Z1141 7),Z7033,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u45 Z2310 45),Z3620,(R (R Z5525 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6036,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1656 u94 94),Z7839,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u116 (R u99 Z2645 99) 116),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z655,(R Z6432 u104 104),Z655,Z655⟩,(R u45 Z1876 45),(R u57 Z2940 57),(R (R Z4890 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),Z6814,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2162,Z3319,Z5247⟩,⟨⟨Z1177,(R Z7312 u82 82),Z1177,Z1177⟩,(R u126 Z2386 126),Z3733,(R (R Z5557 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5678,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z7535 u82 82),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,Z2458,Z3825⟩,⟨⟨(R u71 Z365 71),(R Z6180 u82 82),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1741,(R Z2741 u61 61),(R (R (R (R Z4814 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R u7 Z710 7),Z6580,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1957,(R u57 Z3022 57),(R (R Z4972 u29 29) u93 93)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),Z6897,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,(R u99 Z2233 99),Z3422,(R (R Z5420 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5748,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u62 Z1515 62),(R Z7623 u104 104),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2506 u104 104),Z3874⟩,⟨⟨Z440,(R Z6256 u28 28),Z440,Z440⟩,Z1762,(R u126 Z2803 126),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),Z6713,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2018 71),(R u116 Z3106 116),Z5016⟩,⟨⟨Z1102,Z6973,Z1102,Z1102⟩,Z2273,Z3512,Z5489⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z5976 u82 82),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7737 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R Z2581 u52 52),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z6356 u82 82),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,Z1836,(R u120 Z2854 120),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),Z6771,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u121 Z2117 121),(R u63 Z3231 63),Z5218⟩,⟨⟨(R u7 Z1148 7),(R Z7068 u82 82),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R u45 Z2320 45) u61 61),Z3658,(R (R Z5530 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6056,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u99 (R u65 Z1689 65) 99),(R u99 Z2658 99),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z667,Z6460,Z667,Z667⟩,(R Z1894 u5 5),(R u121 Z2955 121),(R (R Z4923 u29 29) u93 93)⟩,⟨⟨(R u20 Z922 20),(R Z6829 u28 28),(R u20 Z922 20),(R u20 Z922 20)⟩,Z2173,Z3326,Z5262⟩,⟨⟨(R u120 Z1212 120),Z7467,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u126 Z2393 126),Z3758,(R (R Z5570 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5711,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1360,(R Z7563 u82 82),Z1360,Z1360⟩,(R Z2475 u64 64),Z3840⟩,⟨⟨Z387,(R Z6196 u28 28),Z387,Z387⟩,Z1749,Z2766,(R (R (R (R Z4819 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R u7 Z719 7),Z6592,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1973 u104 104),(R u57 Z3033 57),(R (R Z4977 u29 29) u93 93)⟩,⟨⟨Z1053,(R Z6912 u104 104),Z1053,Z1053⟩,Z2244,Z3428,(R (R Z5425 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5797,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1558,Z7639,Z1558,Z1558⟩,(R u57 Z2518 57),Z3878⟩,⟨⟨(R u90 Z483 90),Z6284,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u99 Z1802 99),(R u126 (R u120 Z2812 120) 126),(R (R Z4845 u12 12) u76 76)⟩,⟨⟨Z758,Z6718,Z758,Z758⟩,(R u71 Z2023 71),(R u62 Z3191 62),Z5037⟩,⟨⟨(R Z1126 u94 94),Z6988,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2280,Z3528,(R (R Z5512 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5992 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1638,(R (R Z7754 u28 28) u104 104),Z1638,Z1638⟩,(R u116 Z2589 116),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R Z6380 u82 82),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,(R u116 (R u99 Z1847 99) 116),(R Z2877 u127 127),(R (R Z4870 u12 12) u76 76)⟩,⟨⟨Z811,Z6789,Z811,Z811⟩,(R Z2131 u109 109),(R u126 (R u120 Z3301 120) 126),(R (R Z5224 u29 29) u93 93)⟩,⟨⟨(R u71 Z1163 71),Z7185,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 (R u45 Z2356 45) 62),Z3689,(R (R Z5538 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6084 u104 104),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u99 (R u65 Z1698 65) 99),(R u120 (R u116 Z2698 116) 120),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z687,Z6492,Z687,Z687⟩,(R (R Z1921 u69 69) u109 109),(R u121 Z2960 121),Z4930⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6844 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z2183 u122 122),Z3353,Z5271⟩,⟨⟨(R u120 Z1228 120),(R Z7497 u82 82),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u45 Z2402 45),Z3762,Z5588⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5615,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z7513 u82 82),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2434,Z3782⟩,⟨⟨(R u7 Z341 7),Z6120,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1712,Z2719,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R Z699 u94 94),Z6532,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1928,(R u62 (R u57 Z2966 57) 62),Z4959⟩,⟨⟨(R u20 Z973 20),Z6859,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2212,Z3382,Z5299⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5732,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1389,(R Z7589 u28 28),Z1389,Z1389⟩,Z2493,Z3861⟩,⟨⟨(R u65 Z418 65),Z6224,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1755,(R u62 Z2777 62),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),Z6660,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1981 7),(R u121 Z3060 121),Z5003⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R Z6932 u82 82),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,Z2253,Z3470,Z5452⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5942,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z7693 u28 28),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u121 Z2544 121),Z3884⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6308,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,(R u99 (R Z1815 u67 67) 99),Z2825,(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),Z6727,(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z2055 u56 56),(R u126 Z3197 126),(R (R Z5208 u29 29) u93 93)⟩,⟨⟨(R u7 Z1135 7),Z7010,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2293 u76 76),Z3614,(R (R Z5519 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6016,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1652,Z7812,Z1652,Z1652⟩,(R Z2635 u52 52),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨Z652,(R Z6412 u28 28),Z652,Z652⟩,(R u116 Z1860 116),(R u120 (R u116 Z2922 116) 120),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z6810,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2159,(R u126 Z3306 126),(R (R Z5230 u29 29) u93 93)⟩,⟨⟨(R u71 Z1172 71),(R Z7293 u82 82),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2365 62),Z3712,(R (R Z5547 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z7525 u28 28) u82 82),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,(R (R Z2453 u109 109) u127 127),Z3805⟩,⟨⟨(R u71 Z361 71),Z6168,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1729,Z2735,(R (R Z4809 u12 12) u76 76)⟩,⟨⟨(R Z704 u94 94),(R Z6560 u28 28),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1945,(R u63 (R u57 Z3019 57) 63),(R (R Z4966 u29 29) u93 93)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z6880,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,(R u99 Z2223 99),Z3388,Z5308⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5738,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1424 90),(R Z7600 u104 104),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2503,Z3866⟩,⟨⟨(R u65 Z427 65),Z6244,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1759,(R u62 Z2790 62),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z6688 u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1993 7),(R (R (R Z3093 u28 28) u52 52) u64 64),Z5010⟩,⟨⟨Z1079,(R Z6950 u82 82),Z1079,Z1079⟩,Z2269,Z3475,Z5462⟩⟩,⟨⟨⟨Z267,Z5964,Z267,Z267⟩,⟨Z1606,Z7727,Z1606,Z1606⟩,(R u121 Z2551 121),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R Z519 u3 3),Z6340,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1829,(R u63 Z2842 63),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨Z800,Z6760,Z800,Z800⟩,(R u57 (R u45 Z2089 45) 57),(R u126 Z3207 126),Z5213⟩,⟨⟨(R u7 Z1143 7),(R Z7054 u82 82),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u45 Z2313 45),Z3633,(R (R Z5526 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6040,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1658 u94 94),(R Z7843 u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u116 Z2646 116),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z657,Z6440,Z657,Z657⟩,(R u45 Z1879 45),(R u57 Z2945 57),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z6817,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2166,Z3321,Z5254⟩,⟨⟨Z1182,Z7324,Z1182,Z1182⟩,(R u126 Z2388 126),Z3735,(R (R Z5566 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1341,(R Z7542 u82 82),Z1341,Z1341⟩,Z2463,Z3830⟩,⟨⟨(R u71 Z366 71),Z6184,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1743,(R Z2744 u61 61),(R (R (R (R Z4815 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z6584 u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1968,(R u63 (R u57 Z3029 57) 63),(R (R Z4973 u29 29) u93 93)⟩,⟨⟨(R Z1046 u5 5),Z6901,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2238,Z3424,(R (R Z5421 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5754,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u62 Z1516 62),Z7627,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2507,Z3875⟩,⟨⟨(R Z462 u12 12),Z6260,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1764,(R u126 Z2806 126),(R (R Z4840 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),Z6715,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2019 71),(R u116 Z3117 116),Z5017⟩,⟨⟨Z1105,Z6974,Z1105,Z1105⟩,Z2274,Z3519,Z5495⟩⟩,⟨⟨⟨Z287,Z5980,Z287,Z287⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z7742 u28 28),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R Z2582 u52 52),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z6360 u82 82),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,(R (R Z1839 u35 35) u52 52),(R u120 Z2855 120),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),Z6775,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u121 Z2119 121),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5220⟩,⟨⟨(R u7 Z1149 7),Z7069,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2348,Z3663,(R (R Z5532 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6060,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u65 Z1692 65),(R u120 (R u116 Z2693 116) 120),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z679,Z6472,Z679,Z679⟩,Z1898,(R u121 Z2957 121),Z4924⟩,⟨⟨(R u20 Z926 20),Z6835,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2175,Z3337,Z5264⟩,⟨⟨(R u120 Z1217 120),(R Z7474 u104 104),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u126 Z2394 126),Z3759,(R (R Z5572 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1372,(R Z7568 u28 28),Z1372,Z1372⟩,(R Z2477 u64 64),Z3854⟩,⟨⟨(R u1 Z389 1),Z6200,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1750,Z2767,(R (R (R (R Z4820 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R u7 Z720 7),Z6600,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1974 u104 104),(R u121 Z3047 121),Z4984⟩,⟨⟨Z1056,(R Z6918 u82 82),Z1056,Z1056⟩,Z2245,Z3443,(R (R Z5426 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5800,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u63 Z1560 63),(R Z7648 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u121 Z2535 121),Z3880⟩,⟨⟨(R u90 Z485 90),Z6292,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u99 Z1805 99),(R u126 (R u120 Z2813 120) 126),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨Z774,(R Z6721 u28 28),Z774,Z774⟩,Z2031,(R u62 Z3192 62),Z5040⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R Z6993 u28 28),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2285,Z3550,(R (R Z5514 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5996,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1640,(R (R Z7759 u28 28) u104 104),Z1640,Z1640⟩,(R u116 Z2598 116),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z6392 u82 82),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R u99 Z1848 99),(R u120 (R u116 Z2905 116) 120),(R (R Z4871 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z6796 u28 28) u82 82),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2141,(R u126 Z3302 126),(R (R Z5225 u29 29) u93 93)⟩,⟨⟨(R u71 Z1165 71),Z7262,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 (R u45 Z2358 45) 62),Z3690,(R (R Z5540 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6092,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u99 (R u65 Z1700 65) 99),(R u120 (R u116 Z2703 116) 120),(R (R (R (R Z4799 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z689,Z6500,Z689,Z689⟩,(R (R Z1922 u69 69) u109 109),(R u121 Z2961 121),Z4931⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6847 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z2185 u122 122),Z3372,Z5273⟩,⟨⟨(R Z1229 u84 84),(R (R Z7502 u28 28) u82 82),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u63 (R u45 Z2404 45) 63),Z3763,Z5591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5636,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1276 121),(R Z7518 u82 82),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2448 u109 109) u127 127),Z3787⟩,⟨⟨(R u7 Z342 7),Z6136,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1723,Z2723,(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R Z701 u94 94),(R Z6536 u28 28),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1931,(R u62 (R u57 Z2970 57) 62),Z4961⟩,⟨⟨(R u20 Z976 20),(R Z6869 u104 104),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u99 Z2217 99),Z3384,Z5301⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1391,(R Z7591 u28 28),Z1391,Z1391⟩,Z2499,Z3862⟩,⟨⟨(R u65 Z421 65),Z6232,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1756,(R u62 Z2780 62),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),Z6664,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1986 7),(R Z3069 u127 127),Z5006⟩,⟨⟨(R (R Z1075 u69 69) u93 93),Z6933,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,Z2254,Z3471,Z5454⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z5950,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z7696 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u121 Z2547 121),Z3885⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z6316,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,(R u99 (R Z1816 u67 67) 99),(R u63 Z2836 63),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨Z787,Z6732,Z787,Z787⟩,(R Z2056 u56 56),(R u126 Z3198 126),Z5209⟩,⟨⟨(R u7 Z1137 7),Z7015,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2294 u76 76),Z3616,(R (R Z5521 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6020,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1654 u94 94),Z7816,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R Z2637 u35 35) u52 52),(R (R (R (R Z4770 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z653,Z6416,Z653,Z653⟩,(R u116 Z1864 116),(R u120 (R Z2928 u104 104) 120),(R (R Z4885 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z6812,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2160,Z3317,(R (R Z5231 u29 29) u93 93)⟩,⟨⟨(R u71 Z1174 71),Z7294,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2367 62),Z3713,(R (R Z5549 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z7527 u28 28) u82 82),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2454,Z3806⟩,⟨⟨(R u71 Z362 71),Z6172,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1735,Z2738,(R (R Z4811 u12 12) u76 76)⟩,⟨⟨Z705,(R Z6568 u28 28),Z705,Z705⟩,Z1950,(R u57 Z3020 57),(R (R Z4968 u29 29) u93 93)⟩,⟨⟨Z1023,(R Z6887 u82 82),Z1023,Z1023⟩,(R u99 Z2224 99),Z3390,(R (R Z5418 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1433 90),(R Z7607 u104 104),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R Z2504 u104 104),Z3868⟩,⟨⟨(R u65 Z430 65),Z6248,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1760,(R u62 Z2792 62),(R (R Z4834 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),Z6700,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1997 7),(R (R Z3094 u28 28) u64 64),Z5014⟩,⟨⟨Z1082,(R Z6955 u82 82),Z1082,Z1082⟩,Z2270,Z3503,Z5467⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5968,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1609,Z7729,Z1609,Z1609⟩,Z2556,(R (R (R (R Z4737 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z535,Z6348,Z535,Z535⟩,Z1831,(R Z2848 u56 56),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨Z804,Z6764,Z804,Z804⟩,(R u57 (R u45 Z2095 45) 57),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z5215⟩,⟨⟨(R u7 Z1145 7),Z7055,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R u45 Z2316 45) u61 61),Z3653,(R (R Z5527 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6044,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1659,(R u116 (R u99 Z2647 99) 116),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z660,Z6448,Z660,Z660⟩,(R u45 Z1885 45),(R (R u57 Z2948 57) u61 61),(R (R Z4899 u12 12) u76 76)⟩,⟨⟨(R Z859 u82 82),(R Z6819 u28 28),(R Z859 u82 82),(R Z859 u82 82)⟩,Z2169,Z3322,Z5258⟩,⟨⟨(R u20 Z1193 20),Z7367,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u126 Z2390 126),Z3737,(R (R Z5567 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5700,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1353,(R (R Z7557 u82 82) u104 104),Z1353,Z1353⟩,Z2467,Z3833⟩,⟨⟨(R u71 Z368 71),Z6188,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1744,Z2758,(R (R (R (R Z4816 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R u7 Z714 7),Z6588,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1971 u104 104),(R u63 (R u57 Z3030 57) 63),(R (R Z4974 u29 29) u93 93)⟩,⟨⟨(R (R Z1047 u5 5) u29 29),Z6909,(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,Z2242,Z3425,(R (R Z5422 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5759,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u62 Z1520 62),(R Z7633 u28 28),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2509 57),Z3876⟩,⟨⟨(R u90 Z472 90),Z6272,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u99 Z1793 99),(R u126 Z2807 126),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),Z6716,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u99 (R u71 Z2021 71) 99),(R Z3120 u122 122),Z5019⟩,⟨⟨Z1118,Z6978,Z1118,Z1118⟩,Z2276,Z3521,(R (R Z5510 u29 29) u93 93)⟩⟩,⟨⟨⟨Z291,Z5984,Z291,Z291⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z7743 u28 28) u104 104),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R Z2584 u52 52),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z599,(R (R Z6364 u28 28) u82 82),Z599,Z599⟩,(R (R Z1842 u35 35) u52 52),(R u120 Z2857 120),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),Z6780,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u121 Z2123 121),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5222 u29 29) u93 93)⟩,⟨⟨(R u71 Z1158 71),Z7078,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 (R u45 Z2351 45) 62),Z3675,(R (R Z5535 u29 29) u93 93)⟩⟩,⟨⟨⟨Z334,Z6068,Z334,Z334⟩,(R u65 Z1694 65),(R u116 Z2695 116),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨Z680,(R Z6476 u104 104),Z680,Z680⟩,Z1903,(R u121 Z2958 121),Z4926⟩,⟨⟨(R Z943 u3 3),(R Z6839 u28 28),(R Z943 u3 3),(R Z943 u3 3)⟩,Z2177,Z3341,Z5266⟩,⟨⟨(R u120 Z1223 120),Z7483,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2396 u109 109),Z3760,(R (R Z5573 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1373,(R Z7578 u28 28),Z1373,Z1373⟩,(R Z2478 u64 64),Z3858⟩,⟨⟨(R u1 Z392 1),Z6212,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1752,Z2769,(R (R (R (R Z4821 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R u7 Z722 7),Z6608,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1975,(R u121 Z3048 121),Z4986⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6919,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,Z2247,Z3445,(R (R Z5427 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z5841,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u63 Z1562 63),Z7659,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u121 Z2538 121),Z3881⟩,⟨⟨(R u90 Z486 90),(R Z6296 u82 82),(R u90 Z486 90),(R u90 Z486 90)⟩,(R u99 Z1808 99),(R u126 Z2815 126),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),Z6723,(R Z779 u12 12),(R Z779 u12 12)⟩,Z2041,(R u62 Z3193 62),Z5043⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R Z6995 u28 28),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,(R Z2290 u76 76),Z3609,(R (R Z5515 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6000,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1649,(R (R Z7760 u28 28) u104 104),Z1649,Z1649⟩,(R (R Z2611 u82 82) u122 122),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z6400 u82 82),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,(R u116 (R u99 Z1852 99) 116),(R u120 (R u116 Z2909 116) 120),(R (R Z4872 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z6802 u82 82),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2147,(R u126 Z3303 126),(R (R Z5226 u29 29) u93 93)⟩,⟨⟨(R u71 Z1167 71),Z7266,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2360 62),Z3696,(R (R Z5544 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6100,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u99 (R u65 Z1701 65) 99),(R u120 (R u116 Z2704 116) 120),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨Z691,Z6512,Z691,Z691⟩,(R (R Z1923 u69 69) u109 109),(R u121 Z2962 121),Z4933⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6852,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R Z2186 u122 122),Z3373,Z5279⟩,⟨⟨Z1235,(R Z7503 u82 82),Z1235,Z1235⟩,(R u63 Z2407 63),Z3776,Z5596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19789 ok19789)
