import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s23227 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981870486714007580) (lf 90117) (lf 90117)) (node (lf 11215908654132547092496) (lf 1026940568519524410) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6241820701) (lf 138004682752110) (lf 6241820701) (lf 6241820701)) (lf 3227927)) (node (node (lf 2214731789) (lf 116553870164008) (lf 2214731789) (lf 2214731789)) (node (lf 175926223011872) (lf 117661166649416) (lf 175926223011872) (lf 175926223011872)) (node (lf 1062977070777794724) (lf 6272586616372495335436) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3178833)) (node (node (lf 50031738724379) (lf 8043645201829859950636) (lf 50031738724379) (lf 50031738724379)) (node (lf 15638012103) (lf 16643981418) (lf 15638012103) (lf 15638012103)) (node (lf 1974385) (lf 107764890763296) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 15369281699) (lf 116560447045686) (lf 15369281699) (lf 15369281699)) (node (lf 102762974726246480931749908) (lf 138001461116940) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716307161204) (lf 891820490707484740) (lf 206716307161204) (lf 206716307161204)) (lf 1026926274868150283))) (node (node (node (lf 872488965) (lf 9150449837458353291292) (lf 872488965) (lf 872488965)) (node (lf 12282388643) (lf 136347495776314) (lf 12282388643) (lf 12282388643)) (node (lf 105784551419033653416149022) (lf 855766401699463176) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260711)) (node (node (lf 5570256915) (lf 109958276907048) (lf 5570256915) (lf 5570256915)) (node (lf 13624729795) (lf 8265123239698251857992) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 7453250294686092181516) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139)) (node (node (lf 33537319477269) (lf 126455380754476) (lf 33537319477269) (lf 33537319477269)) (node (lf 99740291233317385788735498) (lf 9150666041026793046100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9445818464107210014928) (lf 882809991575666724) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 954848888546885643)) (node (node (lf 26940786663433) (lf 963870382929657910) (lf 26940786663433) (lf 26940786663433)) (node (lf 14967038103) (lf 1130514567479771162) (lf 14967038103) (lf 14967038103)) (node (lf 1941725) (lf 936859785918808138) (lf 1941725) (lf 1941725)) (lf 1117009263874179083))) (node (node (node (lf 13221666949) (lf 10469851164) (lf 13221666949) (lf 13221666949)) (node (lf 11437512780695877238806) (lf 125357211287616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025212113) (lf 104465953783816) (lf 123710025212113) (lf 123710025212113)) (lf 3309873)) (node (node (lf 1220755) (lf 1080983764853276712) (lf 1220755) (lf 1220755)) (node (lf 1026937276696404162) (lf 1117002666804592712) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1117020816129425608) (lf 828753600833699860) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424615)) (node (node (lf 2080595991) (lf 8855446056262632734764) (lf 2080595991) (lf 2080595991)) (node (lf 7449862223) (lf 9150612001129799385178) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 936853187238428710) (lf 2023635) (lf 2023635)) (lf 819749693805658123)) (node (node (lf 90671650296583557193433100) (lf 981890277923356730) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15101239497) (lf 138001058676774) (lf 15101239497) (lf 15101239497)) (node (lf 3219847) (lf 8191291226307494019142) (lf 3219847) (lf 3219847)) (lf 1117024657037197323))) (node (node (node (lf 1155085) (lf 8855464061865049227292) (lf 1155085) (lf 1155085)) (node (lf 2039993) (lf 8855401031261475225664) (lf 2039993) (lf 2039993)) (node (lf 15504007363) (lf 5534689831825006821388) (lf 15504007363) (lf 15504007363)) (lf 3506497)) (node (node (lf 14429642899) (lf 864785690750566444) (lf 14429642899) (lf 14429642899)) (node (lf 126457260597442) (lf 125358956118106) (lf 126457260597442) (lf 126457260597442)) (node (lf 7584194605) (lf 828753601236353050) (lf 7584194605) (lf 7584194605)) (lf 3391859)) (node (node (lf 3422871587) (lf 1116992771199549494) (lf 3422871587) (lf 3422871587)) (node (lf 5704933443) (lf 9150666050922397696102) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 104465954111536) (lf 8121147447) (lf 8121147447)) (lf 100062672109579)) (node (node (lf 1450155) (lf 14630469690) (lf 1450155) (lf 1450155)) (node (lf 12765570287955624935450) (lf 1130512369932877872) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326217) (lf 8412490002516081475612)))) (node (node (node (node (lf 286731) (lf 1080949679992553500) (lf 286731) (lf 286731)) (node (lf 12953460909) (lf 1117012562409111610) (lf 12953460909) (lf 12953460909)) (node (lf 15101305045) (lf 1130517869235929162) (lf 15101305045) (lf 15101305045)) (lf 3244315)) (node (node (lf 3288473609) (lf 126450682773544) (lf 3288473609) (lf 3288473609)) (node (lf 140750441922744) (lf 126457259802696) (lf 140750441922744) (lf 140750441922744)) (node (lf 13208400242012121219110) (lf 7453178237092054122508) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342673)) (node (node (lf 10470252690) (lf 8855301941074556616748) (lf 10470252690) (lf 10470252690)) (node (lf 114912455598217) (lf 9150548947436481200212) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657386792662171696) (lf 15570812960) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3539325)) (node (node (lf 15369281669) (lf 125356540198966) (lf 15369281669) (lf 15369281669)) (node (lf 990909030104334484) (lf 1130494776001740822) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712016057) (lf 936857586492899398) (lf 16712016057) (lf 16712016057)) (lf 13422362635))) (node (node (node (lf 1409392645) (lf 8043681221830785957916) (lf 1409392645) (lf 1409392645)) (node (lf 12013838485) (lf 7896107289032050409536) (lf 12013838485) (lf 12013838485)) (node (lf 15034212570) (lf 891787497707929608) (lf 15034212570) (lf 15034212570)) (lf 3457321)) (node (node (lf 10403111059) (lf 15301640232) (lf 10403111059) (lf 10403111059)) (node (lf 15235375299) (lf 9150566955237920948296) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 1071957875780075532) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342687)) (node (node (lf 85837127663780156267462668) (lf 954857686116761644) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1786059) (lf 9150593984532266614870) (lf 1786059) (lf 1786059)) (node (lf 9445818464106941382832) (lf 828755801064947750) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 85769020735499)) (node (node (lf 1333091880732491784) (lf 8855419040162426601526) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 122609976533143) (lf 1130534358689366042) (lf 122609976533143) (lf 122609976533143)) (node (lf 25636552798) (lf 127557309022288) (lf 25636552798) (lf 25636552798)) (lf 1026940568519524363))) (node (node (node (lf 319495) (lf 8412670146501176623132) (lf 319495) (lf 319495)) (node (lf 135802505322663) (lf 136352327729216) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305041) (lf 127555697967112) (lf 15101305041) (lf 15101305041)) (lf 3522871)) (node (node (lf 14295474325) (lf 125351439925288) (lf 14295474325) (lf 14295474325)) (node (lf 1026937276696404100) (lf 123159530176596) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 59930565173291) (lf 909831588266197012) (lf 59930565173291) (lf 59930565173291)) (lf 3441003)) (node (node (lf 53330676293663) (lf 8855473077860397006892) (lf 53330676293663) (lf 53330676293663)) (node (lf 12396644407632502259728) (lf 1117012562409242714) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056371) (lf 7453376409769309945894) (lf 2056371) (lf 2056371)) (lf 963864884028997643)) (node (node (lf 90673421238057828838834188) (lf 13422362682) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 2040021) (lf 1130517866820010022) (lf 2040021) (lf 2040021)) (node (lf 3318163) (lf 8191291228506517274698) (lf 3318163) (lf 3318163)) (lf 10469310492))) (node (node (node (lf 95118293049477) (lf 864785690750451752) (lf 95118293049477) (lf 95118293049477)) (node (lf 11584825526706189451290) (lf 981890278997311552) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 13134604257418382426180) (lf 6124985642184786214924) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227973)) (node (node (lf 10134659209) (lf 963864884029112364) (lf 10134659209) (lf 10134659209)) (node (lf 1646665) (lf 136354072559706) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 936849887898239002) (lf 15906676909) (lf 15906676909)) (lf 3252619)) (node (node (lf 11476967587) (lf 8043645207327418089526) (lf 11476967587) (lf 11476967587)) (node (lf 14698586323) (lf 1130488177992351752) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 1071957878195994672) (lf 7986798679) (lf 7986798679)) (lf 125351036928011)) (node (node (lf 1400999) (lf 868410) (lf 1400999) (lf 1400999)) (node (lf 122610245001371) (lf 1130534360165761072) (lf 122610245001371) (lf 122610245001371)) (lf 3162383) (lf 9150359765465805717532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822284264148849655836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131954281685164) (lf 1117015860944044090) (lf 131954281685164) (lf 131954281685164)) (node (lf 53332690034775) (lf 5460866824533992112136) (lf 53332690034775) (lf 53332690034775)) (lf 3522845)) (node (node (lf 5436219409) (lf 954868679756480552) (lf 5436219409) (lf 5436219409)) (node (lf 4765294659) (lf 8043735289215570313288) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 891789696731185164) (lf 131407277777095) (lf 131407277777095)) (lf 3424597)) (node (node (lf 14631002258) (lf 8412616112101741101100) (lf 14631002258) (lf 14631002258)) (node (lf 15638077641) (lf 8855419056655101018196) (lf 15638077641) (lf 15638077641)) (node (lf 132507192074449) (lf 936857579513495584) (lf 132507192074449) (lf 132507192074449)) (lf 3441023)) (node (node (lf 56628540153895) (lf 136351656640566) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232641372183) (lf 1130514567211335702) (lf 52232641372183) (lf 52232641372183)) (node (lf 892989) (lf 127557308973136) (lf 892989) (lf 892989)) (lf 868359))) (node (node (node (lf 9463472261) (lf 8855337961075482624028) (lf 9463472261) (lf 9463472261)) (node (lf 101167016476820) (lf 8486403099391829803072) (lf 101167016476820) (lf 101167016476820)) (node (lf 53332690051153) (lf 7231871349203642138632) (lf 53332690051153) (lf 53332690051153)) (lf 3309867)) (node (node (lf 14161240211) (lf 981901273039798312) (lf 14161240211) (lf 14161240211)) (node (lf 55531042021381) (lf 8486529204579442917448) (lf 55531042021381) (lf 55531042021381)) (node (lf 136905372803303) (lf 7305793435686459179020) (lf 136905372803303) (lf 136905372803303)) (lf 3514795)) (node (node (lf 86321998758028) (lf 9150548925446248644652) (lf 86321998758028) (lf 86321998758028)) (node (lf 5436465223) (lf 9150621006130030886998) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 104465954029606) (lf 974931) (lf 974931)) (lf 94560953106439)) (node (node (lf 10994736873683535806474) (lf 9150611981338590085174) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16711868629) (lf 16845881376) (lf 16711868629) (lf 16711868629)) (node (lf 17249018049) (lf 8191246189211708604484) (lf 17249018049) (lf 17249018049)) (lf 1026943867054456843))) (node (node (node (lf 9740205138888510980100) (lf 8412697168098940895260) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076626847213796245654) (lf 8412670166292385923136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 8191237149027105013768) (lf 6913040483) (lf 6913040483)) (lf 3473723)) (node (node (lf 14295474325) (lf 819749694074175532) (lf 14295474325) (lf 14295474325)) (node (lf 98530627489893313900199942) (lf 131955623329876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355938164705535279146) (lf 828753600967917590) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3285391)) (node (node (lf 10625612834976808796176) (lf 864791188308705334) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 132506252353737) (lf 9150612004428334268512) (lf 132506252353737) (lf 132506252353737)) (node (lf 1126035161941164210) (lf 104465954062378) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 864791188308672523)) (node (node (lf 95119232770189) (lf 1008916274136809530) (lf 95119232770189) (lf 95119232770189)) (node (lf 2040009) (lf 1130512369530224682) (lf 2040009) (lf 2040009)) (lf 3482023) (lf 1116978477548240924))) (node (node (node (lf 11544002701) (lf 1035922479140667432) (lf 11544002701) (lf 11544002701)) (node (lf 4094124061) (lf 8486511185782886891584) (lf 4094124061) (lf 4094124061)) (node (lf 13134604257418382180388) (lf 855765302456254476) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3227975)) (node (node (lf 1237129) (lf 1035922479140782124) (lf 1237129) (lf 1237129)) (node (lf 44535120437257) (lf 131956428636256) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211047) (lf 101166210138144) (lf 7584211047) (lf 7584211047)) (lf 3449251)) (node (node (lf 15235080355) (lf 109963377180726) (lf 15235080355) (lf 15235080355)) (node (lf 14430134467) (lf 1130500272620437512) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 7453376415266868084784) (lf 16712130775) (lf 16712130775)) (lf 900825483422728199)) (node (node (lf 1958055) (lf 1026937269984591930) (lf 1958055) (lf 1958055)) (node (lf 9224371956933029609626) (lf 138004682702958) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293455) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 8412580074508629049372) (lf 1335443) (lf 1335443)) (node (lf 3959840787) (lf 126450951569466) (lf 3959840787) (lf 3959840787)) (node (lf 6510338079) (lf 5682263782215928414216) (lf 6510338079) (lf 6510338079)) (lf 3277089)) (node (node (lf 3422724115) (lf 1026926274868150312) (lf 3422724115) (lf 3422724115)) (node (lf 13356277955) (lf 8855392028460266979400) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 7305658327697637818380) (lf 127008828350631) (lf 127008828350631)) (lf 3424599)) (node (node (lf 51129505521691) (lf 117659287601196) (lf 51129505521691) (lf 51129505521691)) (node (lf 1663051) (lf 8855473099850629562452) (lf 1663051) (lf 1663051)) (node (lf 132507057856721) (lf 7305658340891777351716) (lf 132507057856721) (lf 132507057856721)) (lf 85764591550475)) (node (node (lf 15503646887) (lf 8412670160794827784246) (lf 15503646887) (lf 15503646887)) (node (lf 12618104419007622332438) (lf 138001058578458) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056429) (lf 999906882167226436) (lf 2056429) (lf 2056429)) (lf 16643981323))) (node (node (node (lf 10000375941) (lf 119857237147676) (lf 10000375941) (lf 10000375941)) (node (lf 30239992635415) (lf 116561118134336) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585320401457348640) (lf 855780695350837256) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3506477)) (node (node (lf 1243008891726479364) (lf 1117010363385823272) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 125907571876035) (lf 1035937872572366920) (lf 125907571876035) (lf 125907571876035)) (node (lf 132506789388489) (lf 7674539170375017906196) (lf 132506789388489) (lf 132506789388489)) (lf 3457381)) (node (node (lf 120956816359564) (lf 8855419034664868462636) (lf 120956816359564) (lf 120956816359564)) (node (lf 6375989323) (lf 8412724223781565628506) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 936849888703545382) (lf 679987) (lf 679987)) (lf 116553870016523)) (node (node (lf 33538393350187) (lf 900825483422728250) (lf 33538393350187) (lf 33538393350187)) (node (lf 1843415) (lf 138001461313572) (lf 1843415) (lf 1843415)) (node (lf 1157561459784024256) (lf 1044949475913236548) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 125351439925259))) (node (node (node (lf 106507) (lf 1008892085552283676) (lf 106507) (lf 106507)) (node (lf 12953526455) (lf 8265105220901695832128) (lf 12953526455) (lf 12953526455)) (node (lf 6913024035) (lf 8191246156226359771144) (lf 6913024035) (lf 6913024035)) (lf 3375425)) (node (node (lf 47832447049751) (lf 8264961094718503436332) (lf 47832447049751) (lf 47832447049751)) (node (lf 127007083520195) (lf 14362165334) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584194667) (lf 8191246163922941165590) (lf 7584194667) (lf 7584194667)) (lf 3441009)) (node (node (lf 2617548835) (lf 963870381587251254) (lf 2617548835) (lf 2617548835)) (node (lf 131956429430984) (lf 1117015860944126048) (lf 131956429430984) (lf 131956429430984)) (node (lf 2023543) (lf 1071957877793341482) (lf 2023543) (lf 2023543)) (lf 963870381587218443)) (node (node (lf 1062946280693907620) (lf 1080973869248479290) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51133398278171) (lf 101166881873968) (lf 51133398278171) (lf 51133398278171)) (lf 3211529) (lf 7379472334386467536924))) (node (node (node (lf 647185) (lf 100059450884136) (lf 647185) (lf 647185)) (node (lf 12886466742) (lf 1035933474525855808) (lf 12886466742) (lf 12886466742)) (node (lf 1062977070778040516) (lf 7674512144379207122956) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3162443)) (node (node (lf 1515657) (lf 7379562415175108132908) (lf 1515657) (lf 1515657)) (node (lf 128106595147973) (lf 136354743648356) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927759) (lf 891809487940616224) (lf 7449927759) (lf 7449927759)) (lf 3187075)) (node (node (lf 55528088969251) (lf 8412616117599299239990) (lf 55528088969251) (lf 55528088969251)) (node (lf 1744981) (lf 1130514566271811592) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 107764891713604) (lf 16577650871) (lf 16577650871)) (lf 963875879145439243)) (node (node (lf 62125695672361) (lf 1026938369496236090) (lf 62125695672361) (lf 62125695672361)) (node (lf 6241869909) (lf 138002266832970) (lf 6241869909) (lf 6241869909)) (lf 3227925) (lf 900805692213379100))))) (node (node (node (node (node (lf 155653) (lf 1026906483658801180) (lf 155653) (lf 155653)) (node (lf 11216124826914660876304) (lf 1035947767908483130) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101305051) (lf 1130514570432561222) (lf 15101305051) (lf 15101305051)) (lf 3277079)) (node (node (lf 3288473613) (lf 119852807700520) (lf 3288473613) (lf 3288473613)) (node (lf 1441187618913386528) (lf 119860189937736) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1892455) (lf 828747003226963980) (lf 1892455) (lf 1892455)) (lf 3211601)) (node (node (lf 50031738740763) (lf 8265006130714777223212) (lf 50031738740763) (lf 50031738740763)) (node (lf 13490512009) (lf 136355548954736) (lf 13490512009) (lf 13490512009)) (node (lf 62129856946257) (lf 108864402407456) (lf 62129856946257) (lf 62129856946257)) (lf 3441021)) (node (node (lf 11611185285) (lf 117659958689846) (lf 11611185285) (lf 11611185285)) (node (lf 12544308438262509764628) (lf 1130494775867523092) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716307161204) (lf 936856486981271620) (lf 206716307161204) (lf 206716307161204)) (lf 105560230330379))) (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 1117024657037197370) (lf 12282388627) (lf 12282388627)) (node (lf 123710025195735) (lf 7305586267904576503816) (lf 123710025195735) (lf 123710025195735)) (lf 3309863)) (node (node (lf 10403094675) (lf 14227767336) (lf 10403094675) (lf 10403094675)) (node (lf 14161600707) (lf 8412697192288196706376) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 891813890684928012) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539291)) (node (node (lf 33537319477261) (lf 11543593004) (lf 33537319477261) (lf 33537319477261)) (node (lf 14631395522) (lf 8412697199984778100822) (lf 14631395522) (lf 14631395522)) (node (lf 9445818464107210014896) (lf 7453376408669798318116) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 963856087935844363)) (node (node (lf 26940786647049) (lf 9150548930943806783542) (lf 26940786647049) (lf 26940786647049)) (node (lf 16577650887) (lf 1130517866014703642) (lf 16577650887) (lf 16577650887)) (node (lf 140754267504860) (lf 999910180702109770) (lf 140754267504860) (lf 140754267504860)) (lf 117654858416139))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091735) (lf 126456722931776) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321425) (lf 882806691161735176) (lf 15101321425) (lf 15101321425)) (lf 3359031)) (node (node (lf 10537312403) (lf 1117012562409111592) (lf 10537312403) (lf 10537312403)) (node (lf 954873085387358340) (lf 9150666034429723279432) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1117024664621465800) (lf 7305703368091958116372) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457383)) (node (node (lf 6375596059) (lf 9150593961442522431532) (lf 6375596059) (lf 6375596059)) (node (lf 1712209) (lf 1035947768177016922) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 1071961176059789350) (lf 2023603) (lf 2023603)) (lf 94561892663307)) (node (node (lf 90673421238059478307651620) (lf 1035933474257109050) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16711950549) (lf 138001461329958) (lf 16711950549) (lf 16711950549)) (node (lf 3252619) (lf 1044949476047454278) (lf 3252619) (lf 3252619)) (lf 774704900767809564))) (node (node (node (lf 80999653353768227677749252) (lf 9150611967044938924060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1414163272303001642) (lf 8265123235300205346880) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 15504007331) (lf 5682263784414951669772) (lf 15504007331) (lf 15504007331)) (lf 3522881)) (node (node (lf 14429905047) (lf 900814488306401324) (lf 14429905047) (lf 14429905047)) (node (lf 1035945575462789314) (lf 126458467762266) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693613) (lf 828755800259641370) (lf 7315693613) (lf 7315693613)) (lf 3424627)) (node (node (lf 6644097059) (lf 7379562420672666271798) (lf 6644097059) (lf 6644097059)) (node (lf 6107619411) (lf 1117024657037197418) (lf 6107619411) (lf 6107619411)) (node (lf 974951) (lf 891813893100847152) (lf 974951) (lf 974951)) (lf 105557411708939)) (node (node (lf 1450151) (lf 15033172026) (lf 1450151) (lf 1450151)) (node (lf 12765561280206010400794) (lf 1130514568956166192) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3178765) (lf 8486276978811053899804)))) (node (node (node (node (lf 548875) (lf 1116978477548388380) (lf 548875) (lf 548875)) (node (lf 16174686381) (lf 1026943867054456890) (lf 16174686381) (lf 16174686381)) (node (lf 15101304989) (lf 1130525565817438282) (lf 15101304989) (lf 15101304989)) (lf 3277083)) (node (node (lf 5435957257) (lf 7114014760) (lf 5435957257) (lf 5435957257)) (node (lf 140750441922736) (lf 13422641224) (lf 140750441922736) (lf 140750441922736)) (node (lf 13208400238163494748198) (lf 7674539165976971395084) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342675)) (node (node (lf 119857237680274) (lf 9150449846254446313516) (lf 119857237680274) (lf 119857237680274)) (node (lf 15638012101) (lf 8412697198885266473044) (lf 15638012101) (lf 15638012101)) (node (lf 1657386792527724592) (lf 891820483057057824) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 3359103)) (node (node (lf 1026915284114751620) (lf 126456051843126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1761367) (lf 1130496975025029142) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 999907981276201030) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 14630469643))) (node (node (node (lf 4630618117) (lf 8265042150715703230492) (lf 4630618117) (lf 4630618117)) (node (lf 12416491669) (lf 8043681241621995257920) (lf 12416491669) (lf 12416491669)) (node (lf 15034212566) (lf 828752500516749320) (lf 15034212566) (lf 15034212566)) (lf 3195179)) (node (node (lf 12013723795) (lf 868392) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 8412724213885960978504) (lf 1613893) (lf 1613893)) (node (lf 132506789404901) (lf 891817189219811340) (lf 132506789404901) (lf 132506789404901)) (lf 3408225)) (node (node (lf 86322065875085) (lf 8855392013067104190508) (lf 86322065875085) (lf 86322065875085)) (node (lf 14631395522) (lf 1026938369899003990) (lf 14631395522) (lf 14631395522)) (node (lf 9445818463007429755056) (lf 1044928583178731558) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 1080949679992307723)) (node (node (lf 1400875) (lf 9150566945342316298294) (lf 1400875) (lf 1400875)) (node (lf 9076798001593970114710) (lf 137999849668640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25636487262) (lf 127558248546398) (lf 25636487262) (lf 25636487262)) (lf 119853881704459))) (node (node (node (lf 581639) (lf 954848890023739420) (lf 581639) (lf 581639)) (node (lf 135802505322647) (lf 7896161332227578953792) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248821457) (lf 909831587460890632) (lf 17248821457) (lf 17248821457)) (lf 3359035)) (node (node (lf 1220741) (lf 1080990361923141672) (lf 1220741) (lf 1220741)) (node (lf 1630279) (lf 125358553464916) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 936853186030469140) (lf 61030076604459) (lf 61030076604459)) (lf 3457387)) (node (node (lf 35736342732817) (lf 1080958476085968940) (lf 35736342732817) (lf 35736342732817)) (node (lf 12396716465226540187664) (lf 9150666044325327929434) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1859795) (lf 7674737338654227218470) (lf 1859795) (lf 1859795)) (lf 981879282806915083)) (node (node (lf 90673421238059478307602444) (lf 954873077803057210) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16711950537) (lf 1130525563401519142) (lf 16711950537) (lf 16711950537)) (node (lf 3326211) (lf 1044957172897398858) (lf 3326211) (lf 3326211)) (lf 981870486713860124))) (node (node (node (lf 94568470126724) (lf 11543085096) (lf 94568470126724) (lf 94568470126724)) (node (lf 1414162721943142426) (lf 8855419045659984740416) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13134604257418382426148) (lf 6272559594774731063308) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293509)) (node (node (lf 12416376981) (lf 981879282807029804) (lf 12416376981) (lf 12416376981)) (node (lf 44535120453701) (lf 125359358771296) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 127555698114586) (lf 1957999) (lf 1957999)) (lf 3375481)) (node (node (lf 12013838499) (lf 8265006136212335362102) (lf 12013838499) (lf 12013838499)) (node (lf 14295916739) (lf 137997836353544) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 1071961176730878000) (lf 7986798647) (lf 7986798647)) (lf 7114014731)) (node (node (lf 1564843) (lf 16107044922) (lf 1564843) (lf 1564843)) (node (lf 120410684874907) (lf 16845881528) (lf 120410684874907) (lf 120410684874907)) (lf 3211535) (lf 819740897981153308)))) (node (node (node (node (lf 1204357) (lf 7896071240443822080028) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 125351439925306) (lf 1466419) (lf 1466419)) (node (lf 6510338139) (lf 5682227753418909384712) (lf 6510338139) (lf 6510338139)) (lf 3178785)) (node (node (lf 1204243) (lf 963875879145439272) (lf 1204243) (lf 1204243)) (node (lf 5033730115) (lf 8265096218100487585864) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288199) (lf 936825693675978764) (lf 135805324288199) (lf 135805324288199)) (lf 3473749)) (node (node (lf 1286173) (lf 8486403088396713525292) (lf 1286173) (lf 1286173)) (node (lf 14027399305) (lf 9150566961834990714964) (lf 14027399305) (lf 14027399305)) (node (lf 132507192074417) (lf 999907975236206624) (lf 132507192074417) (lf 132507192074417)) (lf 3473791)) (node (node (lf 10846928731713944436742) (lf 7896161326730020814902) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 65426780905495) (lf 1130494776270176282) (lf 65426780905495) (lf 65426780905495)) (node (lf 761917) (lf 130857454469230) (lf 761917) (lf 761917)) (lf 868363))) (node (node (node (lf 10000343173) (lf 9150485866255372320796) (lf 10000343173) (lf 10000343173)) (node (lf 11946721428) (lf 900825485704495168) (lf 11946721428) (lf 11946721428)) (node (lf 53332690051105) (lf 7305658325498614562824) (lf 53332690051105) (lf 53332690051105)) (lf 3326251)) (node (node (lf 1220629) (lf 116555346772008) (lf 1220629) (lf 1220629)) (node (lf 11953868501719538221060) (lf 1026930673317609544) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789404873) (lf 7453376395475658784780) (lf 132506789404873) (lf 132506789404873)) (lf 3375461)) (node (node (lf 120956816408724) (lf 8265123224305089069100) (lf 120956816408724) (lf 120956816408724)) (node (lf 6376005711) (lf 1080981565830152278) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 882806693175001126) (lf 974899) (lf 974899)) (lf 94560953106443)) (node (node (lf 11544125602) (lf 9150620988537844842550) (lf 11544125602) (lf 11544125602)) (node (lf 1761493) (lf 138002265882656) (lf 1761493) (lf 1761493)) (node (lf 17248952545) (lf 1044943978355015748) (lf 17248952545) (lf 17248952545)) (lf 123152416636939))) (node (node (node (lf 79791760605864921497911300) (lf 981870487788011548) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953526455) (lf 8486457142587358347328) (lf 12953526455) (lf 12953526455)) (node (lf 7181475939) (lf 1044942874816839688) (lf 7181475939) (lf 7181475939)) (lf 3506491)) (node (node (lf 14295408773) (lf 7084369473998944649260) (lf 14295408773) (lf 14295408773)) (node (lf 98531217785703672605851654) (lf 136353669906516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355929156955920744490) (lf 7305703369191469744150) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3342703)) (node (node (lf 10625756950164884652048) (lf 900819985864540214) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 131956429430984) (lf 1035951066711900256) (lf 131956429430984) (lf 131956429430984)) (node (lf 991349) (lf 891813892698193962) (lf 991349) (lf 991349)) (lf 900819985864507399)) (node (node (lf 97318390243469) (lf 1026930672914726970) (lf 97318390243469) (lf 97318390243469)) (node (lf 1117015867253227720) (lf 1130514568553513002) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3547567) (lf 6715389547731715719196))) (node (node (node (lf 94568470126724) (lf 94565113888808) (lf 94568470126724) (lf 94568470126724)) (node (lf 4362575917) (lf 1008911876761583680) (lf 4362575917) (lf 4362575917)) (node (lf 128108474425509) (lf 7231790286609372577804) (lf 128108474425509) (lf 128108474425509)) (lf 3260743)) (node (node (lf 1515671) (lf 94565114003500) (lf 1515671) (lf 1515671)) (node (lf 1477220814650114056) (lf 136354475212896) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584211023) (lf 891803990382395424) (lf 7584211023) (lf 7584211023)) (lf 3473785)) (node (node (lf 12013887651) (lf 7822320307239519846454) (lf 12013887651) (lf 12013887651)) (node (lf 14430134419) (lf 138001058430984) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 7674737344151785357360) (lf 16712130743) (lf 16712130743)) (lf 900825483422728203)) (node (node (lf 1958079) (lf 1080980466318344250) (lf 1958079) (lf 1958079)) (node (lf 9224362949183415074970) (lf 138001864179780) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326223) (lf 7822239228152575868956)))) (node (node (node (node (lf 1597587) (lf 8486367050803601473564) (lf 1597587) (lf 1597587)) (node (lf 1499315) (lf 1080990361923141690) (lf 1499315) (lf 1499315)) (node (lf 6376087639) (lf 666607513789169672) (lf 6376087639) (lf 6376087639)) (lf 3162407)) (node (node (lf 5570207763) (lf 105560230330408) (lf 5570207763) (lf 5570207763)) (node (lf 13624713411) (lf 9150539933640156676168) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 828755799320117260) (lf 131407143297191) (lf 131407143297191)) (lf 3490135)) (node (node (lf 15944730714125) (lf 119858310889516) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175256455500754599946) (lf 9150621005030519259220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303419314385) (lf 828759099465662500) (lf 141303419314385) (lf 141303419314385)) (lf 774704900767711243)) (node (node (lf 126456052375714) (lf 8855392018564662329398) (lf 126456052375714) (lf 126456052375714)) (node (lf 14430134471) (lf 138001461231642) (lf 14430134471) (lf 14430134471)) (node (lf 2056413) (lf 909835989131280454) (lf 2056413) (lf 2056413)) (lf 1026937269984591883))) (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (node (lf 1396180759362289702) (lf 117660629778496) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 12986944728738600452128) (lf 7231916385199915925512) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522861)) (node (node (lf 10182981046450943836164) (lf 1008926169741606952) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125908377182403) (lf 8855473093253559795784) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835899593) (lf 101165002129428) (lf 136904835899593) (lf 136904835899593)) (lf 3506533)) (node (node (lf 2214846491) (lf 9150566939844758159404) (lf 2214846491) (lf 2214846491)) (node (lf 7449731147) (lf 1008926170412744794) (lf 7449731147) (lf 7449731147)) (node (lf 13651122103079349665842) (lf 999900283486847014) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 123151745089547)) (node (node (lf 26941055131661) (lf 12885426234) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711868617) (lf 1130496976098770982) (lf 16711868617) (lf 16711868617)) (node (lf 3162371) (lf 7674755370644922777670) (lf 3162371) (lf 3162371)) (lf 1080989262411497483))) (node (node (node (lf 221195) (lf 9150593952646429409308) (lf 221195) (lf 221195)) (node (lf 16711622839) (lf 8412679173491640680512) (lf 16711622839) (lf 16711622839)) (node (lf 15504023779) (lf 1044943974328483848) (lf 15504023779) (lf 15504023779)) (lf 3408193)) (node (node (lf 10256632915856606773254) (lf 819749697295401004) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 127008023060679) (lf 131955757547606) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742821) (lf 101165404782618) (lf 7315742821) (lf 7315742821)) (lf 3457393)) (node (node (lf 3422855203) (lf 981884780365168694) (lf 3422855203) (lf 3422855203)) (node (lf 1728595) (lf 9150666047623862812768) (lf 1728595) (lf 1728595)) (node (lf 991351) (lf 909831589742592042) (lf 991351) (lf 991351)) (lf 981884780365135883)) (node (node (lf 1062946280693907596) (lf 1117002666804314170) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232909905947) (lf 138001058758704) (lf 52232909905947) (lf 52232909905947)) (lf 3227913) (lf 94568469331996))) (node (node (node (lf 647199) (lf 1026920777309929512) (lf 647199) (lf 647199)) (node (lf 1581121) (lf 1116998268758081600) (lf 1581121) (lf 1581121)) (node (lf 1062977070778040484) (lf 8191020978444014092300) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3195211)) (node (node (lf 101165137297544) (lf 105564659515436) (lf 101165137297544) (lf 101165137297544)) (node (lf 110514274869385) (lf 15435907174) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143666995278) (lf 936845484885409824) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3219847)) (node (node (lf 55528357437477) (lf 900819988146356278) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132995625029) (lf 138004279656456) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117028512710705334) (lf 108864403341382) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 981890277923356683)) (node (node (lf 62126769446957) (lf 117654858416186) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241869853) (lf 138002669486160) (lf 6241869853) (lf 6241869853)) (lf 3277077) (lf 10469457948))))) (node (node (node (node (node (lf 286725) (lf 1035913683047759900) (lf 286725) (lf 286725)) (node (lf 11216124835161333661712) (lf 119853881704506) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14832853205) (lf 1130517868967493702) (lf 14832853205) (lf 14832853205)) (lf 3326231)) (node (node (lf 5435957261) (lf 123151745237032) (lf 5435957261) (lf 5435957261)) (node (lf 106115624272048) (lf 123158724870216) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029808365639) (lf 855768600991186956) (lf 61029808365639) (lf 61029808365639)) (lf 3244369)) (node (node (lf 85232590831888008332066826) (lf 8486367059599694495788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 128106595147913) (lf 8043744303011894837332) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856716849) (lf 111063425695776) (lf 62129856716849) (lf 62129856716849)) (lf 3473789)) (node (node (lf 15369347237) (lf 119858981978166) (lf 15369347237) (lf 15369347237)) (node (lf 14295802005) (lf 1130496974890811412) (lf 14295802005) (lf 14295802005)) (node (lf 16712130793) (lf 127556503666756) (lf 16712130793) (lf 16712130793)) (lf 1080969471201902603))) (node (node (node (lf 2483101701) (lf 7822320292945868685340) (lf 2483101701) (lf 2483101701)) (node (lf 12416606373) (lf 109964048269376) (lf 12416606373) (lf 12416606373)) (node (lf 123160269373654) (lf 693629111553441800) (lf 123160269373654) (lf 123160269373654)) (lf 3326247)) (node (node (lf 12013707411) (lf 14630469672) (lf 12013707411) (lf 12013707411)) (node (lf 15235342531) (lf 981894677043822664) (lf 15235342531) (lf 15235342531)) (node (lf 9076843046387410583718) (lf 909828289194442764) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277151)) (node (node (lf 51129505521677) (lf 131952938975276) (lf 51129505521677) (lf 51129505521677)) (node (lf 14631395522) (lf 9150566962934502342742) (lf 14631395522) (lf 14631395522)) (node (lf 8892402629997261095088) (lf 8191246171619522560036) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 981870486713761803)) (node (node (lf 1333091880732508196) (lf 8265123229802647207990) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14430036119) (lf 1130525562596212762) (lf 14430036119) (lf 14430036119)) (node (lf 210014640652382) (lf 127556906369098) (lf 210014640652382) (lf 210014640652382)) (lf 1117010363385823243))) (node (node (node (lf 73735) (lf 136349911810076) (lf 73735) (lf 73735)) (node (lf 101717107859607) (lf 12885770304) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821471) (lf 891813890416492552) (lf 17248821471) (lf 17248821471)) (lf 3408183)) (node (node (lf 14295408787) (lf 1035951066443415592) (lf 14295408787) (lf 14295408787)) (node (lf 1026930679425286276) (lf 117661971955796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117024664621449416) (lf 936849887495585812) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359083)) (node (node (lf 6375596055) (lf 1026915280154820652) (lf 6375596055) (lf 6375596055)) (node (lf 62128917192783) (lf 8855473103149164445786) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056419) (lf 7305793449980110340134) (lf 2056419) (lf 2056419)) (lf 864785690750451723)) (node (node (lf 90673421184014633310388236) (lf 105560230330426) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1843413) (lf 1130512369261789222) (lf 1843413) (lf 1843413)) (node (lf 3260675) (lf 8781587036667273412678) (lf 3260675) (lf 3260675)) (lf 85765799608348))) (node (node (node (lf 9887580933094851559428) (lf 9150666010240467468316) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1414163272303001626) (lf 8412697187890150195264) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1876069) (lf 666609712812425228) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 118209782145171) (lf 11543199788) (lf 118209782145171) (lf 118209782145171)) (node (lf 126458200129735) (lf 14630600794) (lf 126458200129735) (lf 126458200129735)) (node (lf 16175177957) (lf 1044928582373425178) (lf 16175177957) (lf 16175177957)) (lf 3506547)) (node (node (lf 3422904355) (lf 105565330604086) (lf 3422904355) (lf 3422904355)) (node (lf 5839151123) (lf 16845881461) (lf 5839151123) (lf 5839151123)) (node (lf 974935) (lf 936849889374634032) (lf 974935) (lf 974935)) (lf 475147)) (node (node (lf 1564849) (lf 15301640250) (lf 1564849) (lf 1564849)) (node (lf 12765570287405265141786) (lf 1130525564072607792) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195149) (lf 774704904928591900)))) (node (node (node (node (lf 548883) (lf 7379562406379015110684) (lf 548883) (lf 548883)) (node (lf 16174817457) (lf 1035951066443415610) (lf 16174817457) (lf 16174817457)) (node (lf 14832803997) (lf 1130534361910591562) (lf 14832803997) (lf 14832803997)) (lf 3375389)) (node (node (lf 3288604689) (lf 136347495383080) (lf 3288604689) (lf 3288604689)) (node (lf 140750441873584) (lf 131954818023496) (lf 140750441873584) (lf 140750441873584)) (node (lf 128108608643271) (lf 101164465258508) (lf 128108608643271) (lf 128108608643271)) (lf 3375445)) (node (node (lf 14631010459) (lf 109962706092076) (lf 14631010459) (lf 14631010459)) (node (lf 13490495625) (lf 8486484175180238897236) (lf 13490495625) (lf 13490495625)) (node (lf 132507192107241) (lf 936856480001851424) (lf 132507192107241) (lf 132507192107241)) (lf 3383707)) (node (node (lf 1368103) (lf 12214681654) (lf 1368103) (lf 1368103)) (node (lf 52232641470487) (lf 1130500273559961622) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056411) (lf 127556637884486) (lf 2056411) (lf 2056411)) (lf 15301640203))) (node (node (node (lf 4630683653) (lf 8412616103305648078876) (lf 4630683653) (lf 4630683653)) (node (lf 12349489316) (lf 8265042170506912530496) (lf 12349489316) (lf 12349489316)) (node (lf 14967062742) (lf 7305649318299359805448) (lf 14967062742) (lf 14967062742)) (lf 3244331)) (node (node (lf 14161207443) (lf 16107044904) (lf 14161207443) (lf 14161207443)) (node (lf 55531042021443) (lf 1008916274808094792) (lf 55531042021443) (lf 55531042021443)) (node (lf 136904835916005) (lf 909831587729326092) (lf 136904835916005) (lf 136904835916005)) (lf 3440993)) (node (node (lf 121506572230797) (lf 9150539918246993887276) (lf 121506572230797) (lf 121506572230797)) (node (lf 14631395522) (lf 8855464093750886432854) (lf 14631395522) (lf 14631395522)) (node (lf 958547) (lf 828759099599880230) (lf 958547) (lf 958547)) (lf 1116978477548142599)) (node (node (lf 58827831877675) (lf 9150593966940080570422) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101255893) (lf 138000118136864) (lf 15101255893) (lf 15101255893)) (node (lf 17249018097) (lf 130857454518382) (lf 17249018097) (lf 17249018097)) (lf 1080983764853276683))) (node (node (node (lf 1122313) (lf 9150539909450900865052) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 8043735284817523802176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564942032) (lf 936853185225162760) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391803)) (node (node (lf 1745045) (lf 131948912394280) (lf 1745045) (lf 1745045)) (node (lf 56630687899719) (lf 126458065109076) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355938164705535475786) (lf 127556100718612) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506539)) (node (node (lf 53328528777233) (lf 1116987273641803820) (lf 53328528777233) (lf 53328528777233)) (node (lf 12396716473473078771728) (lf 1026943867457142880) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1859763) (lf 8191246172719034187814) (lf 1859763) (lf 1859763)) (lf 1008900880973791243)) (node (node (lf 97318390292645) (lf 963880277192015930) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843401) (lf 1130500274902138922) (lf 1843401) (lf 1843401)) (node (lf 3350935) (lf 1071984269562069086) (lf 3350935) (lf 3350935)) (lf 1008892084880736284))) (node (node (node (lf 10470137988) (lf 981879282806915112) (lf 10470137988) (lf 10470137988)) (node (lf 4362575931) (lf 9150566950839874437184) (lf 4362575931) (lf 4362575931)) (node (lf 13134604253569890156580) (lf 6493920523659648335884) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342661)) (node (node (lf 1237141) (lf 1008900880973905964) (lf 1237141) (lf 1237141)) (node (lf 40136939708425) (lf 126458870415456) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 909831588668850202) (lf 62129856929895) (lf 62129856929895)) (lf 3408249)) (node (node (lf 15235063971) (lf 864791191127326774) (lf 15235063971) (lf 15235063971)) (node (lf 14295916691) (lf 1130494775062216712) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 7305793455477668479024) (lf 7986667575) (lf 7986667575)) (lf 131948912001035)) (node (node (lf 1958059) (lf 16643981370) (lf 1958059) (lf 1958059)) (node (lf 9224371956933029675210) (lf 138002669437008) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244303) (lf 7084369465202851627036)))) (node (node (node (node (lf 1335429) (lf 8043645193033766928412) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 1080989262411497530) (lf 3959873587) (lf 3959873587)) (node (lf 6510338135) (lf 630578716770140168) (lf 6510338135) (lf 6510338135)) (lf 3211553)) (node (node (lf 1543675923) (lf 981890277923356712) (lf 1543675923) (lf 1543675923)) (node (lf 5570601027) (lf 8412670170690432434248) (lf 5570601027) (lf 5570601027)) (node (lf 135805324288167) (lf 828753600296828940) (lf 135805324288167) (lf 135805324288167)) (lf 3490133)) (node (node (lf 18143888236565) (lf 900814490588217388) (lf 18143888236565) (lf 18143888236565)) (node (lf 128107132035209) (lf 1008922871877861460) (lf 128107132035209) (lf 128107132035209)) (node (lf 141303419363537) (lf 1071965570347876384) (lf 141303419363537) (lf 141303419363537)) (lf 3506559)) (node (node (lf 10847144904496058220550) (lf 8043735279319965663286) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12618104422856248672326) (lf 1130496975293464602) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1711431637323710524) (lf 891820491110137924) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 16107044871))) (node (node (node (lf 11074084997) (lf 116558702215196) (lf 11074084997) (lf 11074084997)) (node (lf 12349374612) (lf 8855337980866691924032) (lf 12349374612) (lf 12349374612)) (node (lf 53332689952801) (lf 7674593206973476683784) (lf 53332689952801) (lf 53332689952801)) (lf 3391789)) (node (node (lf 46731190509587) (lf 1117009263874179112) (lf 46731190509587) (lf 46731190509587)) (node (lf 11953940559313576148996) (lf 8855464086054305038408) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915977) (lf 828747003763834900) (lf 136904835915977) (lf 136904835915977)) (lf 3391845)) (node (node (lf 120956816408716) (lf 8486484153190006341676) (lf 120956816408716) (lf 120956816408716)) (node (lf 7449747535) (lf 1117010363385987158) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 891813892429758502) (lf 811091) (lf 811091)) (lf 3892641803)) (node (node (lf 1417261) (lf 1116992771199942710) (lf 1417261) (lf 1417261)) (node (lf 15101255881) (lf 138003608223776) (lf 15101255881) (lf 15101255881)) (node (lf 17248952513) (lf 8781541999571487998020) (lf 17248952513) (lf 17248952513)) (lf 1080987063388209163))) (node (node (node (lf 9740205152083120300038) (lf 9150566931048665137180) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1515703) (lf 8855392024062220468288) (lf 1515703) (lf 1515703)) (node (lf 6778806339) (lf 7453376393276635529224) (lf 6778806339) (lf 6778806339)) (lf 3522875)) (node (node (lf 1237015) (lf 7379517379178834346028) (lf 1237015) (lf 1237015)) (node (lf 98531217821735768226848774) (lf 123159664394326) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164155175485482) (lf 936853186164686870) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3375473)) (node (node (lf 10625756967207516225552) (lf 12214288438) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15034097864) (lf 9150621011627589025888) (lf 15034097864) (lf 15034097864)) (node (lf 958565) (lf 936849888971980842) (lf 958565) (lf 958565)) (lf 900819985864507403)) (node (node (lf 130304007577741) (lf 1035937872303685690) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794139) (lf 1130525563669954602) (lf 1794139) (lf 1794139)) (lf 3383707) (lf 774704901707366428))) (node (node (node (lf 139275) (lf 1080958476085461032) (lf 139275) (lf 139275)) (node (lf 4362575901) (lf 9150593972437638709312) (lf 4362575901) (lf 4362575901)) (node (lf 130307766132933) (lf 7305577262904345001996) (lf 130307766132933) (lf 130307766132933)) (lf 3293511)) (node (node (lf 1220745) (lf 1080958476085575724) (lf 1220745) (lf 1220745)) (node (lf 114912455614661) (lf 15301689444) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960551) (lf 936839987327189024) (lf 7449960551) (lf 7449960551)) (lf 3506553)) (node (node (lf 15235113123) (lf 7896107283534492270646) (lf 15235113123) (lf 15235113123)) (node (lf 14698569923) (lf 138001461084168) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 8191246178216592326704) (lf 16577781975) (lf 16577781975)) (lf 12885426187)) (node (node (lf 1450033) (lf 1117009263874179130) (lf 1450033) (lf 1450033)) (node (lf 1810525) (lf 138001998397510) (lf 1810525) (lf 1810525)) (lf 3178773) (lf 8412535038512355262492)))) (node (node (node (node (lf 1597603) (lf 864776897476165660) (lf 1597603) (lf 1597603)) (node (lf 1466531) (lf 1117019159478976570) (lf 1466531) (lf 1466531)) (node (lf 6376087631) (lf 855765302187819016) (lf 6376087631) (lf 6376087631)) (lf 3211559)) (node (node (lf 1812127763) (lf 1116998268757737512) (lf 1812127763) (lf 1812127763)) (node (lf 14161584323) (lf 963880278534307912) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 855777397084340236) (lf 135805189808295) (lf 135805189808295)) (lf 3359067)) (node (node (lf 33537051025429) (lf 123156845821996) (lf 33537051025429) (lf 33537051025429)) (node (lf 12175328513094792527882) (lf 1080980466318524500) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 141303419314353) (lf 7305703376888051138596) (lf 141303419314353) (lf 141303419314353)) (lf 85765799510027)) (node (node (lf 26940786663461) (lf 9150539923744552026166) (lf 26940786663461) (lf 26940786663461)) (node (lf 14967038151) (lf 1130511268944838682) (lf 14967038151) (lf 14967038151)) (node (lf 2105581) (lf 936857586895552582) (lf 2105581) (lf 2105581)) (lf 116555346771979))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (node (lf 1396180759362289686) (lf 119859653066816) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1585320401323032608) (lf 7305703361494888349704) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3178801)) (node (node (lf 1243039678521843730) (lf 1035947767908483112) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 125907571875973) (lf 9150620998433449492552) (lf 125907571875973) (lf 125907571875973)) (node (lf 9150666052579048063176) (lf 891794094777696276) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539301)) (node (node (lf 2214846487) (lf 8486511174787770613804) (lf 2214846487) (lf 2214846487)) (node (lf 6375989319) (lf 9150593986731289870426) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 127555698212902) (lf 2056439) (lf 2056439)) (lf 125351036780555)) (node (node (lf 59926672416811) (lf 954868679756480570) (lf 59926672416811) (lf 59926672416811)) (node (lf 1761481) (lf 1130500274633703462) (lf 1761481) (lf 1761481)) (node (lf 3187075) (lf 8191264204709729747014) (lf 3187075) (lf 3187075)) (lf 1117018059967332363))) (node (node (node (lf 352267) (lf 8486529180390187106332) (lf 352267) (lf 352267)) (node (lf 1581241) (lf 8486466149786613104704) (lf 1581241) (lf 1581241)) (node (lf 15369789635) (lf 8191291192222633558024) (lf 15369789635) (lf 15369789635)) (lf 3440961)) (node (node (lf 10256777031044682629126) (lf 8855256905078282829868) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 127008023044291) (lf 136353804124246) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315742765) (lf 891797393312579610) (lf 7315742765) (lf 7315742765)) (lf 3482023)) (node (node (lf 6644080675) (lf 100062672142390) (lf 6644080675) (lf 6644080675)) (node (lf 5839167571) (lf 9150666049822886068324) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 127556100898858) (lf 8121147495) (lf 8121147495)) (lf 1008906378532012043)) (node (node (lf 1062944631225090188) (lf 14227767354) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232909840411) (lf 104465416757296) (lf 52232909840411) (lf 52232909840411)) (lf 3260681) (lf 7822194192156302082076))) (node (node (node (lf 9961593097067841011718) (lf 1116992771199516712) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 35738221944865) (lf 9150666030031676768320) (lf 35738221944865) (lf 35738221944865)) (node (lf 1044961022799544484) (lf 1044916486805815308) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3244363)) (node (node (lf 1269787) (lf 7822284272944942678060) (lf 1269787) (lf 1269787)) (node (lf 14027399367) (lf 136354877866086) (lf 14027399367) (lf 14027399367)) (node (lf 16175194343) (lf 108863999754272) (lf 16175194343) (lf 16175194343)) (lf 3375485)) (node (node (lf 11611185315) (lf 8855337975369133785142) (lf 11611185315) (lf 11611185315)) (node (lf 12544308438262509879364) (lf 1130484879725854732) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 114361961480272) (lf 2039929) (lf 2039929)) (lf 1008911876090232843)) (node (node (lf 62126769446953) (lf 1080981565829988410) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510321749) (lf 138003609010270) (lf 6510321749) (lf 6510321749)) (lf 3162391) (lf 954848888547131420))))) (node (node (node (node (node (lf 548869) (lf 85769020981276) (lf 548869) (lf 548869)) (node (lf 11216124835161333628944) (lf 1080983764853276730) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 14832853149) (lf 1130534361642156102) (lf 14832853149) (lf 14832853149)) (lf 3195163)) (node (node (lf 2214731785) (lf 125351036928040) (lf 2214731785) (lf 2214731785)) (node (lf 1153027620231119024) (lf 125357748158536) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808136231) (lf 7305604284502109274124) (lf 61029808136231) (lf 61029808136231)) (lf 3260753)) (node (node (lf 120407060603027) (lf 864785693569187884) (lf 120407060603027) (lf 120407060603027)) (node (lf 14027399365) (lf 963886875604074580) (lf 14027399365) (lf 14027399365)) (node (lf 1657386792662171728) (lf 114361960628256) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3506557)) (node (node (lf 125905692565637) (lf 123157516910646) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510330671253) (lf 138001461182484) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018089) (lf 909835988728627270) (lf 17249018089) (lf 17249018089)) (lf 1116998268757737483))) (node (node (node (lf 4630585349) (lf 7896107269240841109532) (lf 4630585349) (lf 4630585349)) (node (lf 12416606357) (lf 7822320312737077985344) (lf 12416606357) (lf 12416606357)) (node (lf 123160269373654) (lf 104462731706376) (lf 123160269373654) (lf 123160269373654)) (lf 3408169)) (node (node (lf 14161191059) (lf 15033172008) (lf 14161191059) (lf 14161191059)) (node (lf 14161633475) (lf 8855419050058031251528) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266164902) (lf 936849886958714892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 136350985551916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663170) (lf 1008923971389489238) (lf 1663170) (lf 1663170)) (node (lf 9445818464107209818288) (lf 8781541981979301953572) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1026906483658555403)) (node (node (lf 1333088032240467976) (lf 8412697182392592056374) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 118211661586583) (lf 138004279803930) (lf 118211661586583) (lf 118211661586583)) (node (lf 25636552814) (lf 999913479236993104) (lf 25636552814) (lf 25636552814)) (lf 1008926169741606923))) (node (node (node (lf 188423) (lf 8043735265026314502172) (lf 188423) (lf 188423)) (node (lf 105015642841239) (lf 131954281152576) (lf 105015642841239) (lf 105015642841239)) (node (lf 141302345490641) (lf 936849886690279432) (lf 141302345490641) (lf 141302345490641)) (lf 3424567)) (node (node (lf 1286293) (lf 1117015860944044072) (lf 1286293) (lf 1286293)) (node (lf 8412670170696942895236) (lf 119860995244116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030211084331) (lf 882809990501924884) (lf 61030211084331) (lf 61030211084331)) (lf 3391851)) (node (node (lf 53328528793629) (lf 1035922479409578028) (lf 53328528793629) (lf 53328528793629)) (node (lf 62128917192777) (lf 1080983764853407834) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056403) (lf 7674728331454972461094) (lf 2056403) (lf 2056403)) (lf 11543085067)) (node (node (lf 90673421238059478307651596) (lf 1116998268757737530) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1745097) (lf 1130514568285077542) (lf 1745097) (lf 1745097)) (node (lf 3285391) (lf 8781650087062056714310) (lf 3285391) (lf 3285391)) (lf 864776894657396764))) (node (node (node (lf 9887652990688889487364) (lf 94561892663336) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1414163272302936090) (lf 8486484164185122619456) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 59930162520133) (lf 6051198665889813790732) (lf 59930162520133) (lf 59930162520133)) (lf 3195205)) (node (node (lf 117659959222418) (lf 954857684640153644) (lf 117659959222418) (lf 117659959222418)) (node (lf 126458200121538) (lf 131956025983066) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175177901) (lf 909828290133966874) (lf 16175177901) (lf 16175177901)) (lf 3539315)) (node (node (lf 11208532131) (lf 7822284278442500816950) (lf 11208532131) (lf 11208532131)) (node (lf 102157552558725185994768402) (lf 1130480481410842632) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974903) (lf 127555698294832) (lf 974903) (lf 974903)) (lf 119852807700491)) (node (node (lf 1958065) (lf 15435874362) (lf 1958065) (lf 1958065)) (node (lf 122610245066907) (lf 138004279984176) (lf 122610245066907) (lf 122610245066907)) (lf 3244301) (lf 8855211860285916020764)))) (node (node (node (node (lf 548899) (lf 105563585773596) (lf 548899) (lf 548899)) (node (lf 132504104607917) (lf 123152416636986) (lf 132504104607917) (lf 132504104607917)) (node (lf 1826911) (lf 1130534363252768862) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 5436088337) (lf 12885426216) (lf 5436088337) (lf 5436088337)) (node (lf 1597507) (lf 136352864600136) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 104463000141836) (lf 128108608643239) (lf 128108608643239)) (lf 3391829)) (node (node (lf 119857237680274) (lf 8265042159511796252716) (lf 119857237680274) (lf 119857237680274)) (node (lf 128106595131529) (lf 981901274113589332) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419363561) (lf 909835981346619424) (lf 141303419363561) (lf 141303419363561)) (lf 3408255)) (node (node (lf 30239321546787) (lf 131953610063926) (lf 30239321546787) (lf 30239321546787)) (node (lf 47834326425623) (lf 138001461198870) (lf 47834326425623) (lf 47834326425623)) (node (lf 893021) (lf 127556906319946) (lf 893021) (lf 893021)) (lf 15435874315))) (node (node (node (lf 4630814725) (lf 900805694495195164) (lf 4630814725) (lf 4630814725)) (node (lf 12349489300) (lf 8412616123096857378880) (lf 12349489300) (lf 12349489300)) (node (lf 1843297) (lf 828753600028393480) (lf 1843297) (lf 1843297)) (lf 3260715)) (node (node (lf 12013756563) (lf 16643981352) (lf 12013756563) (lf 12013756563)) (node (lf 55531042054213) (lf 9150593976835685220424) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608659657) (lf 1071961174314958860) (lf 128108608659657) (lf 128108608659657)) (lf 3490145)) (node (node (lf 121506572181645) (lf 8855401020266358947884) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436465227) (lf 9150611998930776129622) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 7305703377987562766374) (lf 974947) (lf 974947)) (lf 1116978477548142603)) (node (node (lf 58827831861283) (lf 8855464076158700388406) (lf 58827831861283) (lf 58827831861283)) (node (lf 14430150857) (lf 138000520839200) (lf 14430150857) (lf 14430150857)) (node (lf 17249018081) (lf 7453376426261984362564) (lf 17249018081) (lf 17249018081)) (lf 1117012562409111563))) (node (node (node (lf 9740061023700435124228) (lf 9150548916650155622428) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9076653869361651925142) (lf 8265096213702441074752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859683) (lf 127556100620296) (lf 1859683) (lf 1859683)) (lf 3440955)) (node (node (lf 10537312389) (lf 1117024657037197352) (lf 10537312389) (lf 10537312389)) (node (lf 56630687883331) (lf 14227947604) (lf 56630687883331) (lf 56630687883331)) (node (lf 13355938164705535475754) (lf 891795194289324054) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539307)) (node (node (lf 53330676293661) (lf 9150666019036560490540) (lf 53330676293661) (lf 53330676293661)) (node (lf 101553901350691461298454544) (lf 8855464099248444571744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 8781541983078813581350) (lf 1728691) (lf 1728691)) (lf 1116987273641295883)) (node (node (lf 97318390292621) (lf 981894675969933370) (lf 97318390292621) (lf 97318390292621)) (node (lf 2040033) (lf 138001461362730) (lf 2040033) (lf 2040033)) (lf 3449251) (lf 1080949679992406044))) (node (node (node (lf 11543879812) (lf 1008900880973791272) (lf 11543879812) (lf 11543879812)) (node (lf 4094124077) (lf 8412724209487914467392) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076771388835266596) (lf 828743704692031500) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162439)) (node (node (lf 12416376969) (lf 1026915279751823404) (lf 12416376969) (lf 12416376969)) (node (lf 44535120453641) (lf 15033253984) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211051) (lf 7453376403172240179226) (lf 7584211051) (lf 7584211051)) (lf 3424633)) (node (node (lf 12013854883) (lf 9150449851752004452406) (lf 12013854883) (lf 12013854883)) (node (lf 14698602707) (lf 1130496974085505032) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 7674728336952530599984) (lf 16712130791) (lf 16712130791)) (lf 136347495383051)) (node (node (lf 1564839) (lf 1008922871206674490) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675162) (lf 16846225592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260687) (lf 7379517370382741323804)))) (node (node (node (node (lf 1597573) (lf 8265006121918684200988) (lf 1597573) (lf 1597573)) (node (lf 3691405347) (lf 1117018059967332410) (lf 3691405347) (lf 3691405347)) (node (lf 6510338127) (lf 7305541231908302716936) (lf 6510338127) (lf 6510338127)) (lf 3244321)) (node (node (lf 1812111379) (lf 1008911876090232872) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 954873079279550536) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 855775198061051916) (lf 128108608413863) (lf 128108608413863)) (lf 3359063)) (node (node (lf 18143888236557) (lf 116559775957036) (lf 18143888236557) (lf 18143888236557)) (node (lf 15638012041) (lf 9150611997831264501844) (lf 15638012041) (lf 15638012041)) (node (lf 141303419363505) (lf 828753601907441700) (lf 141303419363505) (lf 141303419363505)) (lf 3539327)) (node (node (lf 10847144912192706764806) (lf 8265096208204882935862) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12618104422856248672278) (lf 1130500273828397082) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105595) (lf 936856487383924804) (lf 2105595) (lf 2105595)) (lf 16107044875))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 9150485886046581620800) (lf 1499191) (lf 1499191)) (node (lf 1585320401457348688) (lf 828759097586614280) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457325)) (node (node (lf 46731190509573) (lf 1008923970718318632) (lf 46731190509573) (lf 46731190509573)) (node (lf 97926681115941660810297348) (lf 9150611991234194735176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803301) (lf 7305604288900155785236) (lf 136905372803301) (lf 136905372803301)) (lf 3424613)) (node (node (lf 990878240020267148) (lf 981879283881033772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5302214727) (lf 9150666042126304673878) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059)) (lf 327691)) (node (node (lf 26941055131685) (lf 9150666024534118629430) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711950551) (lf 138001058660388) (lf 16711950551) (lf 16711950551)) (node (lf 17248821441) (lf 8191291225207982391364) (lf 17248821441) (lf 17248821441)) (lf 1117015860944044043))) (node (node (node (lf 13422895236) (lf 8412724189696705167388) (lf 13422895236) (lf 13422895236)) (node (lf 16711622839) (lf 8043744292016778559552) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 7674737322161552801800) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 47832446984211) (lf 100067101294636) (lf 47832446984211) (lf 47832446984211)) (node (lf 98531217821735768159698950) (lf 125358687682646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 127556100734998) (lf 1941613) (lf 1941613)) (lf 3408241)) (node (node (lf 1335331) (lf 954863182198292534) (lf 1335331) (lf 1335331)) (node (lf 16107839688) (lf 1080987063388291168) (lf 16107839688) (lf 16107839688)) (node (lf 958549) (lf 127555698245674) (lf 958549) (lf 958549)) (lf 12214255627)) (node (node (lf 130303739076749) (lf 109958276907066) (lf 130303739076749) (lf 130303739076749)) (node (lf 52233044189211) (lf 1130534359763107882) (lf 52233044189211) (lf 52233044189211)) (lf 3178761) (lf 7084324429206577840156))) (node (node (node (lf 253969) (lf 1116987273641295912) (lf 253969) (lf 253969)) (node (lf 4094009373) (lf 9150611986836148224064) (lf 4094009373) (lf 4094009373)) (node (lf 128108474179749) (lf 7453151215494289850380) (lf 128108474179749) (lf 128108474179749)) (lf 3424585)) (node (node (lf 1515669) (lf 1116987273641410604) (lf 1515669) (lf 1515669)) (node (lf 13490512069) (lf 131956697071716) (lf 13490512069) (lf 13490512069)) (node (lf 7449960527) (lf 891806189405683744) (lf 7449960527) (lf 7449960527)) (lf 3539321)) (node (node (lf 1351717) (lf 8043681236124437119030) (lf 1351717) (lf 1351717)) (node (lf 14698569875) (lf 1130512367248523272) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 1044949474571059248) (lf 16577781943) (lf 16577781943)) (lf 954868679756480523)) (node (node (lf 35737416605737) (lf 1008923970718318650) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321755) (lf 111063426048074) (lf 6510321755) (lf 6510321755)) (lf 3195157) (lf 864776894657544220)))) (node (node (node (node (lf 106663500726404) (lf 8855301932278463594524) (lf 106663500726404) (lf 106663500726404)) (node (lf 1466515) (lf 131948912394298) (lf 1466515) (lf 1466515)) (node (lf 6376087583) (lf 7305577260705321746440) (lf 6376087583) (lf 6376087583)) (lf 3227943)) (node (node (lf 5570224147) (lf 13422362664) (lf 5570224147) (lf 5570224147)) (node (lf 15235326147) (lf 9150548940839411433544) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394310) (lf 7305676342096147333132) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391835)) (node (node (lf 18143888187405) (lf 125355869110316) (lf 18143888187405) (lf 18143888187405)) (node (lf 12175328519692063694858) (lf 1117009263874359380) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132506789224625) (lf 127555698196516) (lf 132506789224625) (lf 132506789224625)) (lf 864776894657298443)) (node (node (lf 22542605918217) (lf 8486466144289054965814) (lf 22542605918217) (lf 22542605918217)) (node (lf 16577716439) (lf 1130512368456482842) (lf 16577716439) (lf 16577716439)) (node (lf 2105565) (lf 999907981678854214) (lf 2105565) (lf 2105565)) (lf 1080980466318344203))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (node (lf 11437512780695877238806) (lf 123158187999296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321437) (lf 7674638242969750470664) (lf 15101321437) (lf 15101321437)) (lf 3244337)) (node (node (lf 1243039678521843716) (lf 119853881704488) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 125908377182341) (lf 1080973869248757832) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117024664621465828) (lf 936830091722489876) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359079)) (node (node (lf 6375612447) (lf 1008900881645305900) (lf 6375612447) (lf 6375612447)) (node (lf 7449731143) (lf 1026940568922259546) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1071957877524906022) (lf 2023651) (lf 2023651)) (lf 136347495235595)) (node (node (lf 26941055082509) (lf 963875879145439290) (lf 26941055082509) (lf 26941055082509)) (node (lf 2040023) (lf 101166210785318) (lf 2040023) (lf 2040023)) (node (lf 3195139) (lf 8781560015069509140550) (lf 3195139) (lf 3195139)) (lf 131948912394251))) (node (node (node (lf 614411) (lf 1026906484061798428) (lf 614411) (lf 614411)) (node (lf 16711688377) (lf 963875880487796800) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 1044949471886704648) (lf 15369789603) (lf 15369789603)) (lf 3473729)) (node (node (lf 10256777044239291965446) (lf 9150404810258172526636) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 117661167575234) (lf 123159932829786) (lf 117661167575234) (lf 117661167575234)) (node (lf 7584194661) (lf 936833390257373210) (lf 7584194661) (lf 7584194661)) (lf 3359091)) (node (node (lf 2886000675) (lf 1080963973643714614) (lf 2886000675) (lf 2886000675)) (node (lf 6107603027) (lf 1117019159479009382) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 1044957170749915178) (lf 8121147479) (lf 8121147479)) (lf 1026920777309929483)) (node (node (lf 1062946280693858444) (lf 14362001466) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12765570287955625000986) (lf 138001461411888) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3293449) (lf 8043555121041219354652))) (node (node (node (lf 1140957193) (lf 475176) (lf 1140957193) (lf 1140957193)) (node (lf 175926223011888) (lf 116561655005256) (lf 175926223011888) (lf 175926223011888)) (node (lf 1062975421309026468) (lf 8781316788803793485836) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342667)) (node (node (lf 32437539397651) (lf 7896071249239915102252) (lf 32437539397651) (lf 32437539397651)) (node (lf 128107132035271) (lf 16107044970) (lf 128107132035271) (lf 128107132035271)) (node (lf 16108085478) (lf 114361557975072) (lf 16108085478) (lf 16108085478)) (lf 3391869)) (node (node (lf 125905692565667) (lf 9150485880549023481910) (lf 125905692565667) (lf 125905692565667)) (node (lf 12544308438262509879316) (lf 1130496974353940492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716307161204) (lf 15570813112) (lf 206716307161204) (lf 206716307161204)) (lf 1026926274868150279)) (node (node (lf 62126769446929) (lf 1117010363385823290) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510321693) (lf 16846225598) (lf 6510321693) (lf 6510321693)) (lf 3211543) (lf 963856087936090140))))))
set_option maxRecDepth 524288 in
private def p23227 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x59412a8b9893f7074c100496d9c8619722e6c5cd0d111c2e0bb82328b031604325c5950dda1c0437f46298dba18a22c1ce05087105962c1858d02ca281431e8b6504c2288453486eb0e1a1c2c70f841b082627ec1dc8a0e82cb059452f864b12d929a62ad858094bf0594325827917d62d942b3826114f6297c2078e1f1d021c2a52fc58d14d22ff420d841314be0ee453940eb81d62ef25acc25d04591d86387869f8e021a7a325c25d0b0715245db416584f609b413c8b6517d6059410a82650c96195438686650dd61c5c6eb82610b051bbe0fe827e8b0738642c68b490836104c59a83b916b105963b088ab04f609e471d8b6504da39fc4da855b1d0e0994133816504323a2c32e86f10dde160a745c04704fe0a040fb813d0362036c744ce630c593a1e2ad827b04f22d943258e818e1a1bac2c04e7f84f609e41308bea9c471ccc325870d1c45390e37886ee8be317c403e4e3b973638c45c74bef8d361ac438a468f8e021a3a5f6c0c7045d2ede1178bad1731175613f85d50c952dae2b284150b51252e5fc833b180121d60d980190ba521c60ab81b28e67085413245f78bee1bec2ec473183d607d42c685490a8a14f42cb85990c7a07cc5f881ef1296219c43688730e661cc443884ef09ee128425488751bfa149c5db8b6b17a22eb41174b6b82062dac7144bd1972a132c5d04bb78a920c54116494b83e607bc5f8863d178206740d08bb716e62fbc01a81f50a8a14f42cb8599062a015c2938bed060a1414254894a974b040c20f8ba4975b028c2e94b91976604f45c84b8b975a04ec09e8b951c622e2a5c4c1b100fa391c315463d84aa38ea2e1c58d17a637f45e845bd809201f42f685c30c3e17a42de863d1cda38b411b827904f613c41034b838dd2187a5b6c6170bb71ba42ed40ef8092068473f40eb97e207bc7428e871d122e247188243172609e45d5827b027603bc0758b6d1706011408a8e42971307bc7448e8717123a0409e8baa9d1301740f58bba9d0f02345d54e8183de2e240238bf11d0a01f42f485ed0b7a170c309860117563a04023858d01b6037411b838b04f209ec0aa842f084e10545e54e858b1a0cec19f8bc71bfa2f12740c093013a3a02741c70d0c953a062e98b9296d702340448b6a9cff008c0274e7d978e121c60145e58df61792714ce290405379e29d85951bce1b7a73dc5a91cf316546f3870a9ceb376c3594e3788d614ec71b86b2840300ec03540e980be39d40248e6917aa050c074807d040217b413d85c304f2187c11b81969ceb02345d640e99cd22f541ee814300be012471881b50b8201f4044808316de2dfc0748e748b83017c02485eb0bda17042e1867b0c3e0654007831a8c3b0174024815f1cda06c430e86fb0c55397e72f861e9bf701247364b79978e2de473680891bf539de2f486f90bc539d6018806a9ce713bc50c40e98b3603a40994e5d86760cfc60145cd80fa17342f945c98c36188c2de85c90bae19d472e4e718bda01f272ece5d00a539be37486709cdb057c0ca4e6b8b1a0ca2734c58d1ccf0ea42164e658b1a0cec19f8be31bfa2f824a5c94909ea252a18ac03506290816102807c8b8f171c03e4e638dd21802730c6011cbf1ba42f645c78b8e17ba102c5f1040a19062e486409cbb001c1694e5b80b601745ca4b8d972e05045c64e59972a05045c54e578df217f271fc0471c7d389e027807d1c4e175a72ac6d10c1521c643984f510e1394e17a82c48b8f171c30180da9ca3050406d4e4f8df2186a726c6fb0c0d392e2cc81eb03b5392637c866e9c8f1bec2f54e458c26054a721c15100fa389c3094e418b1a043271fc09d00fa17a42f585ed0b7a17042e186130c0e18040a981050822037271ec5fd0df2175a71dc25d04f138e630a86fb0bed2fc671c825d17e138e613c825517e138de38686de9c6b172431146c78e021b1a719c62300fa17242f84e318b1a38aa717c5e70b8617e405c4e2d82be064a715c0a9022108061008e2980fa18f4713c6f90bd138962c6833d067237766038dfd18191b6e38985090ba3174436d46498ab6169c6ee857e861300dc18445d38b1a04420b8c5d30c9105be0b781710aa1388e32c82809c43038c1284e1f8ab616a2706ce0d0c95173e37785cf0cba09fa70ec21b045d386e0b6801e8bab175432c4e198ace16a270bc281047a385632c86438e1a190a709c0c90265384612e80cd045d1b8e371853a8d231bc43484e0f8d421ac4329469d8e1a1a72706c70d0dd5382e2e7864704791a5e38686968a1b14342d145078b4a141c385870d0da938262bf8e07886e381637786f10d59380e2b3823a9c03155c1ae837c9bff004c00d82c29bfb0a841964dfb8406186c37c863c9bf319cc249c6d10c05123624684930aa137de2ca86b70de21c0a0b6c16b02da15426fac52103ce14aa6f9c29d053e08a42a84315862a015a187c30f00ad37c633786f90d01111e22384410b450c9614d83249bdf0bd414c82e086130c2402b4ded86e20dcc2a78de9045937ae2ca827f0dfe1c0432d4de98312060400f4de78e1a1bf26f2c5530b0211ac6f1c6ed0d6b1c0435a4de187ee0f7a6efc5530ab612a427585810b4e37763758ddb8e1a1c2a6ecc5531baf15842c14dd586d60db400f4dd389c207ec2854dd1842a09b4131457f8aa615fa6e7c34715e5) (q (ReplayFast.packedGroup 6 0x16666fe8bf888530cc41978e6b18050c7e1a185bd020616342cb85991196149c30081ef17e20c7c28288c101d70684075431f885216f4465860103de2fc4337805b01fa011418f807d02862e347348be4863f17ac37d867b063e07ac5e6431f8b1a37f45f1810300b60c7a300c3430b7a165c2cc88cb0a4e10a4081894b1766252c1a185bd0b2e166446585270852040c2c68bab10e20504466860090e3232c4a583430b7a165c2cc85270852040c02d804518022f0c49a8505174a06842418e291c6606d44384bb383d224d62c68c0117ea2f3c2828dfd12692eae2a2853d180e12a45d248cb83e607c4214858d119605043008bf5119b399c5c748cb8852252c2de805b008a2f0c0f681a1179e057c5ea84ff0a0238a40da81bb036e2e045dc8623807601ba214c3430b7a040c2c685450a7a165c2cc82cb0c46149c21481ef17e212a45d288cb177a121c2778b4288530d0c2de85970b32188c29382ef020601142c68bdf119a1804600842d085214145d2838b085e2f2a466c6230b7a23345ef4ba58a0a232a311c1f30b7a07c42c68ba50c0210b4214838b085e188a5d2c2ef00b6011403e85e90df2175c4a58bc303420152501c1ed179d252e2de8bde926b2fe42658b46919b0bbc02d804500fa17a437c8681180214141a548cb8b1a2d1c27a8b448b7b078c2de4889852e3a82300c14317f916f60f285bc8be7397c03e45bd820616342de81e71296222474a45bd8206016c022858d0b7a2ff45d8813b03ce10b4444838b00fa2fd42f68e690dd22e3c30085f28b7b040c02d80450b1a050c0f38c0100fa17ac37d867b11122fd46fe8bf903c216f2444cc01178616342a2853d0596121c2548b43140613bc0f08b45179e082c0d689348d4f16341948e5c8ce31bec33d45bd863e2f3a003c045000d040e08182d5810e02245d881e5175d040e16a81030b1a16f4214842d08860e7460245f3813a3a8a16ac2d503e2300419a81ef0be50b56081858d0b7a10b416a8c01066a17cc0f2839d0cdf0d0c2cb85990a4e151429e8bc517c212a40d08505119517ce08185bd0b1a10b41c5805b008a2fd47348b8f013a0504191c07d1cc2037216ac1f3020616f42c68e8f0859040e2de858d08520b5408181ef1d19001e028800705a1040e16a88cd059616f402d80450a8a14f41918c0109520cfc5d986710dd217b403e813b02062ebc5d5848703422222191c2d50b7a163421481f31d190b56466858d0b7a10a4217842d0716016c022833105de0c8c0f88c0103de2f7c282834f0d0a1a2437486570ce217cc16a807d02062e92191c2ef066223342c685bd085210bc216838b00b601143118c010cde040c03e8bc9064519be29e82cb0a8a12a46058c0e8c470bbc198804503e607b45e78bc317be057c0d0862305a20a3c14b8c0917f1188e33786750df21a9c3408623069e0654280848309fd23360f188cc9797120c60648cd8b7a016c02281e718020cfc4668bb30ce21ba42f6807d027607945d84bb3867e0b2c2c6842d071610a40228bb3051e0a5c6048e7d17960b52604c58d06592ece19f858d085a0e2c214804505ae121c5d948cd83ce300419f858d0b7a10b41c5805b008a0bbc46683231812121c03e813b1755302602285bd0b1a10b41c58429085e0b2c0f38c0105de2334191833f0a7a1514254805b1812303e19f8e73181b0b546f8834e86470cfc165858d0bda1ba433882d105aa0a3c1918e7c919b0bbc16581e718020cfc29e8545095216342de8429085e10b41c5805b008a0a5c168866f0ce21be437486810bda0d3c4668c09820601f2466c50109e23022465c8cb09ea23325e4c5ed0dd219c42f486f90d020bbc022858d052e3aac168848707162ef421385051791302e2438ba5177930267398a1a97cf0bc41a44bd5808a120c71981a117cd2f2e177844318112f26217834e976b1c3c2d24bb388862f222dece6b0b792e962cb85990686141429384f5143d16f65d985bd010e2ed22dece7f1766303c605833b17fa07ac5ea84cb0b7a07bc5e545bd9cfe2ecc60781eb17aa016c07e81e517ca06842de8ba5111503ae0758bc0976739ac1ee8e7f1c4a050c02d8c0d1d4e2f4c5fc81ef03ca2ecc7584ea787ba3a9a5d9c08717653ac65e38be31d5f06842de4ea783d62fe273fce7f1d4d3aae1978045052e3aaa756c0451d570bbc1694ea980fa17a437c8ea89cff07cc73f4ea98d020d2a753c1f317f939fe1ee8e7e9d4b17cc03e4bd78b860cec5eb4ddd8b1a3772751c04501b92f460b28bd117513a86265832098032fc46004e9f8bb61a1272ece5d180e0cdc6064e9d83d22f3a74dc5e900f93a6672d8b9502be38ca5f3cbe709222f8274bc58d06720cf45fc8e959bfa2fd218fc4cb063d3a4e0438bb09c6738cc0ca4e9181a20e22370c7010dc214ea31fc5db0c7d3a3e1ce8bf49d1b110c5fd4e8b80ba017c7358bd29d0f10d41a74e258682389272fce5f032d3a061948bf89cff39ac5fc4e779cc61822723c01100fa391c2df46318d4e18c20e6c169039919a637486689baf39dc03e4bb78bd601f22fbc023008a021c08a80510bee02e20e6c1cd03652e6653481a50c521bca534c55314d10a0e13981f70505297e136827e83bb077c0f081dc82cb059452f804d04aa38c45d680fa96cb1c3c326c7010c9918be368862e94bf) (ReplayFast.packedGroup 6 0xbc43834a038bc21a241a7494b9c2a09fa49ac03900dd232e018806c8e0f1c1c02848bd807622f245fc03900d922f60e9806e91130a44168487182a60194386c5e50c291c2674f83488e0f17642f280648a37037424985c48a33146c28c85a28e0b075c2d147039d0619fa0b6c16d03151c0633c8e448dff037473b81048dfb0d4429546fb89be1a2a37cc69b0c6d17d62fa80b88de338bc03146e98bb6015229dc23b02e214ea373c5950cc60a0214fc29f053a1542372c03b03ae01ba371c1431c7d0c7e02c831e8dbf012471945f3809217ca2e4c04b0b911b760458be68da70ccc74345f7812e17da06dc13d01b51b4609e8ea28d970cc47564053808a014a027c045009d0146022805080ab011402a446d8aaa11b2237c55508dd064e024819280cf016403341b180ba06c2082c05b02090b4e02582d280c70164031431d80be0c72168c04b05a10b5e02582d6832b01240ca41978092065a06ec04701b9037e02380de8637017c18d406580b201921c1c55707050e062ab838086ff155c1bf432180be0c821bec55706f911c62aa847088d31554234446b8aaa11aa360c6f10dc51ade37886c08d331bc434c46778de219da323c6f10c8d1ac637886b68d171c0434546358e0218d22fcc6e90bf119e637c8e9a8b771be42dd46658df219e2331c6650cc5195633286548c77199431d46118cca1842357c6b10d5d1a8635886a08d371ac434d46958d621a52307c6b10c1d1b1636e86ca8d871b7436146b98dba1ae22e5c70d0b951afe38686c48caf1c3435f43678cae0d9a354c6570da51a9e32b86a88d13195c344466d8cae19b230cc6d10c3116fe37d85be8ccf1bec33345958e121652352c7070b291a2e37f85948cff1bf42ca467b8e0a1652337c7030b2914ee373853a8c6f1b9429d45cb8dbe14ea1b3c68b06cd00462e580108b8b171400845bf8b7e00422ddc5bb002118be0248e2c8c5702740238e508c3f103470943ef8b1a0fba1f8c58d07e10fce2c683f287db16341f6461b85420b7a074c0e916ed182e0748b708c0f03a45b7460381d22d9a300c0e916d1054630b81508bfb1b7431b40ef811203ba2fdc62f0c1517be0f282d48bdb195c33f40db812a036a2f5c0e916e517a60b3818a8b8703a45bd45bd806a015a03ec5ef00f916661828056863f375c03342d581d22dd407c8bea82072dd4074ce6b063e07ac0818e31063e170c0748bf082cb1b442fd40e985aa03a40b28b8b09962e4216ac31f05aa07bc2de858d0b321706088801b065916662de85990b1a37f418f80e9008a2e4c5cf8b97034217ac5f8833f090e07ac74c45bd863e07bc18f85bd03ca17022dec5bd063e03a40b285c309ee2fc22e1c1f3063d16f618f81eb0b7a017402f8bd28b7b03a40b28599063e040c0f581f30b862fc4022807d0bd21be42eb85bd09963abc5e34103863e07ac0f981028b33079418fc0e90b1a2e6c088801b0b3203a40b2831f178607a45e784cb03e2300218fc0e91c760c7c09e8bb0863f0c7c5ef80e91c762e6c2c6811101462e1c2e080ef0bae1be42fe85e900be024c022807d01ba0ce41c5842d17f917ae2c68dfd01d201140f68c0900360a6c2e98b9d172e2e7c5c98e5b172a009c17680890342014c2eb86f90bd2186c03e8e6d0662120c5d184ff0a222e9a2e1cbe3179a132c5f445c1810e02245d745bd8b1a04440518bcd170a03bc5dd431f81d205942c681e717363004088801b063e132c2ccc32d17f10c7e0f08bce820703a45e840eb9c92175a074c0e9010e02245d781e51d2603a608185bd01d20c7c2cc8bf103de03ac19f8e8503d62f5c0d085c08b3307cc18f4429835a22fa18fc0e90852163418f442983e218044a5842901d201ec022858d0b323a5c5e18bfd17ea068421683a907162e3c04e8ea30bfa180c37c86d10bae18840278e6d004e120c49a459981d2163419b8e80885303a42c68a03063f300419d85990d4d03ae7328be881d316f40818429063e17ac5f881ef01d203ac2e0c045009a16342a2853d110622fc27a81ad099613bc45e8b791bfa12a2074c31f0bd607bc5f884290206016c07e80450b1a151429e81eb1776068445f84f5117a12a416585c301d239642e0807c8bd707cc18fc4290206016c022858d10e201f42f586fb0c0e18ac33d85ed063e187c6008bf51bfa2fe42658ea1001a003c08281b1022606d40dd80711701187e18f85ed10e2016c022807d0bd61bec33d81030b1a30044448e80863f3a7418f45ed83e20c7e18f88710852040c02d80450b1a19bc03e85eb0bda1bec374867b0c3e232c3528bfb17ea2f0c6008dfd03422fe47368ea109060a4c49acdef17e51a96465831f10e2016c022866f00fa17bc36886a50bd21be42eb842902062fec5fa8bc3179e068449a8def17e6009c02982e905ca0d541c5839d085e10845fe49358a8a14f424184a11c660bfc0ab81b3036a38a4466c50106ad232e438805b008a19bc03e85ed0dd2187c21488cb178630040d084871cd9232e29e866f0a8a0b2c25488710852040c02d80450b1a2f0c5e78c010342121c5a18e3302ae13bc0d981b51c5119be337887182762ec2337ca030c0210a402d804500fa2f0c2f686e90c3e01140d08e6d090613fc2888bfe8c030c7c5fd44298b7a252c31e8bda863f163418f8331066a0cbc6ee81f30852))) (q (ReplayFast.packedGroup 6 0x2e846fe8b9f00ba2e540f48b9303da2ea42a2853d1e7d3d1e0638ec89e8b00c402b4f4380de005c19340eb890e03aa7a0c01d064d3cfe24384a90f1d3cf631a81c69e7705ec2718dc89e73059c0cd4e3d8a16396c53445c9812a008c3688e3d00a103ae07585c89baf375c136827110213cde136827110253cc61fc8f309e6b363c6c984cb1aad3cce7998f3509be2bd279acaff1e67136426d8af687330d741cc4f31880220e2171c5790aee0b8a6d9c2ef1b653cbe27884ef15713cb62bb845b093d3cae157889e87cf02c41f34f2982d2062a793c36907dd3c96231801e82c7156c0b14f2385320b7a790c5b50a4d3c7e149831a9a3b12441704d199a32068468e4f1d8b5a09842c54f1b88163c662d98ef88a6f13c42d387110c8e1adc11d853709113c5e02d809d0282391a78ac48703293c4e1758c5c9d330fe41af837c90e300a4438415982b23a6271bce3708793c4609e808d06453c3e7218a688897112c22485a29e1b05141c880dc9b6736cc1788dc29e1710ac1f64d1d833e3472783c11f1e0d3c2602e815f0b7d3c1e040806490e3047c4384f0588b611e2302c4210d4e1812781c5d10cc614242c8827e8b9b17341a64f01835a374277fc4f11cd53bf62af857e9df7057c36f4ef989ce168a74cc19d0dbd37c61fc8e989a1b342c1778d0c82c715fc6f886ea82c3058c0b085ca9def15fc2e586ea9deb114c26d846a8a7f116c23d44a7898a130c22d847e8947129c29f84a29de7319409e8c609d2300847134c8785da360a612cc2519ba046c6484c25823e04546434c1b8ab6169260cc40d1d21305620285a29827304c60d8c11022e3062609cc13182a046c6124c13823e04546094ef19dd23112075c00f000a03aa757c4e31d5d3bbe107828c9ddb0fdc73d4eeb856216fa774c2ef05e23602773c4e90b452e061488b809a3334640d18d2e9dcb3864771c27f1dc3198c38b4edf881a0b0a76ec4070b45346e0d0819f1a353b6e274818517d608b2339c45b0949001e2ee867305de001a2e4c5c90329385e0a08e168cfb101c09c46698cd219f21f3c3e702213b6615485508a530fa46fe45258a4a16742944ed782562fea37fc141013a045437f4ed592da29a2769c0fd04c93b462bc85509d9f0abc766c45308d13b2e205844c9d93095470e4ec789be0ff4762c2af17c51a461fe8690926b168409a893502653ace22d8eb29d87087c06282329d830ae415e801e9d7f138c139817b03ee072a75ecc2f1a660bb469a4ebb89ea122275cc1911a793ade2b78eb58b62162a2c0c55307fe1602759c4af08f132ee1fe855719753ac623d854d04593abe0bd84709d5b02cc1bf4eab8ade162a753c54f045d3a8e2af85808c6f18dc750c69506f93a7627285a2997708540ba4be58d162f9265accbb196a045c6374e939d26165274dc45308d53a661af837e9d2f39e42d3417584de05d2746c5611d193a5632686449c17382c3884e938caa1cca747c561042a3a3611e857f1d0f05c437b4e858d2a1bd46ec470382021c0c1324e8188260f7a73fc0c70261322e08f811519151b0636087108cf7174433d4bc7978e19ba5f4cbe906f939f62a985809cef00f4037417589ba06b433f8e8304c505ce0b981750aa139ce02e85f09cdb017c19c86789cd7158c2d34e698a3e0d5a733c4df1b9139962388e619bc615fa237c45308dd397e2a98dd904e6192a72ec5091cb717443794b7b96f60b4272cc76107bd394601080649c8b0f7418d4e3f8d5218ca71dc1bb063d38de35786a49c6702bc0884323808e0c8a718c043003d38be2308e2d8aee1542712c505040d385605480e697872f0c6ec4df19bb616926eec6db0b4d375e3fe827513793726228846a981f0d741bf4c0d8d66302e6ed8b6a9813164c348c35d0d21301e2288e36980b1abc38a469196d60dfc3488710980709845f64c018812168a5ffc573096e16b42c54bfd86de0fba5fdc0a302112fe627785a697eb09b41334bf385420b82164c5ad0b450b06160801705912fc633d85d10a152fae2a6847e97d31a543524be78b5e168a5f2c6ed14d12e8e26d8ba297c71a3c35a84690a6a0df21f2c41b07c9134626c84d097c30da41c44bdf830a08ca5edc4b908f12f5e12e823497ab15e41274bd3882a10e2269c67b0d8a134a5e8c54b08f611e4021829d05852f3e10d8230979b15e4071824e89a313bc2684bcb8b66168a5cdc5b705110f8620983e08d5b2e6c3564bc98d2a1bd42bf4bc78d220dfa5e2c55b0afe2f0e3758ddb0b512ef615a86670d052eee0fe850a9773117c22e801e973b0ffc5ce4bb386d20fb233ac3f90ce925b64b68280976303441194baf83f6071a5d5c25d05192e9607b81329747017c02e8b968d93390c3644b9d80b6016413a814f024d2e6e721857e972f114c2694b918b6e168a5c7c21504d519d61af83e28013012433a8e6f1c6a39c40048194971b017c19d867897170a6417b82de970f00f403640eb85a603ac029431f810600ac18f4b85881604e25c0c02705da0b4c5bdc0eb00a11c36054810880c7018c386815296f302bc084430f806e0c3a5bbc47706160b125bac18b043a08ba033c0850056019a5b9c035062e015a5b8cb7106660cf46dd4b719b920cc46de4b6f881a168a5b4c2a5054615425b3c29f058507560ea806e9687086c11647078042) (q (ReplayFast.packedGroup 6 0x30ac68d8d168853099c7ec8428a07f15e47aa503d88f6153422e845f046640ee061801e839f073c73b5039843a087c00f4221844240e281bc8f109ea23ca803d007120d3bde2a98ef686df0dbc815493b9286104c49d4b65a06e2d9281cc223003d073e0c281ce9dcb07cc16a41cf9fa6073a592c4151649350e207902a839f13940e78a1d841607624d9c9b3178a26444f6826d1dc916ae53984f514e1073e01e81cf0a2f0aec064829d9d8608cc10e801e839f073c01e851709ca0b0c6ff829d03d60b545e583550a4e167c81c83f3205603f4207842b073e0a7c2d589b3978a29222d5c21303d606ac7a385ab178a288413586550e2e38644d985a88b5707a40d581630b5625844468d43143928365068a0e9443288427a8a1ca07304440638ba5046940de0d1819d185d3b7e136896c8a2f13940f681d90a26145c23d854508ba3b7c2d14d679892359c0d08d3c9797102c5e55035830a077a710c5791c4140ce0638234a0633d942d389b38ac626ca61bc26104692d966968d1b186d16ae136826316ca16aa053c6470e21029605280a70aa1405e2ad9016a05f103409c502d822204c2815c40707d9380e10a81911c0540a60fe8ee4a04f231c0c88b54a04b0ddc1f75023830a11fa810c2af1bed407e1fc8ae4a03b0d7c1ae8a569feb3fd433f501b8aca2fbc2d250198d1e3ab280bc5650ace268a80acee10b4d39e673c8efe9c0b103c7025013855e2a3a808c2af15053eae1398faa899f115c26749a58aa63a8a296c4130ace38643878e7b0d3e14b46f04997932e0fe44d24f258aea1544230c4611e49118e231801ea01f15847ce4bef97de0e5a7cec45309b63e727afcf5f16d5378e26d8de28beb16ec2fa4e818c6a196a3b0c3fd08263a043b08e189d3719942f14de38afe378c74d470b8d6a1a3c74d870b06fd40361578a849eaf13bc7ab4e598aca0d8c20d8e590b51402e20d8e189f2716b42b982571f251c2e059870aa01305dc116500789ea24126fbcdf71d993e360e4863b0d7915ae22b856b09da06442444241809209043a94f8b9f163e327b1cf6308e140160638232a0070dc46f44e3d83fa38f27edc4e109e23f6a800c1fb03f222527ffc25d17d93ff60fc85089ff70dc42a84ff989de39727fbc2571c393fd634e83de9fe7033c0c482329fe310547ad486d83fa21b27f7cec108f13fb62778f649fd70af423e4fe98b3a0a325dac68b17693f9e2af8bc91c013dd622d8f7497b713945ed4f7585b63dd27f0c4e51eed3e6e7cd8fe09fcb2b3c26e89169fc7005400e82c29fc32b241fb8ac69c5b116c7164fdf95ca137448d4e8186be3a027eecaef09ba24727edc1f91cb93f660fb827e97d30d745f44fd787fa0e0a7eac45709da133a71cc3f7130902ee05d8e3902a53f4e14d83269b6f36dc26e84d912493f467e88b4709ba24e27e8c4d909c224da4a6c94d09ba13644a74fcf960213744934fcd89ba136446e4ee39dc6169a72ece5d14d13f2e20a81629f9315942d3494d96c613844a64db79b6e2bfa7e3c3ff108136de270892298bb36dc6e082ed18b93f161fb8ae49f870ffc1fb88529f8313ac2914fbf90be138c3f244638aee118c2a84fbd8836104c59447cb87ee1f2a7ddc81507ee205a7dcc4e508b612ac23c4fb789b613743f04fb5908a0ffc5794fb385023b8470c4f4f9bb225b437584331e9d3ec657583ff10793ebe51f83ff101d3eb62028369008600fc1c44fab83ee37aa7d4c4db15953c862738f208b9f173c2bf4fa789d607d42934e079c0e29a27d2c4db1cc23b327d1c4e30d153a861578ecf1d421aea7d0c2af15153e7e27a85630b493e760bd8de49f370fe41fe8ade9f3310542d24f9788a215746f2452589d614927abcee31ec91a6e357869b0d2a15941ae84151ead3e562bb825097d3155c5f44f938962162a292c1f50a493b661538ed89f2312ac25181e30a493e2e26d8f8a899b115c27a84cc9f1f0d442904f8d95ea138c4914f8b89ba247a7c4c47f08f612e41614f879f0e20d41ff8ac89f0f0ff4200883a9f0b00ec0364f83829e1b9a7c0c1f503b13dfe26d8a409efb136c5754f7b89b62be27bcc4db10793dde22d84ab08f53dd62ba849e9ee70a841934f719bee11aa7b7c10110593db62b2841b1cf53dae60284368d5b1ab421c4f6989be2f927b3cb650b512e5e26d8b969ecb159c2d34ef788ae157477b4e0f9c1e19d27b1c6950d753d86154829b08f13d7e78787109ebb13c43244f05895a3c127adc56309e216927acce670a1206742444abb89de13d455d4f5786fa0e5417584369eab0dcc2a84f5388362f127a8c41317893d3e6ed8e189e9b136c5374e058b66113221ec43d1c0a29a226ac45709ea13527a5c2af1c013cbe7978abe9e93053c4b6c96d1bb1350e0c88d429e43083c7904e37829e38da78fc4531e3d3cfe2ad8e7c9e3f156c6f246c98d921342269c55509a53c260f685228a6f158c0c88536941b13d45064f0789de1922269c4db08a6134a5e1c56717852dde0218b7680c702040314871810221c2003c08b000d38960488e248733157c1cc4db3868636ca777c0491e113b3e26d8ece87cb0d8c1f243e187ee0f8237ec5b30df91c1e04287068da7023c3694ba9865e3c7a5d0c0291e0d2e7e2da8eee88df136c2374b9587fa303a06dc04701b52e4e02d858d00be) (ReplayFast.packedGroup 6 0xffc345508589be39f21b3c095028a0372008c3670021420e2eb804ea103022c0ca4df789b637da83fc56704e23a5a73acbf91cea3bd27b0cf61064d2ffe12b8bfe9f0309b46e8827f03563e0283ec26d1bd541ee0bd8ef4a0f30e7430d460b84de182a83bc1ef095141d610e822ca0e70844838c4e9030a14fa837c4e908f50886110801e9d0f15848378e8714d141be0c88ecc99f7022c0438cfa9cc30114044807c982b163460a4c1b8826306a5f7c35d0aca2dac20a8bee8177025409e80ba8cd30a4c18e8669056933967308ece99b708541314c8399ca336c641506d881a0e22672c11f190532f602e805b19c903ae19f80ea8bab17546e84cb78aae10043454c8d98ea32f408b8cb69907323408a8c8299b7046c66d4e5b9cb6142a835c22b051941960129064a0d300940285067813a0372247c48f0aa141960d1804e8c033904300506385ea3c8a830c02100a1417e2b0855f12e94176009905c9903017402d8c80a0bb006c162505b9056104c4144f0385420b9a007c21b04a600fc117400b8016003c36f4eff89e23bfc0fe87131e061c5a82cc2a907e63f4c23e423f808e012411f505789ce076282ac32f0695414e81c801f018208ba071c21b01c541462ae84f50b490aa62a583f305520c9a360c6c10b51413e2c684070591413613a82809ccf3bfc73a8e66a097094c70e504987f6411e138868aa08b094c5a1428b841e16d4145503f8086410a071c25501c505be0b7819a941b008c04b8115010e04145068050a06f0cdc14b82d0a05b025c09d8104a04b0c4c803c44306a9400e036801706593c9e2028f269ff702240294fdf8bba0142705c5651c162daa7eccee111013b4e10a8ed286cb02541b283969f7b027c04a837e9f470d741ca4b6d96da01427c4c2ed1b711ab61fe86ac9cb7396c2bf4f59872234ea7aac2130b953b3610a823a9cff139c2da820f0a4539a63478e009cbb13c477f8e2f88a2137c38787110e261ad435b85d11eb1385e0fc84e11cb9384e20790029b3b136c7664d9785fe39a2211c403084504d62038134938713a44e145c7808e171a5bdc13b1c2d1b8e02d86e28c4304f4811419585e2009c02840078c42177402780050329000e00382ef09261b44006800316f535062aa8fa29a3710dc60285a8991f15543454bed81fa384a5f2c04105852eb60a783ff0871082658084d91605077e10481de967b104c70c40e581ca0942110c221207d181e3038a3c964b120423d845d058528ce51884f51465283672685d8935729fc1fe8a848a2f15dc25241cf857e145a058c0b1030a073c4d549c388be05fc23d49b39f7a2c9459e459b88be166a4d5c4e512d5265e2bc8ffa92d7082c0ef45cf8312173a4b4c21b1c5d182e0d681c28847108c5fe460787f228e2301c60b0c0e180a0dbc1b704fd24ee15d836b0711225626e89e88a6714cc2d4487989ba2912398c5751ea916ae56983fd15e5166e2728f88816302c40e780c7027110a61fe8a38826b041c81240b1826a10340588fcf115e249c1cf83f51f5629221cfc55715a502c6058840b0b3e13941cf84ab112d0e7e27280b1026a073c324840b080e0fd42cf84eb0a4e0d0c1cf8f4708162f14206840707ea10a407e8e7e885329a437b86630dda19344b58fd904e621e42098428873f29a437a86af0aa6401c2d5843708263f7c5f289c08397010c23c40b1880e073c058902d17d902c609a8c8f080e1034205835507ea166c2cf81cf09ca044c112822b026204446ff8fb903ce14842398f47022237fc2de817703ca0d540fa81e301fa006c058832b0aa20f4c1d18559073e26cc80188951276072c3988081175924ee579893b082626aa398c6490e622eb421a8a0c912b29244b4889514d22e640c886ed138624143268996991f073c0638407026238cc1194bad991e340461387071a0d1cc66cb8d41189a346c6ce460783d61cc40dd8606826b16d40e784e5206e04d42d1416982d206ca09ac135175a04e25f2c26f17c940de20381cf208928367ee9037141941167ff902d818e087c81650438536007a820c25d206540de2a98be504de24724d5ca0916922c4c65d89aaa0630cac22e829b08fd3e2600a801d1f11408e04a80dc8ba7083c0ef41cf839e16d42e984e5081a03442d185491fe608cc0c2806e8ba7174c0c286228ba7073c2e9812f17ad400e19c8b708ba713942da8f450b4615142f5847f174a37fc2e94d6fa00635ba7ecca690dee198c1398fd9114d400e81f9002910b09cc7ec43db8c9a1b841ed826481c7038c71081ef17a9073e0e7803b204601ba0e7c1cf09ca11fc2a69004910309b4140487984e629a437b86631fb221e444288830ec22202768c26d0e6535be10d8ed0932f09bc39941cb94d22f1432486ed0dee193433181cb0b260a042198a0d0e66265a0e5c55312d609cc0e58be51fb213740de8267111525ae2a9903704da1ccc1338be5098e236a4b4c969082625aa61fcc3f1ade0bb46b95023a04615340c290049eef101c7bb502389ca073c8114f7786ee041c19383f29a37121c5c0489786aa14aa44ac897082622522e7cde92072173a510c577044215424dac1e30941073e0e784e51eee061473b45cf818608ba0e5c2730b9e09fc32d86590c6a19346ed81cb2062137451087331369173e13985ce98570a6481c4b6596ca)))) (q (q (ReplayFast.packedGroup 6 0x8c2182c21b04aa2f3217fc25516850b9e10d82551c410a8616d8672853b09d4136880084c710044144245841e0a1a112c4e706ad080e15d82bf070e0a720cbc21f01862f7a0cac4d91fa9064e274847e82b3336c39981b10bf60412075c1ad042a09bc13140e184de278a06cc2731a81034e061813280f3060c069823280a70234738400b8b3e04e2004c03d2085001e8558c1101c242d463481a100f2428c6308c7103e631fc0048c790a0a07ac635813d0016431c00385d70bbe393c320862f1c4a080c06c8c6f04e625b41308adc800f002c0048c79000e31d48558c1101c242d463481a1218e014c02a8c7305d23c8a005c079000e002c63a407980f231ac0f58c7080f3002463c80eb000e31d407090b518d242ac60881a1218e011402e8efb1ce2120c2ed805318e60a6417090ab1822038485a8c6905d201e2029c02705e2014a004c0090326001c63a815909060b940ca800b80160ea4779415982b231dc63f819318e207ac63584cb216a31a407580e1215630440d08dfb0c4a1aa446684fa832b056463b805f032a038485a8c69218e056463b805f2156304402280eb000e31d40d084831bde4324639419581d6038485a8c69215630440d090c7008a43120c9c00703250566638800718ea0a8407580e1216a31a486381eb18d631f417f90d517e6120c86083a520f231840a28c7a81d705647b9400781d6001a005d0bf18f5001e0ca8c79000e17cc6324007a16a31a40ca8c79048a03848558c110342431c003822500160e2c0738237032d091624382448017002c075c33d01d631ea005c19518f2038485a8c69218e002c12240eb832a31e48558c1101d60ba485d835481d7065463c80e1216a31a48558c110342431c0758244844b065463c8225048b002463f422581c242d46348c61032a31e4863833f00160e2c1c88c7b088610aa0cad0b518d242ac60880e1215209120c9d0b718e902b61128e3080f3068486386e8801302b48688c6d18fa064c6378c65218e1444188858906b2130c2218483092231ec63a8079027e00241c880f318c1064e0f88c690342434c60840ad83e231a203dc13f1cd901e619e8c7505fe3472003c01b000e31d403c8c63015a0cf419b8c7b00f631da056c0ad218e0382056c0ad18c2123485a8c69000e31d463881e503d607cc6368c6b18fe01740af848721621b7a049c3e9085901ee1f4832c8017121c85880098012002c16b4079848a42d463480ad18c2050402d800718ea121c19f90d118da17c403d4007815a3184246807918d2001c0c98483215601ee6088c7103ca07ac6368c6b218e068477d4079a186064a003d0ad000e064c63e849718d206840704007832a01e403d8193090602b463080930036015417482df071603742498007219d06560c9819518f20cd48538c7e832b006c049807b015a31842eb8e5701ba0e2c85c419380360b8485e80ad18c2123400d82e7015a0c1460890cd0716318404980dd0326124c19a85dd18fe06546398cb518f90c1600d83048327006c17082e905ce0e2c0568c6101260374191849300023f7a002c1a11ff600140c9448d827a3192056c0ad048b31fc0acc1f318e102b605680e1a1a231b2056c0e118d2006405580ad16fa31f463782450336125424740e1802603840d090b1182231d42cc8c7c81c3431c24e80a918c6016c00d848d18f60d040708c110be231d40ac8483060b0c1417041598be231d4863815918ce0c142de45f1a18e121c0ac8c67215e42cc63c40e1893a01240548c6300b617c471a80e118ea420c78a40e1893a01240548c6300b639c42ed801b01c2015417482de891b006c2468335067e31e463a83a92171123602490c7093a02a4631805b015a02ac00d85f11c6a31c40f58c6b02be3c542468c74893b02a4852448d96fa0ea463e848d05cd126624c849d0aa1435617f82de9ff706847fd50d3833a42cc63350d183ca31c2867d0c318d143360478c64a1970bac4444d1d867a347463a50c9804e389a68ec341067231fc63b82a11a39175613685d4a18f0234632506581124192862c6df210719e40029082a187125c63e4305860a31f2860c05d02be056436f8c67034216f46084f7398fe0cfc19d8c751ee631da85fc13f18c942f685b8c78a1770bbc2218c78a1730b7c85bc2ff18f938c614f8e3080a7022c02950b583de31c271fc1b11c7e13ea17dc2fb006d3bee02e8efa8be704fc09e8c7b18c2110c1d0842a832f065c2f98e4f0002420a859c31518f942c60ce81a118fa319c60890af062a31e2857d0a9215b3044855c0f918dd42a604881a105de03aa853c49118f94296631814118c2428e0798c6ea143074c73b4cb585f23472641cc831969427e1d1839b0aa1171e04a85c6863b415426586830ce20c7271bc2751c6d427600682d09a3f347c69e819f1891426e13a826d0ff142660928ebea12f09cc13a87d898a70bbc1758c52806f00dc02b509588022b325e7c255179d38366ec8e0d1ba130062d98c009f93163420185a2991b376c7e4449f8a86153424f452b889614aa612cc25191938de1ff8e36a1270e141634e1789de385a848c5430459423e27382c8a11b10ac2b885b8949f293c1ff8810a1170ffc1fe88489f773eec1ff83fb14c53f167e28aee9f873f0c42c83fb1675422626c8e7ca02b4054440508784ee) (q (ReplayFast.packedGroup 6 0x3fac4dc502d901a26e48248a2a9ff73fec5435023a0be15fa810c9d304da28ba7cccf99137209cc4715015956e28bc4b689788b13152c2a785889ff7136c26f8abe9feb425c406827711f13fbe1fc8a829fd709b4138880c9fbf10044114fd788020ff44154fd58abe0d7473e857f0dda1a3c36f84671c013ab627184db1229098e1fc82628d7b3ab47fb463b9e7605ec0fb863b0d793e66137826d11f13e3e1378e7c9f1303341c44f839536404c55b4f73819e40ea7a6c5b31f1d351e1768d4685670a441594f2b86ba2f1a5cdc25d17353c8e2db828c9e2f0d7436f43d987b208ca5d8c0d11762153c8364f158b6a3a72188c3111a793bce1768d1097c310145f04ef18b663a72777c0fd1da10b4619882d087b3153c1c4401187b200420dbc273036e3742770c5611cf93aee6ec86f70cc63892742ce851fad3a9e2008e0096db2db40a94e1181a23a9c8364dc388023f9a6d9c5b306a2149a385c4db0e15317e13782710fd1314e6298c5f1f12370a6d6c477098936960668bd704ba38441e3821f0b7a38741d98d5d81ce03ea62dc1f30509127e2a68543094a07c424f4c539b66314c62d4cbf93920d1c4f54c9391a209dc3f549979b5a36942658d5c91b33a1c46c40338066015a003c0070236045c65f4007800e045464942318462015a31dc63b0c15029e0538e18806b00d44cb80569d2b04f46834c8980b2017c6444e5992d2042a6aac1011cb1265e07a89971aa93a462ff8667056936260fb81fd129d35962aa8557162d33fe02e805900be32825b9cdd50711265e07c8b728443265c1104b7396e600d411781f119fd35567648f3899ff127c674c2d9207129361b18a4c92d316342a8837786ee25a2662c40b026525a61ba801e854f0a9c4b44ca7906a211441b8f3118f12cb612e8284919f09d437346f186620cd41978dbe8b8b233c43b81fb113912fe5a78415165906c60af81b082d7210c1ff8af082cb2b4c200884481df00d45ba40b984ee239a041ccc5097e3a543868ce91c3a08d4117816b043e020c6b289fb039a078c6538d551a7200a408d815f009202e4147801f0086360c1488d89074a039a05cc09700b617d2041c22f046a3a5425f870d19d233146be8083030607bc81c8d39051e03bc05c808d19fd03be25f8cc500523e1465340b9809206d404b805b0de2329c0e88d5502be3bbc2e285d902ca03bc05c8e91188d1bc604b811b0de1020e74a8d7d046a331425f870d19d2025c75d81eb194e3554014811b010606ec3784ebb897e080274ac2351d2a03ea33ec0b90bf2179c03241318cfa04c225fcd7d045e087c11a8111097e3ada088c1310272101c0884eb79c3a09e225fc8bd03de08bc2a6854300760a342da85b103e640e431181851b22131425f8ea385b212a274acb731b213a4608988ca9cdb008c043804e8cfb19f47154c9f80ba016464f4c91810e01fc6484e4f89d212e472789c31d8139ae57c84e3124d16262c484a89cc30abc31b494b9296380a6fbc7331d2a380a6f0c5551bed1a7e326869f04ca14e46f0453f895e14fa729c3471c6d14ce35186a10caa1c542994e4f88f22ee40c384809c97270c7f74e4587fe3e0a299c53318e538c64f183ff0ff538960a7904c9c43053c4404e1b9bb639aa527ca4f08020ff440b4e0b959e13645684def898e06c26b7c14f202935a6154847e9ab319347694a739e9a29ca055c0ab01cd042608483f2815f02bc0874d1d868e2b7a5bec56316f9283609d8a0c81bf04f406f4d1b8aca3e62305c4dd0c1533ee02e8e60892316d42484cb58662432a301ce4b0c0532a60448cfa990301fc8304c7f841e415a63ec1152059174e27385d2976710145d94c7b80b23202296c3f70a5931e62ab8ea28c6f155c31b496b89ce25aa120c047048131de0238f1698eb03248174c7384da0992302c605204531c61f4842498df00fc70d4c6d8282419a162c03d05360b12635cef11b1110f614c8e5284fb09f421e4c69882a346a5b7c4e716dd2fce20a8bf28d5b15b416684510322122a2c1c4151cf50e5e2c18efc82a30d742af83fd0afe1ab437686eb0dea1a3c34b86af181e38041cb8365086e00b409e80b9011e17e40a84c67896a3ada632c2151c151a6e1fe869a97e7053c5f94bc78aae2f1a631c3fb02023fd2630c2ab1d651c0e10a8702982b09d43374c1185563ee25f9ce191dc241325f5c58d06d23eb40b642458b6a09125b1c4d91ff12d866ac8ca9037635a25afcb5f16c213d45b14b5f89de13c45af4bcd80b2011403f8e909713095482980cb1c392df622b8eba926b15542ab8a94920701745c448cd8082424a127c24f04a307bc12847f784ae2d0a3eac21b1add1ba613c8d608dbf085437046a982ee2d62339c1ef0509190679f8a69178a1bdc21986631101133e27a84ce8c5f0c34160462586220d4a001c331000517ee09e81528be7136c81045f18be21f5c13687d48be309cc13787f68bbf09dc13a89028b3309dc13888f689f713ec454458996d20b7a282c0cf0186118227dcf2b1145127619c8e44826f00fc01d8136892f01140d08e26832b06b40ca44958436118e4b484628923139c60a448f977206140c9410b8146042a101c1850b42080c246cbeb04650ea62738934870f09c473e432da07208ca191c45b095e3faa007c00f208908c610d82550196) (ReplayFast.packedGroup 6 0x140453486ed0dd619343218823139208545e182710c923a3411d873319b603fc0a5824101ba3f5c1ff8a9281bb057c1a081450ac2154c1c3826b09b606c471f862d08a2398c36f838d01b90906326827119b62a5465b84c71565052e53486ed0c9a09c466d8733020203f410a86eb0c86158411d818d178619241a08e8d028a103c2a9842f029609042018bfd07e20fbc30d835b0a82152c36f8ddf08a2114c55c424184e215842a9826315220e1c1358fd509b606c421086a70c65052e1388a95104a32dc2c6840309ae2e4208ec0ef023a25c41e28feb14d22f141ed86ed0dd61bdc32687550cc61ccc82d8101145638845504141970637ea08ec0ef1fd625c42b0814b0afe1bb437586f70c9a1a3c3218663178a19241a083db042a1ccc66d8e8d047e08ec02d8141013a057c08e85c912da090413f8e21022a04647888c0f152517262b0857f0dda154c4068a4f144e0e1c6a08fd51bde108e7448c6c87b73fac4dc87f91e9227420a5c9710ac23fac5348bc50c921bb437583410c9a190c4e482150e66336c746823f047605040af811d07b625b4120814b023239cc1c38d410c6237ba1edc0fd0aa620345138101080228ac7ea84231451047653486f70cc62f1432483410dda2a544168a2f196e25b413f84c7037a052c48140ef815e04744b889c9042a3a3406a80c704ba2f5c5cf80ef01f509ae1378d40823b25c413583db023a172410a840d1bb21bb43268bed18e517265168f5f076628a21edc26b078a27447af83b3139909ae4b885610226272408e83db04d617245168bc30afe3d7c20784130dda28a4515864d080e3b4c5fe45c982260902135c2150ac216442c9882904da1dcc3b88a2d178615fc7468f5f081e104c20c86ed0dd628a4515864d0d1e190c2038bfd1f7a08ec07e826b02be03742ff8be3055a3baa1edd021048228ba08ec9c9015e09e44b8811d081616cc7cc82d51df1047620580c70be902be057811d156e2b0c4bf89db0aaa137c1ed883304e207fc55487550cfe0ffc2e447559bb63a0c70c840f0e061cca30ec4131dd90f6e08e80af01a2276c1ed840d156e2b0c26f855512fe159c30e836920da04e409982c501fa2ecc399840f1ecd1d4e7d98e23081e1c0e07e8f268c3b2aa41d9901507ee17261e28aae87b709b46d28a3687130454399411d815e369408e41ff82020fec749411d92e215840ff89c9023a02bc2bf86ed0dee1934331873301fa0e245e2840f1e4e0f6c4188101154d0f6e2a984df1eba40b437783da87130f141c441ff83fe02bc08e89c901a2158420685c90afd07fe057811d139218744be84df1b4a29a437b86630c9213cc5e289630eaa1d4c089900b0c82297c09f81ff0e011876068840d12f217d653485c98dda3564099411d815e04746d28fea823b02bc08e89c904da17246d28a348b9303442068a69178a3c1c375840f1bb617245528369176641b416281388b932cf420d8aad075a2a7208ec0af12a609b46d28962815f2a3c057811d14d21bb42e48a7f151a137c7ef8f3e8b932a544168ffb196d0f6e10a855b0c9237644b686ed0dd61bdc5e1813f0c9a190c331834119b608ec52f808d1df50586787864e815f2724057811d02c229a43758ddb0dda193420389710e66386407e840f07de153c7ff41619392044c08e816112fa28d4120ca690c922f1410a896d0dda1bdc1a08e8d0c9a198c399827f011a1b8a0b0ca691e0e3d7437686eb0dee193432186630ab628944b88cdb04fe3b340fe81fb0c39047608e89db156e2a6c0b084c50582404c6c2416184da097451b411d823a058454c8f07152d0586546859114d21bb42c98be31e0e3e8208ecab51e0e2aca057c161015e276c41982710e0502be057816104c624d41208561023a085473e8a690dda1934399882509be2a641ed8aa6823b274c84289d8815f05840578271104502be0b085f50ac215fc376868f0b92272c3fc89cf1be202cc08e825d045e02bc2628cea8beb254c13887ee88cf40643874161951e058423343db87b62f12233c2410ac225d42bf43db8afe1bb43478e9907f20f6c2338f3e848324d44be897912e63da20b0c5930b2217240b08a9b156e2b0c4bf8aa906be090438786b50d1e404c238838102ee02cc5eb42418ace2fe4560416194d21bac6ed88270dda164c2c8897113920584548901117c505862b08a690dd6376c0b08a9917f22a5a0b0c93514d21bb437585610c86085411d8e8d04821a3c2c9859102262f8c7de835f1be20ac415681610f1217d2413cab50ab62fe455948259ede2a8a131c2631ea62092381c93515362adc561897f13b62aa4419826309be1c0a2e4c279098a209c1c58d7f01e603e407b8d0919ae313c66680870b9125de0fd827e92e725cc1fc897692eb1bb449a8ffb0d163fbc53f4829939609b45134827898a2db47f58935104e25d47a98ffb10512db60638b6ca02b2aa47b68a9ea01725fc76a89629ea710041fd8a90905319fc3458ddb0dda408c554900b153d209e41988291ea6209a5b6c11304f20f4c217840b170a04cc7a28e2b189e333466b8d09010e008c09e8b6c92eb25fc4bb8f5312e905ce0b981b2955709545554a8387f62a0a5e7c0cd179d2aae0668e1c87133fac517882d1556053c80a436d90460ffc542436b87120f641b6836b030605f400f4feba136))) (q (ReplayFast.packedGroup 6 0x15fc37586ed0aa6204c40c870b1021129e406881310220e6440d41978ac2302c77583c5018e102c1e6857f0dda193409c857d0162065c73486070b9611162c6840b016213a40c28bdf0b4601a41968e27094e153c222829b2055181e3038e7c9dd715847758eed0afe1bb435a8a411d9e28920cbcc0b081615842c9857f0dda1a3c77d8f0f018e04e4672840b032e2f7c034848f0a9e152410e82ab20863b9c1be844520564072787c3c50afa0f340588f0714a93bee60583c51dda26f64de8a409ddb0f346054eeb98160f1451c4ed3830a065c5ef854d1c9f087476081929c9713a45dc8e4f1c96295444884af0ad6294a605cc0b147d26f651c89bd1449302e2b0857f0dd6302c51d4ec5981e28ea08ecde3023a3e92761c56b14b938462c684031e3124a6442892890e721cc0db888a96fb385c3eb47b58f6a2e7439542bb9c220aec2e749f183222df2473c2bb2071234e22b819109170b34245435b897202c214acfa913e209b4770402f931605ec3ed835b122d00462b08fa51bb21bb42a984530dc20a5437584db00220dec72f8ee08023376437686c7174615847d28de3005e114c26d88d31dc20044316817b11cd242626e84d91211305626c8c149d13137447d4e739cfa422426e89089cd313645234e5f84da09cc4724ce591f62bb613789ba8b03339451241af8ac22bb42c040119bb21bac32186ed0c9a15842a982151da238340d786df047e02840084e3f85da31221ccc35d0ac20e6256dcdd90dda1a3c2b090891c022b6a713c4e908f615346fb4dfb89ba235a666ce5f1e7e09b447447dd84ea09cc3ee4b6d999a2db21ccc4571dee0b342458239073137de7f9903c9bdf065c72747eb84ea09b43f547d384ea09cc3e94a5991fe204c52c8ddf89ba421a6eac89511e52a8655088389acb3b0c24781930a9a01e24bcc26d1bed000e0438002839f073c4bc4d59895e3dd26aac01b1eed322602d8c88848f154c6b240ab848e02aa684c5550cdd33ae0228e26863b0cbc18e427d8b2609f224bc089092d33a61fe8e7c8b9f173c06740b999d209c405c4ce98ffa09bc3ee49bf937e09dc137880699af09c43e949bf91e609c43f246039e6e180c4df49bd8b2633942988ea091a7205c47e826f1379205e139826d11cd1fb63f6827711a5177e2ef8816999b23fc13b88128e17114c38549bf9e6e26fa385c35d1eaa1c2a4e2cca7120e09bc4e24ca784e609b44794c6d91fa09dc4084c6384e609d43ed481d98c6241c13b881c98c709cc13a87e497db2fb44dd8271101d2fee4f9826d14a916262bf86ed0b2616447d28ec5133609b451c45418a8216225f6c27504da1fea5d9c5750a9a2ecc81c4be3864e042259ecf9b1e7d128e0f684a292db2cf44b649cd8a4a172a4cdc2af13b9172e4e688fa86f7154c2298fa506f6172a495ca5513362c74495882913e52ece16e84a890972c541ff884a92ef3c1c4bb4b9187ee0ffc4284b8390320ffc5374b798e1e2fe25b6ca4b196e204a59ecf07152929365268a4a92ef29144bb892291df21041fd8ae490cf3f1c577482d905a1f1413b88668fc31f84401827711dd1f8613782710fc12c9652d8c0f14a1202647a880904de1f9a47ac27104ee23d2578ca4104ea20f2316c62d11450a8615081f11ee925e60688bb120da06244bc4aed89ea1922565c7bf17461eea55ac3630836318a191c18906452a9e674849e92e725cc41e4a939e622a4c551c3fb158d2a6654c87c895430fdc41d4a9987f6229254bd095107d2a564208401159d2a4e2c98ca692db25b456841ff84e207fa548c0cd04652a2e727818511e22a0e0608232939f273c565497f8aba25fa4b1c4dd15f523c62a6821d043e20167608bda871b0e3457547e3900a1f8c13888f0900b09dc13788048f87258c3e382730f85241648287e304e6206a482c27504ee241253ccb7917f608ba51acf771bd128b64c383fd1301033e1168235019e40e2515cf73207208ba4a8c95104e609b4468495192a209bc46949d98fe20ffc4c349d39472100440749d18b263d3a4e7c401107914966ec86f70cc61924292827e939b26ec0758a4493973edc7df49b9819640e24cfc98108021fc24c5c8a308021f22150c575054125fe2af8561133d1a9e57d898b1242290c41489e683b31a9c0ec497d94f21374482497983023752486c90d09ba2a2a057c57d015d2446756891109ba2aca4bac3551f2125ce1fd8ae092bf20a44f548dd91ba09bc4af496d8802210a4b1c27704ea21a2470c52303c620c62909063094520b6138826f0f8520a60d68e0c904f03dc1444825807600fc09c47f986ee0fb2318c63115d91fbe56883fd15e11e2600d8b888ee713a481a4771890211ec592854d00822f7a2c0caed0b1e160441f46a79f0a076a319cda507a518c61fe8acc8be3136c57d45c98be217241f9c27104ee23820c5c01d002e062a084c369080a042405183f28c5b0ff4453460384ea1ffa2f7c5ef0c0517fe734870e8beb0aac70045c984ea17c224ac5b30b4211242904151882a0542210c0b31d910fc60fb8a5e87df0fec6aa43db88020fe4428438d87fa2b2a1c3cf5f14b50dc61bb849486b709d465b426386e23c92120ca831045052e7ef8a7e823b0aac0bb8bb081ff09c459e841302021a7c38740dd951e02be08e8da512e2158408e80ef015e) (q (ReplayFast.packedGroup 6 0x15847c58386832f0a5408e8121032e0fcc4b685610afe1bb432684e90dee198c0c28f810d1e390c29f8553035e27f460a87fe8a7f158470585ca87e704840cb818502d60474545853f1fc215842bf86ed0c9a13a437b8663030a3e0434783f3035e277a0cbc16b032e14fc14a811d12d914fe1fa85b31df2132613c82d4832f0a540b5811d0ac204842bf86ed0dd6065c7998e7d04ea132429f8f0710c114fe2a9870b106d13262b08f331cfa0a5408e8dd6832f15842bf86ed0c9a38440cb8af11dc23de42648ae10a4b04047684295824205ac063840b02662e142be8295079a02c42228f070be911165ef84451c650a5609085610afe1bb4326816b018e102c09980fd1da204742be829513c9132626d89e4852b3e944cd83cd01b906be0c281ae84fb15842a9827c832f15842bf86eb0dda154c26d8ee11bae1c2c301416b823a04842b0816b032e3e1c26485c9052a39f2264cf870ac215fc37b86630dd61a5c37986c30dda1a3c326818509d23e04264908913be27744f58a8b1fc227241cc89e6899306146eb8603035f1a6c700419782d604742b081210afe1bdc3318197035e0a541cbcee1167a18b46aa83970ac215fc376864d0afa02c425c88f11fe627345dc830717b50a562b0857f0dda154c26e8fe5123223941ae827d9c1a132436f41af832e04842c88593199a09cc13685610afe1bac6ed8b6b11d9065e063816b023a1584090857f0dee198c376864d0afa061476984e917be3e042a6847f055602c40cb81af0b1e18b43f78e3d197e278a0d7c5611cfa2b6c70541978afe1bb434785910b26065c65f827d13fa38045fd419793de38044fb416b823a04842b0816b1f1600447c3838680233e2c0cb80c70ac215fc376855308a6378c0bb823304260044370835d102e3b84316900f122d05ae08e81210ac205ac7c381af15e23b844f28f7d0c0e3de20d7c4db17da39f20b5c11d0ac204842bf86ed0c9a154c06381af02d627947688e0d01fa04cc1fa8ee1052a132478b8ad682d7031c2b0857f0dee198c37686c709b6378c73e8b3d02ee18b4119816b072f1bbc3f741af824209b44f28121023a158413685930afe1bac376855313ba1c2c4ef416b8a9e101c2738a1d03562e5c18c8f0a823b0f140908561023a0e5c29f80cd040605ac73e84dd1fba1f6c30388e482d704842b0857f023a0e5c29f80cd04061bdc33183c7035e25dc0b541af824206bc7dc84ab0c921494275906312e914fe066853e872f033410185610afe1bcc2e886ed0c9a15f415d840d078e2e9405880fd1da20e5a303c14f1dbd122e59c83fb10ad047608e80cd17da15842bf86eb1bb60f647d88e7d1efa2dac56b43d98ac2136c7d28de31dc20aac0bb83f507b104762b08121023a065c0908561023a2b5c2b0857f0dda19342458ed101fa187a245c40d019a15842bf86eb1bb60dac1558fa516d6282a1f9c5610afe1bcc3618acd14fe2b141f98457091517d64af892487e72b340c888a2872f278c4f588e5197e374a13ec27d1cb5065e4f28829123d04862b0819702423bac1cb83c50afe1bb42fa89090c0e1f1c1f98cb68f8f295447e8e171121181e40f8b7d0f8d0fe61fc88148beb0f342b0857f030a13a440785f508b611fc1558a390802370c5308603211117d637986c3101a29847618892857b061476d822d05720af481c4397872e048477583cd09ca16cc0cb85f51f7212ac27e88e08beb15842bf86f30d861bb42fa88110c0e23fc26e8b6c8c0f15842bf86eb0d2e1bcc36186070802204c73e8ff507322412409c4dd12fa0e6447c48118ac215fc376868f1c22129c4068a4b14ba10041bf8ef70166084c5ef480d830a1bcc36186ed0d1e158430384011d4e1a6e60782ab016620340c945f58f8e27c440d45df88a61ad43708ef5042640222e5cdd71cf9129e80e8a4c872f0f14090432d82fa0cb2090c121032e15842a9857f0dda1bcc37586f50d861a5c1cb85cb149e129c52c85df1cfa137448487d711fa23e46e1839905563ee44be45df98da177c34d8ff4894f065c2b0857f072e172c52786f30d86129c30185f5211229822fac1851fc229744f88892891f0aac24744a7872e065c2b085cb149e129c2fa8e691cf917d60c28a4f0afe1bb4347881117be15346eb85f503252046527857f0dda1a3c0598c0f1bad129e1cb84e9030a065c2b081210afe1bb42e58a4f0dd61a5c37986c30d1e3f8425386071b86303c15580b308fe20362a68bde8c0f289c52988d31121172e0668faf0b9614fc73e45cb84063a2229fc5c90407080c0c28d6517be24ec15f9038872f158409083970afe1bb435a853f1452296c7678a4a8a7f065c1cb8a4f0ac204842bf86eb0d2e1bb434789bd1cfa136c5398a2f14a2380420a8fa305d638221cbc561032e033429f8bed072d14fe7dd8be105563e945c143979efe39f2090c121032e15842a9857f0dda1bcc36183c7072e172c5308a59030a13a4449853f1d85172e52785610afe1bcc36186ed0d1e172c739868f149e17242e5c1850b962f7c2a6821f1c9d172e05980cb0182303c7254397949e15845458e89070f172473e4121832e15842a9857f0dda0f1c52781210d16136c1c38a72824328ec2b083c7149e172c2bf86ed0d1e181c5378b25024210541cb4607949e15842bf86ed0dd6154c3858dd68b97) (ReplayFast.packedGroup 6 0x324008898c819303241dc8119028200444cf8120823304841fa811901920f340638139026615f422281970022259446b816b131d065e090814102320324008857d079a02c44cf4121802204640a0819702420a546fd898118f2260a090c1af0242073c4c1855f0701073e4c983f3134906be0c28fe112fe26042bf86ed0d1e06bc4c1419782320324008857d0816031c0998139079a02c42228fcd12a23cfa0b5c1fb16c505061e280c8824313644c741198022032408c83c5133e00444c480c70192004408c83c512ca0fd409980fd08a6163c2ad857f1bca1bb437581770c9a08cc109837b18e6255a064c011072e04841fa8a2d13b20e1c06481ce824300441cb8203028215f479f8a6909ae13646fd86ed131e26040c2868f02d608cc090854d12d626140c98197170d05065348011073205021f9c96704ea1fca1ccc6ed0d1e080c1cb80110afa25442748185073209b44ab8121032e256a1ccc01112c9080e1018397002204746fd8f3e84070e5c0088203023a0a52101c0110192080c4a843978022046451689d9076603244c1855f070e2f841558fa513110e1e71c8986852b1f4c3f641418fd6259208cc1410022046479f41418022259413689548233136c4c44011828204640088561148a15fc376864d052a0f1454a429587ea031c4f481b19dde04ca08cc0110232219c0d841bd90960ff42008858836f06045b941b18362004408c881d0ac206dc2bf86ed0dee19343318ee11baa3f746e8828104fe053c0de87e4836f046400881b1120e21e40db411980220464063814107ea0f647e281cf839e24ec51a4141836200444e281410ac215fc37b86630dda19347708dd51ba209fc0de8922828306c400889c50ac2241c43c8e7c823306c4008814102320a547c58397078a0fe42008386872f00440d88141036f207477041418232158414a857f0dda1934008840b018e04cc07e8ed114260a542b0857f0dda19340638119081604cc07e8ed1170a018431a81b100220fca08cc561052a15fc37b8663036200441cc811910be25145a6814f0506232208cc81d0ac215fc37b86630dd6190c376864d08460e5c7e183d508d208547688dd11d9a0a0411e8b7b023202743f28105036e22143048f97028111a640383ff141d108e27189cb1e9224fa1cbc81d0ac20e5a1ccc561052a15fc37b86630dda19340d88011018e329c1cc8a13128a3b446e8827f01fa06f473e83f502650e660d8801107320a521fcc5610afe1bdc331892911650fce4798ebf11150e6665385611f160e6473e83d9959e0ff457743999f16329c06385610afe1bdc33186ed0c9a18d47708fc517c231d4155861f00c2399407e88731da23afc47943978afe390c68443878ac200442bf86f70cc61bac3218ddb0dda193440382151da222043248e1914be08f404683410dc506c60088561052a15fc37686f70c9a198c0d884e9030a3e044f441b1802206c414a85610afe1bb43268841072e3ccc75d8aef1c220e1c5724397852a00440d88397108209d454a8f3e872f21041e285610afe1bdc3318e2515dd0e1e29289e887032f240d742a18d6a1a3c2348535070106c600882950ac215fc37680c70c9a06c466280fd1da227a20d8c2a10716004414a85610afe1bb437586430c9a06d44f482151da237447668e8d084606c2150c5610afe1bac6ed801115de2dac56c42958022291213ecf45185d05ae05980cb0182123c1c141219be23a6405982ab091903be20083f8814319242638cda805f12bc1504011805e0ee401785610242376437b8663014200442e483b31f0e39f426e8fdd1c4a1f6a008c0a10242376437b8663005e0ecc0088e5f072e0484050802f076600446ec86eb0c860e2c26e8fdd1fca36dc472886b042a380c07786a718223a12077cdd90dda193426e8fe511ca3b4476f827d1d1a0d7c37f40a18242376437b86630dda193405080ef09d206147c087fb1d76278a077c0a10242376437b86630ac203bc0b58f871cfa3df47128f7882d7376437b8663019a0f6441e8e2515d503be5f680a1805e04846ec86f70cc61bb4347864d0afa0ecc06380a109d206140cb8bdf1f0215340c982ab13ba3a644f040a1824200bc1d980ef02d6376437b86630dda19341c58561052a2bac3c689e519d208547688edf178609f413f84171d1a0284788429589b63e9467483bd201905ae7d48ac913a23b82077c02f02421584077826d13c904860908e89005e15841d9829502d628e214acce5024304840c282951f5e15841c38e7d111e39a47f08a431d0e26ea1c3cbed052b00bc09085610afa0ecc0c280c7046615342bf81930dda0aac0cb868f14723a6451e4197830a031c11985491da613a420385a3016216e20b5cce9147d0486520802f076615841de8581147103be1d9857d0b120ef4077411d819a080a017c121052a065c1c3802f023a10042b0857f0dee198c0b58f07110a1f3a0b5cf070fcd04760cb802f023a3c1c495402f870e00bc14a816b023a16cc1fa858f0afa2a4c2c68e9c870f065c14a8121070e36dc1f94387805e065c14a816b023a04841e685610afe1bac34b86f30d861bb4347838707e6137448689191c020e641558fb912410fce2b08c631cf90e1e7f287dd1cf900be14a811d070e163c0cb8561024215fc37689cf005e378a1c3c197052a))))) (q (q (q (ReplayFast.packedGroup 6 0x6042fa456b9e5622d2276cb5110c6053c53b419583f213b428486d70db21b1c35b81950ad625822aec55d1159180e2e487e9121639144a145f5977220122f9c10112f1122e5c8848a8abb1384435453f8aba208413889c687f330fc29f83f88bbf21344278b9510b5172e27085570cfe1afc7958b3113fe065459a446188c23e0a084cbe31db204222aec27504da202a0e7c1cf0aba2a5a0e7ce7d1e62073a297c57f0dda1ad46f18dc915f50b1e29782c68b3307d47e045899ef62c0223ec01115f10e8e1d1847d1215160e56084f5157911f61d1847c8b0334341788ef2894707a4251456d802229ec4b7890b01d6271a27dc56d09f50afe15f88e6894b12944f6456d84de09cc4e3450b96423cac59b44fb91ee09b448544a5949226444938f011601119e2c68edc87370e6c2338b5c891b397c672447d84ea1fa2233c4df160511862308b17055e2be2230c2af15a50f6e6e78a8e874709dc13988208737137c57c438196aa105459842dd87fe2b7a163c5551ee106e60dc8d2a8307060c27084df123d060e57b84e3124900ce12e80328087139423f4033808616f40198042819f033c0be8183145506f61578ac88087010c1dc81bc808709742f580428513317c2cc880a84c711dc260416f87361262021c04301c606f20b3c4ff0a15010e0de83bf02ce15b412e8da504c6010c11a822f043e0f6c0e681e3098605bc0c48289058e079c1c0889f1e6a2ae475c897a8513130c1a98c5303ce142a021c16704c615b46d2825d008608a414481bd05c20e8c5b442898986079c1c0850a82df0b04233404389860d4c12e822d02de1534144847d113e010c61582a084c7059c2b6825d04c608bc16e849f07b709740de83a501f50b7612e8235045e06f40f184c50312079c5d94263837a0f6c22d82dd007e08a40c0826285bb06f412e822d0196118416e903888c3059c0de857507b6078c22d81e709510f6e6d2856d098a0374160856d06a612320b7c1e31a3d059e2b6835304ba059c11a816f09863ce46b38581113d0e06261838082df097433981bd04ba059c11782350ada36940b7818918b62eca0b7c353098a0b041ed41678ada36940b3825d019605bc2618f391ace0a2411480c106a606f45dc889f213e0a821c0c353054105be261825d045a153c2a1816f1ace0a247f48eb085130d4c16080dd09f60a246dc41678ada09740de80c101960e04114857508c23c941318ded02ce13141cd84a48703032c116821d20a608b42a681bd05ba0e0414245818512020a2b6c20d0b6a2eaa2b0cbdf030a1534837455f907a21043ed8845201e1fc2131c73104c6007a29fc2f105de35b2233c4c106a6119a1c0c57507010a264538347115906f612e8289037a16f48194289837a14fc2d882888a7f06f431985b70513031c14441bd9b4a06f2292c4e508be11fa237c46f185d142e6c984cb95763cba1edc3db01b911be69a82ef1a7111a66288f1318b1119e62980dc8847097c8488eb4851309742338288837b09740de85b5051a08340de420784ba2e7a027c0890342081c31f804e83bf108c23441bd84ba11bc0ef81bc891f09c455a448d84ba0f6a143c1e303de0a1a0efc1df04ba15f4237c3d31e4607945cd4033806608d2163d03f053606041634469986a30c41758c3288cf08bc222c0ab01f5108e21182f105de3512211cd471a950fe661d82eb18790556043815480870104021823487e737346af84cb1b950f6e6c88c4905e236121c3cc6b070e321c62342a1989236441778d8c84a3195c34641df87e60f3c12e8f2307b6077c54f8833153613bc2b2835d04a2100423385a683bf0fcc1ed84d9079e097479181f50542077c1fc884e83bf0f3c12e8f2304a202cc0b28ad303be2b741ae84d90b322f1a150c1f5048e108c150884f10c60d7427785650b4e177c38742a184a2100405982a11d420dfc597868d09de3232150c4d90a620d7459782af05422de2211c4d916120fe627785651bb90f6e1e7825d1e462b0c4328b37164209441ae840101660dfc349868d0d7217f4741856507b62d7412e8f2303ea077c4a783f9208a05dc3058a2287f3253c4db80eb1445077e12e8edb09d206145c381de87b70abc1ed846f04261aa21f9c39907a50f6e2298e60873316c412e8202872f22fc0ef43879dd20bac621438183e641da115c5550be506de11581b6852b15b42c14251846a29e44fd8c82837b0f242d8825d037a3ad42a18387045d06f61df83cf037a094414a8aad105e2a7455f89351566137c2b289d704e2160a18ac35d18122f1a14ac251079e0efc2d8825d062a0a54825431584a20f3c0de83bf04ba0e041178235043e05dc18a808315fe0d1c5938b15169a137c1578f631e950c5618a8d5c87030f3c1df85b104ba0a56059828d03ea0a545ab8b330d222c7214ac25d07020efc799829487032c541c08b4c852b0d1c28586d70daa376c5b58b071d8e2caa128c5850b6212b41288295157e25ec55c85371141094612e904b043603b41288826852b0f3c12e83970c4a020c14a8afe872f16c412e8387904e07941464381855e0d4c1608d83052b0d1c5774203851a079414441cf954620d20d7c7db07f6246a0cbc9e107f61fea0b5ca3d07f6203a0a0c3db16160fec424412187f620ea08cc7cd07f622ea064c58f099a3e7c18c8d428023) (q (ReplayFast.packedGroup 6 0xcf484e8f0c8ba7009c0289081010e33d20e1c1f70385064e5ef81850a9a064a003cc13000e0bbc61245cb808a012c62245b79a6a0cf469d45a7895a162a2d0c1851685166e2978e1c82bf057c4814007800e337c0038c8b1971077627481dc88d3317423482ef05e236c222fc4e908be05fc23f4599934a3f2c2818e0681cb15e4072459189c219ec7fe456b882a10dc6028f5a8a0f13c4283454b877a00ca282c50502fa25a2297c573049f03b410d824e8a1710542b28e7a89f3137c72940e584460392195ced9065512262aa84df091112a62ff8d1a891315a4278841517690a36146891c87b70f6c58141018202276a21dcadd059a2bf216ec555180d0486550812105b90dc62c6837087e7109c1f943d79cce18c21a1c5b50221074e0e985b50222069215fc5b70221074e06583430ab605dc01981a508ca031c0888fff0016150c2a681d3165a07bc0f982bf1e6614ba1a1c465034a032c063825d02222dd42cf8824857f12a418084a0840b28641378946834f2d644dc8bd6823304641ff87ca834b00441da8177034a164428585550ab629a46f286ed08a60afa0d2c3b502ee142c0d2856b058d069613d83d7036a11941da81770a16163c26d84df11563ccc2ad87930f222bbc4c688410a9615fc2f886f30dea064422886290d861abc24481a5034e13ac27c80891e4208141a18419028e10ea1ebc50b076a05dc2328f8b0ad60f5c163456b876a05dc78f88668a97083c2738033096639fc7c281ed03b5142e2af801087af0ed40bb855b07ae379413b8453124513b66e48e1b0d6502ee05d823c894b135c2c886eb0dee376c33185a70b3209fa23ec14f1da9118645f81dc87af156c42087c91f3a1f6a1dac2ff01960042196c91708021f6a00ac015065904861fb8120875f061471343ab8a9e39621cfc26d0c810c76149831c872f159463440cba08203541cf8f3314d21bb406585531b4a09745eb855f072e3fa40fa83ab1ff20afa1d5cf870aa6210c82389ea873f032c82085d3117e2f5a163c2c71cf9032e82280ca82e305c445440cb8afa2f5c06380ca870316341b48a2085b7410c3fc42bf90ce210482389e884cb21e447d419d9a320674616425984b23c8a113c14f1449087e019801081ab035410f803304ba0af210fc2ff0021035606a8f472066097400840d585fe0352084c5b31f9103562be80cb8196042406a417189c621aa06ac0110ab605c40198a690dd6190c10f8673044e099432482150aea0b6c5e28e8f047613ac20780d5031a0eac2a584a8844f239413b87fa843f087c2ad8f8b1cfa089c15f899f075a276215fc55b1cfa0fd453486ed0c9a1ccc5e280fd07ae103c5fe8f31035e3e741d78b0e844f0ed4718421f94d21bac2ad87e1043e3e2c73e4171905a05c46d2898a843f25cc4f289cf0eaa26220b8ca690dda22a46a0886a8213032c00883b3044e05c410f810904ca3cfc4cf8e87152d09963398e870fc5042601981091b6d087e2ad857f0de61b0c37680cb00220ecc11381710aa6065410f868b0ce626fc4f887e2844f00cc1918b58843f00cc1da8f86832b22544724171931620b40198f3f0aba04264788b588197087c0ca82bf0196042414482471cd60594352869513da16540b88033202e08742a6854304262f5c2af80b3018222bc2ef89911c0641fc73d823b070213ac0c68ea2821309e408483cd02ca0a241238e6b0b2a195410982c108c211f46bc86250d52089c663861f04ca045468042bf9b4a065410f80cb04260afc1e28fb4857f39ac80b8289078a0afc2aa89b1142e29dc2b584ed0ea50afe2ca8e7b0d2e195420789b30e0609920cac21f0512032c15f8165073e00cc5eb832311e202cc4a681950a150e7e10f82bf1f9e05941cf82890b2a195425242bf819615342a782bf08fe16847c4455f879a00ca10fc59b0022172c10f855b0abd172e01983cd1f0d087e065821f043a1534008803304ba3b0423f82038b3a080a2cdcda5002115ee74388d681972a0c065456d828a1812065c0cb04662a442bd8b590ada09e408483cd0582118407b8d788adb09e40b282891fc208442e2894d17ba165432a8deb0ad915ee5ac80108abf3e2c73e855f105911f616084611a4104260848a488197032c5ac847d002218ea084c1651cd61724123860281972d642bd85cb0466042413c80110cae166c06586be821316340844603915e180c0fb869a8caf084427f85c516be35aa2e5cb590022172c45745c58cae171236cc86909ba226a36ac0ed1d911afe5dc89688d6f139425c86fc8c77249c57e8b01115e292431d89ec8d531fa40bd8862833b3464619819d18791a9e13a8e448d37091c6f58a488caf362453e8d890cad070e13981c31d022212060c0c10196007a0e2c1f903890a361fe8916807701bc73b803a82233ffc063825d17ae087c14688bd022100ee01d8bb08d2f14fc4e3880b1c8a2842339cc9304de335a32bc1f9121518fe273820b0c6707ac0ec462591722fa445a456b96a2218c4d88b411b4a04042b58a768be712bc8384323864612bc553455f8abe09dc13888e48903083c2738033030a12e43b98b870901172e4c889ed108a2bf452485f315d1066e0cd8f3920e915ae0a78e228a1715ac45c4195929a065459a8f2b163d06564a6850b124e06542e58b1a8c3f23dc0bd8a168c0f) (ReplayFast.packedGroup 6 0xba41c28be4801b044c0068d3301ea30bc67880631a720494174846f0532173c4664063801a34cc0018bc1070a0c1c22582c108ea34f2015c2f520c60edc21e80b106ad0036006808119e1003600180ed19a203d401582ab022610bc61787071a7233c409e85fb00c6185c2ed8c811d7a34f46cb81bb1a59000e0018311001904960478c810bb2179472840dfa102178434486dc800700340018d35013f0c0469e4003801a000c033c30b1a79015661785db1902015464a8d67117a347a001c0ed19a233c469c80f5185e0cc4047800d05d22efc699802721020a445c085d70bb2178472b85e50d12019c64a80031dae3382001c003071e0e4c022805b013a18ac2df821708b214ea006ccf101ea00340ae809f1d7a0d2c69e84b1077e0b9204fc09f00662a141138822813f03d4617800d02ba34cc08983551a72027c3838c94813f0aa40898bc1025604bc670809f00b604ec54680f5011e30bc02290810bae177430c8153068a19e204fc3a9059100360ae8d33019a0f4c07a8cf1185e0034280809f02ba34cc15482b2813f009c04380510bc21a2415981250da634ea006c15d1a66033407a8c2f004e33c404380ed19a20f4c1c5806901660d2c02885d70bb2395c33380df0da2003404f828f08ca0adc1bf83530d2a34e437a8dd907b50d2e0ae8d3305520d6469c428f898a34f20aec0f5185e03341a58cf1010e03b466883d302fe34d40258041055601a40598bc117ca0b04147829b1a6e017c19b83711a7211bc001839107260e3c53f83830d1a1a7469e858b0b0a345c5b3802520d2084c2eb85d90c6e3924332815d0d9616fc22b809d07be0c821b8c353096e34f21a5c17f1a6a0e2c07a8c2f01da33c4668800305670d5469c42a985e206fe07a8c2e837706d40dd81bf1a5205a468b40ab827a34c40558cd0851b1c346684125873a0a3469a412385f234f2033cc810bb2199c2eb8e4900420cc43838067196a2e841a582b3024604942708f2a851b0e2c1d0800319a1097e08b8ce0837b2edc09e818781e233420bfc38505322f9209bc5df01da334209ac6b70161033e2d68eaa8193198c3774069819210a431680cf0b5601a40fb8a690dee198c52f8504819f01a406484290c5a07dc2c9813502ee1fdc516827f0cb61934067413580d20324214862d03ee0f64282860b0bfa197c52f40cf819210a403483d91e021412064c0cf0fde0324034862d03f22d8c1ec40cf819215f47cd858d00d20fd478a838d026e1bb435a862d20f60f62064c5ab1f0e16c408840c384be319c019406980d20a3409a8a2d07ea3e6c2c68f87018616c4773838d211e1fbc1ec856709de18b412f8033019e2de463383750d8e18c471780c8826b0fd47cd858d018616c4773838d211e0f5c3f740c38b5604d47cd8f870b1e132c822800f20960e340bb817d01863e5c1b88630826b074c265838c80d304d4034413794d216aa034c069002216aa034c069051904d67a38f8680d33e6c325862d0fde06f41c684e9026e28b40348f050a6e18c2034c137145a06f41c682a90b1a0fd47c38ee70c5a1fbc0bf81351d8201a400b829f211a0b6a09acf870b2610c409a417f837a0e342c683f502fe3b9a034c069058505fe2a6818502fd04de0de838d07ea3e1c10d813682ff13a42c3847a80d301a40c381dc826f15cc1548137020e05fc25a86be8553117c4e184bb1fc505fe0bf81870d7d04de2b9837702fe04dc154896886ef15cc274858d096a35a45b384bb13860ddc82c44b580d207720dec7ef037a0f5e7c387f7096a05dc1eb450593c60ff44ee44b58ae61fdc7fb821b007e14120dec62d0fde164c51681bd0863103c8148429885228fa0deca2d0fde18b413c86990c6211942188dab096a26ac1a982c11b4e36641a381bc886328b43f7862d0ace163c34d87130ba210c41ec84ef0a1207f451f469b8fde2fe41ec44318b1e0ff42188bbb14711a662b38e5c8c970a347c383f5211e152460146418bde0b5231dc4bb00650dae20680d106d518760c287708c030b542d14481806637bc24045c38ace1872142c253208a07340f582848b4f021c380458b88ee0b022c1c553097229a4486864a893b10547b58d1a80cb0a4c24e8e9b00c9109e1ea842689ff00cc13c41018b1a160c55480b11066040427f45838a7a165c25b85c301f2162a27fce410a8a18041878ba689db15bc2d340a78ace029c11d44db9fb22daa265c18501a9058e26584eb02c6192455e4163899613ac0b18649156d058e26584ff09d62a042b284510c7613b40b18fcb1bca106c75684db154a384455644ed89da2b02265c4c1099609546c944cb950215942c1857f0dda1ad42658ab10c822ae2265ca810aca160c2bf86ed0d6a132c27a88a115663cec48a8f5f178a2ab420d8e11154913b627a84db09d91a5e0bb80ca8cf715bc32bc4b11e39190677a863b82ee0bfa314c1fd09de1b6c7f64625927207dc460461f810e0152187c4b909ca16f4187847e8c0b41541498bbc8c07022c0438d068a1f012c02f83371ce1143616c849e89533d1c16e43958a1e143216ec1d300210b3e1ae82dc83b7139c10781db1f0a31fa06dc35d0ac60ff420a8d1b0952406c38787110e2a1a3c34c86af172a0e5421c802d01b60b3c74845ff82f621f20ebc62303ae111a2f8c32f0db9177e72b8e490722))) (q (ReplayFast.packedGroup 6 0x19e1d2906280cb30bc0438003198201140188d3700560ce409f805f07ba31f472a807c80a7014c04980311a6e00ac0018cc1008a008c043805100f6175a029c02b000633046688053185e008c04380510bae395c2ef806680a70c1c0328c95170e014c54083b307720efc31780b106a5019e3108d350716418a030c0031982044c08f8b87192900f60898b86805734ec0158067007a0264014806108dd026669d8067200d01867a28c94807b34ec03390070006330469d8105185e008c04380510bae00ac69a803d19a204f4085403d9a7601840148c95007a019c04f8a81005634d40188d37066e0a5c0018cc1020a30bc011808700a2175c72482d30ad2012c02f8bbf1782042c09d80ab19c234c40548e1503e6092c69f829f090a007c0ab85bb0132026c37c8364821700c469b83370096017c33c410580c2019c01b40298006330408f8028819f0204043827d192901860308067019e0d52030c0311a6e00ac69a833700ce027c69980cf00c21764025805f1a72174c04781bd185d033e69980311a6e00ac69a83370006330421784431a72023c0068349185e1a0c34385e50c322e8464a88cb022603c42fd8cd080c300c469b82b30ce2018204fc02b1a6a00c469b8003013e3302033c02b1a6a00c469b800319820ba403383cd019e027e1c583a1206e027c66840cf862234cc0188d371a7234f418b8c2f2102175c3328061884e2ea2015c061073a00ac1ce842a80c3110c17e8354807312c4067403180c200e464a8cf10006330408f8031005101866788039192a000c660811f00c200a206fc04519a2024e0788c2e8073041469c8cf11fa634cc0018cc10072024c1c5839d074234d4668833105d6222404fcdf90c41024e01c81051a7233c40018cc10216024c69a8dfd0c3614a41ea830319c2283461740938072000c0498c2f1196027c21f813307d20ca204fc093185e232c01c800318e204cc20384248127041469c810b007233c40018cc1012610bc63885f719c1024e0828d390662012c01c8cf10006330404f809319c1027e02d813b022a169a01cccf1020a34e40478fd31a66000c6608d3b027e10d40878153022604544658ce1185e0bc484085d70072037c69a40399a723f4c69990810bae027c01c410f9fa634cc30b86130bb6027c8408c2f021e34d4181861a821f3f4c69986170bb642046178e6f1a76018c65a410b9fa634cc17482eb0c3634d2082ccf100c200c204fc38b1fa634cc7248e57196a34d41ce807f1a75025e2888d3e80c30bf430d83b906a900a60018cc100520254668809719c20184098870c805334e40018cc1010a00a433e407f800633041c583a506ce3342032ccd1027a000c6608871085e0c4c1aa4053871633448318d35204a3d62026c62119a100c669a8bc1009a30bc189902506ae0d5469d807f192a00c40378f1b119501360298d3500063304026808700ca175c2ee8619013e044c08f8c9520062e1c1f48ebd1a76037e2ef828c813f027c1888354813f10bc2218153027e34ea032c08700063304011804d1cda01441748ebd06ae0a6c69e8b770a3e2d92029cd35000633046708097022a04ec0328c2f0046021c02986170c2a176c7268051020a027c75e40539a6a01946178087000633040118ce1027604540a9842f06aa0ba402885db00a501966708003062640941aa8d3b0892019464a8031026601b2029c0531a5a079469840538006330404b813b0c1204141ea80df1a7e014c6fe8d3480a704ec02d804b067e014a06fc1f31a61027e1ea832480ff10bc6788059067a012c0018cc1027e020408f870080cb000c6608059067a012c2178143023633c4040870080c70e440c3402b80560a6409182de8073003469b809f0c3500ae699842f1a7233c401c802b185d00e6181861b030e34e469b832f00be023c21780031982011c09e8871192a232c08987008057003469b83cd0c3500368408e9f0be1000e0318039021e000c07a8c2f01be3254010807f00b201140158d39088633c469d813f024a34dc19c829300ca338400685ed1d49003669b800d06360f540854065822e0192092c00300c600e4092402b8072018c07a8c2f00560ccc1978d3b20f234da092c3b90c35043e0bf8d3281bf003445f406381ea30bc69a80631a7211bc198802b1a66022c0068003085e2e1c64a87091901018e01c8d3500060034224844319e234ec0318d3300822e1c1c28c9501da0ee41e78cd1072237fc7f18d3d05b6162c1da810f04be213a031c00319e2110c69d80f5185e021c69a82ed004e014409b85d680730f34001402b800610bc06f400d800610bc089800d192a04ac6788ce1027600ac69980391a72023c0a986170bb642040df4039805634cc0068c9519e204ac670813b0006102c089842f178203d46178027010e054c30b85db00a234f4174851906ad00ae0068c9519e204ac670813b0072044c0018063005604941848c2e824b10bc5e0808702a6185c30c85db024a345c8328d2d03aa112a092ce77178242840e881d71a5a34a42db8cfa80c7003464a8cf10256338409d805b0226000c2178d39011e018c69a804b06621c02031c06305f630ba031c00d192a33c40958ce10276000c21781131a72023c0a986170bb6102c5e0804d00c6187c8348d170dca2f2c5f388bd1ace0be46d640638532) (q (ReplayFast.packedGroup 6 0x12dc56e841b0089013e0f78d9a808b13d45a4400d808a30a40468c3c800f018c01480670652001c288851f00420034022c089010e33e2010c02106720d046df40219b7a0cec6e3400d805200340108d4d03de367a006c5b300fa03a406a8329000e0214033842f0052018c23b851f001a009c280804500a6344c6ba813d009e362c6cf8cd904f6090c008408580b2017c02d8cb319de3e14311812d0e09014e09f8143028a33747158cce808b011433c84970c2633e40aa8d6304f603dc07980111986334c11b85c6804310bc01480d500c611dc0338329000e144428f800d00fa12ac25b802103d23ce41ad8f8504aa014a010c027008a35246798d2f1a9e017c09f8b8d0b4e33ac309811302aa3e140fb831f193100360228daf1b6235b4685805f067204fc2d381131f0a32c46ca802103de125c6a240078652019c022806301aa11dc01484e50b6614042178ecb010a001c7098527195207c40068daf1ada3514685805f034204fc5e68e29196206d4100400d9952384c013800d00f635cc6dd8d110342017c09f8cea80f742041788a02801b35240068d4a800f140403180d508ee019c1948513039a22f4648807b085e00a4042813f000d02166d88dbd001a370203dc5811a1e342c67b8d15063a3442003c0290652018c289807b00ce035445e8c91039a33fc02284770a0210bc33c8681000e16041a78d10800f019c022842f0652035445e81cd19fe00a4031851300f6169c64886790c26055413a85b3089a0fd4765847700fa0f340c28583012603dc086800680f71bc47098dc080cf0ca403e8c290052316409f806301aa14042178c5500ce017c03d851f117a078c62b8c171866021403f407b805201f40338c5518b230a427285b30a0210bc61e808d00e6315c29381f1069a30cc340804900f501ce03e80e909ca112a029cca31b0e172c67e8d8b1aa6358c6c08339027e38ea028c05309ca014423f8545180101460c4807300fa13940288053081206da039c05308121394292847f177203145b940538812018c25583cd075a0b9425b807d08ee03540298afc80c701cc272853d0b66018c0f3852a80c70f34039853d09ca0f141dc85b30a421254031407380e618f41e283cd09ca027c23c8dff00e611ec7f182d5015901ce272809f078a0f3423d8bd1077201f403982d50aa208a407d84e508f237fc10d80e680e7139404f8479078a0f3404d82c308f62f441dc83cf00fa187405880730c8215446f98444813f151427285b30a56168c0f384948137072c23d407d879a01b62de80f501f208d2014c42d0052083403640298156026c2d9809f076e13940148df506b6079c0548afd074607d403e40ab8b66027c27285271dca37d421f8394813f13942d98351088202ac288851f013e111a055c4e50156151422340ab81360edc1a880b100e2139423d85bd0c82111a014c4e50b6612ac22d857509fa00a4291409b876e082c09a84e50b66076404d81ed0882149a054c0ab01aa02a445e85bd0c8102ae27284b91e9902a606a8033002202a423987d5085902a62d984e50886148204fc4e50a4612dc2a282d501620c3c2f78071013718cc3004099835a070a04bc4dd1e7d024e1c3890d04823cfa040c2651e7d01fe02485cc80fb2c0452484f50ac63b8a003c00719121c02036c6b70065019e62c833918a901962d9855b0c9215fc37b84a50996198c255806509ba0fc44554065924613d4490406183c23c22015c565082a00aa02ac1910005014e778810101d20b3456e40518bd63002026c24f1c39012e0cc8516808f196c377403d8336000a018c63b084500b60348dea8033097400d801920a500ae2ab8e7a8053079c4da400399e2000c0148c95005a00ac022827c805700ac0018d39086a023c0188d37067204fc02f87010226000c0148c95007a2e1c699403d805a000c0148c95005634e421a80311a6e003413e402d8056000c69c8435006234dc01e8d35005a34cc0068303185d00f6174803d005a34ca01ec0311a6e0a5c01580031a7210d40478339001a0d24617868500c239bc168402d85d2000c0148c95005634e421a808f027e0c3418580550c2e00f40a94003805604fc0188d37000633040298d33005a011c174831305fa30bc69a808700a2176c2874047805604fc0188d37000633040258047192a02045d088710bce178c2088e6300f6188406f404780a600ac09f80311a6e000c66080471a6a033c28780651cc60132023c0311a6e00ac19c813f00be2f0403683a500fe3344249804700ce01f2032c0031982014c699802d005604fc0188d37019e143c73785db0131012e0188d3700a634cc1498003198200ac19c8093192a025c69a806500950266028903700c230ba04bc0311a6e0ce40018cc1178201b41c583a519a215b4217835481270a4c5d08e9b063501b616f801701260d541ab8bcb00d9024e112806e80c7112c2d183590b5a0f4a025c0311a6e00ac19c813f00be012c0678bb6809b3af407880630099019e043827c80cb19c418d406180c600aa029c00300a60c2407d405386120194670805307aa38aa029c309185e011403080311a6e00ac19c813f00be019c69a8053082a169a029c0311a6e0a5c0298309185e34f4043804505d201840158339027e017c2d3850f176e10bc737867105ae0c8427a809706a5) (ReplayFast.packedGroup 6 0x3a43c380bb0f6e2e743068e8301f102ee074878701761ebc00387bd00ba384439f874f02f6138c0e140bb81761a8c32a80f980ea1dba05dc0010e5e0fec02d805f0cea0f8c3d08363075a1e9203ac0e90f0e016c02e8bf480031e6407483cf0002095c00080f900b6017c02c8ca50216339a000c765020a03e408c82790992016c02f805900ba2fd432a8ced1ab632b45fb8717025a04ac6648d050002368c2d483e70ab205ca000c05b00ba2fd432a87170ca61a8402f840f00021d741f08b6b0eb60dbc3ac4001881e016c02e8bf50caa1c5c32986a10ca217f432786470226017c2b380010e9a0f845b5874b06de1d22000c21504da01d4000805900ba022408d806908660de405d411b8b2a05d426b82c90f7d046602d805f0e8a1d8c3be875104de1ccc32986550d421c5c1f08e1916d61dec207836f0ef1042e0958ff681f3042c08c812b01f23fdc130827900ba354208cc0f900b2017464e811b04f103e6085810500b221d40f481ed03d617041f581730ae215bc781878f01f232bc64b8487195503e6082812b01f1042e082810b1e8206ca085c1051e8631ea082c1050216016402f805d194207ac656410b823e041463d805900ba2dfc085811904f238cc2b9832a8233041408c411f821607ac2e0810500b60164642411b80b2017412d8c9a8233016402e8c9c82171634203908f0215041608584e7209e04145c985ad16de01a408a810f0d1a1e2c02d805f07c2104c350871502321ddc70c835f0d7a1d4208cc05b00be0f843518655022f0174084411580b6017c02e877d0f4e278c5648e0f17e9043e02d805d1d06043c3bd8bf50ecd043e34e805b00be0f82082c1050b5a042a086c76b17ea1e0a085c05b00be01743ba87970f261344367865502132fd43b24105825604b40808705186d040674581eb05a903e60b481b3043a08ca07bc27104cd03a61cc879881cf0b7455580e903a641148258177016601a407384e30ab629a479f8de50dda09bc29a868f06fe3d1c3fe40e981d209cc57640f189c63cfa074c55b00d2138c73e40e78226069427180e704ee05dc0748f3e81cf044c13b84e3036a119416380f100d2369407340f1834a09dc27182c701d32f3c03440e784ee138c0d282c71f2e062c53483ff00d2138c37686f70d6a198c235844f01d2027c7dd80e714e1027e04f828281d301a408c88c501cf3eb41c040e5908a29240a78af281bf13146d440db80ae17aa067c4bd02cd031628a8352818722743e886a7118d02b61b9822301ca17ac24c40ab9e8e0042054cbd91bd501f606184ad20e5011613686e6805301f405483ff022602ac0148a25068e01145224029818600a2055c3d1015309c405680c5019e02a457e80ab04e20ffc20a856501b61aac38784370b4a140c01540db8d1e32dc70084d718c1033e13880ad07fe140421783db072d031613880ad07fe1054280842f15f20e6c04d86ab00562b4c1e383db086d02b61ff84150b3102a613883ff05d213c47f884890e1e1c4438a864d0d1e390c3578efd01520f44055c3c715a502a613883ff082a0d7406d837f071210e2014c565005202a454484f11ade00cc51240a980520ffc1a38396805320fc0148822813f09cc27186352132323a04dc5550df5026626e8098812700941d74029868e159420a802880e309d423e403b807601c2044c2730111023e2a38540811313845d740878312181a042c2610575020666d81ab03b501fe55789db106628dc03ec14f09b501ee12b859a80ef409c4d64073981e2b22033c2b91d65019653e8b5b1c6e2192031c88504e63cf432d405583360152029c4610ac101462569070809f09848194049800e0d5a022c4ef093900a62b5858f0a0d00360fe907c800f139408483cd001a0354014800711de01142af818501023cfc0328194808b00cc0c2881c800f00a4031800d01aa014425583cd006606142e480070b1e073a003c3b9001a0f3401980d5030a018c01485c90b06001c2ad80451cfa0b3426e8918808b003403184ab1cfa279c0328a428053018c012c4b706b500862ab8e96801b018c25b84ab000e0f3454783b90875001e031800709560f341dc82e4800f018c0148007065200842888b711c260cbc6e0400780c612dc255800715fa01f41e68029008a144c288800d004a017c54788af00920fe40f88469070e077c02980f301ee06840c88c230b8e307a024c47703e20672012c07d00c60114289800d0652144400384b7005214042178d7118aa36f46dd805300f6013c6d78d4908ee0684691873f004a33aa022c00700c612dc01484e50b66140421780730a4e078c022804900fe019c03b80531b7a3704192807b1b6101fe6a58d49011601ec1928d4480cf019c23b83251a46343c0cf8025010e1cfc6754067885e019c6888d0b011601ea033c087085e019c03d83291b75019e1948dae809301142d984e500e6149c0f1807d005214042178c2918b2315462b8c3300a640c40478049039a22f464f85cc808b16cc27280730a4e078c014807d0a0210bc02f80451852316462b8c3300a6023c03f404580c612dc00388af079a2a3c2d984e500e6149c0f1807d005201142348d4d08ee067c692404580c601cc25585b309ca149c0f183cd096e001c54788af00ce0ee40228afc80cf353c6e2819f05e2349c23b8db4808b)))) (q (q (ReplayFast.packedGroup 6 0x10c5c381dc8087010c22e845f0182064a026c1ed03b1012e2d7826109d901261078258802f0ba400b404184a62e7a000c0010a3500d60008e46804f00047544005800a116c257804a800b12bc01a84eb08b60b6424d82fd000636441748465046e0bdc18184791b0a312426b8327004e022c6c78605052629a415a86f30cd619b42e88e350bc20014284403588b6035425782e908ca15dc6c984a11e5a00d416c82fd1892364419a82f71b0a07a419380271e6a19a46c7403f84aa086c1168041007e3872020c059009a07c400b805b1502166c44f8033011e130c26081e303d202ec058818500fe01ac53486f70cc6036c020804916c1023e0cc805880b701640f7830480b30b9c7a3821b009a166c06680bb0aee09340568017113e079402c81f30bd62d940478e2d00b503360668e1c81b723e4067c90f0fb2388447140cd8b3603341e940ad8b36013410d822f0b4213040768f9480b7005c543891100663fd40bb805b058e2a3a02dc01706da052c1208beb075a15dc0b1404d84360954116805b04aa013202dc05b04aa086c11785770ae615e412a8017113e00cc07a80cd1ace0f4c0568211030a033a056c5770ae615e400b800702c5016e12a82491afd012651984f5050620bc0a78aac8083005c44f803313aa28c41f88912802f095400b8ec9019a14bc07183d2802f010400b80ad070e11242f580490a32016a024c3cf0082005c05683870092131402d40bb8982001c26140ad843603d4117405b9b0a38fc6c640418daa005c10d8255008215cc2bb8059045a2aac13182a10582012602483548083095410d805901f617ac066804116cd005e02d82a50546005c00d801d0436095406d822108c60b9202dc25500b60b8416f80590bd6086c0b7405b85c60b8416f80590bd6016c056821b1f2a0e9c05d8c6f045902ee0198eb680b7086c5ea805b04990296108818509d240cc230823481472b74569869115e5022635682511e9501d62aa85571331004e009801880c71894535405fa00221b4480405d832200f6130803c80b70e9c24c40598b7a08c2023c3ff028e106421c401f89ba133a000c01f0dda000200fc05b0c9a045c00f800194d2000200fc77500021bb400f80470f2e01640e98253173e01d202cc0330d8e193402f805d0ed201643af82530f720a1426a8d5709661e3a023c0010dda011c019800f0996411482581810f2e17d425c80a302d232f2023c001099619343b2804700b21d02023c05b00ba09bc13482150ead007e3ba801f0dda00040e9864d008e1d7c3b4805980b601745c740478002132c3a386ed0c6a1384023817700c61cda023c0cb0001007e3ba86ed0d6a011c26f80750202016c02f8059001e094c10d9045209605f40bb8dc908d61e3c22785770aa2007c6738ca502560eaa00fc577014a0a9c00f407588ca016c02c805d001e094c822904b1e52326c76b8ce2808f1bb431a8001008e132c82281770e8e016402e84e100c607241378734808f011c3dc406380b201740e240478002017c02e86c914d1000605d806300ea011c02d805d00020f3c3a68b9d0c1a3a0c5fa87428003018c0008089029e03dc39d40898002018c13a804700b601640448b9d024e1cec20083c30e7102263078661209a018a000c06304ea016c02c805d03ee000404481c70b1e049c3078661050500060fb800100c6011c02e814f01d203dc2ea89e281ef0f3c02340e9879e1d72044c5fd0cbe0a0a000c06304ea016402e800103f603a40444001800205dc3fb80468003018c13a80470002016402e80f7115a07dc0e086390c1e0f3c3da40f7808e018c13a805900ba2ffc7c9878f01ee138c2288f8d08d503de02c805d0e7a07dc0e080e98bfa197c13f406381d2000438f80750e36016402e871903ee03dc2c7806281ef0004074871f00ea1c6c08287210aae1c640fb82731bd61374394407581fe01d407b80f9159204161e4804681f303a41bc811480eb03e407b805b00be017408286cd0d42042c03a810907f619d41f2810d04ea134c3c6410d808e03a43bb83b10ef1042607b878a80eb001c07b81050d9a1a8408586cf0caa03a403a8118820b011c07b805b00be0174082810b09a2042400387ad078619d43cf410b80b6017c3d5867507ca1e741d687a28213016c02f8ba30f5219d41e1879a820b011c02f805d020a1e4c26884d5159619ec3c741058d461954074805b00ba0434023805f00ba135408240f981f2011c07b80010e4a016c02f867507ca1c841d8872281ff03dc000805b00be03fc39283e101f31a8c32a80f881ff03a407f827104ea1d8a082c0510f1d03fe1ff80f7008e03a402d805f00b204143bd83e10d46184409480b31fee1d4407f8762820b03a407b8b9d021e183207bc0e900b60174082810901ee1dac3c187bf17ea194c3078b9d1c221eca07bc105021203a402d805d0216046c07b87628237016c08b411980b601743b68bf50f09042e082810900be017432886530d8a183c5d184d50f1e011c07480510f021eec5ce8e110f610426023800100be0174394872b01f219443628ba309aa1c9c3c784b720e1041603a879281f30004074805b00ba1c745fa871e80eb01d405dc0e90ee901d602f805d09a21b3c32a805b0211011e05d87c101d21e1c000872f04ea1dbc03a864d008e1cfa05dc0010e5e) (q (ReplayFast.packedGroup 6 0x1fc2738053159216cc1a8803d13b9014e027805114723d1c41a8a690dee198c71089dc80a33d1c03f8a690dd6376c028805300e20ef45b5883680a701441fe804f00fe29a4376868f00a5014602782ff14d21bb47a3807f0d1e01444e980539d920ef40598ec480a329a437686b502ee3bd44208a690dda1ad40bb803100fe3bd427380510b660d4401e89e880a3100403f8a690dda1a3c76483bd0166303c56a404f819616d4018820f20d6412a01eca690dee198c52f8fa70c9100c601e8923003e00c2025c3ed000100f60738039879a01fa018c4a9006210bc07388e5095200c421780e70fb612a4018842f14d21bdc3318e2101ce23ea018c0390062012c02787d713a600f2027c04b0fb629a437b8663110a29a437687c5131609aa025ca690dee198c376804b009e027c4c580d8809f0cb4025807f14d21bb424684650aa61a2c47284d714d21bdc331864914be13ac0fa8db30305012e51c840111f600f624680f08073039c48e4031878201fa014cf3f178a0fd4702401d846e015457e4015803a005200cc3c700fd001610d800f208a094c2f48f948003000400280328003000451e400587a20012000c02915c20014130800104f6006413c804f00b202940c280511ac100a60008f47130a00c40148ae68063137c452862915c900a645282370052120c0c8803d000900a6571867b000b2ba400280190021007e53486ed0d6a1a5c77a4005800a2ba400c81d2800b2b8401c804b15d229a437686c70c9a00c40148939168e06b40758033003e26a40028b4480972ba45348e430062154c2808fd11e0e24dc137866f1b4a407c587400584a6001201ccae100622ba401c8a051106385c475403995c2000450380b111e23ffa018c4cb15d100a61a1800080333d1c000c05b07a200645748261079200cc01f802d009600045858a39108e00a42aa8039079e2c4427c8ac8805322c44ca805d161900064528839005a014c13080330062100402f806300020efc52b808914ce00e44e083cf14d600a453140018ace10041578fb3209a196c32e86b50d1e191c7a5838306fa02d405b85350a720d84236823d047e05e40004063807e261202fc02d00a60abc1e480330062017c1df806b0d1a376c0198a57079e2dac531405f880200b40a7822b079e2cea029c3c90066012c018885114ca0504029814f079e2ce2029c03314ca00fc4d38557119e413432d86590c9a376c7b28a01015e336a028c05f00c5012e025811d009613a400c805300a2010c5a54051812e00fc029804b00b201444568b4500ba26a204bc04b057a0984029804b00322a2c5a5405380a600fc019804b003200c457488a5130a28f402881fd13c2252c571405b80322ba2029c05b0096006401885f30152014c1dd8b1315fa155c73c40538152014c04b40a989b22b9204bc04b030a00644238b13015212ec2118a3880a7012c2f982bd00b6006401885570d161b5c02984bb11862bf4278850903fa025a029c4e9030a014a025c01915d20f4402540a980f62c144ca8bf307962b2202dcf31158d012e02d801915ce012c574407584f22f72025c033147a00cc02f805b042222940258eff15c5012e01684ad00960d4c68e8d7680b7006402c8ae88033016c2ad8019035e2a6479881970afe1bdc33183f1158e36940b54019803200c479f401980b63f4403f805b00ea0ed40c481810bea006402d80a900e9016e05d803f079a016a05dc4cb006206944d38a010c92058466d80af12e63cfa057c4c7167d016e26580af034a269c59c805b00663d7c1de8b22815f02bc0188adf08fa20e2057c031155601a479f807d147902a62658007114a29a437b8663107202a44808e25126502a64428a3c812f09745364031853a02bc13889c100620e645044031815e09c40188a01053a270405481a5208a025c50240af853a00c440a8851073221540d28a69208a1bb40bb86b51dea214a018c29d015e132c0c280bb04e220540188854817727040188a08815f02a43ef827111d502a613782771001025e53486ed0d6a05dc77a8a01099623aa047c26f012d01f6822818500f90216129863f048901f61298b9f1e6501d657084e31235016e11b8010805b016c1e7803f0066289403a807d105609d401680bb113e021454681fd1eae2ab2042c67b00b501f605d805b015e01d403e80c1010a227c00689e2810b023c034407d80b615542ab8a87010a2b2203ac89f0176016c1308039151a07f403a827b0dd202ec02d8261007209b41ac81e5197e35f203ac0c10176016c1e48261113e01a401c8a8d03fa02a46f5807d126900b60648a8d018202ec06680cf113e07f402d8051079201d401640cf84da254a066c0c9151a23540fd8273018209ec02d82110792098403480a88193016c33d80ba8183243405d80c100b615bc54384df0cae2a32060c05100b502ee544803f00b6227c241805d007e25c2057c67b151902b60bd8098811f0f2402dc05b00663e6401f8a8f0996037203fc033007e004202dc05b151e00fc057405b80662894547889f0996016c5468007016229a437b8663110a033a02dc89f14d2032437b40438086016a035ca3901de129c1be405b938606142b0847b08ba030202cc059096e07941308d7e80b312dc2d684e5000e0f4444b4043830a010a000c1450001010e25b84b90162) (ReplayFast.packedGroup 6 0x1c3c2d4401d842a159c136868b0cfe39ec83e80450c8a3a0c20f841d011a08ec0af8dd0801f003c00e40f1801e2be2051c00f0145030e00780c281cb003c0724077801e01da032c00f00c903be0078afc81d3003c2ff40e7801e1622071c00f0a7d038600783a281bb003c1ed40db801e253206cc00f0735035600784fa819f003c14440cd801e1712065c00f02c903260078e6a8183003c10440bb801e3f3a05cc00f1f6902de007872c816b003c58440af801e268a055c00f13fd02a60078b28814b003c4e340a1801e29d204fc00f15a5025e0078990811f003c493408b801e2b72044c00f149102160078b028103003c579407f801e211203ec00f0fd101ce007896e80e3003c4ce406b801e231a031c00f12590186007894280bf003c485405d801e27b202dc00f11ed0156007896080a7003c4fa4051801e237a026c00f10410126007880a808f003c4464041801e22ba01ec00f126100e600788b8806b003c43b4031801e21f2017c00f109d00a600788b4804f003c426401f801e2c0200dc369000100660c08b89002f006c043818a8023022c01a400f8022369400784cb002e003c0088019003e01fc06a8181137e009c759859d0221009e0098ec0802f003c00b80190072007c2ad807f005e15fc376868f00d2004479f84d7032a36dc7f28eb30b6a0aac0138e011341007e7838017007201a400f8a691e7e1bb43268195014237ea00fc019002209ec01c800f003e278c01488f513e601fc0a8802f13f900a6007803913c629a43768019002e01a4008855309ca087c2da84ab1f7201841558f610052119c05c8fe7005e1ffc6ef88e8805329a43758ddb0002104c60d84eb1ab20fca00fc00f0032005c008826f003e087c2da88d7004f3ee425584e514d21bac321855b0c920854275823b1ab20634418401f84de29a43758ddb003200e4007894100fe2dac017892e8033005c01c80690022003c01880d502ee3ce400c821f090212e40b4801f14d21bb437986eb0d8e1b0c6ed8027005200f426e8f3f04de13d4266905113e2306c7e58319081e2564339836f000100f6034803d112a257479f819103722e6201ece87131900a601488db1d0e23ca014ca690de61b0c2bd89f111a1009e490806912c63cfc13789e6803f156c4f18fdd003e2d4c047893c803f3e3c46c401980d2154c53486ed00321a2c265801f13c609bc49f8f071281007e53486f30d86007c0138f071fb6248a013c8dd004e3a1c50f402793e2237200fc205003e286c58c88dd1976252200fce17124100662658db6802f3d1c00784cb0072005c53486ed00d2154c00c8db70d1500664df8f071011005e008800f00fe03540098086802300e400884d7003201fc00f8f3e8023003c265807f0022167c1fa8027097200a400b8f3e805329a4132855b0949009e00783f5099636dc79f8019801e005e265848c802302ac00784cb0072005c03f80d5030200443c48086802f15f42dc8db70b4616342e481211e7d003e00c8017007a003c3f08f8b1e7e003c4e74017802e003c57a4017802e3c1c0078af6802f005c01e84e7004e087c0088351041e01347904027802e012400b800f00fe0d4401489e4802f003c5758051007a005c008863f0515005e02980510a02009c0208016804f0ef403f401794d21bdc33186f50d5e003c00b89f91c4228ea00bc04707fe003c20a8fcb17a62eb421b84f7029a1dfc00b802680a701442738a690de61b0c01e8031001e014c10f80110fea083c4f8885d0966013473f4053807a3de4007803d00a2200c0298f3f010a2bc2029c00f2116122c1cf849110310146028803d1e0e003c53488610dda0ffc2a98f33208e2852028ca690dd6376c2ad800f17f22d3a01ec0ab007a0afc03f80511e8e003c53486eb1bb626bc70c83bd097d014605582bf00fe003c7838b4d14d21bac6ed800f16d60ef4595404f82223ffc82085970b3e153c2a1882502d900a60078029148100f67a38343002100c600c804f10fe00c43e484cb007a09bc435403d81aa01fc01e8051010e35547a8800080a3132c01e842f00d2157479f4031801e044c018882d04e2132c443403190fe044c01e842f00d2003c02888ad006229a479f86ed0dee19343318e21113205c403e808110f500c601e8051115a29a437b86631c4200f421780691e7e01fc06a84cb006206042fa80130db1014601e8501085e01a479f800f1152132c2ae403d807a004403f8013009e03542658189030217d4456855f10de13846d2806901c23cfa01ec03d209602cc6d28a690dda1a3c071855f116e01a4039403d807a013e00788a8807b3d1c03f84cb0f86229c1e080070aba262c79f40298b6609b401e84d7005100c60c480d4803f0f1c034400f80320b7402784651e6629a437686b5001e007c23581770769007e22989e8801f01440278a690dd6376c72184650aa63ccc007855b003e00c4337826d00a500c653486ed0d6a367415682b11dea156c3758ddb06f6056c10c803100a72fe4523403194d21bdc33186eb1bb6387c4408a5f0c923c1c1a0808d027e1e5401a401f94d21bdc3318aff148a09b437788aa801f013c028801f208a412c059803102fa003c10d84651e6629a437686b502ee11ac227868f15fe3d7457d857712d237c40004051809e2b447838ace809f013c0288a390062))) (q (q (ReplayFast.packedGroup 6 0xfc13c801d20ba0084012800f16de0dac01b80d1002a103408982cb06f2146428e8023021a30e46208c1d012231d4079800901263084625813d012a143c2fc80bc8047034400a836b02260de40418c4d199631d407980230c06002466a80bf1b423a542fc850e804b00040078b6f06d6034400a80370596127c6279005003e128c086903f1b5203144cb402186a6037406f401d878a000200cc0ef000200641e38108803300041d9808a802f0004068840d007604e2006c3c70001002e02e800b0022000c00083b30112022c03f83ef0056020407284da8017004c02e80010006038c06c80f10aaa02e455583c500160f1c00680dd00c9004e0018088802300440018089019202e407885551f56000c00083c501850046064800301e21554000805f00fa1a9c1e28060801f1524081807900ad002e00083b3006201aa002c01b0095000e6d280018002000c2a5904b0abe02cc0514003812e004c020809f00ba159c001800f000a002c06780f10136191410a823b031e02ec1238e93047a027411f870f1c32050c7b284f30cde1ac40658455011e026c31381f902f63abc0d48bf105620042009c01701de0004019832304ba004c1168de90406019a00bc00309e20174001800f000a158c00b853700a201c413785570b21005e02e800f000a02ec01a802904de0082005c001000a013c82080c702220624037800a801f02e400082bf00d1001600f8003013e00040029045030a03c482580b302ee3bd435d8695001e01a473a853106fd003e00184ef00020014822818501e202ec0bb8ef50d6a1b5c28481f504b1001604b8003000a061407881770ace39d400f4005812e000c00b800f00020afc00280bb017201fc83f805c801f001400c8069000202ec02e907f001d006600180178a02041c00f400fa08201fa002c557013d000e04280bb003a00940138003046a02cc002802900d603fc01c4005800200cc1039045045a23c40788213004e405c0078005034d003e05d80ef001e01c4057805101d20b3a002c4b30a19000e042801d000200cc1038017000606040c4905280070214012802700d2000410380bb048e000c01a806b0072142c13780468007021400e8025000216d400282870006091c0788027202e081c00c8063007a01440308bef06ba105411c80fb0d81006600085b5000a0a1c00180f1004e00640778077001e3cec60680ae8033009c00080330966091c10380690176013c0b480cf003e355c0d689e30a1602aa002c0270002412c0598069040e00bc564806100d602a400c835d01e200141bf402f804e01a40008207017600bc03180b50032091c285826f00a5001634986b91e7603bc0768004805f000482580b3004e02ec07f808a8033000401982070031009e2a58000804b157c000401d84ba0006044805d000202e400e40019e8e01740448097003a01a41368001018e331407e8ed10c9a196c08b827e803b000405d8118800301740008f47000200fc02480250086091c05d80b901c600747b683bd005d00760128043048e012400080e3017602e4247801d01ee0ee405a401d86be10845e34001804a010c024800101c6091c05d80f1036a007403881ff004d00761af8097017208540ff8567009a02dc6f384530039000601280490086091c05d805500020284039811f0b85000605d80010102031c09980fd0089015613c82d51e3501260128043048e03c405d802b00d2012451c826d01ee19fc0008e831e8e031c0d880708087139c02140498aae009401580690176012415882ad023e1a2c02a865b01120204710812480ab022433f8e830d161c3c322802b1bd61b9c04680810082025c2b382151d9a3864768823d031e105c63b4049803e00940158069023e3782015c1010b66041477c4025811202ec01280e1017200ac1238041011e1a2c32d83f100b900ae04f8025008202ec0248007017203842ab85950caa0264039803f014200ac1de8a3a8093001c05c80e10aae1a2c32d804900b60184710807c809302e4345865b07e20a0c024814f13c5009605d800101aa015405284e5000e02c4012806911e237dc04380d301ce03f409085570ec23a4c4f140a5848e02ec02a80d5008202b434585950cb6195404c8885011d0266052805f01d6007a02ac0550082155c123806300a628e403884e5004a086c6fb801f02ee026202ac0d500aa02b60208069000e023c044805d01e202b400f405581823d1c02a40c181761a2c32d811b00820fc409140bb818202ea073c0f501a5030626b80c10086039a092cf4700fd04862968ac881f7114c00f40cb88d6032c0474093984e0434681404587ee104c13680fb0d3e14c402240018242102c000840d07ea01740928093013e010404785571f55049651c80a10aae170c091cf4700e5024e20683f50126046604f80850082155c00640938002102c20681210102024c12385c30231048602e811f84da022208dcf4700a104667a38096822f021404481fd0081041e27780848097041c025411587ee0202016c2f30059043e176802c821b0bbc016410b85e200b2084c2cd005900062038000820f1014000410588060002080c58d000103fe1fe831480570ff401540fb8a660f7a065c17b008102e606583c5017103e601980e481ef2b2451c86a7004d00c60188295007103d60838000808b) (ReplayFast.packedGroup 3 0xc07080b9050210e405040098016036c00180cd0011002e00080030422033455580748013005c00180e1017237ac0444005801a002c000801d000a045400980f100120dac02e801f055609b46f04005800a002e00b8010800b0014004c03f003a004c00083b3011601fc0408bf3012d0016000801b003a004c00480f107663064155803f202e0174005858f0082003c2d4840f000a0b1463a400f8e1e1c4438b86b50cee198c238802d0346297a005c01304da044c0da800101e20ecc6f0808b0102010404b841516d6136c632821501ae1c3c0a480a70c9a063c0ac40098016005c00083c7001600041b580190006)) (q (ReplayFast.packedGroup 2 0x41e48003000a01b462083bf000e0d646be810b021a35e45c58d7a800f00040368c4100b219ec1728d7b021e0b046bc400587a20002001c3cf00030004002811d000a0024003808100020ecc00184150115000e0028009000e005c00083b31556405c1e385a90e2e1c5433186af01f200140048007002e) (ReplayFast.packedGroup 0 0x20984000807b0002000c1e884fe8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23227 : (runProg 6 (evenMask 217) (s23227,get4 s23227 0) p23227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h102 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23227 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4971 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1203 u23 23),(R Z5560 u93 93),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u62 Z2367 62),(R Z6600 u31 31),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3425⟩,⟨⟨(R u7 Z336 7),(R (R Z5105 u84 84) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z5654 u38 38) u102 102),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2612 u122 122),Z6920,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3689⟩,⟨⟨Z609,Z5239,Z609,Z609⟩,⟨(R u108 Z1852 108),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2878,(R (R Z7453 u31 31) u80 80),Z2878,Z2878⟩,Z3875⟩,⟨⟨(R u90 Z899 90),(R (R Z5454 u38 38) u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2161,(R Z6068 u31 31),Z2161,Z2161⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7741 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4447⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4989,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1276 121),(R (R Z5582 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2423,(R Z6755 u31 31),Z2423,Z2423⟩,Z3503⟩,⟨⟨(R u1 Z405 1),(R (R Z5134 u84 84) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1698 65),Z5680,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6976,Z2661,Z2661⟩,Z3739⟩,⟨⟨Z664,(R (R Z5263 u38 38) u102 102),Z664,Z664⟩,⟨Z1897,Z5786,Z1897,Z1897⟩,⟨Z2925,(R Z7531 u31 31),Z2925,Z2925⟩,Z4083⟩,⟨⟨Z976,(R Z5477 u117 117),Z976,Z976⟩,⟨(R u108 Z2222 108),Z6272,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3207 126),(R Z7782 u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5008 u38 38) u102 102) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1367 u31 31),(R (R Z5602 u38 38) u102 102),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2482,(R (R Z6839 u28 28) u31 31),Z2482,Z2482⟩,Z3550⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5169 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1759 u102 102),(R Z5703 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2716 u84 84),(R Z7097 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3787⟩,⟨⟨(R u7 Z716 7),Z5295,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1997 7),Z5826,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7600 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4195⟩,⟨⟨Z1097,(R Z5513 u93 93),Z1097,Z1097⟩,⟨(R u108 Z2279 108),(R Z6412 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3320,Z7824,Z3320,Z3320⟩,Z4723⟩⟩,⟨⟨⟨Z247,Z5044,Z247,Z247⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5622,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u121 Z2547 121),Z6884,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3618⟩,⟨⟨(R u76 Z523 76),(R Z5222 u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5726 u38 38) u102 102),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u62 Z2787 62),(R Z7322 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3835⟩,⟨⟨(R u1 Z825 1),(R Z5429 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u57 Z2091 57),Z5866,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),(R (R Z7688 u28 28) u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4355 u117 117)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R Z2319 u61 61),Z6508,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3359,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4976 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z1210 87),(R Z5564 u93 93),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u126 Z2386 126),Z6656,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3445⟩,⟨⟨(R u7 Z340 7),(R (R Z5110 u84 84) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5658 u38 38) u102 102),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2635 u52 52),Z6926,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3696⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5244,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1857,Z5759,Z1857,Z1857⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R (R Z7459 u31 31) u52 52) u80 80),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z3879⟩,⟨⟨(R u90 Z910 90),(R (R Z5458 u38 38) u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z2187 u122 122),Z6184,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u108 Z3117 108),(R Z7749 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R (R Z4471 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4994,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1322 90),Z5589,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6786 u80 80),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3512⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1704 65),Z5685,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R Z7000 u28 28),Z2665,Z2665⟩,Z3757⟩,⟨⟨Z677,(R Z5273 u117 117),Z677,Z677⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z5800,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨Z2929,(R Z7568 u28 28),Z2929,Z2929⟩,(R Z4107 u117 117)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5485,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2233,Z6292,Z2233,Z2233⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7789 u31 31) u52 52),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,Z4627⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5015,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1385,(R (R Z5606 u38 38) u102 102),Z1385,Z1385⟩,⟨(R u108 Z2491 108),(R (R Z6846 u28 28) u52 52),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3579⟩,⟨⟨(R u76 Z479 76),(R (R Z5179 u84 84) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1764 u102 102),(R (R Z5710 u38 38) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2726,(R Z7139 u31 31),Z2726,Z2726⟩,Z3805⟩,⟨⟨Z768,Z5304,Z768,Z768⟩,⟨(R Z2052 u38 38),(R Z5833 u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2960 121),Z7612,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4219⟩,⟨⟨Z1101,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1101,Z1101⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6432,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3326,Z7834,Z3326,Z3326⟩,(R (R (R Z4910 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨Z290,(R Z5060 u84 84),Z290,Z290⟩,⟨(R Z1472 u61 61),(R Z5628 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2581 u52 52),Z6888,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3635⟩,⟨⟨(R u76 Z574 76),(R Z5226 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1818,(R (R Z5730 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z7357 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3854⟩,⟨⟨(R u65 Z843 65),Z5435,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2115 121),Z5968,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),(R Z7696 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4399 u93 93)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2336,Z6532,Z2336,Z2336⟩,Z3382,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4981,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5570 u93 93),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2402,Z6713,Z2402,Z2402⟩,Z3458⟩,⟨⟨(R u7 Z344 7),(R Z5117 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1663 1),Z5664,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,(R Z6939 u80 80),Z2645,Z2645⟩,Z3710⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5252,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u108 Z1861 108),Z5765,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2910,(R Z7469 u80 80),Z2910,Z2910⟩,Z3883⟩,⟨⟨Z926,(R (R Z5462 u38 38) u102 102),Z926,Z926⟩,⟨Z2207,Z6212,Z2207,Z2207⟩,⟨(R u62 Z3192 62),(R (R Z7761 u28 28) u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R (R (R Z4537 u38 38) u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4999,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5593,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2456,Z6810,Z2456,Z2456⟩,Z3524⟩,⟨⟨(R u65 Z431 65),(R Z5149 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1732,Z5693,Z1732,Z1732⟩,⟨Z2697,Z7009,Z2697,Z2697⟩,Z3763⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5283,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u7 Z1984 7),Z5809,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R (R Z7588 u28 28) u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4121 u84 84)⟩,⟨⟨(R Z1046 u23 23),Z5497,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u108 Z2271 108),(R (R Z6316 u31 31) u80 80),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3303 126),Z7800,(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4651⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5030,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1391,Z5611,Z1391,Z1391⟩,⟨(R u57 Z2509 57),Z6860,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3594⟩,⟨⟨(R u90 Z485 90),(R Z5208 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1787,(R (R Z5714 u38 38) u102 102),Z1787,Z1787⟩,⟨(R Z2743 u61 61),(R Z7217 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3823⟩,⟨⟨(R Z779 u12 12),(R Z5418 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z2073,Z5841,Z2073,Z2073⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7643 u28 28) u31 31),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4319⟩,⟨⟨Z1108,(R Z5525 u93 93),Z1108,Z1108⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6468,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3335,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5068 u84 84),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u62 Z1510 62),Z5633,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2586 u52 52),(R Z6892 u31 31),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3645⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5230 u93 93),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1831,(R (R Z5735 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u63 Z2830 63),(R (R Z7413 u28 28) u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3861⟩,⟨⟨(R u65 Z853 65),(R (R Z5443 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2123 121),Z5988,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),Z7712,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4421⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z5545 u93 93),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2345,(R Z6568 u28 28),Z2345,Z2345⟩,Z3388,(R (R Z4955 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4985,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1254 57),(R (R Z5577 u93 93) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u63 Z2411 63),Z6732,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3472⟩,⟨⟨(R u1 Z395 1),(R Z5121 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u65 Z1689 65),Z5669,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z6964,Z2655,Z2655⟩,Z3719⟩,⟨⟨Z656,(R (R Z5259 u38 38) u102 102),Z656,Z656⟩,⟨Z1871,Z5780,Z1871,Z1871⟩,⟨Z2916,Z7494,Z2916,Z2916⟩,(R Z4051 u84 84)⟩,⟨⟨(R u87 Z961 87),Z5467,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z2213 u44 44),(R Z6256 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3197 126),(R Z7773 u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4547 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5004 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1355,(R (R Z5598 u38 38) u102 102),Z1355,Z1355⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6830 u31 31),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3533⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5163 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1741,(R Z5698 u117 117),Z1741,Z1741⟩,⟨Z2704,Z7063,Z2704,Z2704⟩,Z3780⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5289,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u7 Z1992 7),Z5817,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z7592 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4151 u84 84)⟩,⟨⟨Z1078,(R Z5509 u93 93),Z1078,Z1078⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6368 u31 31),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3315 u127 127),(R Z7810 u52 52),(R Z3315 u127 127),(R Z3315 u127 127)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5038 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u76 Z1426 76),Z5618,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2522 57),Z6866,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3614⟩,⟨⟨Z512,Z5215,Z512,Z512⟩,⟨Z1794,(R (R (R Z5721 u38 38) u102 102) u117 117),Z1794,Z1794⟩,⟨(R u62 Z2774 62),Z7275,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3828⟩,⟨⟨(R u1 Z814 1),(R Z5422 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5848 u117 117),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z3018,(R Z7651 u28 28),Z3018,Z3018⟩,Z4335⟩,⟨⟨(R Z1124 u94 94),(R Z5529 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2302,(R Z6493 u28 28),Z2302,Z2302⟩,Z3352,Z4925⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5088 u84 84) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5643 u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2607 u122 122),Z6896,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3661⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z5235,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1847,(R (R Z5741 u38 38) u102 102),Z1847,Z1847⟩,⟨(R u63 Z2842 63),(R Z7437 u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3866⟩,⟨⟨Z868,Z5448,Z868,Z868⟩,⟨Z2136,Z6008,Z2136,Z2136⟩,⟨(R u121 Z3060 121),(R (R Z7733 u28 28) u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4435⟩,⟨⟨Z1195,(R Z5553 u93 93),Z1195,Z1195⟩,⟨(R u62 Z2354 62),(R Z6580 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3415,(R Z4967 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4973 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1205 u23 23),(R Z5561 u93 93),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u126 Z2377 126),Z6632,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3427⟩,⟨⟨(R u7 Z337 7),(R (R Z5107 u84 84) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5655 u38 38) u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2613,(R Z6922 u28 28),Z2613,Z2613⟩,Z3690⟩,⟨⟨Z615,Z5240,Z615,Z615⟩,⟨(R u108 Z1853 108),(R (R Z5750 u38 38) u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2881,(R (R Z7454 u31 31) u80 80),Z2881,Z2881⟩,Z3876⟩,⟨⟨(R u90 Z907 90),(R (R Z5455 u38 38) u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z2162 u44 44),Z6120,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7743 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4991 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1277 121),(R Z5584 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2428,Z6757,Z2428,Z2428⟩,Z3505⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1700 65),Z5681,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,(R Z6994 u28 28),Z2662,Z2662⟩,Z3741⟩,⟨⟨Z666,(R (R (R Z5264 u38 38) u102 102) u117 117),Z666,Z666⟩,⟨(R (R (R Z1918 u102 102) u103 103) u117 117),Z5790,(R (R (R Z1918 u102 102) u103 103) u117 117),(R (R (R Z1918 u102 102) u103 103) u117 117)⟩,⟨Z2926,Z7546,Z2926,Z2926⟩,Z4087⟩,⟨⟨Z982,Z5479,Z982,Z982⟩,⟨(R u108 Z2223 108),Z6276,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7784 u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,(R Z4607 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5009 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1373,(R (R Z5603 u38 38) u102 102),Z1373,Z1373⟩,⟨(R u108 Z2485 108),(R Z6840 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3572⟩,⟨⟨(R u90 Z472 90),(R Z5170 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1760 u102 102),Z5705,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2717 u84 84),Z7121,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3789⟩,⟨⟨(R u7 Z720 7),Z5296,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2030,(R Z5828 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2957 121),(R Z7604 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4199 u93 93)⟩,⟨⟨Z1098,(R Z5516 u93 93),Z1098,Z1098⟩,⟨(R u108 Z2280 108),(R Z6416 u31 31),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3322,(R Z7825 u52 52),Z3322,Z3322⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨Z268,Z5045,Z268,Z268⟩,⟨(R (R Z1469 u31 31) u61 61),Z5625,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u121 Z2548 121),Z6885,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3619⟩,⟨⟨(R u76 Z529 76),(R Z5223 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1815 u67 67),(R (R Z5727 u38 38) u102 102),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u62 Z2790 62),(R Z7333 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3837⟩,⟨⟨(R u1 Z827 1),Z5431,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2095 57),(R Z5869 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7690 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R Z2320 u61 61),Z6512,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3372,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4977 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1212 87),(R Z5566 u93 93),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u126 Z2390 126),Z6664,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3446⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z5659 u38 38) u102 102) u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2637 u52 52),Z6927,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3706⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5245,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u108 Z1858 108),Z5762,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7461 u80 80),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z3880⟩,⟨⟨(R Z913 u84 84),(R (R Z5459 u38 38) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2189,Z6188,Z2189,Z2189⟩,⟨(R Z3119 u122 122),(R Z7751 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4523 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4995,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1328 90),Z5590,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z6796 u28 28),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3519⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1712,Z5687,Z1712,Z1712⟩,⟨Z2693,(R Z7002 u31 31),Z2693,Z2693⟩,Z3759⟩,⟨⟨Z683,Z5274,Z683,Z683⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z5803 u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨Z2930,(R Z7576 u52 52),Z2930,Z2930⟩,Z4111⟩,⟨⟨Z1023,Z5486,Z1023,Z1023⟩,⟨Z2241,(R Z6300 u80 80),Z2241,Z2241⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7794 u31 31) u52 52),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5017 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1386,Z5608,Z1386,Z1386⟩,⟨(R u108 Z2497 108),(R Z6850 u31 31),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3589⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5184 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1765,(R (R Z5711 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2735,(R Z7140 u31 31),Z2735,Z2735⟩,Z3806⟩,⟨⟨Z772,(R Z5307 u117 117),Z772,Z772⟩,⟨(R Z2053 u38 38),Z5835,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2961 121),Z7613,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4223⟩,⟨⟨Z1102,(R Z5522 u93 93),Z1102,Z1102⟩,⟨(R u108 Z2285 108),Z6440,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3327,(R Z7840 u52 52),Z3327,Z3327⟩,(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z5062 u38 38) u84 84) u102 102),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5629,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2582 u52 52),Z6889,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3639⟩,⟨⟨(R u76 Z575 76),(R Z5227 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1819,(R (R Z5732 u38 38) u102 102),Z1819,Z1819⟩,⟨Z2825,(R (R Z7360 u28 28) u52 52),Z2825,Z2825⟩,Z3858⟩,⟨⟨(R u65 Z845 65),Z5436,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2117 121),(R Z5972 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),(R Z7704 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5539 u38 38) u93 93) u102 102),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2339,(R (R Z6536 u28 28) u31 31),Z2339,Z2339⟩,Z3384,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4982,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,(R (R Z5573 u93 93) u117 117),Z1235,Z1235⟩,⟨(R u63 Z2404 63),Z6715,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3469⟩,⟨⟨Z387,(R Z5118 u84 84),Z387,Z387⟩,⟨(R u1 Z1666 1),Z5665,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2647,(R Z6941 u80 80),Z2647,Z2647⟩,Z3712⟩,⟨⟨Z652,Z5253,Z652,Z652⟩,⟨(R u108 Z1862 108),Z5766,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2911,(R Z7471 u80 80),Z2911,Z2911⟩,Z3884⟩,⟨⟨(R Z938 u23 23),Z5464,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2209,Z6244,Z2209,Z2209⟩,⟨(R u62 Z3193 62),(R (R Z7768 u28 28) u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R (R (R Z4539 u38 38) u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5000,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5594 u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2458,Z6811,Z2458,Z2458⟩,Z3525⟩,⟨⟨Z440,(R (R Z5153 u84 84) u117 117),Z440,Z440⟩,⟨(R Z1734 u38 38),(R Z5694 u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2698,Z7016,Z2698,Z2698⟩,Z3775⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5285,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u7 Z1986 7),(R Z5811 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R Z7589 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5501,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6328 u80 80),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u126 Z3304 126),(R Z7801 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨Z164,(R Z5032 u117 117),Z164,Z164⟩,⟨(R u90 Z1421 90),Z5612,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u57 Z2512 57),(R Z6861 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3595⟩,⟨⟨(R u90 Z486 90),Z5209,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1788,(R (R Z5715 u38 38) u102 102),Z1788,Z1788⟩,⟨(R Z2744 u61 61),Z7241,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3825⟩,⟨⟨(R Z780 u12 12),(R Z5419 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5843 u117 117),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7645 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4321⟩,⟨⟨Z1114,(R Z5526 u93 93),Z1114,Z1114⟩,⟨(R u108 Z2289 108),Z6472,(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3339,Z4922⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5069 u84 84) u117 117),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u62 Z1515 62),(R Z5634 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2590,Z6893,Z2590,Z2590⟩,Z3647⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5231 u93 93) u117 117),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5736 u38 38) u102 102),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u63 Z2833 63),(R Z7416 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3862⟩,⟨⟨(R u65 Z854 65),Z5444,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2125 121),(R Z5992 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),Z7713,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4423⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z5548 u93 93),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2346,(R Z6572 u31 31),Z2346,Z2346⟩,Z3390,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4986,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5578 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u63 Z2413 63),(R Z6733 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3498⟩,⟨⟨(R u1 Z396 1),(R (R Z5123 u84 84) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1692 65),Z5670,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z6972 u28 28),Z2658,Z2658⟩,Z3722⟩,⟨⟨Z657,(R (R Z5260 u38 38) u102 102),Z657,Z657⟩,⟨(R Z1893 u38 38),Z5781,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2921,(R Z7512 u28 28),Z2921,Z2921⟩,Z4055⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5470,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u108 Z2217 108),(R Z6260 u31 31),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3198 126),(R Z7776 u31 31),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4567⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5005 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5599 u38 38) u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2478 u64 64),Z6831,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3534⟩,⟨⟨(R Z462 u12 12),(R Z5165 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1746,Z5699,Z1746,Z1746⟩,⟨Z2706,(R (R Z7072 u28 28) u80 80),Z2706,Z2706⟩,Z3782⟩,⟨⟨(R u7 Z707 7),Z5290,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1993 7),(R Z5819 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7594 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4163 u84 84)⟩,⟨⟨Z1079,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1079,Z1079⟩,⟨(R u108 Z2276 108),Z6404,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3317,Z7818,Z3317,Z3317⟩,Z4683⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5040,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u76 Z1430 76),Z5619,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2535 121),(R Z6867 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩,⟨⟨(R Z514 u12 12),(R Z5218 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1799,(R (R Z5722 u38 38) u102 102),Z1799,Z1799⟩,⟨(R u62 Z2777 62),(R (R Z7297 u28 28) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3829⟩,⟨⟨(R u1 Z819 1),(R Z5423 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2083,Z5850,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7654 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4339⟩,⟨⟨(R Z1126 u94 94),(R Z5530 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2308,(R Z6496 u28 28),Z2308,Z2308⟩,Z3353,(R (R Z4926 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5096 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1606,(R Z5648 u117 117),Z1606,Z1606⟩,⟨(R Z2608 u122 122),Z6898,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3663⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5236 u38 38) u102 102),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1848,(R (R (R Z5743 u38 38) u102 102) u117 117),Z1848,Z1848⟩,⟨(R Z2848 u23 23),(R Z7439 u80 80),(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z3868⟩,⟨⟨Z877,(R Z5450 u117 117),Z877,Z877⟩,⟨Z2141,(R Z6024 u52 52),Z2141,Z2141⟩,⟨(R Z3069 u127 127),(R (R Z7734 u28 28) u31 31),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4439⟩,⟨⟨Z1197,(R (R Z5555 u93 93) u117 117),Z1197,Z1197⟩,⟨(R u62 Z2358 62),(R Z6584 u31 31),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3417,(R (R (R Z4968 u38 38) u93 93) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4974 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1206 u23 23),(R (R Z5562 u93 93) u117 117),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u126 Z2380 126),Z6636,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3430⟩,⟨⟨(R u7 Z338 7),(R (R Z5108 u84 84) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5656 u38 38) u102 102),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2625,(R Z6923 u31 31),Z2625,Z2625⟩,Z3691⟩,⟨⟨Z621,Z5242,Z621,Z621⟩,⟨Z1854,Z5753,Z1854,Z1854⟩,⟨Z2888,(R (R Z7455 u31 31) u80 80),Z2888,Z2888⟩,Z3877⟩,⟨⟨(R u90 Z908 90),(R (R Z5456 u38 38) u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u108 Z2177 108),Z6124,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3105 108),(R (R Z7746 u28 28) u52 52),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4459⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4992,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1316 90),(R (R Z5587 u38 38) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6764 u80 80),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3506⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1701 65),(R Z5683 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2663,(R Z6995 u28 28),Z2663,Z2663⟩,Z3754⟩,⟨⟨Z667,(R (R Z5265 u38 38) u102 102),Z667,Z667⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5794,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨Z2927,Z7549,Z2927,Z2927⟩,Z4091⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5481,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u108 Z2224 108),Z6284,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7785 u31 31) u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4615⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5010 u38 38) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1375,(R (R (R Z5604 u38 38) u102 102) u117 117),Z1375,Z1375⟩,⟨(R u108 Z2486 108),(R Z6841 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3574⟩,⟨⟨(R u90 Z476 90),(R Z5173 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1761 u102 102),(R (R Z5708 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2718 u84 84),(R Z7132 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3801⟩,⟨⟨(R u7 Z723 7),(R Z5299 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2038,Z5829,Z2038,Z2038⟩,⟨(R u121 Z2958 121),Z7605,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4203⟩,⟨⟨Z1099,(R (R Z5517 u93 93) u117 117),Z1099,Z1099⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6424,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3323,Z7826,Z3323,Z3323⟩,(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5054,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5626,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2560,(R Z6886 u80 80),Z2560,Z2560⟩,Z3620⟩,⟨⟨Z535,(R (R (R Z5224 u38 38) u93 93) u102 102),Z535,Z535⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R (R Z5728 u38 38) u102 102) u117 117),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u126 Z2809 126),(R Z7341 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3840⟩,⟨⟨(R u1 Z828 1),(R (R Z5432 u38 38) u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u57 Z2099 57),(R Z5918 u31 31),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7692 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R (R Z4379 u38 38) u93 93) u102 102)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R Z2321 u61 61),Z6524,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3373,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4979,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z1217 87),(R Z5567 u93 93),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u126 Z2393 126),Z6672,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3451⟩,⟨⟨(R u7 Z342 7),(R (R Z5113 u84 84) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5660 u38 38) u102 102),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2642,(R (R Z6936 u28 28) u80 80),Z2642,Z2642⟩,Z3707⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z5247 u38 38) u102 102),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u108 Z1859 108),Z5763,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2905,(R Z7463 u80 80),Z2905,Z2905⟩,Z3881⟩,⟨⟨Z917,(R (R (R Z5460 u38 38) u102 102) u117 117),Z917,Z917⟩,⟨Z2202,Z6192,Z2202,Z2202⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7752 u28 28) u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4531 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4996,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5591,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6799,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3521⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1720,(R Z5689 u117 117),Z1720,Z1720⟩,⟨Z2694,(R Z7003 u31 31),Z2694,Z2694⟩,Z3760⟩,⟨⟨Z687,Z5275,Z687,Z687⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5804,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2936 57),(R Z7578 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4113⟩,⟨⟨Z1032,Z5492,Z1032,Z1032⟩,⟨(R u108 Z2269 108),(R Z6304 u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3301 126),(R (R Z7796 u31 31) u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4639⟩⟩,⟨⟨⟨Z141,Z5019,Z141,Z141⟩,⟨Z1389,Z5609,Z1389,Z1389⟩,⟨(R Z2504 u80 80),(R Z6851 u31 31),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3591⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5187 u84 84) u117 117),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1773,(R (R Z5712 u38 38) u102 102),Z1773,Z1773⟩,⟨(R Z2740 u61 61),(R (R Z7143 u31 31) u52 52),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3808⟩,⟨⟨Z773,(R Z5308 u117 117),Z773,Z773⟩,⟨(R Z2054 u38 38),(R Z5839 u117 117),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2962 121),Z7615,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4227⟩,⟨⟨Z1103,(R Z5523 u93 93),Z1103,Z1103⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6452,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3328,(R Z7852 u52 52),Z3328,Z3328⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5065 u84 84),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u62 Z1504 62),Z5630,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2584 u52 52),Z6890,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3641⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5228 u93 93),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1822,(R (R Z5733 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2826,(R Z7364 u31 31),Z2826,Z2826⟩,Z3859⟩,⟨⟨(R u65 Z847 65),(R Z5439 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2119 121),Z5980,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z7705,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4411 u93 93)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2342,(R Z6552 u28 28),Z2342,Z2342⟩,Z3385,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4983,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),(R Z5574 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 Z2407 63),(R Z6716 u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3470⟩,⟨⟨(R u1 Z389 1),(R Z5119 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1668 1),Z5666,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2648,(R Z6961 u28 28),Z2648,Z2648⟩,Z3713⟩,⟨⟨Z653,(R Z5254 u117 117),Z653,Z653⟩,⟨Z1863,(R Z5770 u117 117),Z1863,Z1863⟩,⟨Z2912,(R Z7473 u80 80),Z2912,Z2912⟩,Z3885⟩,⟨⟨(R Z940 u23 23),Z5465,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2210 u44 44),Z6248,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7769 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,(R (R Z4541 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5002 u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5595,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2463,Z6813,Z2463,Z2463⟩,Z3528⟩,⟨⟨Z447,(R Z5155 u84 84),Z447,Z447⟩,⟨(R Z1735 u38 38),Z5695,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2700,(R Z7058 u28 28),Z2700,Z2700⟩,Z3776⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5287,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u7 Z1987 7),(R Z5812 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),(R Z7590 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z1076,(R Z5504 u117 117),Z1076,Z1076⟩,⟨(R u108 Z2273 108),(R Z6340 u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 Z3305 126),Z7802,(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4663⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5034,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5614,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u57 Z2515 57),Z6863,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3596⟩,⟨⟨Z493,Z5210,Z493,Z493⟩,⟨Z1790,(R (R Z5718 u38 38) u102 102),Z1790,Z1790⟩,⟨(R Z2745 u61 61),(R Z7260 u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3826⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5845,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7647 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4323⟩,⟨⟨Z1118,(R Z5527 u93 93),Z1118,Z1118⟩,⟨Z2295,Z6484,Z2295,Z2295⟩,Z3341,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5070 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u62 Z1516 62),Z5636,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2598,Z6894,Z2598,Z2598⟩,Z3649⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5232 u93 93),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1845,(R (R (R Z5739 u38 38) u102 102) u117 117),Z1845,Z1845⟩,⟨(R u63 Z2836 63),(R Z7418 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3863⟩,⟨⟨(R u65 Z856 65),Z5445,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2126 121),(R Z5996 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),Z7715,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4427 u38 38) u102 102)⟩,⟨⟨Z1182,(R Z5549 u93 93),Z1182,Z1182⟩,⟨Z2348,(R Z6576 u31 31),Z2348,Z2348⟩,Z3412,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4987 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5579 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u63 Z2415 63),(R Z6739 u31 31),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3500⟩,⟨⟨(R u1 Z398 1),(R Z5125 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1694 65),(R Z5676 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R Z6973 u31 31),Z2659,Z2659⟩,Z3733⟩,⟨⟨Z658,(R (R Z5261 u38 38) u102 102),Z658,Z658⟩,⟨(R Z1894 u38 38),(R Z5783 u117 117),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2922,Z7515,Z2922,Z2922⟩,(R Z4067 u93 93)⟩,⟨⟨Z971,Z5471,Z971,Z971⟩,⟨(R u108 Z2220 108),Z6264,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3201 126),(R Z7777 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5006 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5600 u38 38) u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6832,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3545⟩,⟨⟨(R (R Z463 u12 12) u26 26),(R Z5167 u84 84),(R (R Z463 u12 12) u26 26),(R (R Z463 u12 12) u26 26)⟩,⟨Z1754,Z5700,Z1754,Z1754⟩,⟨Z2713,(R Z7075 u80 80),Z2713,Z2713⟩,Z3783⟩,⟨⟨(R u7 Z710 7),Z5293,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1995 7),Z5821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4167 u84 84)⟩,⟨⟨Z1080,(R Z5511 u93 93),Z1080,Z1080⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6408,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3318,Z7820,Z3318,Z3318⟩,Z4687⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5042,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5620,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u121 Z2541 121),Z6875,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3616⟩,⟨⟨(R Z515 u12 12),Z5219,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1805,(R (R Z5723 u38 38) u102 102),Z1805,Z1805⟩,⟨(R u62 Z2781 62),(R Z7300 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3830⟩,⟨⟨(R u1 Z821 1),(R (R Z5427 u93 93) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u57 Z2086 57),Z5860,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),(R (R Z7658 u31 31) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4343⟩,⟨⟨(R Z1127 u94 94),(R (R (R Z5532 u38 38) u93 93) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2310,(R Z6497 u31 31),Z2310,Z2310⟩,Z3355,Z4927⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R Z5100 u84 84),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1620,Z5650,Z1620,Z1620⟩,⟨(R Z2610 u122 122),(R Z6899 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3665⟩,⟨⟨Z599,Z5237,Z599,Z599⟩,⟨(R u108 Z1849 108),(R (R Z5745 u38 38) u102 102),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u87 Z2858 87),(R (R Z7446 u28 28) u80 80),(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z3873⟩,⟨⟨(R u90 Z895 90),Z5451,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z2157 u44 44),Z6032,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3071,(R (R Z7736 u28 28) u31 31),Z3071,Z3071⟩,Z4443⟩,⟨⟨Z1200,(R Z5556 u93 93),Z1200,Z1200⟩,⟨(R u62 Z2360 62),(R Z6592 u31 31),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3422,(R Z4969 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4975 u93 93) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1207 u23 23),(R Z5563 u93 93),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u126 Z2384 126),Z6652,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3443⟩,⟨⟨(R u7 Z339 7),(R (R Z5109 u84 84) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1654 u94 94),(R (R Z5657 u38 38) u102 102),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2632,Z6925,Z2632,Z2632⟩,Z3692⟩,⟨⟨Z632,(R Z5243 u117 117),Z632,Z632⟩,⟨(R u108 Z1855 108),(R Z5757 u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z7456 u31 31) u80 80),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z3878⟩,⟨⟨Z909,(R (R Z5457 u38 38) u102 102),Z909,Z909⟩,⟨Z2180,(R Z6136 u31 31),Z2180,Z2180⟩,⟨(R u108 Z3114 108),(R Z7748 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4993,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1317 90),Z5588,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z6784 u31 31) u80 80),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3509⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1703 65),Z5684,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2664,(R Z6996 u28 28),Z2664,Z2664⟩,Z3756⟩,⟨⟨Z676,(R (R Z5266 u38 38) u102 102),Z676,Z676⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R Z5798 u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨Z2928,Z7551,Z2928,Z2928⟩,Z4099⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5482,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2230,(R Z6288 u52 52),Z2230,Z2230⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7788 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5013,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1379,(R (R Z5605 u38 38) u102 102),Z1379,Z1379⟩,⟨Z2488,(R Z6843 u28 28),Z2488,Z2488⟩,Z3575⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5176 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1762,(R (R Z5709 u38 38) u102 102),Z1762,Z1762⟩,⟨Z2723,(R Z7137 u31 31),Z2723,Z2723⟩,Z3803⟩,⟨⟨Z762,(R Z5303 u117 117),Z762,Z762⟩,⟨Z2047,(R Z5832 u117 117),Z2047,Z2047⟩,⟨(R u121 Z2959 121),Z7607,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4211 u38 38) u102 102)⟩,⟨⟨Z1100,(R Z5519 u93 93),Z1100,Z1100⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6428,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3324,Z7831,Z3324,Z3324⟩,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5059 u84 84) u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5627,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2566,Z6887,Z2566,Z2566⟩,Z3633⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5225 u93 93),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5729 u38 38) u102 102),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u126 Z2813 126),(R Z7356 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3841⟩,⟨⟨(R u65 Z840 65),Z5433,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2105,Z5956,Z2105,Z2105⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7695 u28 28) u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4391 u93 93)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2334,(R Z6528 u52 52),Z2334,Z2334⟩,Z3375,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4980 u38 38) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1223,(R (R Z5568 u93 93) u117 117),Z1223,Z1223⟩,⟨Z2401,Z6708,Z2401,Z2401⟩,Z3456⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1659,(R (R Z5661 u38 38) u102 102),Z1659,Z1659⟩,⟨Z2643,(R (R Z6937 u31 31) u80 80),Z2643,Z2643⟩,Z3708⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5251,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1860,(R Z5764 u117 117),Z1860,Z1860⟩,⟨Z2909,(R Z7468 u80 80),Z2909,Z2909⟩,Z3882⟩,⟨⟨Z919,(R (R Z5461 u38 38) u102 102),Z919,Z919⟩,⟨Z2204,(R Z6200 u31 31),Z2204,Z2204⟩,⟨(R u62 Z3191 62),(R (R Z7757 u28 28) u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4535 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4998 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5592,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2454,(R Z6808 u28 28),Z2454,Z2454⟩,Z3522⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1726,Z5691,Z1726,Z1726⟩,⟨Z2695,(R Z7008 u31 31),Z2695,Z2695⟩,Z3762⟩,⟨⟨Z696,Z5282,Z696,Z696⟩,⟨(R u7 Z1981 7),Z5805,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z7581,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4115⟩,⟨⟨Z1041,Z5496,Z1041,Z1041⟩,⟨(R u108 Z2270 108),(R Z6308 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u126 Z3302 126),Z7797,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4643⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5027,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1390,Z5610,Z1390,Z1390⟩,⟨Z2507,(R (R Z6854 u31 31) u52 52),Z2507,Z2507⟩,Z3593⟩,⟨⟨(R u90 Z483 90),(R Z5190 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1779,(R (R (R Z5713 u38 38) u102 102) u117 117),Z1779,Z1779⟩,⟨(R Z2741 u61 61),(R Z7195 u80 80),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3809⟩,⟨⟨Z774,Z5310,Z774,Z774⟩,⟨Z2055,Z5840,Z2055,Z2055⟩,⟨(R u121 Z2963 121),Z7617,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4247⟩,⟨⟨Z1105,(R Z5524 u93 93),Z1105,Z1105⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6460 u31 31),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3333,(R Z4918 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5066 u84 84),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u62 Z1509 62),Z5632,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2585,(R Z6891 u28 28),Z2585,Z2585⟩,Z3642⟩,⟨⟨(R u76 Z580 76),(R Z5229 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1825,(R (R (R Z5734 u38 38) u102 102) u117 117),Z1825,Z1825⟩,⟨(R u63 Z2827 63),Z7377,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3860⟩,⟨⟨(R u65 Z851 65),Z5441,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2121 121),Z5984,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3046 121),Z7707,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4415 u93 93)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5544 u93 93),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2344,(R (R Z6564 u28 28) u52 52),Z2344,Z2344⟩,Z3386,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4984,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1250 57),(R Z5575 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u63 Z2409 63),Z6724,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3471⟩,⟨⟨(R u1 Z392 1),(R Z5120 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),(R Z5668 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,(R Z6962 u31 31),Z2649,Z2649⟩,Z3716⟩,⟨⟨Z654,(R (R Z5258 u38 38) u102 102),Z654,Z654⟩,⟨(R u108 Z1864 108),Z5777,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2913,(R Z7491 u28 28),Z2913,Z2913⟩,Z3886⟩,⟨⟨(R Z942 u23 23),Z5466,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z2212 u44 44),Z6252,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3195 126),(R Z7771 u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4543 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5003 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1341,Z5596,Z1341,Z1341⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6829 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3531⟩,⟨⟨Z458,(R Z5158 u84 84),Z458,Z458⟩,⟨Z1736,Z5696,Z1736,Z1736⟩,⟨Z2703,Z7061,Z2703,Z2703⟩,Z3778⟩,⟨⟨(R Z703 u94 94),(R Z5288 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u7 Z1990 7),Z5814,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4147 u38 38) u84 84) u102 102)⟩,⟨⟨Z1077,Z5506,Z1077,Z1077⟩,⟨(R u108 Z2274 108),(R Z6364 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3306 126),Z7809,(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4667⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5036,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u90 Z1424 90),Z5617,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u57 Z2518 57),Z6864,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨Z509,(R (R Z5211 u38 38) u102 102),Z509,Z509⟩,⟨Z1791,(R (R Z5719 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2772,(R (R Z7263 u31 31) u52 52),Z2772,Z2772⟩,Z3827⟩,⟨⟨Z811,(R Z5421 u93 93),Z811,Z811⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5847 u117 117),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7650 u28 28) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4327 u38 38) u102 102)⟩,⟨⟨Z1121,(R (R Z5528 u93 93) u117 117),Z1121,Z1121⟩,⟨Z2299,Z6492,Z2299,Z2299⟩,Z3351,Z4924⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5071 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u62 Z1520 62),Z5641,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2602,Z6895,Z2602,Z2602⟩,Z3654⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5233 u93 93),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u108 Z1846 108),(R (R Z5740 u38 38) u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u63 Z2839 63),(R Z7427 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3864⟩,⟨⟨Z864,Z5446,Z864,Z864⟩,⟨(R u121 Z2128 121),Z6004,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R Z7725 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4431⟩,⟨⟨Z1193,(R Z5552 u93 93),Z1193,Z1193⟩,⟨(R u62 Z2351 62),(R Z6577 u31 31),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3413,(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4988,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5581 u93 93) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u63 Z2417 63),Z6741,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3501⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1695 65),Z5678,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2660,Z6975,Z2660,Z2660⟩,Z3735⟩,⟨⟨Z663,(R (R Z5262 u38 38) u102 102),Z663,Z663⟩,⟨(R Z1895 u38 38),(R Z5784 u117 117),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2923,(R (R Z7529 u28 28) u52 52),Z2923,Z2923⟩,Z4071⟩,⟨⟨Z973,Z5476,Z973,Z973⟩,⟨(R u108 Z2221 108),Z6268,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3202 126),(R Z7779 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4579⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5007 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1365 u28 28),(R (R Z5601 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2481 108),Z6834,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3547⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z5168 u84 84) u117 117),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1758,(R Z5702 u117 117),Z1758,Z1758⟩,⟨(R Z2714 u84 84),(R Z7077 u80 80),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3784⟩,⟨⟨(R u7 Z714 7),(R Z5294 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1996 7),(R Z5824 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z7596 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4183 u84 84)⟩,⟨⟨Z1088,(R Z5512 u93 93),Z1088,Z1088⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6409 u28 28),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3319,Z7822,Z3319,Z3319⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5043 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 Z1433 90),(R Z5621 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u121 Z2542 121),(R Z6876 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3617⟩,⟨⟨(R Z518 u12 12),Z5220,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5725 u38 38) u102 102),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u62 Z2783 62),(R Z7302 u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3833⟩,⟨⟨(R u1 Z823 1),(R Z5428 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2089 57),(R Z5864 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),(R Z7685 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4347⟩,⟨⟨(R Z1128 u94 94),(R (R (R Z5533 u38 38) u93 93) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2318 u61 61),(R Z6500 u31 31),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3357,Z4929⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5653 u38 38) u102 102),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2611 u122 122),Z6900,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3670⟩,⟨⟨Z605,Z5238,Z605,Z605⟩,⟨Z1850,(R (R (R Z5747 u38 38) u102 102) u117 117),Z1850,Z1850⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z7448 u28 28) u80 80),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z3874⟩,⟨⟨Z897,Z5452,Z897,Z897⟩,⟨(R Z2159 u44 44),Z6056,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z7739 u28 28) u31 31) u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,Z4445⟩,⟨⟨Z1202,(R Z5557 u93 93),Z1202,Z1202⟩,⟨(R u62 Z2364 62),(R (R Z6596 u31 31) u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3424,(R Z4970 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23227 ok23227)
