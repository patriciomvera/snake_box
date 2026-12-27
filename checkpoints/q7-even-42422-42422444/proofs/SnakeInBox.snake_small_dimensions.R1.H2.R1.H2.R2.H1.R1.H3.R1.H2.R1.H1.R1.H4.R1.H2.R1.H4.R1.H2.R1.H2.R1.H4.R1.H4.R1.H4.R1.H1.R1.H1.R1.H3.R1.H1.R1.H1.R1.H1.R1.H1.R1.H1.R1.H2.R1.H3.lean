import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s25400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125351036878872) (lf 57349) (lf 57349)) (node (lf 11879637129) (lf 8855473099850629562452) (lf 11879637129) (lf 11879637129)) (node (lf 118761551708308) (lf 909811792493494298) (lf 118761551708308) (lf 118761551708308)) (lf 3211529)) (node (node (lf 900799099506311300) (lf 426012) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959873587) (lf 828750301493461000) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 972878686393663536) (lf 1843297) (lf 1843297)) (lf 3522869)) (node (node (lf 1812111379) (lf 1144040757645852716) (lf 1812111379) (lf 1812111379)) (node (lf 125908377182403) (lf 7010456379322219577356) (lf 125908377182403) (lf 125908377182403)) (lf 57731273498697) (lf 3162479)) (node (node (lf 1279038238836817932) (lf 1035940071326974006) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 129207314800843) (lf 101165002522644) (lf 129207314800843) (lf 129207314800843)) (lf 974947) (lf 1138742))) (node (node (node (lf 1204357) (lf 475160) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 139653278580836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103972048137830297449857048) (lf 8191264183819008819232) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3326223)) (node (node (lf 81000834017453136398098442) (lf 139646432886812) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1414164371814629402) (lf 101164197216264) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181475939) (lf 999907981276201030) (lf 7181475939) (lf 7181475939)) (lf 3342661)) (node (node (lf 46732801155093) (lf 1026930672914726964) (lf 46732801155093) (lf 46732801155093)) (node (lf 12027628456416746422278) (lf 7453250294686092181516) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 131407411765419) (lf 3539321)) (node (node (lf 10671579287) (lf 1026940568519524406) (lf 10671579287) (lf 10671579287)) (node (lf 112713499443340) (lf 828750302432985110) (lf 112713499443340) (lf 112713499443340)) (lf 958517) (lf 1117009264881107028))) (node (node (node (lf 4630585349) (lf 1008922871206674456) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 909801899371872264) (lf 3288719399) (lf 3288719399)) (node (lf 1558295504352788506) (lf 855785095410728998) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277083)) (node (node (lf 1302673) (lf 15033171996) (lf 1302673) (lf 1302673)) (node (lf 12819308705) (lf 909801896888844296) (lf 12819308705) (lf 12819308705)) (node (lf 125909316706469) (lf 8191264200311683235902) (lf 125909316706469) (lf 125909316706469)) (lf 3293521)) (node (node (lf 86871553228934) (lf 1144030862041055284) (lf 86871553228934) (lf 86871553228934)) (node (lf 48933703852103) (lf 828744804740546580) (lf 48933703852103) (lf 48933703852103)) (lf 110621361578709332567638062) (lf 9060057112)) (node (node (lf 2617548835) (lf 123158724870216) (lf 2617548835) (lf 2617548835)) (node (lf 16040714439) (lf 7453340372176197894166) (lf 16040714439) (lf 16040714439)) (lf 1693419988130267224) (lf 1080983766665396314))) (node (node (node (lf 73735) (lf 1035951066443415576) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 5903624711100845686792) (lf 12819226791) (lf 12819226791)) (node (lf 12913288357932669026382) (lf 8781559997477323096102) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3309863)) (node (node (lf 5435957261) (lf 136347495333932) (lf 5435957261) (lf 5435957261)) (node (lf 15235326147) (lf 7010429357724455305228) (lf 15235326147) (lf 15235326147)) (lf 108203214782563847118798886) (lf 3342687)) (node (node (lf 32437673615379) (lf 1144040757645852724) (lf 32437673615379) (lf 32437673615379)) (node (lf 119310502125765) (lf 7010483405318030360596) (lf 119310502125765) (lf 119310502125765)) (lf 8855513644349823500462) (lf 116557292929052)) (node (node (lf 15369281699) (lf 8486529206778466173004) (lf 15369281699) (lf 15369281699)) (node (lf 5704933443) (lf 7453205266386399789082) (lf 5704933443) (lf 5704933443)) (lf 140204243271870) (lf 126450682527768)))) (node (node (node (node (lf 548869) (lf 136347495333912) (lf 548869) (lf 548869)) (node (lf 12416491657) (lf 123159932829786) (lf 12416491657) (lf 12416491657)) (node (lf 53332287332425) (lf 7453232291282698944544) (lf 53332287332425) (lf 53332287332425)) (lf 3326217)) (node (node (lf 352267) (lf 128649974415388) (lf 352267) (lf 352267)) (node (lf 11363716796102272647188) (lf 7969714090555602108424) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287299617) (lf 891809488611885104) (lf 53332287299617) (lf 53332287299617)) (lf 3162431)) (node (node (lf 10403094675) (lf 116553870131252) (lf 10403094675) (lf 10403094675)) (node (lf 117111478853765) (lf 7969687071156861091852) (lf 117111478853765) (lf 117111478853765)) (lf 66528037642341) (lf 3408241)) (node (node (lf 4228128799) (lf 1026937269984591926) (lf 4228128799) (lf 4228128799)) (node (lf 1679437) (lf 7453340371076686266388) (lf 1679437) (lf 1679437)) (lf 679987) (lf 475147))) (node (node (node (lf 1335431) (lf 1008916274136809496) (lf 1335431) (lf 1335431)) (node (lf 95668988559498) (lf 139654083887216) (lf 95668988559498) (lf 95668988559498)) (node (lf 136904298930377) (lf 828753601907441700) (lf 136904298930377) (lf 136904298930377)) (lf 3277077)) (node (node (lf 112159649513604) (lf 13422362652) (lf 112159649513604) (lf 112159649513604)) (node (lf 34638576148511) (lf 7453340364479616499720) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772459235) (lf 999910180299456586) (lf 15772459235) (lf 15772459235)) (lf 3260743)) (node (node (lf 83418980840614172431630340) (lf 13690830900) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 127007486189767) (lf 101164465651724) (lf 127007486189767) (lf 127007486189767)) (lf 129207784521898) (lf 3391869)) (node (node (lf 14966579351) (lf 1035951066443415606) (lf 14966579351) (lf 14966579351)) (node (lf 5436465223) (lf 720658410730946582) (lf 5436465223) (lf 5436465223)) (lf 8121147447) (lf 14630871130))) (node (node (node (lf 4630683653) (lf 1080980466318344216) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 101166210785318) (lf 4228243499) (lf 4228243499)) (node (lf 120410684874907) (lf 101166210482214) (lf 120410684874907) (lf 120410684874907)) (lf 3178785)) (node (node (lf 1433739) (lf 16643981340) (lf 1433739) (lf 1433739)) (node (lf 1450145) (lf 74773770665992) (lf 1450145) (lf 1450145)) (node (lf 125909249589412) (lf 891820485338775620) (lf 125909249589412) (lf 125909249589412)) (lf 3490133)) (node (node (lf 13745439023113) (lf 15435874356) (lf 13745439023113) (lf 13745439023113)) (node (lf 48933166964745) (lf 675621314945531924) (lf 48933166964745) (lf 48933166964745)) (lf 140203907735783) (lf 109960223064088)) (node (node (lf 11208532131) (lf 9150593976835685220424) (lf 11208532131) (lf 11208532131)) (node (lf 62127843434569) (lf 891795196571336726) (lf 62127843434569) (lf 62127843434569)) (lf 136905708208312) (lf 1053965467436007520))) (node (node (node (lf 1122439) (lf 1117018059967332376) (lf 1122439) (lf 1122439)) (node (lf 1369121227842879504) (lf 666607517010395144) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123710025195727) (lf 909828291207708714) (lf 123710025195727) (lf 123710025195727)) (lf 3244331)) (node (node (lf 3288604689) (lf 123151745204268) (lf 3288604689) (lf 3288604689)) (node (lf 14161633475) (lf 666609716033650700) (lf 14161633475) (lf 14161633475)) (lf 135805726941383) (lf 3514795)) (node (node (lf 85232590957989897477251082) (lf 116553870164022) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 118760746303684) (lf 7969714097152671875092) (lf 118760746303684) (lf 118760746303684)) (lf 62129856913489) (lf 128652189450268)) (node (node (lf 10846928735012479320070) (lf 9150621000632472748108) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295916691) (lf 7453223280784909303834) (lf 14295916691) (lf 14295916691)) (lf 3162371) (lf 139646432673816)))) (node (node (node (node (lf 286731) (lf 116553870131224) (lf 286731) (lf 286731)) (node (lf 96768164659336) (lf 139652607492186) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933972287513) (lf 909828290536620064) (lf 48933972287513) (lf 48933972287513)) (lf 3260685)) (node (node (lf 1400971) (lf 3892756508) (lf 1400971) (lf 1400971)) (node (lf 34638307581975) (lf 7305658325498614562824) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025179297) (lf 909831590682116158) (lf 123710025179297) (lf 123710025179297)) (lf 3309887)) (node (node (lf 12013723795) (lf 131948911968308) (lf 12013723795) (lf 12013723795)) (node (lf 125908377182341) (lf 7453205258689818394636) (lf 125908377182341) (lf 125908377182341)) (lf 13282160193960349040712) (lf 3473779)) (node (node (lf 6375596059) (lf 14630469686) (lf 6375596059) (lf 6375596059)) (node (lf 44535388872717) (lf 909808493958610964) (lf 44535388872717) (lf 44535388872717)) (lf 2023603) (lf 13691347020))) (node (node (node (lf 1335443) (lf 954875276826345496) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 9150639022727563657306) (lf 26941055131685) (lf 26941055131685)) (node (lf 136354006204616) (lf 909828290805055524) (lf 136354006204616) (lf 136354006204616)) (lf 3227927)) (node (node (lf 385035) (lf 981901273039798300) (lf 385035) (lf 385035)) (node (lf 96114251522628260181950494) (lf 882780299124572168) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 118759604682840) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 116558232961156) (lf 1080976068271767604) (lf 116558232961156) (lf 116558232961156)) (node (lf 1035937878814244998) (lf 7453340366678639755276) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 69826572574827) (lf 3506557)) (node (node (lf 10625473221738958618640) (lf 1053968763756265526) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6375989323) (lf 8191102048734865047574) (lf 6375989323) (lf 6375989323)) (lf 16712130791) (lf 15436144742))) (node (node (node (lf 11074084997) (lf 15033171992) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 909831586185822270) (lf 7449600047) (lf 7449600047)) (node (lf 120410617757850) (lf 1071957877524906022) (lf 120410617757850) (lf 120410617757850)) (lf 3326241)) (node (node (lf 1433759) (lf 1080990361923141660) (lf 1433759) (lf 1433759)) (node (lf 4765294659) (lf 5534689831825006821388) (lf 4765294659) (lf 4765294659)) (node (lf 57731273482279) (lf 972886377069412422) (lf 57731273482279) (lf 57731273482279)) (lf 3277145)) (node (node (lf 48929945346057) (lf 1117012562409111604) (lf 48929945346057) (lf 48929945346057)) (node (lf 44535120437257) (lf 6493947549655459119124) (lf 44535120437257) (lf 44535120437257)) (lf 131407411994831) (lf 125353386082328)) (node (node (lf 11476983971) (lf 9150611991234194735176) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192781) (lf 8781559988681230073878) (lf 62128917192781) (lf 62128917192781)) (lf 69826438225983) (lf 1117024658312331376))) (node (node (node (lf 1122313) (lf 1117024657037197336) (lf 1122313) (lf 1122313)) (node (lf 1450159) (lf 828744803935240200) (lf 1450159) (lf 1450159)) (node (lf 140202833862815) (lf 7453340383171314171946) (lf 140202833862815) (lf 140202833862815)) (lf 3178801)) (node (node (lf 10805715085) (lf 981901273039798316) (lf 10805715085) (lf 10805715085)) (node (lf 55531042086981) (lf 8781316788803793485836) (lf 55531042086981) (lf 55531042086981)) (lf 1108016365720846534) (lf 3539301)) (node (node (lf 981871590588432522) (lf 136347495383094) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1663051) (lf 7969741118750436147220) (lf 1663051) (lf 1663051)) (lf 1657386792662138960) (lf 112159514787892)) (node (node (lf 88859811120685952352403462) (lf 125358553464916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972254741) (lf 7453250302382673575962) (lf 48933972254741) (lf 48933972254741)) (lf 3252619) (lf 360472)))) (node (node (node (node (lf 548899) (lf 126450682740760) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 139653010145376) (lf 1400875) (lf 1400875)) (node (lf 66526963769369) (lf 7453376406470775062560) (lf 66526963769369) (lf 66526963769369)) (lf 3211535)) (node (node (lf 42334217805837) (lf 119852807667740) (lf 42334217805837) (lf 42334217805837)) (node (lf 2039993) (lf 7305703361494888349704) (lf 2039993) (lf 2039993)) (node (lf 123709958062240) (lf 107764488405060) (lf 123709958062240) (lf 123709958062240)) (lf 3178821)) (node (node (lf 7748434236364146507923) (lf 136347495383092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8412670172896167501956) (lf 738667311682322444) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 61030076604459) (lf 3408249)) (node (node (lf 10805829787) (lf 16107044918) (lf 10805829787) (lf 10805829787)) (node (lf 112713566560397) (lf 972858890352525332) (lf 112713566560397) (lf 112713566560397)) (lf 135255098540210) (lf 14228185172))) (node (node (node (lf 1089541) (lf 1035940071326973976) (lf 1089541) (lf 1089541)) (node (lf 1351106279510458404) (lf 8855473108646722584676) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232909905947) (lf 828755801064947750) (lf 52232909905947) (lf 52232909905947)) (lf 3408153)) (node (node (lf 647215) (lf 1080980466318344220) (lf 647215) (lf 647215)) (node (lf 1564857) (lf 891787498379329544) (lf 1564857) (lf 1564857)) (node (lf 13134604255219359170628) (lf 7453376422963449479230) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3178833)) (node (node (lf 84022336846697872777953286) (lf 1035944469373550644) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 44535120453701) (lf 891789699013197836) (lf 44535120453701) (lf 44535120453701)) (lf 69826572574799) (lf 3408255)) (node (node (lf 15100813471) (lf 16643981370) (lf 15100813471) (lf 15100813471)) (node (lf 13893198023) (lf 909828289865531414) (lf 13893198023) (lf 13893198023)) (lf 66528440295513) (lf 17046757502))) (node (node (node (lf 13221601413) (lf 16643981336) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 7305541231908302716936) (lf 16040468655) (lf 16040468655)) (node (lf 69825498701915) (lf 909818389563260966) (lf 69825498701915) (lf 69825498701915)) (lf 3162407)) (node (node (lf 1187857) (lf 426028) (lf 1187857) (lf 1187857)) (node (lf 5570650179) (lf 6124985642184786214924) (lf 5570650179) (lf 5570650179)) (node (lf 65427989127207) (lf 972886378143219782) (lf 65427989127207) (lf 65427989127207)) (lf 3162463)) (node (node (lf 48930482233353) (lf 1080989262411497524) (lf 48930482233353) (lf 48930482233353)) (node (lf 57730333810761) (lf 693635711844433940) (lf 57730333810761) (lf 57730333810761)) (lf 140203773452495) (lf 136348502523928)) (node (node (lf 55528894275619) (lf 9150639012831959007304) (lf 55528894275619) (lf 55528894275619)) (node (lf 101553901350691461298454544) (lf 6272613645666841002010) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140204310388959) (lf 3892543512))) (node (node (node (lf 9740205138888510980100) (lf 119852807585820) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174686353) (lf 7969669054559328321544) (lf 16174686353) (lf 16174686353)) (node (lf 1008928926708908190) (lf 8191264189316566958122) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375413)) (node (node (lf 11879587985) (lf 16643981356) (lf 11879587985) (lf 11879587985)) (node (lf 97926681115943860034904068) (lf 6051225687487578062860) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1108016365720617126) (lf 3342697)) (node (node (lf 18143888236557) (lf 1026930672914726966) (lf 18143888236557) (lf 18143888236557)) (node (lf 120410416455883) (lf 7453277320681902964756) (lf 120410416455883) (lf 120410416455883)) (lf 16175186096) (lf 123154631229492)) (node (node (lf 1035923583015338118) (lf 8412724220483030745172) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530389) (lf 999900282681540634) (lf 119311307530389) (lf 119311307530389)) (lf 3482023) (lf 3624304664))))) (node (node (node (node (node (lf 90117) (lf 126450682724376) (lf 90117) (lf 90117)) (node (lf 12416508041) (lf 9150621005030519259220) (lf 12416508041) (lf 12416508041)) (node (lf 117112082825364) (lf 909811794104107034) (lf 117112082825364) (lf 117112082825364)) (lf 3227913)) (node (node (lf 1138699) (lf 119852807651356) (lf 1138699) (lf 1138699)) (node (lf 12013813906) (lf 7305631303900850290696) (lf 12013813906) (lf 12013813906)) (node (lf 53332690018385) (lf 101166881767472) (lf 53332690018385) (lf 53332690018385)) (lf 3522871)) (node (node (lf 1812127763) (lf 1144046255204073516) (lf 1812127763) (lf 1812127763)) (node (lf 117111747322053) (lf 7305604284502109274124) (lf 117111747322053) (lf 117111747322053)) (lf 66528037642343) (lf 3285391)) (node (node (lf 1302559) (lf 14227767350) (lf 1302559) (lf 1302559)) (node (lf 8043708269824413548682) (lf 972878684514615316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974931) (lf 119856096297014))) (node (node (node (lf 1335429) (lf 918844280247222296) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 131956831289446) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123709622493385) (lf 909815092638990368) (lf 123709622493385) (lf 123709622493385)) (lf 3178773)) (node (node (lf 79174300680324) (lf 116553870163996) (lf 79174300680324) (lf 79174300680324)) (node (lf 1414162721943142426) (lf 972878683709308936) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 108864000032838) (lf 7181492323) (lf 7181492323)) (lf 3162439)) (node (node (lf 46732801187861) (lf 1035937872303685684) (lf 46732801187861) (lf 46732801187861)) (node (lf 98531217785703672605851654) (lf 7453277316283856453644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130857656139978) (lf 3187075)) (node (node (lf 12819095707) (lf 1035947767908483126) (lf 12819095707) (lf 12819095707)) (node (lf 13758922892) (lf 7453205264187376533526) (lf 13758922892) (lf 13758922892)) (lf 2023543) (lf 1117009265149542484))) (node (node (node (lf 1409392645) (lf 1026937269984591896) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 666609718516678668) (lf 4228259887) (lf 4228259887)) (node (lf 122610245066955) (lf 882806693175001126) (lf 122610245066955) (lf 122610245066955)) (lf 3293467)) (node (node (lf 1433745) (lf 15301640220) (lf 1433745) (lf 1433745)) (node (lf 12819243169) (lf 8191264170624869285896) (lf 12819243169) (lf 12819243169)) (node (lf 15369781444) (lf 909831585313407038) (lf 15369781444) (lf 15369781444)) (lf 3342673)) (node (node (lf 10134634630) (lf 14630469684) (lf 10134634630) (lf 10134634630)) (node (lf 57729796874311) (lf 7453160227091591118868) (lf 57729796874311) (lf 57729796874311)) (lf 110621361578709332299202606) (lf 9060122648)) (node (node (lf 2885984291) (lf 131954818023496) (lf 2885984291) (lf 2885984291)) (node (lf 16040845519) (lf 7453367393773962166294) (lf 16040845519) (lf 16040845519)) (lf 16712122584) (lf 1117012563684425818))) (node (node (node (lf 188423) (lf 1117015860944044056) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 828743704423596040) (lf 16040452263) (lf 16040452263)) (node (lf 12913153249393756454942) (lf 999890383050244134) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326247)) (node (node (lf 2214731785) (lf 116553870131244) (lf 2214731785) (lf 2214731785)) (node (lf 13624729795) (lf 7231790286609372577804) (lf 13624729795) (lf 13624729795)) (lf 131407143526599) (lf 3408225)) (node (node (lf 50031738740763) (lf 1117021358502264884) (lf 50031738740763) (lf 50031738740763)) (node (lf 110514274869385) (lf 7305631310497920057364) (lf 110514274869385) (lf 110514274869385)) (lf 9372026984762097385646) (lf 1105948)) (node (node (lf 15369281669) (lf 8855464088253328293964) (lf 15369281669) (lf 15369281669)) (node (lf 6107586627) (lf 720660608143589402) (lf 6107586627) (lf 6107586627)) (lf 140204243140798) (lf 128649974218776)))) (node (node (node (node (lf 155655) (lf 139646432870424) (lf 155655) (lf 155655)) (node (lf 12416589961) (lf 125358956118106) (lf 12416589961) (lf 12416589961)) (node (lf 66526963769429) (lf 747685504442744864) (lf 66526963769429) (lf 66526963769429)) (lf 3178765)) (node (node (lf 614411) (lf 131948911951900) (lf 614411) (lf 614411)) (node (lf 1387172460461588500) (lf 720650714149552136) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1585320401457315872) (lf 891809490222497840) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211583)) (node (node (lf 12013707411) (lf 442420) (lf 12013707411) (lf 12013707411)) (node (lf 125907571875973) (lf 6272613637970259607564) (lf 125907571875973) (lf 125907571875973)) (lf 62129454227529) (lf 3457393)) (node (node (lf 6375612447) (lf 1035944469373550646) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921925) (lf 7969849205141493235732) (lf 44535388921925) (lf 44535388921925)) (lf 13651122103079349665842) (lf 1138746))) (node (node (node (lf 1204363) (lf 1026930672914726936) (lf 1204363) (lf 1204363)) (node (lf 1053937981793255562) (lf 139654620758136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1117015867454554312) (lf 7453232293481722200100) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326229)) (node (node (lf 253969) (lf 1035937872303685660) (lf 253969) (lf 253969)) (node (lf 69823216705591) (lf 855758701360300040) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 111063023288394) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 10000416900) (lf 981896874993221684) (lf 10000416900) (lf 10000416900)) (node (lf 127007486173379) (lf 972878683977744396) (lf 127007486173379) (lf 127007486173379)) (lf 1071985919098699946) (lf 3416479)) (node (node (lf 14966841503) (lf 1035953265466703926) (lf 14966841503) (lf 14966841503)) (node (lf 6376005711) (lf 7453223278585886048278) (lf 6376005711) (lf 6376005711)) (lf 8523800679) (lf 15033491552))) (node (node (node (lf 4630814725) (lf 1117009263874179096) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 909818392046288934) (lf 7449468971) (lf 7449468971)) (node (lf 122060489244874) (lf 972878685722574886) (lf 122060489244874) (lf 122060489244874)) (lf 3211553)) (node (node (lf 1695883) (lf 1026943867054456860) (lf 1695883) (lf 1695883)) (node (lf 12416589985) (lf 8191327221019652587528) (lf 12416589985) (lf 12416589985)) (node (lf 15369535652) (lf 972885277557784644) (lf 15369535652) (lf 15369535652)) (lf 3539285)) (node (node (lf 48929945346069) (lf 15704342580) (lf 48929945346069) (lf 48929945346069)) (node (lf 57729259986953) (lf 6051225691885624573972) (lf 57729259986953) (lf 57729259986953)) (lf 140203907735759) (lf 116557292929048)) (node (node (lf 11476967587) (lf 8486529204579442917448) (lf 11476967587) (lf 11476967587)) (node (lf 62128917192783) (lf 909809593470238742) (lf 62128917192783) (lf 62128917192783)) (lf 16711876792) (lf 1117015862219309152))) (node (node (node (lf 1237127) (lf 1080990361923141656) (lf 1237127) (lf 1237127)) (node (lf 11216124826914795126800) (lf 7969660047360073564168) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 140202833862875) (lf 101166478917674) (lf 140202833862875) (lf 140202833862875)) (lf 3260715)) (node (node (lf 5436088337) (lf 126450682740780) (lf 5436088337) (lf 5436088337)) (node (lf 15235375299) (lf 7969660049559096819724) (lf 15235375299) (lf 15235375299)) (lf 135805726941351) (lf 3391845)) (node (node (lf 85232590957989897410068490) (lf 475190) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 110514207752328) (lf 720657311219318804) (lf 110514207752328) (lf 110514207752328)) (lf 62129856913457) (lf 136348770959388)) (node (node (lf 10847144907794593103878) (lf 9150666036628746534988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698569875) (lf 828753601236353050) (lf 14698569875) (lf 14698569875)) (lf 3187075) (lf 3490021400)))) (node (node (node (node (lf 548875) (lf 442392) (lf 548875) (lf 548875)) (node (lf 101166211170440) (lf 125359358771296) (lf 101166211170440) (lf 101166211170440)) (node (lf 66526426865689) (lf 101165807829024) (lf 66526426865689) (lf 66526426865689)) (lf 3293453)) (node (node (lf 1663115) (lf 109955995058204) (lf 1663115) (lf 1663115)) (node (lf 65425170161703) (lf 7453232278088559411208) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101313240) (lf 104465953521726) (lf 15101313240) (lf 15101313240)) (lf 3350935)) (node (node (lf 14161207443) (lf 139646432886836) (lf 14161207443) (lf 14161207443)) (node (lf 8412670172896167502018) (lf 720652911562194956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13282196226605860044872) (lf 3539315)) (node (node (lf 4228112407) (lf 15033172022) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920104460) (lf 8191264177221939052564) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859795) (lf 981896878281670732))) (node (node (node (lf 1597587) (lf 13690830872) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 9150666047623862812768) (lf 26941055131661) (lf 26941055131661)) (node (lf 136354476007624) (lf 7453340379872779288612) (lf 136354476007624) (lf 136354476007624)) (lf 3277079)) (node (node (lf 647179) (lf 1026937269984591900) (lf 647179) (lf 647179)) (node (lf 17114325167) (lf 7969876220142187741192) (lf 17114325167) (lf 17114325167)) (node (lf 15772442819) (lf 122058139566174) (lf 15772442819) (lf 15772442819)) (lf 3244363)) (node (node (lf 116558232961156) (lf 14227767348) (lf 116558232961156) (lf 116558232961156)) (node (lf 1035941177416278150) (lf 7453367388276404027404) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 69826572574823) (lf 3539325)) (node (node (lf 87046200935750735069642768) (lf 1080990361923141686) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6375989319) (lf 828755799991205910) (lf 6375989319) (lf 6375989319)) (lf 17114783975) (lf 15435874315))) (node (node (node (lf 13221568645) (lf 15301640216) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 5460866824533992112136) (lf 11879702699) (lf 11879702699)) (node (lf 999919527894007962) (lf 7453340380972290916390) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178789)) (node (node (lf 1695903) (lf 1144040757645852700) (lf 1695903) (lf 1695903)) (node (lf 5033730115) (lf 5682263784414951669772) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 999907975236288582) (lf 61029942616135) (lf 61029942616135)) (lf 3342681)) (node (node (lf 18143619751945) (lf 1026943867054456884) (lf 18143619751945) (lf 18143619751945)) (node (lf 57730333745221) (lf 7010456383720266088468) (lf 57730333745221) (lf 57730333745221)) (lf 131407411994799) (lf 125353654517784)) (node (node (lf 12013887651) (lf 8634112164368642523208) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192777) (lf 82470352060438) (lf 62128917192777) (lf 62128917192777)) (lf 1720444884563640414) (lf 1144050654123114616))) (node (node (node (lf 40133852209157) (lf 1144046255204073496) (lf 40133852209157) (lf 40133852209157)) (node (lf 16174686383) (lf 7305586267904576503816) (lf 16174686383) (lf 16174686383)) (node (lf 140202699612367) (lf 7453376411968333201450) (lf 140202699612367) (lf 140202699612367)) (lf 3211569)) (node (node (lf 11879456909) (lf 15033172012) (lf 11879456909) (lf 11879456909)) (node (lf 97926090784102505085681668) (lf 5682272791614206427148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1108016365720846502) (lf 3424615)) (node (node (lf 119857371897994) (lf 954873077803057206) (lf 119857371897994) (lf 119857371897994)) (node (lf 58829979623499) (lf 8191102047635353419796) (lf 58829979623499) (lf 58829979623499)) (lf 1657386792662138928) (lf 116557292929076)) (node (node (lf 11745419427) (lf 131955623329876) (lf 11745419427) (lf 11745419427)) (node (lf 12544308436063486623812) (lf 828759098794573850) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3318163) (lf 126450682658840)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948911968280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 126459138850916) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526426767385) (lf 891800692518862880) (lf 66526426767385) (lf 66526426767385)) (lf 3244303)) (node (node (lf 80999653353768227677749252) (lf 125351036895260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638576050203) (lf 7453277314084833198088) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101264032) (lf 909835988728627270) (lf 15101264032) (lf 15101264032)) (lf 3195205)) (node (node (lf 1220629) (lf 918844280247222324) (lf 1220629) (lf 1220629)) (node (lf 56629748359235) (lf 828753600296828940) (lf 56629748359235) (lf 56629748359235)) (lf 1630363545429098570) (lf 3424633)) (node (node (lf 10805829783) (lf 16643981366) (lf 10805829783) (lf 10805829783)) (node (lf 13758972100) (lf 5903651740395191353366) (lf 13758972100) (lf 13758972100)) (lf 991349) (lf 14228217940))) (node (node (node (lf 872488965) (lf 1117004865827602456) (lf 872488965) (lf 872488965)) (node (lf 1351104630041640972) (lf 9150621013826612281444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 52232909840411) (lf 7453250308979743342630) (lf 52232909840411) (lf 52232909840411)) (lf 3162395)) (node (node (lf 81605370723245044590002182) (lf 1117009263874179100) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1564849) (lf 7969885227341442498568) (lf 1564849) (lf 1564849)) (node (lf 13134604255219359170596) (lf 891817185193279550) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3211601)) (node (node (lf 10256524826167014998022) (lf 1053958868151468084) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 48933166964805) (lf 909804095912099852) (lf 48933166964805) (lf 48933166964805)) (lf 69826572574767) (lf 1105931)) (node (node (lf 15100813457) (lf 1117012562409111610) (lf 15100813457) (lf 15100813457)) (node (lf 14966972619) (lf 101165136740374) (lf 14966972619) (lf 14966972619)) (lf 13872496543863466164312) (lf 17046790270))) (node (node (node (lf 11074183301) (lf 17046683672) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 7453115184498247565320) (lf 11745452199) (lf 11745452199)) (node (lf 53332690034719) (lf 7969903258232626429990) (lf 53332690034719) (lf 53332690034719)) (lf 3211559)) (node (node (lf 1140957193) (lf 119852807651372) (lf 1140957193) (lf 1140957193)) (node (lf 97322144410151951708749891) (lf 6272559594774731063308) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 999917870841004112) (lf 57731273252903) (lf 57731273252903)) (lf 3244383)) (node (node (lf 10330573015638421438472) (lf 1117018059967332404) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 48933703852041) (lf 7969687075554907602964) (lf 48933703852041) (lf 48933703852041)) (lf 140203773452463) (lf 9060122652)) (node (node (lf 55528894341157) (lf 9150666034429723279432) (lf 55528894341157) (lf 55528894341157)) (node (lf 101553901350691461164236816) (lf 6493974574551758274586) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 140204310257855) (lf 109955994845208))) (node (node (node (lf 9740205143286557491204) (lf 131948911886364) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16174686353) (lf 675614717875765256) (lf 16174686353) (lf 16174686353)) (node (lf 1144037465621479582) (lf 909820590197129258) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3391797)) (node (node (lf 792721505079361672) (lf 1117012562409111596) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 117111478853827) (lf 6125012663782550487052) (lf 117111478853827) (lf 117111478853827)) (lf 9076870067985174806694) (lf 3359083)) (node (node (lf 15944730714125) (lf 1035937872303685686) (lf 15944730714125) (lf 15944730714125)) (node (lf 129206509478091) (lf 882806691967041556) (lf 129206509478091) (lf 129206509478091)) (lf 16175186096) (lf 136348502523956)) (node (node (lf 11879637157) (lf 8486529211176512684116) (lf 11879637157) (lf 11879637157)) (node (lf 117112149942421) (lf 7453340374375221149722) (lf 117112149942421) (lf 117112149942421)) (lf 3547567) (lf 3892740120))))) (node (node (node (node (node (lf 155653) (lf 128649974415384) (lf 155653) (lf 155653)) (node (lf 12416589989) (lf 9150666041026793046100) (lf 12416589989) (lf 12416589989)) (node (lf 118761551593620) (lf 7453223284083444187168) (lf 118761551593620) (lf 118761551593620)) (lf 3260681)) (node (node (lf 106507) (lf 125351036878876) (lf 106507) (lf 106507)) (node (lf 1387172460461703204) (lf 7453205256490795139080) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690018337) (lf 7453340386469849055280) (lf 53332690018337) (lf 53332690018337)) (lf 3359035)) (node (node (lf 5570256915) (lf 3892756532) (lf 5570256915) (lf 5570256915)) (node (lf 125907840344261) (lf 7453178237092054122508) (lf 125907840344261) (lf 125907840344261)) (lf 62129454243913) (lf 3309935)) (node (node (lf 2214846491) (lf 981901273039798326) (lf 2214846491) (lf 2214846491)) (node (lf 8634004080183119200394) (lf 101165002719252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 974899) (lf 131948911968267))) (node (node (node (lf 1597573) (lf 954873077803057176) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 136354877866086) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 136904298930389) (lf 8781559994178788212768) (lf 136904298930389) (lf 136904298930389)) (lf 3195157)) (node (node (lf 918813498284261508) (lf 131948912001052) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564735) (lf 101164197412872) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 1071965575314260038) (lf 6913024067) (lf 6913024067)) (lf 3211591)) (node (node (lf 83417800140907063963435012) (lf 1080973869248479284) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12027736546106405347334) (lf 882806691430170636) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 130857656139946) (lf 3219847)) (node (node (lf 14966579355) (lf 1117012562409111606) (lf 14966579355) (lf 14966579355)) (node (lf 1695823) (lf 720658409120333846) (lf 1695823) (lf 1695823)) (lf 8523817079) (lf 1144030862913814612))) (node (node (node (lf 2483134469) (lf 1035944469373550616) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 765696606900404250) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066907) (lf 891813892429758502) (lf 122610245066907) (lf 122610245066907)) (lf 3440925)) (node (node (lf 1695889) (lf 15435874332) (lf 1695889) (lf 1695889)) (node (lf 1515697) (lf 8781559980984648679432) (lf 1515697) (lf 1515697)) (node (lf 15369781412) (lf 104460584615998) (lf 15369781412) (lf 15369781412)) (lf 3391829)) (node (node (lf 10604437638) (lf 15033172020) (lf 10604437638) (lf 10604437638)) (node (lf 44535120453641) (lf 675621313334919188) (lf 44535120453641) (lf 44535120453641)) (lf 132507192090855) (lf 9328558104)) (node (node (lf 2886000675) (lf 136352864600136) (lf 2886000675) (lf 2886000675)) (node (lf 53331750412365) (lf 7453376400973216923670) (lf 53331750412365) (lf 53331750412365)) (lf 16712122552) (lf 1144034161448697946))) (node (node (node (lf 319495) (lf 1035953265466703896) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 7305577260705321746440) (lf 16040583343) (lf 16040583343)) (node (lf 105785658228184424664121374) (lf 7453277332776530870314) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162411)) (node (node (lf 3288473609) (lf 442412) (lf 3288473609) (lf 3288473609)) (node (lf 14161600707) (lf 7305577262904345001996) (lf 14161600707) (lf 14161600707)) (lf 131407143526567) (lf 3440993)) (node (node (lf 85231410240267290920763402) (lf 1144046255204073524) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 119310502125705) (lf 7453205263087864905748) (lf 119310502125705) (lf 119310502125705)) (lf 9372022478413690945710) (lf 1138716)) (node (node (lf 125355399856260) (lf 9150611993433217990732) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698586323) (lf 7969714100451206758426) (lf 14698586323) (lf 14698586323)) (lf 140203706269886) (lf 131948911755288)))) (node (node (node (node (lf 548871) (lf 109955995058200) (lf 548871) (lf 548871)) (node (lf 828759099600830600) (lf 131956025983066) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 53332287332377) (lf 7453250305681208459296) (lf 53332287332377) (lf 53332287332377)) (lf 3195149)) (node (node (lf 1155211) (lf 136347495333916) (lf 1155211) (lf 1155211)) (node (lf 34638307680295) (lf 7453223270889304653832) (lf 34638307680295) (lf 34638307680295)) (node (lf 1585320401457250336) (lf 909823887121399856) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244351)) (node (node (lf 14161191059) (lf 125351036895284) (lf 14161191059) (lf 14161191059)) (node (lf 125908377247941) (lf 7010483400919983849484) (lf 125908377247941) (lf 125908377247941)) (lf 66527500738633) (lf 3482023)) (node (node (lf 2080595991) (lf 1080980466318344246) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921869) (lf 891794095449096212) (lf 44535388921869) (lf 44535388921869)) (lf 2023651) (lf 13422878792))) (node (node (node (lf 1335435) (lf 1035937872303685656) (lf 1335435) (lf 1335435)) (node (lf 128654538793098) (lf 8486529214475047567450) (lf 128654538793098) (lf 128654538793098)) (node (lf 123159866671304) (lf 7453250307880231714852) (lf 123159866671304) (lf 123159866671304)) (lf 3162391)) (node (node (lf 385041) (lf 1080973869248479260) (lf 385041) (lf 385041)) (node (lf 11732412989545260630046) (lf 855758702970912776) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 12348883024) (lf 15369789603) (lf 15369789603)) (lf 3342663)) (node (node (lf 116558232961156) (lf 1026932871938015284) (lf 116558232961156) (lf 116558232961156)) (node (lf 927851487757353094) (lf 101164465848332) (lf 927851487757353094) (lf 927851487757353094)) (lf 1957999) (lf 3441021)) (node (node (lf 1318945) (lf 1080989262411497526) (lf 1318945) (lf 1318945)) (node (lf 7449747535) (lf 828753600967917590) (lf 7449747535) (lf 7449747535)) (lf 7986798647) (lf 15033524320))) (node (node (node (lf 9463472261) (lf 1144030862041055256) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 909820591069544490) (lf 4228243495) (lf 4228243495)) (node (lf 122060489244826) (lf 999900283486847014) (lf 122060489244826) (lf 122060489244826)) (lf 3244321)) (node (node (lf 1302663) (lf 1035953265466703900) (lf 1302663) (lf 1302663)) (node (lf 104465954111648) (lf 972852293282758664) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892455) (lf 107759119499332) (lf 1892455) (lf 1892455)) (lf 3178841)) (node (node (lf 18143619768329) (lf 16107044916) (lf 18143619768329) (lf 18143619768329)) (node (lf 48933703852101) (lf 6125012668180596998164) (lf 48933703852101) (lf 48933703852101)) (lf 140203907735727) (lf 196615)) (node (node (lf 12013838499) (lf 8634103157169387765832) (lf 12013838499) (lf 12013838499)) (node (lf 53331750395977) (lf 8191264178321450680342) (lf 53331750395977) (lf 53331750395977)) (lf 3113076) (lf 1117018061242564708))) (node (node (node (lf 1368199) (lf 1144040757645852696) (lf 1368199) (lf 1368199)) (node (lf 11216124826914795126800) (lf 666607518621007880) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123710025195679) (lf 972878685991010346) (lf 123710025195679) (lf 123710025195679)) (lf 3309867)) (node (node (lf 5436219409) (lf 131948911968300) (lf 5436219409) (lf 5436219409)) (node (lf 1613893) (lf 8191020978444014092300) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 3424613)) (node (node (lf 120407194820755) (lf 123151745237046) (lf 120407194820755) (lf 120407194820755)) (node (lf 118760746303624) (lf 828753600833699860) (lf 118760746303624) (lf 118760746303624)) (lf 62129856716849) (lf 1138732)) (node (node (lf 10847144912192639614982) (lf 119860995244116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1744981) (lf 7453232287984164061210) (lf 1744981) (lf 1744981)) (lf 3195139) (lf 3624239128)))) (node (node (node (node (lf 286739) (lf 123151745204248) (lf 286739) (lf 286739)) (node (lf 101166882275464) (lf 131956428636256) (lf 101166882275464) (lf 101166882275464)) (node (lf 66526963769417) (lf 972878685319921696) (lf 66526963769417) (lf 66526963769417)) (lf 3326221)) (node (node (lf 1155085) (lf 116553870131228) (lf 1155085) (lf 1155085)) (node (lf 65425170161687) (lf 8191102041038283653128) (lf 65425170161687) (lf 65425170161687)) (node (lf 123709958062240) (lf 909834889216999492) (lf 123709958062240) (lf 123709958062240)) (lf 3547567)) (node (node (lf 12013756563) (lf 116553870164020) (lf 12013756563) (lf 12013756563)) (node (lf 7822338331541218279556) (lf 7969714092754625363980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13282196226605860028488) (lf 3252619)) (node (node (lf 6375596055) (lf 15301640246) (lf 6375596055) (lf 6375596055)) (node (lf 1495237412451287052) (lf 8781559987581718446100) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859763) (lf 1053954472319729740))) (node (node (node (lf 1597603) (lf 1008918473160097816) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 9372026976508780085344) (lf 24741897609229) (lf 24741897609229)) (node (lf 1117015867454554312) (lf 7453367401470543560740) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3293463)) (node (node (lf 385055) (lf 1035944469373550620) (lf 385055) (lf 385055)) (node (lf 17114325151) (lf 882780300735184904) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 130854232637544) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 14228299908) (lf 981901273039798324) (lf 14228299908) (lf 14228299908)) (node (lf 1035941177349128326) (lf 7453376395475658784780) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856897103) (lf 3359103)) (node (node (lf 10625756950164884652048) (lf 1144040757645852726) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7449731143) (lf 7453250300183650320406) (lf 7449731143) (lf 7449731143)) (lf 139654621749478) (lf 15704612970))) (node (node (node (lf 10000375941) (lf 15435874328) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 5682227753418909384712) (lf 11879702695) (lf 11879702695)) (node (lf 1826911) (lf 891803991053746214) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 1695919) (lf 1144046255204073500) (lf 1695919) (lf 1695919)) (node (lf 5033746499) (lf 5903624713299868942348) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 108858631127110) (lf 61029942616103) (lf 61029942616103)) (lf 3359067)) (node (node (lf 48930482233365) (lf 1035951066443415604) (lf 48930482233365) (lf 48930482233365)) (node (lf 48933166948361) (lf 7305604288900155785236) (lf 48933166948361) (lf 48933166948361)) (lf 140203773485263) (lf 126452897726488)) (node (node (lf 15235113123) (lf 8855473093253559795784) (lf 15235113123) (lf 15235113123)) (node (lf 101553310987325458780586000) (lf 6051252716781923729434) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1720444884563640382) (lf 2953019416))) (node (node (node (lf 9739988966106397196292) (lf 3490021404) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450129) (lf 7453160220494521352200) (lf 1450129) (lf 1450129)) (node (lf 140202699612319) (lf 909820588586516522) (lf 140202699612319) (lf 140202699612319)) (lf 3244337)) (node (node (lf 10805715081) (lf 15301640236) (lf 10805715081) (lf 10805715081)) (node (lf 97926681079912863791333380) (lf 7453160222693544607756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1071983720075411622) (lf 3228009)) (node (node (lf 981871590588432522) (lf 13422362678) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 99739700883462732043010058) (lf 828755799856988180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1974510) (lf 1105972)) (node (node (lf 15503515811) (lf 136353669906516) (lf 15503515811) (lf 15503515811)) (node (lf 12544308436063486623764) (lf 7453277323980437848090) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3416479) (lf 131948911886360)))) (node (node (node (node (lf 1106053) (lf 136347495350296) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 131956697071716) (lf 58827831877675) (lf 58827831877675)) (node (lf 12691792317210304249880) (lf 891800694129475616) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3260687)) (node (node (lf 81000833945388945089052676) (lf 126450682740764) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32439015923739) (lf 891813890416492552) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 108863999836230) (lf 1859683) (lf 1859683)) (lf 3227973)) (node (node (lf 29139004497941) (lf 954873077803057204) (lf 29139004497941) (lf 29139004497941)) (node (lf 56630151028807) (lf 7453232280287582666764) (lf 56630151028807) (lf 56630151028807)) (lf 1630363545429098538) (lf 3449251)) (node (node (lf 12819112095) (lf 17046683702) (lf 12819112095) (lf 12819112095)) (node (lf 112713499443340) (lf 828747003898052630) (lf 112713499443340) (lf 112713499443340)) (lf 958565) (lf 981901276328181844))) (node (node (node (lf 1409359877) (lf 14227767320) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 9150666049822886068324) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 828759099599880230) (lf 50033349713947) (lf 50033349713947)) (lf 3195163)) (node (node (lf 1187979) (lf 1144030862041055260) (lf 1187979) (lf 1187979)) (node (lf 1564833) (lf 8191246156226359771144) (lf 1564833) (lf 1564833)) (node (lf 13134604253569890156580) (lf 891817186803892286) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244369)) (node (node (lf 10256632915856606773254) (lf 1080980466318344244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 57729259987013) (lf 5682272796012252938260) (lf 57729259987013) (lf 57729259987013)) (lf 61030076833839) (lf 9059926040)) (node (node (lf 123156108132496) (lf 9150503904843137646664) (lf 123156108132496) (lf 123156108132496)) (node (lf 16040714443) (lf 972878684648833046) (lf 16040714443) (lf 16040714443)) (lf 1693419988264583272) (lf 1026940571136852058))) (node (node (node (lf 13221666949) (lf 1035947767908483096) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 5534689829625983565832) (lf 12819226795) (lf 12819226795)) (node (lf 69825498701855) (lf 8191264187117543702566) (lf 69825498701855) (lf 69825498701855)) (lf 3227943)) (node (node (lf 2214731789) (lf 126450682724396) (lf 2214731789) (lf 2214731789)) (node (lf 13356277955) (lf 6493920523659648335884) (lf 13356277955) (lf 13356277955)) (node (lf 65428391780423) (lf 118754235842640) (lf 65428391780423) (lf 65428391780423)) (lf 3277151)) (node (node (lf 32437673631771) (lf 1144039658134208564) (lf 32437673631771) (lf 32437673631771)) (node (lf 57729796874249) (lf 6272613642368306118676) (lf 57729796874249) (lf 57729796874249)) (lf 9372026984762366017742) (lf 9328558108)) (node (node (lf 10773348923200854310916) (lf 136353133035596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728595) (lf 7010483408616565243930) (lf 1728595) (lf 1728595)) (lf 140203773386943) (lf 229400))) (node (node (node (lf 9740205143287027277830) (lf 3624304668) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3691421747) (lf 5903651732698609958920) (lf 3691421747) (lf 3691421747)) (node (lf 1144037465621381278) (lf 8781559999676346351658) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3424565)) (node (node (lf 1204243) (lf 1080987063388209196) (lf 1204243) (lf 1204243)) (node (lf 125907571876035) (lf 6272586616372495335436) (lf 125907571876035) (lf 125907571876035)) (lf 62129454243941) (lf 3441003)) (node (node (lf 18143888187405) (lf 954875276826345526) (lf 18143888187405) (lf 18143888187405)) (node (lf 129206375243971) (lf 891813891221798932) (lf 129206375243971) (lf 129206375243971)) (lf 1974448) (lf 116557292929078)) (node (node (lf 12416508069) (lf 8855464092651374805076) (lf 12416508069) (lf 12416508069)) (node (lf 119311307415701) (lf 7453367395972985421850) (lf 119311307415701) (lf 119311307415701)) (lf 3383707) (lf 426008))))) (node (node (node (node (node (lf 286725) (lf 131948911951896) (lf 286725) (lf 286725)) (node (lf 11879620745) (lf 9372026969911710318676) (lf 11879620745) (lf 11879620745)) (node (lf 1777753) (lf 828753601639006240) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 221195) (lf 126450682724380) (lf 221195) (lf 221195)) (node (lf 1387172460461703188) (lf 720650712538939400) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332689952801) (lf 7453376415266868084784) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 10134659219) (lf 109955995058228) (lf 10134659219) (lf 10134659219)) (node (lf 125908377215173) (lf 693631313797922828) (lf 125908377215173) (lf 125908377215173)) (lf 66527500755017) (lf 3342703)) (node (node (lf 2214846487) (lf 1008922871206674486) (lf 2214846487) (lf 2214846487)) (node (lf 8634058124478159274122) (lf 1071957876316946452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 811059) (lf 136348502523958))) (node (node (node (lf 1204359) (lf 13422362648) (lf 1204359) (lf 1204359)) (node (lf 129204361715875) (lf 136355548954736) (lf 129204361715875) (lf 129204361715875)) (node (lf 136903762026697) (lf 87967910199328) (lf 136903762026697) (lf 136903762026697)) (lf 3227925)) (node (node (lf 112159850864778) (lf 954873077803057180) (lf 112159850864778) (lf 112159850864778)) (node (lf 34638576148527) (lf 7305766411889671651336) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 111063023091786) (lf 15504023779) (lf 15504023779)) (lf 3227975)) (node (node (lf 83418980732527781374738436) (lf 1117002666804314164) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12027736546106338197510) (lf 909828289194442764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 130857655943338) (lf 3375485)) (node (node (lf 12819095703) (lf 1026943867054456886) (lf 12819095703) (lf 12819095703)) (node (lf 5436465227) (lf 7969714098252183502870) (lf 5436465227) (lf 5436465227)) (lf 8121147495) (lf 14630838362))) (node (node (node (lf 4630618117) (lf 1053958868151468056) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 909815093511405600) (lf 3154468903) (lf 3154468903)) (node (lf 122610245001371) (lf 909828290939273254) (lf 122610245001371) (lf 122610245001371)) (lf 3522845)) (node (node (lf 1302667) (lf 16107044892) (lf 1302667) (lf 1302667)) (node (lf 1515681) (lf 972852292208951304) (lf 1515681) (lf 1515681)) (node (lf 125909249589412) (lf 891820483728162884) (lf 125909249589412) (lf 125909249589412)) (lf 3424597)) (node (node (lf 18143619768341) (lf 15301640244) (lf 18143619768341) (lf 18143619768341)) (node (lf 57730333745223) (lf 7969669061156398088212) (lf 57730333745223) (lf 57730333745223)) (lf 140203907735787) (lf 9060139032)) (node (node (lf 6644129827) (lf 9150566955237920948296) (lf 6644129827) (lf 6644129827)) (node (lf 62127843434573) (lf 891795194960723990) (lf 62127843434573) (lf 62127843434573)) (lf 136905708208312) (lf 1026943869671735392))) (node (node (node (lf 581639) (lf 1080989262411497496) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 7453151213295266594824) (lf 1450033) (lf 1450033)) (node (lf 12913288357932668928030) (lf 855785095679164458) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3195179)) (node (node (lf 5435957257) (lf 119852807667756) (lf 5435957257) (lf 5435957257)) (node (lf 15235342531) (lf 7453151215494289850380) (lf 15235342531) (lf 15235342531)) (lf 127008828350631) (lf 3490145)) (node (node (lf 85232590831888008332066826) (lf 109955995090998) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 119310502109321) (lf 720657309608706068) (lf 119310502109321) (lf 119310502109321)) (lf 1974385) (lf 125353654517788)) (node (node (lf 56628540203047) (lf 8855473095452583051340) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295916739) (lf 828752501724708890) (lf 14295916739) (lf 14295916739)) (lf 1148553160883421374) (lf 136347495137304)))) (node (node (node (node (lf 155659) (lf 112155286749208) (lf 155659) (lf 155659)) (node (lf 101166882275492) (lf 136354072559706) (lf 101166882275492) (lf 101166882275492)) (node (lf 66526426865737) (lf 7453277327278972731424) (lf 66526426865737) (lf 66526426865737)) (lf 3244301)) (node (node (lf 1269899) (lf 139646432870428) (lf 1269899) (lf 1269899)) (node (lf 34638307680279) (lf 828753600028393480) (lf 34638307680279) (lf 34638307680279)) (node (lf 1585320401054597152) (lf 8191264192615101841456) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277119)) (node (node (lf 10403111059) (lf 126450682740788) (lf 10403111059) (lf 10403111059)) (node (lf 125907840311429) (lf 7305631306099873546252) (lf 125907840311429) (lf 125907840311429)) (lf 66528037642313) (lf 3359091)) (node (node (lf 4228112411) (lf 1144030862041055286) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 891794097059708948) (lf 42336231399437) (lf 42336231399437)) (lf 2023635) (lf 954875280517398604))) (node (node (node (lf 1597579) (lf 1080973869248479256) (lf 1597579) (lf 1597579)) (node (lf 128654337392778) (lf 9150612001129799385178) (lf 128654337392778) (lf 128654337392778)) (node (lf 136354476007636) (lf 7453277329477995986980) (lf 136354476007636) (lf 136354476007636)) (lf 3211543)) (node (node (lf 647185) (lf 14227767324) (lf 647185) (lf 647185)) (node (lf 11732696719070832476190) (lf 7305793433487435923464) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15772475619) (lf 130854232637520) (lf 15772475619) (lf 15772475619)) (lf 3162443)) (node (node (lf 14228299922) (lf 1035940071326974004) (lf 14228299922) (lf 14228299922)) (node (lf 8486430125394151096454) (lf 7231979437793722482700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856929895) (lf 3473789)) (node (node (lf 53328528777241) (lf 1144039658134208566) (lf 53328528777241) (lf 53328528777241)) (node (lf 5302214727) (lf 7453232285785140805654) (lf 5302214727) (lf 5302214727)) (lf 17114800375) (lf 15301959780))) (node (node (node (lf 10000343173) (lf 14630469656) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 111063023394890) (lf 7449468967) (lf 7449468967)) (node (lf 122060489179290) (lf 101166210678822) (lf 122060489179290) (lf 122060489179290)) (lf 3277089)) (node (node (lf 1695879) (lf 1080989262411497500) (lf 1695879) (lf 1695879)) (node (lf 1597507) (lf 999873891047030792) (lf 1597507) (lf 1597507)) (node (lf 57731273482311) (lf 972885278631592004) (lf 57731273482311) (lf 57731273482311)) (lf 3227993)) (node (node (lf 48930482233367) (lf 16643981364) (lf 48930482233367) (lf 48930482233367)) (node (lf 57729796874309) (lf 6272586620770541846548) (lf 57729796874309) (lf 57729796874309)) (lf 140203773485287) (lf 1105944)) (node (node (lf 15235063971) (lf 8855464086054305038408) (lf 15235063971) (lf 15235063971)) (node (lf 62127843418185) (lf 909809595080851478) (lf 62127843418185) (lf 62127843418185)) (lf 2089087) (lf 1117021359777448042))) (node (node (node (lf 1630343) (lf 1080992560946429976) (lf 1630343) (lf 1630343)) (node (lf 1369155862660497424) (lf 5903633718300100444168) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 140202833862863) (lf 101166479114282) (lf 140202833862863) (lf 140202833862863)) (lf 3457325)) (node (node (lf 9731940489) (lf 13690830892) (lf 9731940489) (lf 9731940489)) (node (lf 46734412128323) (lf 666609717644263436) (lf 46734412128323) (lf 46734412128323)) (lf 135805189808295) (lf 3457381)) (node (node (lf 86871821664394) (lf 125351036928054) (lf 86871821664394) (lf 86871821664394)) (node (lf 118760746287240) (lf 7453232284685629177876) (lf 118760746287240) (lf 118760746287240)) (lf 62129454063665) (lf 136348770959404)) (node (node (lf 10847144912193109417990) (lf 123159530176596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933972369429) (lf 828755800259641370) (lf 48933972369429) (lf 48933972369429)) (lf 3227907) (lf 116553870049304)))) (node (node (node (node (lf 548883) (lf 125351036895256) (lf 548883) (lf 548883)) (node (lf 101166882259080) (lf 136354475212896) (lf 101166882259080) (lf 101166882259080)) (node (lf 53332287234073) (lf 7453340377673756033056) (lf 53332287234073) (lf 53332287234073)) (lf 3162383)) (node (node (lf 24740957921293) (lf 442396) (lf 24740957921293) (lf 24740957921293)) (node (lf 11437512784544503578646) (lf 7453250292487068925960) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101313184) (lf 107764488208452) (lf 15101313184) (lf 15101313184)) (lf 3457347)) (node (node (lf 14161240211) (lf 475188) (lf 14161240211) (lf 14161240211)) (node (lf 8412670172895966150788) (lf 7453223273088327909388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1925227) (lf 3375481)) (node (node (lf 6375858207) (lf 15435874358) (lf 6375858207) (lf 6375858207)) (node (lf 1495239061920055308) (lf 81370840432660) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1728691) (lf 1117004867103031372))) (node (node (node (lf 7158066364012550996100) (lf 1026932871938015256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 8634112179761805312100) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 7453376408669798318116) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 647199) (lf 1053958868151468060) (lf 647199) (lf 647199)) (node (lf 139650795946142) (lf 7453376393276635529224) (lf 139650795946142) (lf 139650795946142)) (node (lf 57731139018789) (lf 7453367415764194721854) (lf 57731139018789) (lf 57731139018789)) (lf 3490125)) (node (node (lf 1237015) (lf 1026937269984591924) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 891789697402585100) (lf 1646665) (lf 1646665)) (lf 62129856897071) (lf 3383707)) (node (node (lf 10625756950164884619280) (lf 1144046255204073526) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7449862223) (lf 7453277321781414592534) (lf 7449862223) (lf 7449862223)) (lf 2039929) (lf 16644104312))) (node (node (node (lf 11074117765) (lf 16107044888) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 5903588682303826657288) (lf 12819243183) (lf 12819243183)) (node (lf 53332690034767) (lf 891803992664358950) (lf 53332690034767) (lf 53332690034767)) (lf 3227941)) (node (node (lf 7600842271574581133446) (lf 116553870114860) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 5570617411) (lf 6051198665889813790732) (lf 5570617411) (lf 5570617411)) (node (lf 65427989127239) (lf 8191327255104513048646) (lf 65427989127239) (lf 65427989127239)) (lf 3440987)) (node (node (lf 48929945329673) (lf 1035953265466703924) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729259970569) (lf 7453178241490100633620) (lf 57729259970569) (lf 57729259970569)) (lf 140203773485231) (lf 128652189450264)) (node (node (lf 1351717) (lf 9150620998433449492552) (lf 1351717) (lf 1351717)) (node (lf 101553901283135817486237712) (lf 6125039693076896153626) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1720444884563509310) (lf 3624108056))) (node (node (node (lf 79791760533807327459983364) (lf 116553870049308) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1974449) (lf 675614716265152520) (lf 1974449) (lf 1974449)) (node (lf 1144037465621479630) (lf 7969903260431649685546) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3309873)) (node (node (lf 11879456905) (lf 16107044908) (lf 11879456905) (lf 11879456905)) (node (lf 97926681115941660810297348) (lf 5903651734897633214476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1108012517094375590) (lf 3309929)) (node (node (lf 18143888236565) (lf 981894675969933366) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291179273090748661770) (lf 7453250299084138692628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175186096) (lf 425995)) (node (node (lf 15503581351) (lf 9150566961834990714964) (lf 15503581351) (lf 15503581351)) (node (lf 12544308436063486509076) (lf 909828290133966874) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3449251) (lf 139646432804888)))) (node (node (node (node (lf 1138821) (lf 116553870163992) (lf 1138821) (lf 1138821)) (node (lf 32438747488291) (lf 136354743648356) (lf 32438747488291) (lf 32438747488291)) (node (lf 12691900407449987383320) (lf 909815091028377632) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293455)) (node (node (lf 81000834017446539126980612) (lf 131948911968284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1414164371814629418) (lf 909828288926007304) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 972886383511928902) (lf 6913040483) (lf 6913040483)) (lf 3260741)) (node (node (lf 46731190542357) (lf 13422362676) (lf 46731190542357) (lf 46731190542357)) (node (lf 56630151012419) (lf 828755799320117260) (lf 56630151012419) (lf 56630151012419)) (lf 1630361895557480490) (lf 3506553)) (node (node (lf 14966595743) (lf 1008926169741606966) (lf 14966595743) (lf 14966595743)) (node (lf 13758972044) (lf 7453178242589612261398) (lf 13758972044) (lf 13758972044)) (lf 958549) (lf 1053958870366240852))) (node (node (node (lf 2483101701) (lf 981901273039798296) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 9150666050922397696102) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224275530) (lf 7453277330577507614758) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244315)) (node (node (lf 1187975) (lf 14630469660) (lf 1187975) (lf 1187975)) (node (lf 12819308721) (lf 891787499989942280) (lf 12819308721) (lf 12819308721)) (node (lf 13134604255219358924836) (lf 909831583702794302) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3260753)) (node (node (lf 86871553228934) (lf 1117009263874179124) (lf 86871553228934) (lf 86871553228934)) (node (lf 40136939708425) (lf 5903633724897170210836) (lf 40136939708425) (lf 40136939708425)) (lf 110620845065368920025317422) (lf 9328361496)) (node (node (lf 1335331) (lf 116561655005256) (lf 1335331) (lf 1335331)) (node (lf 14966972615) (lf 101165136936982) (lf 14966972615) (lf 14966972615)) (lf 1693419988264583256) (lf 1053962168901124186))) (node (node (node (lf 13221798021) (lf 1026943867054456856) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 5682263782215928414216) (lf 16040452267) (lf 16040452267)) (node (lf 69825364451407) (lf 909818391173873702) (lf 69825364451407) (lf 69825364451407)) (lf 3260711)) (node (node (lf 3288473613) (lf 131948911951916) (lf 3288473613) (lf 3288473613)) (node (lf 13624713411) (lf 828743704692031500) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 122052770775120) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)) (node (node (lf 50031738724379) (lf 1080990361923141684) (lf 50031738724379) (lf 50031738724379)) (node (lf 57730333745161) (lf 828750302298767380) (lf 57730333745161) (lf 57730333745161)) (lf 9372026984762366017710) (lf 9328574492)) (node (node (lf 10773348927598900822020) (lf 9150593979034708475980) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6107603027) (lf 7305631313796454940698) (lf 6107603027) (lf 6107603027)) (lf 140204243271902) (lf 125351036682264))) (node (node (node (lf 13490069641) (lf 3892740124) (lf 13490069641) (lf 13490069641)) (node (lf 3959857203) (lf 7453178234893030866952) (lf 3959857203) (lf 3959857203)) (node (lf 1144036915530023070) (lf 909828291610361904) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3473717)) (node (node (lf 1543675923) (lf 1080990361923141676) (lf 1543675923) (lf 1543675923)) (node (lf 125907840311491) (lf 828747003226963980) (lf 125907840311491) (lf 125907840311491)) (lf 66527500755045) (lf 3457387)) (node (node (lf 1279039888305635348) (lf 981896874993221686) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 129207314784459) (lf 909828289731313684) (lf 129207314784459) (lf 129207314784459)) (lf 974965) (lf 1105974)) (node (node (lf 12416589991) (lf 9150611997831264501844) (lf 12416589991) (lf 12416589991)) (node (lf 118761551708356) (lf 7453376403172240179226) (lf 118761551708356) (lf 118761551708356)) (lf 3178761) (lf 119852807651352))))))
set_option maxRecDepth 524288 in
private def p25400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3916126818f05363554158868d8cba1c543464e43988e39061488bb89c7f1c8c31d4e3d833604fa71dc19b01ad38e601a83169b6b36d41124d4f817615b46a74e37846e037c6a94e3580ca07aa719c0ed075602ea30ec61d017537960328de49c6301941488d809c5f07040f4427184e2035a314c7030c5138b62b683d69c57052403a4e298d4617fa6e5cdcb036d389e00380749b03360405d4e25848e3552711c6a50d631c943584e218122094c06b4e1f81e6035a70ec0610176185c39185ff00f2001c6ab4e1b81f206f21c3c093070d3866036825501ad385e1a883d49c23063c0438e109c2b0a446b04e13878611fa708c1030522360a707c225002a0592706c03b013d382e6d586689c1303941d785f09c0f0e9c03082d5068a0c8a702c6b907ad356e6ad80ba8c43188405d4e038176185c39185ff00f13806030814d027537fe2438d009bfb36ac35e45f1869601842f84dfb8c2e02ea6a7cd4f04dd355e6ab81ea9bf3198436f8635027937be0308dee9bef0a6c1564df59b5619d2196c2dd065937ce0718df180c201f26f7c03f00e937b60a680e3048235826f5c0611af137a6030804106ae01da6f3c48707b135860308d8b0dbe19840f48015000e35826c5c0610c0e18d46c54d819b0207ba347c7030d1d3796081818d01120a6c14881651b9a378e6c2863e9ad7006c05d8d6b0bd9378636f866c9bbf041c6eec06b0352050234ec7150d39376e0838db68d5b1a4c3564dd98d22375e36f86429bab186405d4d6d853602ec6b681649a0302ec1ec8d010c2d374e6d681b09ba3018406d809b00ee373e6d5860e9b9b040c09c49e1945a0dcc4f04dc98b3637226e5cd850c9924ee381866a916f1b0c34986149113026c423c66d0dbe184a402c08d01e636823f1c7e3100a24ec08f88888fc71f8c08e8121116d1f8e42381230fc51cae2de87298b9a1c6439587289b9316942de4dc79b0a19a238dc71d0e35187e30f80ba9a5709fc14346658cca34ac1344dc5838a36766ce8d549b8709fc142c5a1050937060d182b699c7338c2e64dbf893e36f627f8cf29b7703c46a54db981de17ca6dbc06b034e04fa6dac0bb1ad6199a6d9c7230cc936c60a680749b5f1c5432e4dad8c9a36ae38a86029b4b01946d24da9829a06c26c1c0630176360c09e46858e6e1a126c3c6671b0e09aa6d3c04f1a3d369601e80748c1b1c943064d519aa209aa67bc58b0b9a33dc38741638c2e199405d81630449175e39a85d699f7166c67d4da39a2e12ea6d0c0570145367e0448065038a36446cec2211b37196c6ccc7250ccd36066c0865c9afb01946c845f3811a013405145eb8cb219842f585f30bfe1aac6be46a78c3602ea2f8c0bb0c2e186c2f585f10bfe1a9c6becd7d00f1365e38a86a69b2b19646c84d938cc21b7c3554d91838a07aa6c7c1a71b1b01ac0a24d8b80ea001409c4d89813609a43068d878e4a19ca6bfcd7f0175361638a86309b0718c46c0c7150c3535fe30e8d1d027119de2f986769afb00241914d4b811a352a6bdc7230c5935a60318d689af301d46a6c0bb1a9a17fa6bbc7030c8135766ae86589aeb063409c4d738e4619626b8c7250c791a8e39186a29adf02ec30d85f10d4e0c826b6c63d1ad71c9430c4d5b9ab6187a0b9c08f02e535a60818d678176186c6b2c5f10c6204ea6b1c107027d18ce31987030cbd358609c80751abf18b46aec7230bfd189639286249ab707a46acc5f30cc117f62fe86fa9aaf198405d85f30c3d35560e281e89aa709a46a8c0bb1a9f19c46a6c7230c2d352e02a80a28e17030406182b68bf317e43854d498e6a17520bac08f02e9351e39c85d48d070c0c1ff45fb8bf61a0a6a2c5af1a870a642e24d41884e170a69fc1af091533ee39a8cfa82ff057c0bf4cfb8b4a175a2fac5f50e5233ea33dc72b0cf51cd639a85fd8bfa1c9e39385cc9a7b34ec37146c79a2600da2fbc6c70bee1cb639685cc8d8b1b1439586e29a2b0a1c33ec5cd1a2a19f269dc5f50e5217322dfc59b0b7d34e638e86c69a6f045c08a85988dab1cdc36a47178daa1cdc38b46458c8a09ee38e867c84e709ec13980d69a6b09741144d3384b608aa698c30d073534be0e5822893d30efc68649e7821604aa23dc2e308f5279604983b905c60e1a4f1c9e313ca13f428489e893cb27ac27f89e693c727944f1850313c134b66968ac706862aea696cd2315920d1c55c4d2b8e4619c2694c0c1018a11e2693c3bf035211e2344c7230d11349606280d30379348e1ac8341157d3486037832c9a3f01a407a80809a3b1c0c3194d1b8196033c01b4d198b3a12fc68bc5cd0dda345638e872c9a2707340e785989a2301bc1dc832c9a1f0f0c06b4d0d833e11e22e4c5b10b91342e07a819b0379342607a806906ce020236cc7230db1341e21485ca9a0b16bc2e34d0387aa1a8c680c7230d7133fe12c856288f7024c1dc838288ef11ec069847699c71cb42fb867d0e5217d438c8ce299fb16a420c85be99f7166c2e64cf9887e173436a8cf78e6e1c9a67ac1d1045133ce2cd85bd09761c64375c72b0dd508e611c866f8b9a19bc386872e99e30dcc2204cef89da3382676c71719d71cdc39a4171822e05c2674ca15081627ca673c59b0b5216fa672c3e707d200da671c5bf0b0a0a12670c1d104b607e22ddc59b0b75277e1e783d313bd) (q (ReplayFast.packedGroup 6 0x316e588817b16c92ede0e28bb7046608c41048b16976f090c044829b044a199c392867311122c4406f8bcf02f62edc0278b64979f022414d82250cda1b7c309862d000a026a444c24311112ede588817b16ca041c0954a9b982205dc5bf488981d209a2348c56f183d199633282208c8301ac0cd81448c5b02240c7829b1bb2059230dc24318762fb414d861b181203a414d82430c5a311a31fc48718b918f6044864f0c961c0c392866b0c7a383a316c089041230ac0e182310cca089230dc08900d6066c09f810716de09b458e80df0466010c0bd83359112088a136c0f50be501f603e826d18a63214638833517f514e6118820918650cd60438334879330cc1048c90866b324419a80ed197d0cd60e28241041230cc66182310442199c3928cbf0ce615bc135426d84da2fd461f8c65176e0a56043818f0536040c032824d038a0a44639822484db090c6dc829504da090c04481c5066a2e7c57a829b044a19a433387150e4a195c32e8673177208cc06f81c500ca08245d580451b2209ac0ee84fd179d0cd614881c5011201941218335160a08cc6ce433585220714044806504860a6c7244295848630ec5f68b1d01120a6c06f82330cca088a136cbf1176a063c1488c69020601946fc8065041238bc61641c7831e01941488dcc82c715bc62c407d84da071c6298c8517f631c45548bc100fa05340a48c171b762e2203ec295031a03940e28087048201940b18b891b7601f460b41eb820606342ff87230c5a38020b1c10301ca0714043824100ca00f46d285ff0e4617a432c8163003607ac1d282cf063e32e4037832c852b063407281c5010e09040328295182e053429c8177171201f619a82210cd2199c38a87250c06186433983c900f90cd60a680e5038a0904032808d046230cc02b80a3015202fc0628cbf0c7e1c5430d80bb075232e4320832d80ca0cb419a85ff099a1c8c6ca4641806a00cc0f28d3102650cb603a807d00820cdc1968cb68c7f053403286030cba01f40f58337068a13341998cb88c6338cc24386170e4619240db45398206063404381670c7e1c543188e00852b03c414a814908bf352c5c444399c6632fa14ac103031a0714043824100ca0a5454d8220852b03c404682311b4230ca147c0871c99071e1368539187e30ec5498bed175e090c044829b00c203940c781030d220a54147864102d610dc22f8c09029a071c62e84390cce1c94325868b036e0abc24085cf08ed10e607280610112090c112800718b201d462f86030ade1c5433a826e838f040c0448a4b08722a6c11281c719ed117e0308089048603c45e886690e2a18c462d8c5d08be04ea62dc6670e4a18646434bd18112023411281c31b4230aa54dcd650cd11906072806105360224121863f0c821c5438186030cd608940038a9b1b62302254dc0611b7638ac5b746918206063c0728061053602241218a9b02d60ac462e8691029a3024078845e8d23063c07280610536090c6e6862d0e4617fc03080891b161b7c3368e270449117e0a8866118b50ac66c1813d08be18d434882b09537018431f87150c6237340a68149181236ec5b7453984da0234032824d15360a445cf8bb714ea2ed4043818f01ca0a6c0e282250cd2199c38a87250cba1864339868b03d602ec26683a504de0abc13485670a72173c1188bd11756158c02b80c301452a6e1268a9b14fe2fd45cf80e5032637b46b08be1029236ec5ab4a9b849a01940438e51031e09340468c65176a2a5c6f680e5181a35840788151029231dc5bb8055014a0e6c1fe81348cc3067c24881bc84db37143308a9b187e30ec5498bed163a090c044829b00c203940c782330446199c33687250dbe1864339861301763834121826d078e3162643c061048638cc62c4a9b8522375c5cf46619b8a366c6e28661010e063c54d8c3f18762a4c5d78b1d04860a6c03081030466088c639ce470cd12a6e0c7808700ca09346398a9b18ca2edc591829b038a040c06d803b044a19a433387150e4a17bc32e8619003607c405d82cf063e13341d28c871ca701bc19a4c73849a01940438c731ca30a6c0e28e49844a19a438a865d1aa931ce126818f010e10dc5da8a971bda03946068d6102a231dc6398e4918f1393e1d58c749c9303941268c7507563842639c19f092231cc23c4e478e2a18c409e4dc598a632145fd8c7115522f0459880650482021c0e280e5031a00ec11982210cd2199c38a87250c0618643398079079302ec13583c9197d198672486611b372fb45fa8b0517e20194126808504663712330ce490cc2021c0c78e47031e021c1268d9b18ca2edc14d81c5020639360b58dd9927608926cdc24d031e37643468d9b1bda0b1c6064df78922067c23e4c7380ca0e941df83c31b0231cc26f8c7c9bb3063c0438a9714ea0a6c6fb81031bb205aa6cdc24d00ca021c5da8af5053635541198d9b0445392e294858d0bc539267248bed05222e7a724c087031e375c723cc3f18762ebc58e82430536040c119816b044624ee49d86409baf063c0438065049a0a445db8a75176a2bd4072829b038a00ec11982250cd2199c38a87250c0618643398079017609ac1e48bca8cc32fdc6488e430cc2311a348c6df0d211a361268065031e37dc3468d548cc30934032818f010e31a45dc829b020635540b58dd70cc1) (ReplayFast.packedGroup 6 0x37c2684cdab00e9317e6848b6f1bb62ebc0a680e903d637c462c835d18bd34ae02a8135025602a40188d3103c9348e03a85ff1af61c32688c1c3007e088470580749a1301840748185149608fc044817702a6040401e80750bfe18043028e3f0dd218943278167024e06cc1ef8cf988ae33e20b1ccf502c5211e02281c30136211c110416382c63022677c089046233ba0b1c0e9188e08fc1048c2b18be08c40e182211b3219cc0b1826a99eb01f41608c4699df070c5db4ce183221ba2660c56d075a0f5a647c5ff1af604ea642c6570cd131e60bd8bf498ef1adc3884c65866e0cca32fc65f1a3a04f261fc14d0cd9303e19b84329803393c63c4bf5820218b25e7cd93064518c607686308563065c1584bb7847e19925bcc0851b111cde0328d568e6701946c04731811638222f5c0670bd518b6124862c8e5f0194722472581ce385a391c3ab1bcd1c76121826e8e2b09347084713810a3742386c1871c011c1e0c38dec8e0b02147064703848e367a380c35b1a4501e6030807880eb018403a407b80c201ea03bc06100ed12f62ce84bc82cb021c0b241e980ca07a204fc085013d0886044822082cf021c0b3416b810e05aa191c0670645026e042809a86ef022c1bb432180ce0c82193c067064d0c96033832482d3021c0b441ed80ca07b20f8c06503e107be03281ee827b018c09e413b80c604ea09cc06302710dd60458374813b021404e40a1810a0282144c5a105110a1e2d082868517168414543f78b3e0fda1fac59f07e9089604482248b7b166c2de45c18b3617021f9c59f07e5088e0448222897f167425f44b98b3a12e225dc59d09751bce38e86f28ddb1c7437646f58e2a1bd2367c7150d9d195e38a86568c4f1c5431346e98e4637ea2f4c7230bd11abe39187008d2b1c8c35746878d2a1a1a340c6950d01191e34a86468dcf1ba437346c98dd21b2235bc6e90d6d0b6e38682da8dff1c3437f46b58e1a1ad2377c70d0ddd17b639b85ec8df71cdc37d46938d261c1a37cc6930df11b8634986e08da71a4c36946c38d261b0a350c6930d411b7e36f87048def1b7c37b46dd8e061b72368c7030da1193e381864e80371c9400d469b8e4a1a6a32ac7250ca9173639985cc8e231cc42e6470f8e5e17322c5c7130b151a5e388858a8bdb1c3c2c542db8d2e0b6a00dc5ed003517a62f4801a9647038c0308b78855b0a6c0c782490559279e0328e248cdb040c0318d748c07061430146678b4234aa32cc0911a65190e0488d348c7712444f4461980b6279a30bc0911a5d0e0e049838281530234054453980da33ba1c2c093070907e603681f884530244114422b812208aa116c091045910e60488cf4845f0244117432f80de0cba040c0690101029604680a4814f0234053414180d605020b8c08f02e105be047816e866301bc198433380de0cca19ac2e31a2105160298d08817701b4670407d80fa02ec6298c850c82305c5fd8c7114a2051455481430a6a2e220a1c0e9030a0714043824100ca04040a98177007a36942ff87230bd218ec32c801b0286180a0a2cc850c82305c5fd818518e20714043824100ca36340d48cc1087218643928667044214e4648414382ce36446aa84a507c60a742d68cf6817701f40a280bb02862fd461f8c651646021c0c7824d05360714112866d0dbe190c5db8c870c2d0c6e0ac81b28287090c320814317da2c145f88be1010a08cc0e28c768287063c19a814306362a5a5bccdd300e9050e121806b038a31740a14335810e090c61d8a9318122c7414d80e502f200ec11983348d17299c0bd8a5a8cbb066c30dc06b1ac502ee03e80bb17ea30fc6328087031e0a6c12681c5044a19b436f8643027e185e60786030a6a2de2301c087020205dc0b2413f80d6066c09f8021185d02ee0a2807d01762fc461d8a97031e190418dcc0d063617be5bb8535820e0f2e0358142863703940a981771ba6369205dc14500fa2f3c0358c8f063629fc5f080bb1aca2d5a05dc18901ca0194044824302a636942ff86030e461c5430b864d0cea02ec0db826f0796300218dc06b0636359429a431b848602240e2829b044a199c39286190cd21c5432e86030bde063c03281010c5a05dc54280e5007a02ec6c8801b00f20e9426682cf06360cdc1978c188a6b090c04481c50536089433387250d1619cc30c86690e2a19740c7806500d6299c07280bb1b2209bc15783a5099a159c29a85cf172a158c06180d10c3604fa647c24300d62a4c5f68c0901ca063c14d8c8f16de35960838142991f054c0bb863d036132360728da4985f03c40514bcf8c8201f230dc02101470234051414580fa186c5fa8c3f18ca021c0c7829b049a0714112866d0dbe190c0a28b23176e321c60780dd02f22f3c11a8c2f041231fa643c06b1c792ede04380fd020e05940bd8b78828b31941268087038a0a6c11286670e4a18640c7826d181e01940358c8d01d602ec1d58c8f0352051230dc07d0486186c5db8bf1031e19046dc8c6916422fc4043806500d6321c083813f0352082463c8c2d1c9e38da643cb2116ee010c6068bf102f203a40438d89046e08246164bb7848602240e286411b722edc5828be1046631de11086670e4a19cc4444bb7838a090c5db8b271822037c1198179179d31ce1198b2698bb03f4083862d18b7316c0bc817715cd))) (q (ReplayFast.packedGroup 6 0x6cc1f18cf8863f01ac12381c5011201946dd8b89020200f403a85ff1ae61ba42f48d7d074a0b3c18f832d197130d612381c50112019414d82250cd236644028dab1b5e37546f780751be235f41d28041066e0c742668c351a2230da1e3c10102f617a40b3809d024e129418f83e305de0f1a5d5c1c5164e197458ecc7916fd24ee12381c5163a2f0414d82250cd236ac6f78075175600ec49d4b1d848e2c746b082911922040c6cd8205186524ee4028af4820b086c03e810512760f22615c5550bbd24ee49d8ac5857e2a7a520c179108e0814546493b98b20b0c123820b148224ea561c4a9098529060bc8c109277211c1038c308c7b06140c68ba288af36e459341058436091c0e2808900ca01f408280f701e603e453f8aa9150a296c3448ac1053605e431e893b044a375c0d980051b32182c6ea83c50139041603e8105079329fc1058bf6820b086c12381c50112019403e845707921a245258ac314822aa4542829b0c5a18f41128105036619ac6cc8d771baa1c9c62f81689587091c4238207041630c2525c095048e07140bc8c5b150a305c027829b044a19a46c281c71746317409543c9838a1a2c1e48aa918f23794533865d14e90f2612388470792091c0e2829b0c5a089407e86691b5e321c525468b812a091c0e2817b0c7e2aa43458ab7853608946c9866a8c7f30ac12381c505360894335868f059618fc5bf4a4b8416390c4f344578436091c0e2808900ca01f45258bd10d1237645548a5b150a0a6c6f2808d0c7a089453a81b30cd6366403584811aee37540b483a5086e115c56181a91a4e035c55b8259076a2b126ecc21b00fa30ac0e2862d1bca03f41e5820b1771364e347863e98c332440e2862d02022dfa525c07d17a2292c62ccdb91877082c5934c2b841632425f6c06b1c752f46164807c963b063c0c68bc09497092c52d4689831e061460b424b9b72028c542805502ee299a10dc07d17da30ec63f8a9304962c743448bd118c23024615818501b600ec52580750bfe18043028e3f0c1a193c04d81b3043605940b48727020a1b5462c8487087d318603e82c30d1130ae03e8c3b18fe092c58e868917da30ac5494c53807601d2615cbd101b6211c6158205188d2f460bc82c318111a2663f8a9304962c7406d8c3b17da314c6f38bed187631fc549824b163a036c01d807d00ea05e4604817b16de314c2ff86890c7f0b2c156865d1c85092e03e80f3011a31fc5498bed18762f4460480e31bb2379c6298257049600fc4028c2a8497038c0c28061010e01d42ff86051b5635ec32781b30496364c5d7424b80d6069c06b83a50d4e092c63081eb0c7e316267cc06119f21ba26f3cdd70bfe01d400280070c59375e14d82491c7e36cc6eb80150449376607981771a962dba6ebc29b031e05925e8c07d17da30ec63f8bd10586314a5e8ca93100a30ac01f80f304920a6c5e886691b5601d40738c5898ff31fc6234dd1835607aa642c1c3044232140ee4db189120f526cec2d1064131fe105807d9b3a01f463f4d0f899a0cba654c1410066348264dc1b3013a192e306864a80fb367403e8c68964700ec0bc8b228ccb0efc7294613848213542b5853e878f0b6c34b41eb84ca343a0b1c3bf06650286254852880fb36745fb8163038a090403e82330442378430980df011201946ce8665030a05e430f80a1194e0f1c6aa407d9b3a01f45fb41439be237f41ea407d9b3a2c9c33281631b3a01f46dc8a9f0286054c0a68db116fd050e0a181eb1b6118c66d681b283d7061407480890482019465381eb0c6201d46f88ca900820cdc1a28c951936373616e8dc5877e34820a1ca4f02862dfa6d8cddb1771211e11a88469b4b0e4404e4da18bfe35ec639416397da058c61d4d9f891206ca6cec2b900f9366e6478dee9b2b114423f4d9382061c326c8c6850e4d362e16e8d20962f2c5c3034d2b80120c8267ac6e91c0933be01881e499570fc40934c8d835611e258bc67704dd291e33e82848d230b74729466582c60714044869101ca291c6558163038a1a4403e8665148e0b04593466581ca08fc04482330cc9291e34880e502c601f46778a47162e2d9467a82311a56301258bc1491b1e2e8a523ccef0d2201f458b8a46976f13347294b179bb62e8c081818d01ca307c6478df106ba308a49dc16512760892523ccef0d222edc6028057148e03940b181c500ca08fc044807d16ca0404646803d0bfe18046b98db30bd218940f48d7d044a12942d6829d162e057405186e90186030415b8c1f075a0eac61285dd184133be348807d058203946778d331861360668981e49aeb36ac03c4d1185ba0cba660c0e506b6330258bc125162e049a5dbc0e5047e08c46884b179b860f842f686788d23058c3488d81038a022458b8bb714b51a460b18d75150a1a440768c1e979f136c5e78d7c8d2330440e28209180a308c11886911aa935d603e8d331ae9362626d8d8785a20c8a6c0c0df01da2cea6bac2c1041d32ae5888bb784662eda639c18d020604ea58bcb17041231cc0e28cab1aa92c5e0e28b169acb09946b1c3c101ad2c5e0448cef176e08cc58b4d5786060e6a6aac23f1b0e088269ac6b907a934ce02b8c2e8cdb279c319866c995732ac2b78ca699eb07140448bb698bf1b5422b843e82c733d4604807d02c6317c5494d2f9b56) (q (ReplayFast.packedGroup 6 0x2ddc29a8bb482bb0b2c634413f810e0194126818f1ab50416056810502ba038c07380db183e2cec09f8bcb029236ec5c8415d82ba041403e816102d2082c0e3416984162a12082c0ad05262f440828be102a62d5c0a68535173d04165e88293065a02b403e824700ca04140b48183034e06ac1478089183e0f8c60886a71b5608146028c23007e0d7403c4169820a0f1430d8169051f053415f8bb882d30afc6084105878a14d41e2816901a61a2412381c500ca0ab414d8105044a19a46d58daf051e05345e583a9178a35f417784cd0082394c16e8bc285df091c6be8079099a3192158c0330216043472982af89c613a42cc428f838a091c14d82250cd236145d18103052204f20b4c61b0d12091c0e2806501120ab414d810502d20bbc081814d05220a3c1588c2082d30ab43448168855b305c0a68bc082d3091c0e280650536041411283a50cd635dc34782ad055e0a442e78ba308fe10dc0b5816908a203f40bc83e5025a015457a43c580ca071412383c71b1e0f1c34483c9020a0f840d483c502a60f8e60f83ab18410f861d283c700d60f840a98c79183e2c441d6808d01e6309412c80d687c30e941e3806b17220f141d68b951bba09640158e1f18b90f161e28b9087932e240a98c16878f0f1c5d1815316850f1e0a4814d16c90f161d58b9285df2f2c1d58bcc85270cb40e2807d02ba0f1c53f8a85052629fc54f824705de03cc1e242ef848e0bbc05183c59482296a177c05500b6296c1e28a8c85270a4c56282ee878f01f41058bf700fa0cb410582071b72091c5938c1118620f160bc884682bb01f41968247038a05741e28a7f05862adc55443c5865a091c03e82071b4e0f145f48c031b722c140228235190a1c0c25b84db17fa0d8c5ff43c580fa0cb46d3820b040e36e41e282c3048e2cc46198cc3008a08d46428703096e136c65b836319710f165d58e430d19057603e82cb153e01f41658bf700fa0cb41658db905860572196c0ad18fe2a4c1968c0902a605345b78535175d0b9e17382e50b310cb662382cb00f9092e04482491ad904160448249053636d2056c105015a092c54b80e718e90c766ae8e34849701f4056813684370a4407f89e70c6604e2056c105015a039c0718c1f020a02b4073807d0596329a056c07d0792041403e80ad0436092c52d80dd05862a12125c20b05862c9c06e8c10843736e41618a85038f03ac5604161982203ac65340ad8496058410d8105015a01f418e8535038d0c761058c91038a02b414d862d044a03f43348daf13ce0f2c720424b82c2046c10d807d063a292c1258c3b14b5092e03e821b020a058408d831d01b2092a18ec63f05962a7a0b0c21b00fa058418e8c6082bb32440e2815c863b086c0e2807d02c2082c177caa917ea299a0e3c1c5155229d414d81c71b8e08920b0c2ef15360bbc54f868b02c236e45d58b3082c3115c0b042ef8596082c149ca6702ee2a120b0caa914ea0a44336410580fa04140b082bf18d105860828c69020a086c0b0807d17e231c41778b21007601d430086250c1a063c0328087049a17fc3748d731c2a2ed45268205185a070418e8e35051a0a4c1e385ee85df31c41778bf0863b07046f78d5d03d10bbe079808d049a063c70a8bb500d6021c0328205185a31ec0e08def0bfe35cc3748e35074a135463e825901ae06a4600429786ca02020b0c10500fa2a5c09bc20b18d1041610d807d020a04dc0b082bf17ed05861778191030a060c12b8247038a0224032829705862c44610803b00ea17fc6b98db31afa08942668161056e17a42ee82cf184a137c3328c18852f0bbc16180f3011a06440c280b70306095c123863d184201ac14b81eb077e309460f8c1909be0d142f58d7c85df0bbc161831c863f0eac374431d857e2c9c5918c1085df0b0c15f8c1105de2dfc527832c85df03cc6a5429780d6069c06b4137820a086c03e813717f60a5c18e831f05de17fa18fcc5316090c76082813700fa086c14b8b05048e071418e8221046a2fa41028bf6852f2fec14b82ef0bfe37bc4028be885df091c0e28d731b66279c1548224852f0a5c5f08bf705de374c6f7820517d10bbe07981c5100a2fa46f78601014e028c32a869b0712015402c8b5717fa300c01f84b706ae077c09182f8852f2fec1238e150c822e7a09bc105043601f409b80f301f20a5c5988c1702f2091c4238c33040a324216dc03b06a20e4403b829d9b9e027214bc689048e071414d831d0449057658e8b26826f041410d8247038a0224032807d127604dc18f818f0d12294414b8b31007601d42ff86011ae636cc306862513ce35f411285ad053a05740b0865d013a17a45c484a5024e0f84177869705b6136c6614297831e29443448247038a02240328dbb1712040401e80750bfe18046b98db30bd218944f38d7d044a12942d6829d02ba049c1f0858b0bf60a5a18fc07d0436041449d8247038a0224032831f063a089414d829d14a22cc401d80750bfe18043028d730dd21834312864f13ce35f42d683c71712197460b8179013a06cc1e28cbe878f38fc1e3431d848e022403286691b3236ac6d78dd500ea37c46be83a5008200ec19b831d099a2ccc6888b34863f01f410d8105127630d418f8c1714a2117c196c247038a02240328101007a05dc03a85ff0c0a38fc2f4864f02ce) (ReplayFast.packedGroup 6 0x1d1403e80cb0ede1f2c11a848d0fa108d63cb87a3012600bc00f809107a208d43e780a10f9a0c5c1788c96846b087463540cb8eca08d43a282810196031c04787a908f20a8211ac745046a1d142e285af0f521eb422c87ba88a716bc2e2443d819200b40fc82a98b621712151c02b003e04ac2fc42a182be2fe2140c745046b171406580c70126023c2c785af08fa114a041cd3d091501f63c0876d160e1d1403e80830502166c046808f0552057c2e682a315fe2e743438233046a0a845f98be7052207ec5f542a980fa29143d440838eba0a042d4859b0b9a34ec34087191b860a1c39f85bf03ae046c3b384070802164c262407d8eda1d143b2807d043a0a04046802b003e02441518b1f02f604b45ba407d8eda020c2cd8093012201f43e480a10f8e1734340873f0ef101f63b687450eca024c046808f00fa2c2c3c7809915fe057c3ce8afd089e2f2c3d2407d80fa16a42cd8d3b0e3216fc209875680fb1db43a2876516160a042d4859b01260234048808f0a4e14a42968593093a114437d807d01322bfc2a3872702be1e0c3e28ceb0ba901f6140808d011e01f43ca8769055101f62d4859b0192024c0468091005a023c0508529093a12bc0fc807d0df602643968cf715fe1bb421e879d0f821ef428482f109711bee3c78cf707be1e4a041c0830df61d7a39fc1db1b851bee2cd8b3d0e7d17b62cd85fa891b09dc2be40838f022d2c3cd859b0b9a1a1c1408a4501060a840af87a881070aac1528a45160e1d143b68b4b0106120406580c7012602443dd84791c95025e2c685288107166c04182810b52120404b8a450f6a1c9c37d82810196031c10e84a1175e0a8c28e82a502be14b43c183b188f2179204bc7270126023c3cf821d09420a8c2f6815f07ba11443ce40838b36024c04680830122023c3888d3b0dce1c6467e80970f6a02843d742a981322bfa04bc281043a2ebc5f78bb3163e31a415482a7012e05e46b483a7076212325a5c59b08162cd43c04b018b7e2ed438c47458e8a1db23dfc2870e431a0439085be8bf31efc580829b0bf12c3621183fe8ddf1bbc33f4af984fa04741434af784fa0a1a3a2c7450f152bce2a186df0c3d1d4e2cd85cc8e8b0b1c3b2802b003e04ac5838093011a0244016808f0f7e08745868b4b16a22bcc57b81470eae1d1405081e50ea6076c57c4b0d8056007c09587bf011a0a6c15c8b0c96a308cc11a817d17b608145ea4b4b811a023c5698233046a2d441028b4a830306042e645f9811a023c2fc8b008cfb19f46e14b4d8e3219ec6e14b0b812602341cf4afd8126023c235844e8f7f024457e87bf02f205ec5ae47bf95fa02340488adb02ee2c2a3b4c7bf0ed11a362cd840b0e221cb4364868c967b1ca467e43f587be0fd2522c093011e291257dc3f5050e1a043654a4587ca11422fcc5f905222cf45cd817d15e517e6046808f17ae2d340be8afa8ae31c3c2fc85708547024404782a3148a36425a7c70f0dde12e257ec08d0122023c57e8bd902fa2d3a3c1c7c505561e0a1f0c3af07c117f62fe851c8f7f057c3df4b01811a023c5808b0d97822d840bd8b0c96032c045ee4b538d022d4a5e8c27f1a292f3601d80771b9e1c125e5c455055633ea583c02b018e05022fbc17d02ee2c1a1f9c5f707e52f162a385789787166c3254b538e4216f2580cb5302fa2c025e0c17702f22b8258ac17b16292ee66f48d5f02712ed62d08d3a975f08743938685053d07560e981d50b312eae26f83249747022c1d886e8973f09340cb86a6972b120c2334b93834605ba5c4c0f916ff067406b4b7781f22dbe0cf80d696cb094c30b4b5780a202024eac50d0a1227524e7c5030a0e13fc4e74b43871a0e2c5714b3b8b362cd63948ce68baf16ac2eb42ad855a0c82599caeb02a22b42598c0f115d12c8e1d48345078f0f1c19240ad8a3202b2590c03b071a027258ec4ed03f118466bb861101392c466fe83d6960b34243074af5809232aa562c09104ba035a560c0ff02062b4a00dc01b0c012ade0318d6682cb03fc0bd818d02ca378c09d4aa9847e070c1188220953f0ed42698322953715b41374a9783422a4e08781408c8f0ee43234a8d81e60292542c49f097529fe14c85ca826b04240b7412f826a00840974a75860a130a533c3e507fd191e171832e8303191c0c04a5b8b3e29462fb83f4863317dc1fb43138626009418c4a4f84fa2936340828494970f942004a4198ee0e522fac5f50e321a5a4f3c3e5080524ee18684028aef09dc2bb4847860e101228fc70f0dfe147a38dc30d09911c0e25485228daf1b5c69c83f48d2f16942df468f860a0e8a346c71b07ea160c2df468b895a12ac01b468987ca112a336c54d01ad19ae25484c48cd31684393827f0d0a0a8a325c7290b7518fe2a385748c7b072c115462d8b36168c2fdc7290b7d17be38d85be8b1709746e044a580ca1aac6cb8d590d4e004471a445f811a03c406b445785ba0d84690444580b202921f1c60d0d490f8616a834b07930c8c1e3ce2900f10f160cc8170865b0104072835700f10bbe2578522855b38a403b4293809a0292147c10f190d05c62228170838f026c32581b282d3064c148813882c304240aec19902dd04de07080470722027a082c16f02e6045c22540ad8462070c6aa407d80fa02b40828137152e05746068153029a)))) (q (q (ReplayFast.packedGroup 6 0x29f23aac73b0f760d14163875496070e7c18a4aff9a7a123a55ec54509e92aee2238174957305f40bb8b0895330a443bf4a81830e296607f813a8e7b065409d473b8e7601bc581812d0e761cf41658a5902920b0452c806f00da2a0462b8cd5191632f412080e7161d2a06037806d06ba31546448cbb048203945874a5980de01ac52c44f989f20d441ab8cd48e7b1cec39e806f183601bc1ae8c1c94b32f1c1ae8bc88e7b1cec39e8a5900de2a0459b4a5986ba01bc5408b388e7b1cec096815302fa1cf23e7c0cd004e05ba39dc06f00d204b454e873b15061f3c55c848100d201bc0358a73028e03ac57f47cf80d201bc0358a73025a2a7439d8a83030e03fc0a3813b1b0a193455c80eb0f9e29640d947cf890e1f3a548c17d01ba027239dc06900de01ac53980ff160e2aec036806f00d22a440358a73017e198455e82cb0582065454c8aa715720904076829107561cec6c14b0780d201bc0358a7302961d3a57fc06900de01ac539818701fe01b45488aff036619346c2816905722a9a57fc06f00d229660be8a59150302fc00e80a294fb05f464d433f8b26100a096c33f025a01bc0348a7d155e2ae41a78abe94fb01a453e8a57156929f619e833914f929a61a78ab894af0d0c540470785221c1a19fca6906ae0d4419f8a56952b08dc04f4a69867e04b403784f995fe331a19fc34b068a0cfc666812d963e04b45838a9509f201a45344b07952a01a41a2834314d92a560378069160e2a525a5c1c103d12c1e0968b1e8f7701a45a587bb160e2a823ddcb4b068a1eea233c6370dc2119a5a5c06900de2a74581cb0319392cf607282410dd22adc2ff800500e92c7e0378069167a1c045a58b1f15712d2e1a3834915912cf65a58b3d163d2d2e03780691a5a2b325a2c1c50e6d2d061a48b3d86960d1466e4b2f848e35f258fc06f15952c3e0c98e148ce719543394b0b8b522d4c57b412d87fa04b2583c34b19592c0e1ae8ca295ff0d746644afb8b0a0a1a567c7190cf62bda565cacb06b60d7466c4acb99a20d7c66a4a9594ca2e341ae8b8e95030cf45584a7d80d22b22538c4a70989298e1268e1494bf0cfc6664a5780de335227cc34b172d13d627c858d09e929561af8349194529361a58cb09167004c19347d38fa62f7c0bd8b0e8fa705f40bb8b028f9f1f4c1ae835b0f9e0cdc2e1806f086633623efc5a50ba51f4e2e187d3082a1eda3e9c06f0f9e01a455d83370b8610ca3e8c1c10f3d1f3e2e1806906860d141a08c0f15991f362d285fa8e531ca42e047cb85aa0dd23e4c18d1ad11f1e38c87c58cf60a123dec7bd14c2294c0bc8a5e8f7b1ef452b817b14f91ef60be817714a912fe0ed84be8f7701bc0348a9d06862a921e4c019000e0f223d2c06f00d601a453d834314e51d56037806915160d0c54145c38532170c2e285b1019e1d543d2806d0f7a31323dac04100ee0bd43d8c69b0c011eb603580690f691ea61f1809c8b87170c3d48427053217142d880cf0f4a1ec43d647a98f1a0a643d480690b8a033c3d2834506862b3a2e1c7bb0f521f142e1806f00d22b2c1a28cd68b87033c2e147c58f861e323ddc7bb0f8701bc034836c8f83032c54247bb8e9e1eac20b878c819f033c06687ba8f631ec43dec4db19651eee2d7847c8f6b1ed43dd8a6300d601a40a38a708f7701ac3da8069150104b6013801d02591ed63da814d02a62d023dacb5f02922e8232fc65f03e11ebe53b814714d11ea614c80cd1a8a033c23e82a90f521ec23d6c06d00d601a4013801d152a2ec40a4813116e51ea6037806d19be334c26d8c628f4b01bc65047a380d22a1a3adc14d02a62d12372c27b0dc91d2e3ad874a8013181435483450642002403b479f84821cda2f5c5eb1c690cee168833b06411e760e0879b849e38d23cbc3d50f2b35d435e4793809a03bc0404791874e0e2c1ba82f30f1f1a74359478b87820cba3c1c3990f030b7c1c14779820205ec0b34773831a040c09e476f80c6065430f476d85d616623b5c44708f51da612381f08ecf044c0a047658622016c26447618376125a3afc5a913311d763ae875f0fbe0484459475f823a048c421475d9002221408f89368e971cf43a581230e851d6e3ae875b02421d823aec11f023a1dca3abc7ed01321f5a3a2c81909fe205a39fc5af0b851bee2d985de8de3109c34146878b0e0a222fcc5830b0a2bea2eac19d1589149e2d285ba893b0dfc1d0448b894e130a21ec099063b1c3c35a8396854b0bf418580368547016405442358b4219f20afcc39188e146462840cb949a1bc2063c31d00f1025e6378b2d0466320a03ec78b0f02032c03e876d0eca1d1404b815f011e023457f809916161e4204bc745087a2c1c1518235043a1ed404b85c7084a031a04bc0930122025a063c02b003e04b43d48b070192031c049808f15fa113c15b84910bf10a8e15582a315fa1eea151c2a5087a1e0c2d782a30b8e12442f142358192031c0488c67056e2bf43d4407d81961e0403e87450ede1dac5858093011a02440478797013208d410e87cf0142127424587c2893b1f343cb80c9018e0234017801f148a2bf43d18317056e1f4c17882ab165d08d60468091163d032e03e80cb0e8a08d45858a450f861dbc3b58797011a023c04c848b82be2bfa150c5ad094633da11acb0b04690a0615285e0846b) (q (ReplayFast.packedGroup 6 0x156c2f04d39898612b4152457984e615e2322c05d062905fe0bf86450ccd34b60dd82b48cdb04743df454b8a9619b2693c25916ed0ad615a82b301ad34662358496977b2e0c551814917790e860468093074104662c78591023112ae255830109853456218849a9a2335c43004d098826103c41344eb89d61662680c05d026133f618683a298db0c041f38402974f31b46408233165529ae0498a6a972f094c12c8524853f087414f4a89808e2e5a53cc1cb045d29ae16f8036923324645b48a6b029a2d1a48cc91914f2054c5d34919828e052454448e192322382174c2e90705308e6118a0e996303046584cfb84ca159267ccc7908a1316e01f8b229383316c4e049638226166248cc919043a258a676c34306ba2a72584c5a516112cf60328b3c99cf098c0fc4ca19942214266fc10b021a16624b6c27f04fa25b21f5c3eb089924c649883cd12492e862ce8ba099b30efc1b6441193ea216420889c499af103c20d883c99a713fc284895e99a30b741984cc9842a2d5c1074a3f8a0228fa5e3c59d178d32c6062847e92bb16bc50747cd8832214a27bc59b0f9a2572200c27d1602101c65884008197032c25d44b1896213da663c4190fe112f62ce81db0e5a1bb413d828b050a046c2c384bd0805330e2d48990920726dc5238902997f16a44ca4b358b362cd44ca4cb9916e0f5265bc5490ae932ce2098850897b0bb425e4cb182363092655c59d1a75328622c884e8a3b128428e4c9b877611e2648c06f1ac5322e0908c5899130b9c72943b181aa097c1d84c85878611e2641c113079517be2d2859b0e5a33a42f74c7f8b362e82185c30b098d31f60908c2498f7031423e4c7987760e1263bc2a107de309227bc1f509ed315e0e58c5698eb104c5ff4c7185da132a635c023006a0c525f9c1e309951d26096874888132fcc2048c5b13e92fce4f78bf3142d31a6096878c92370f441e9891a97e30eec1de8bf098cf17b4632c5a91215318e4a284190ff93186287892298bf166c3944c5d8786343262dc419082a209a4e0c8510836270262cc27d1849315e129822a98ab16a44c945318a621f7a39ac41910b5174e39a85d298a7101c2024c3b89ee13cc1e08d20986f0c342454c358b2613ca293c4150a1e149a580c5a916010e4e1e88099072530ce25384c69863076c68c47c599e61c642c387c4819716140654c2d861a130a612c5a11a291a1e13d8686948f076c5234c2388b2285a5d8c59b1761308620385ec983f36e41d14c19874636e41b544ad895a07842624bb196021cb42c28bb0982f36ec1d14c1181d21f42607c3e500be303602d84029813167c69d4c018d023002602c5a71601300e1ef83f2980316141424bff824217e21cac17b07292ff6203836c9017047c4054bfb83b616b46df4a4784fa16845234bf98dee1aaa144c58905112fde24f85a71b792fd60eb84c497e7103c4e043f38b3e0fca5eec1db17ba339a3e3c27d0f8e16fa5f8c5af0bbd2fbe02b80a897d3076c5f3c27d05091db6174876c949f293c2e64be5877a035a11dc0990475290604c8a4097c3015c05245fb84fa075c14245f98b4217e42fd4bdf85c60ee41c24bdd84fa1f1a4b7c667050e09f44b747178836217a220c71708812f6e084812a97b316845e84bcb877a097c5ec44fb8b6613ea175c2eb17952f661158035070d2f5e28785ba97ab0c142454bd38342043c0ba4bcb85be130a5e4c7190b792f1e284872895f734ec396871904f62bec2de4aff8ad22bfa37ec6fd04f60a2a4e8c12302421fa2380c9d10e012f060768cf48d1b048c3464bb38b42048c5284acf959e339a5d8c27b050d2eae0cc80d6974334ec38c8dc88a4f34ec38c8526973f16bc2f14133821204ca204c4090816271228fc59d0942147a489c52719ce244a3e0c4fd0f811e5e0738796838f03740e3424b831e092a5bcc0df16f104a602481289673039c59c4a7d81ba29f2004c0e700111e461698790953703b454d4b9d80ca2e7a18dc0e306352e561d58b949647039c591421b8326086a158c3c1056107ae04681ea952b011454a4a578696295a09ec19502792e6e1da8baa93ab13fc4ea4b9781c236925c4c25717110b6e07082da8e4703ac391471d81d21c72389c03b0e252c3e1d38b0e971f069455d4a9180862a42542c4fd15092c761318b1c8e0b036c382466f84ba185a0b8c1a502e110e612d8438847719bc11d4b8d89be0f225bac3c304be035a5b9c3bf08ad2d8621184928b6316c46a1412987e204a25aec14d14c52d4607283c89683357c03b4889846222222f5c3bd04be14842b043c9879217aa3b4c1c50ed12c5602d8132959714242818a3695732ae458a8be49477142c282850f1475275e1a284f893a32744696470193a22b243808acc93a32d0456549cf89fa142c28489d6939727444e789ca83d701a407781ea96730d6c24483d8852703bc1494b3787ca113258fc1a502692c3e169838b06e919660e88658960f012c1a784b705e929de0878db68f7712cc1be85228abf07240fc455d8aba03542af47a5848603b43d1c56f1a011e6e02c80a28e77137c3cd412d80d601a4096873b0f4a29da3aac60f0cae077239dc73b025a01ac1a2834b17a504b63aa87bb025a2c1c3a78149058e1e8a583cb0702592c262e98ced0b7d1d560968755160f051c3a74a7d8086) (ReplayFast.packedGroup 6 0x3974044801115b638d412e8663045a1a4c28b853e9cbb090439b87d1038a2b5c728c66f15b5357626a80c71ca129de1048ade8ecf02dc5748a9b15ca29dc6ae876715c135760cb818f15da111c5694a7785c60ee42b5847b070e0e2428b83d70c261b7c360476783061d9c569818d1b1a2b423b3c44715da065453b8ad08e0f2ba42668241018e01f403882671c3a0ea41d683ab15ca2bc4576806f0ab62b5407d8dd115c21c1c56881a90ecd031e0018011018d156e266819f077e01bc2768ad915de090403e855b01ae2ba407a8a5306ba380c5738d5d0669380e04583a71c39357657780f514a613b456c84cd033e397c570876715a239741488ae31c0635741964e5f81ea067c1df85dd1bee0dbc6c68e5c8ab72bbc2768ad90482133412f855b0aa62b6c04481c5165e1cdc33186c31cbe2ba4731c3a71cc30cd45734e5f833e0efc19b847d09022ba42b783a707b62b9c1c48bde9cbb2b442768ad900de01f46938add04822ba407682bd15c2064c57084ed15b22dcc16f819f07761d9c70a8a5306c634823b3c1410ece04441574e1595a22ccc70a4e5b82822b426d4c5cf08f92a6e54d84d306860ea433a8d970649316e56e824501da0d145c68ad913f327e459fc1fd15bd27e657784d318b62b5a46bc3a915d121de54b8ad290eb104c20c89f88abf157c10b484d82a2055c0ac8b3e903b038c6d447458e8a20723f5c43f10991f563ea87eb10ee048443a47eb823a047c46b47d58fde1f5409187ea9723396c5c8838f15d1396e1c8838b15cd1e5607387951afd39661688a9e9caf0ea4244834107b12f3606d8bcc9cab0e2c6bf85190d761ac41bb4d7f871635fa728c24f1c39393e073835b07b227466fe8076916b22dc1eb480b802e0c8236bc7e1116a0484443443f93a2202c44743df87be1b5c21f421b8292086a0b7c11502dd39361a283391569020e2cd80829c970f442474b5b8056007c0954ab995722d6a5d8c11d17610e8618683a0908f108c4234e498b0617b2723c75f0bd92d5604c839689f30d2c27c47d38fa62d52722c23115b9390e56b84b715c520160bc81b289e316cc25784f089970e8c26588050af9390601a803305050cfe186833f0e35345e048809301412a1668b8a849c7b03d45ab47f98ff2204409187d69c7724cc08f88809c73334c4ab850312b138de2238d0c96a716a45a98be68b0f161c1424e3388261ff2717cd030f3138b63ce839a8f5303843cc838d0f5138ae0c98a589407039c0044a01871a1e5a45dc50310cd223645d8121111927fe4ff8a0509fa280a4fdc5030a1227ea4fec9fd09fe2802714c41310a53286650885a9a9f03b46a74e278b3a1caa712c54f095e16cc2794e1f88a22c7c22542818a5a0a0270bc1db019513c62a784f09c230c341ff4d278786349a707c33713813836072856f1b81382e24381b49c1309a46f747df8a12233222cc4590fbd1e3e16983770f1e0bd2702c109021a1132701c24d03dd36b626d8dac9c0314841154b8d876a2e326fdc0db00f12da60c480eb0c412d8e12f822a856b0ad42f14b5596aa2b925adcaeb16b605e45b44b5596c605e45aa4755808a08dc3aa8a949bf300c4095409b8076026a6faccdf025537b60ea82289bd30eec22387809bcf0eec3c04de5830e05343e74b49829a2d22134cdf504d1378e01d80769bb306a46c64dd38cee1c726a7c2451a9d0a565708ad115a62b6414a8ada9b97061c6e581389b8f051c56f4d53811208fc1188d529b8308fc1374dbf8d4218526dec8ab0a1623426cfc0eb1b3d36d602781309b6336341e580c1004202023cec3b905c6394a37cc4d50f3a198c37c85109b5b12941918da58026006439b4d9b868236c26c9c2df18f10dfe1bf84509b2311ac22647c5882617b2065c7c50b02032a3e2c7c50b79363e02f8e3903c935fe1d383d69afb017c0f243f7823e0fda6bbc3bb070535a62818c7e9a2303d40de4c2199561c625decce507fd2e2e07683ab1aa52dc602f8a6a96a3137c26a8ca2968f09045a84a9981da38b248cc0611c051f1e01e810102ee038c0b38d1100ed1ee61c58b068f57065452c433b87660cea3d3c3a906751e661d782d506411e36080818502cd1216242818b06351cfe0878b8e8b8f12a429240cd819a1edc3ba877f0f561d3c20c8b00825b16a46bb87c6819b1dd4096878d0e9e03342138799024231643bf40cd8e7e03322e2c0e500f1170e34e82f4819f075c10940cd819a033c3dc85a51841033e3db80cf0b8a0a643db40cd819e1eac6be80cd0b86171c3db45c380d601a43a78419177903362e18d7d019a02fc03580690e9e06f448c45c39ad22a643d58d7d0f6e170c3d38a4b0f3210343a74a999afa01ac03487750f6e170c3d38a4b0f321d3c0908b47123201b43a7812105822e2c54c8b709afb009c00e812a9aef075c1084d699ad21eaa6b6c5210709033e3d58d6d019d35d60918af69adb18b46b4c4190e9d033e06787b68f9f038c0d88dad00ed033e2e185af019e1e9c2c787cf08991e9e3d587b908b21e9a6b3c1231849358e0a481471515006e00d80789537091454d4a81828e2a025e5c521179507ae0d581ea952b037c54a42ad80c635fa004c351008201da002c14d00120d1468e870d002e00141564d6180a21b1a18cc59f0631356e08f8a509aab013c0404d3d8b66))) (q (q (ReplayFast.packedGroup 6 0x53456881a915da121c574413f964604fc329c0e901ca15ae56a81dd14a504fe33a818301a22b7c10181fd14a62bbc56b80610ca604fc3038aed0cee3044570824317462b9c2b58ad103362b54444826f15b62bc40e88e008ad72b7c1018c1115de04fc57686751af615ac56a819915821cf2608c6751af62fe60c181a703462b44560813a8ceb17fc3298b3884df0914137465395de2c8c06980e5065a37c4571835f06961366575845715c913460ce81a703462b5433a8ad0872f0d7407382d987562462146c6370d5a0c9209fc1ab033e15ac56a404b95d62f3c529818301a6034452181dd15aa053c5688adf0342080c105820915a62b645778add15ae021c032824d038203a47428737027e354c6ea86530ce2133426c84d1051a2b6c358871d0ace15bc27e8c250e2215842f58cf703be1adc28b8ae705b2012c1cb837697db066c56a8adf02b2294c0d08ad3010e06a45768183076e2bbc101820b04122b6456e8ad709aa30425e7caeb166605640cd8ad4967300545294b238ee62b722b5c7730ad519d661f8ad28ad715ac57880d115ba294c570824301c62cfc56b803f1c1208c456d81d10a7202ec1158ae5099a14841f08ae68ad7294c0718ae10ee62b742b5871d0cea2cfc6d58def15ad1dce0ff8ade84df15ac137472f807e348a37ccaeb08ae2b8a309c06f00fa035c562826104ae2b6c56c8add011207143b980e50f3e184c1ae8ae888bb093c1d283bf0772150c5768ae915ce0d740738e0308ba0f62339c0e71231195627686338782394a2b2c0f917d90a561d382d306ed07b61008e6b15b90776009801584062b7a009caef01ea2b6437c801315d6051400a8ae506ca2ce468f8b5715b6009401c8ad71c86071432a401580262bac5e78aed028a2b8c37c8ad915de01f407a84db067a0b441d983230d56365c6ac86bd165e2b6c12f801515a22fb41de8ae915ce39c456e80ed027b15bc6bf401595b22bbc26d801315d60514571833d05a22f3c57683b306461aac6ac8b2f15b61aa468e86f9002a0a4456f8ae10412082c0ce8ad716462b7200ac1ed002a04f2009cae917f21be456c8aef00fa03d4034801315ca0f0459c8adb048e07140ee80d717da06740cc8ad115c22b4c14a82910c661cbc28b84cd0b9e15920eec6f915b22bbc12c8add01da15bc53b81c5048e2b8c56b8e43009608c4733867303b919563c584cd165e196c32a8adf03ba082c72246f98df22fe60a28aeb00a62bbc07a808106c62ba40098ae48df32bbc56c8af115c635445fc8aeb06a629dc37c4bf995e235445718aef15b22fe437c834f15d12fe657780f516ae0d945748bf915c93546577856b1ce51be656b8e430df12f0619b8357065e0b745714b4b85a61ee259cc3c101ea01a404885d504be2b8406b8bed049a067c0cc8ad115da0a44560813d0c6a35645a58e889647097c04880f500d22ba473d80d68ee701f426d84d515ca3594578465f84b62b6c044825515ba098c5788063047a035406880ed075a15b43108dd50d2635c429f85430a32173c2e88ae715da11fc21b844715a62b0414d816a83e3064c03182910cbe1a9c6c18daf002a07c232fc00f0022197a319c1f10c661dca4b1c56d1781070e04484ed15ca019c57780d9018a030406180bd0386294c07a8e8715d22b5456e83a90ade08fc1188e7f1aa1070e2768ae515de036401f834b00f2181c0e1867715ba08fc118826b0ade2ba20e1cae903860ea41d68ae509da2bc20e1cae9007e13340e18b2315c914460a0811112c5070e07c8ad515d2031401f8aef06ba39b426681d70bfe181c3048d730dee1b0c0e18ad909da2bc4577835d0ad2144459c8e4308ae2baa0e1c1c3048e38d2748c14d1cb53a3e351853901762b94266832506962bba6ffc3ab1bfd3a360ac8df09b2b06ac2ee85211b293a2e56f81fd15ad3a2653b8ad69d0f01a407b80d69d0b062412186e89d07022412486a68ab702bc05b83a9074e0eac1d68ae515ce2bb457880930f3a349c2ad8adc9d0302bc05b8b3101f20ea41d383ab075a2b745728ae715da2bc42ad879c979f01a407a8145033e12445718e8115ca2ba416883a906722bbc03e8bf90786035c11e825f04c62b6c5e78ad89d030d940b185b1086539fe0c18187030a2b445498ad29cfb0d0c5774e7b838209041d480ed07860ef45768ae7011639ec56a818b1cf21e7a73dc08b0752019c7348e7b1b2e1a9c0ca819115a20a3c5694e7b85aa0c8c73cc4db15dd21de0ca819110ee2b4273bc0f51662294c734803f1cd939d61d68af09cdb039c03c4bf980262bac0a28ae305a22bc454d856915ba081c5fc401380fa03d473480690752019c73a801305aa2b9c73b8e6d077a39e426d8ad904c6035c0c1819f033a2bb457084830f4a39ca73cce6907520c9273ace751cef2bc454d8e729ceb39a41d483211cdb01f407a8e6900d20ea43558d971ab21af473a8e7115ba39b47374e759b2e1af473483a907862bb42418e6f1ce72b74738c20b15bd39be076856f07b139b62418aed033e035c11e825f04c62b6c56c81c509b638d2735ca9b15dd39a61a283410672294c575814515c5399e118826a97f3134c5718e43067a2a7c5fc8510968b02245a24767888e2792309c0ab09aa2cbc33186930c2614643b38ae68c27184c732c3ad15d1397e2b584d50482) (ReplayFast.packedGroup 6 0x2ba45298ad5029a061c09c82ad1a3a000c30280770ed30d7457743c584022b440198195030e06345768ad515a60f1408a87688f731dcc56c42b7856e2bc23b4c1c31ca51cde6d78bb70ed11c561968aee8df30a440f4467596722bba32acdf1066e3482309ce5f15dd13be3098aee89cf2b9c266879c89cb39a45c68a5284f307fc574424789aa2bba100c0051b19070e27384ef0b31044e018823d048e09e457881f903862b44088811309c9070e015823d004e00140e1827915e200c412381f90aa2035c5778545099a195457280b9016a03f433a820114a60d2c09d814d064a2b7c56a86ad03fa182473b8ad684030774101820100fe2b5456e8ae91b8e15bc1a1882e8ceb08f4018824703f22bbc266865515ca02e431b86ad15d20d0c1924655848e0adc13c8af0856f00cc32a427984f2091a0e1c24703862bc413cc2451645070e123823d006207e40e18559047a00c4002822b15b6092415b8ae08387091c11e8027005600c400280d704562b6c11f8add04f2070c745427984f21582275c1f909cb1394275424795b20934570824715b600c4321445d831637fa016c4d5049e38d433186c30d261172014c031000a396c266802903ea2b62014c67503fe06fc0168029000a093c37c808901162b6c573825303960ee456b8e8701ae294c07c8ad51c6a05346b985ff1bdd1be612783ad03fe06fc39b4675805a00a40ca818703262bb456a8ae1077e2e2232dc3ad04a21a9a319c6ad15c618743d38ae48c3b0b8c1dc806f066e122420381ff000a2bbc1b7856f1cde0f6c1d6838915e22f7c319855300fe035a2b5c1ff15ce2e441d383d483cf0f04002825900fa3a1a0d3c24103ba2b5407483c1030e01941b28169099a0cbc3238163059e0b745738aed15c62e8c5a18699160e2bba0b4c24101d2070471a865b1ab21a6c0b48aed07561dbc0458e6082d30f0419a8b731a422b9c57182cf0f722bba09fc0e30097056403b401395de371417182dd15c62ba41ce8b91069e208a002c04b14a6004c19b80050c3a2b92025c01315d2001457280d306b60d4437c401395d207fc00983ab15da012c33a8a5280972ba400983a715ce0014572804b15d602c61b28334809704fc56c8ae900260eac57681ab15c206a45688291033e2b540d28ac103fe12240a78dca80272ba40ff813f15b2060c0f3801315aa05a452980b100962b840d381a303562b445608aed090e15ac38a8aeb156e04ec12786370da61b8420f841d172a30242d28d468e2b05a4529800515ca0d9430ec0d301821c522b5c0b115d207fc0028ae5027e2b640c180c1029e371c575836516ae082c56b87d115b9012e57481ff03ce05a452980b100262b540028ae5027e2b64032818301a60304126861d0c9e15ac56881a915da121c0db804b0f4b0d9438acd210dbb0094040404b80962baa2b5c13f15b22ba40ff80b10306093471841f1829e2baa058cae903fe04fc56c808701622b4c0d081a315a207c4570416980262b5457481ff027e2b642b580870006003c56981a103462b44570814d168205a22b5c01315aa2ba40ff81e7027e2b640c186751c3a2bb4126848715c22fe46f886050c9e06da268c6c307a9004e57481ff03ce04fc56c8183002606640ce8a5315a62b84043824d1c3907fe07380eb0ad5079e266800515ca2ba40f38a5303ba2b54268836306ca2bbc5718aeb091207fc0028ae50f3a2ba409f8ad900ca060c0688ae717220b4c1ea86bd0d761ae434e86b10dd21ee41bb824715ae145c31e8ada89a3001457280d30665079e266800515ca060c06981e70e2a0cbc32382dd15ce2b8c04586dc83cf04fc56c824d03ce2b845fc8c1109a11c56266871515d62f3c5778b5d00061e9238ac00515ca060c1b08ae3008224640ffc08b03fd1b760208918800b04fc56c800515a2069c570824d15d2066c56a80eb0e2a294c1a283a90792137c5788ae9000a2b440cd8ad501d60ea40d08ad3010e060c09f8ad900ca069c570824d0dd21ae40d48aed090e1c54529834507aa0e246ff85670c3a1b7406980d1099a158c2e78465086e10ec57389190f0201045714715800a2b4438a8db097370ce46ce471595d20ea40028ad103422b4c0438183027e2b64032819b15aa03ac0d38ae1049a187436e86a71b2e06a457680d301a20cdc6ff85670e2a2bac5ca83251736173c266856315e1012e0258bed15e11c5619b836715de3624571400595d21c5456a80eb075204fc56c80650306348c57081a315a6021c6a880050d4e365c73e8324800b04fc56c824115ba2ba438a8ad5075203ac0028c3e9aa304fc73c8ad89a472ba438a8ad5075203ac09f8ad9049a39e40f8471595d20ea409f8ad9002606640ce8a5315a62b840738714987f39c45294c119abe37c25fcc19d034e2b540a68ad096bb04fc56c867515da0d7c6f885ff1b5635ec5ce8bf915c11e965e7813f15b201940c18d79010e2b4c0d081a30f492ce61278d5c911307541154675827e2b640c181a90356067c568867515c11e9670a8ae08ceb2d7456a41ff8f3a2b9a09fc183027e2b540ee8199033e06745298ad315da2b840438adf03fe07f45778add15ae0394121803f15d20b661ae82d8827f2ce409f8183029a2b4456f81a7034206a40ff8ae115a62bb45778add010e19d4574806106ba0eac3d24675827e)) (q (ReplayFast.packedGroup 6 0x2cc0f38aeb06ca398c30f86770e3a2b8456f8e5f04122bc40d38ad683cf02cc0ee8ad5030e09040328aef0ade194c03e806906b237fc57681e700fe0d8c27183ad074e2bc45738dd10c3a2b846e986c089c7090403287a281670904577808b0166004457382e30772138c57583591cde1af46d78bb71c69138e04580b115cd12960ee8ad5000a12042438aed094a022c0438ae715a60eec2238478894b077456a818714ee077456a848915d6121c57684810ca62bbc56b81c1094a2b945b983bf06ca348421684df85ca100a252c3a909b61e7a1e2c3bd04b23a1a137c3a90672361a0e8caf1077a2b9c1e18aed1cfa0b54045806703fe0e940e88adb047e21dc6b740ad95ba15bc32983c107722bc457381f90392074456b80ad15b509561ae8061011609141d2896312322d0c01c82dd1a35080e3b983bf15ba394c16e8ae300820b8c573820315d60d6c3ca856f15dd080e5b9876915c61e740208ae715de1dcc56e856f0f2902be3298007000a36ac0578df083df194c38341ed95a2064c70a411797262b4a089c00500da181c33b807d01ae38641318add15e2194c13740bb83162e8a057c1411665004e5318ad8800f001c57288d715d209e40098ad9000e2b941008ad1022602bc56a818703dd02be0038ae500262b64734802b004e02bc57880bb15da349c56e81dd14a639e45a340af95d2001c572801315b2137c13c820115a2044c057818715aa077427240138026096c56d80890226095456e865304022b44031826115c2064c3538d8501fa045c56a8ab70e1a371c1018a52822f0774529801304aa2b74329820115a20984570819304b62b6c04480c301762bb408980fd156e1984599401380262b4c08b811500620f1457481ed14a6001c4fc8ae4878b13ac57841ed800e07b457242b7877638da05dc2b715b208045688195000e2b94089877315ba2b7c329820303fa0f145298ad7007e01e430480bb12321ab426688b2878b080c577834b14a50ade13c820115a206540038ae5022607be73c80af894a36941934013802607bc578820115a2021c0038ae50226009c015800504b209e405780d71d0e03e45298ad515d205341d487c8815f07bc578820115a20634043800715ca018c08983a5077a18845738ae90d5a0b5473e83208027080456880af00262b641488ae105722b7a057c00715ca235c56e8653015d07be13c800715ca0ed40098ad909be0804568818d010e018c089861f0c423564356873b00320c9a009c031002607bc3298add04a709540fc41ef802607bc1008ad1031a021c0038ae50226094c5788adf04062bbc52984d30be1094e009803119cd07be0038ae500620ed46738af083871774658401380262bba057c20115a2021c0c680fd0226360a009c00715ca235c13c84cd04022b440c68087000e2b940898adf040617c4529400784022b44031811303de004c0038ad909da2bc457780af15a6021c0c682790c3e19dc3b9826f15b902be08a81170385001e003820115a20a440578ae115be061c105c2c115a902be1008ad1000e0a445708adf015e05a615f8adc815f02bc529801303de133408980330ca605a41e08d21066e031c70e41698ca6004c1008ad1000e0a44570861315e102be003820115a2094c00a81ef0026080456881dd15aa061c57481ff099a2b7c105820915ba2b5c57787d11cbe021c5788ad309d2138c69b4013815e294c003820115a205a4009825395c20a4400ac01515b1004e0578a53074a009c01580050026035c1328e6515e1004e03f801303e32ba41d58aec82d302bc52981dd15aa07bc266820115a207c40a78dc715d6082c10182091cca2b7456c8ad715d205a457840af874a001c1008ad1004e00ac0188005015e05347328ad515e22c7456c829115c2099474080d6815f094c05783a500661952129c0fd016e08046478ad083df00cc0f78e528177044c05d8adb011224620f7c20115a2044c07e8033006203541d283bf07720f040fc8aed15ce2ba45788ad9032a022c0ff8ab706622b4419b81f10cea294a003c20115a2044c07e8007074a0efc1dc8aed15ce2ba40ca808b03fe360a003c033000e34820f3c1dd0026053c56a400784020cdc0f78d1d0c0a079c529800715b2094c56e82b716660d8438a8ae2856f194c6f8425384a6399415b400783ce294c0f78d1d0c0a18d46ac8337022607a40038add015e094a0f3c1ef0c6e1b0c19b802b03ba0d8c1b28ad515d22b8c57584890ad618cc56e825303ce39d2003c3370226001c03c41e98b8a001e00381e883df0cdc1008ad1006600143c28ae10e6e02ac05b8195030e06345768ad515a6077408a811714a60f1456c8e5303de0abc59884ef89de2bc20f7c25315ba044c01980051ca6133415781ef15e2198c2b686c30d260f642a184811b511cde3c28ae1066e0804568811301fa00cc013802b027207c47298a53099a2ccc0a6845715aa2b8c5748aef171201040ff855b0e6d1e1619b820115a2044c07e8033004e064c09c8e53099a07c45298b33029a115c56a8ae315d22bbc2ad804103fe094c39bc2ad15ba2b642b784ed123215ec3c242ad818e1cca0f8c1dd06ca07c456a425384022b44031811300660ab412a825704a62b645708adb0326022439b82790d4d0ab61008ad1022603f4013802b000a035c74380d901f2) (ReplayFast.packedGroup 6 0x3a2a003c005047e2b6c1228af1048214e456c4005805202fc00280070ab62cc2003c015000e002607d8028800f001405b820115a200a406c801514a603e45748ad5000e053456c8adf057e298c570400791ae2b9400a8a5307560eb45768af109da080a002c00504022b4400a8a53002200241008ad1031a2b4c002800717250026002800915b2004c0078add0052036400a8a5300c235e401c8041007e02b45714013800e021c08b4009800a0054529820115a20024008cadf029a082a004c00504022b4401480d9002a294c0308a43001217fc30280130c9e2b540c3881d0dd2021c0c040098052036400a8a5300ea0024001801080270b0456f400980520804568818715aa2cc40ca8aed01b2005452980091be22b8c734835b15ca2dcc575401180222b741008ad1002a2cf45294011800a0afc56f400f84022b4401480f915aa061c57480d9018a005452980610dd235e42ff80411be20194571834509b100161008ad10052036400a8a5315c2064c0028add01f22b540a680131646001601480d9002a294c030820115a22b840c9800f0d4e36bc37485ff018a0044571800515b20a44531873303d22ba42668073038a1a44572400584022b445708193002a294c030802901b2003c37485ff00222b8c0028039007e02b656b81c90052030c05f80bd002a294c00381f9099a00dc53582dd15ce2b943988aee800b08045688ae10326005452980610052036400786e90bfe001c0028d791d222b540568b30802300545298041018d003e570820115a200a405f80070112022c001801115b62b9c0078ad703962dc457180c70bfe35cc37c8b3f15b1031e01480d9002a294c0038005034e01d459881c0801f00a40078ad516620054529800301b22bbc2b7835d162e01e2007c01514a6003c1008ad1005203640a6872e815f124415b40ad802a294c01480d90ed201e2032c35b1d1900a60648ae5005201941df887715d901960648ae5002a294c014820115a2064c5708113000a0634569808f00de06545768dd109dd00a6574811301922b9401480ad15b2090400a8a530ca60194571804106a22464063808b09cd01960e88adb0122044c0648ae500de00a40568ad904820054529865300c2001416e80650d4e022c57383b901ae097c57880af099a031c0f3c337066902be0568ad9048e1eca032c0c915ca02bc69080af022603245728029015a2b6432983b915ce022c19884cd00ca397457041d195d2044c0648ae5005202b456c8241002a294c329806101122d1435384cd1b56069c57182dd015e1e2c6a78af0815f0054529802915d236ac0d38ae301922b9419b8361015d069e02083511cd901960898029015a2b641208653000e0014032873282272ba40d38aed005202b456c82410ca600545298201022607b457080c915ca01bc1d683a715e22b9c0498dd08227044c0f841a787562ba2089c0c915ca2dcc5718ae9002a294c05b80c915ca00a40568ad9074e0d4457381ef0f3903265748029015a2b64120801514a6194c1a283a91cf20f22056c02904ce005452980ad04c62bc457480c918b62b92064c0c9015a00a4574825b15b608f4329801514a62bbc1ae81d103ee2b5c3238112819302b41318af100522ba42b683ad04b62b6c044826115c208f4064806d0ca600545298007000a0cdc0e88ad7039239ac5728aef034e2bb410184cd02822b440c9865e834f00545298061000e065c16c86e900721ae40d341d1807e08c4134807882270724014801514a602b412d8adb04c62bc406a80c900da001c573851902260cb4571805f006e0b741708ae50a560d2c26981f713a502b6574806d0052099c0028aef00fa035c0f380ad15ca2a6c0e881f883cf00545298aef0052194c003800503f62b9427683bf07722bc45768ae703ea05040f3825483f7133400a8a5300522a6c57883bd0aa22b9c70386ab0cee383432c8ada83cf065456841dd80820d443ca402980522b720e2c3451cd900a60148aee83833a4456a40298f7200a403e800509aa136c5788ae5005b09646484029802a294c014806d00de09e456c8ae506962b7c1028ad7038200fc03c85ff0d4635cc71a80b9064900a60ee8af100fa00545298005038a00a456c84f5049e00b471080d715b609e412b8089165e2b846d781e704022b440c982911cca0ab20f3c01514a60d5c1af8ae315d62dcc7328b9d15d900a60e281dd15e201f40028e1900522b940fd8ad704f2079a014c3a5000e0efc195832915d22bb40ff80390052346a0ffc01514a62ba41ae856903fe39b430386090dee1b0c28983d90b6e1204241843315d507160e287b883cf0054529834b007e0e941e341c583ba2bc400a8a53000a093c0168e2115b609e45978d730bfe071457283b503cd071600a8a53178200545298df100f201041008ae316660b741b0832e805b093c00a8a53074a09e40f38ae515d215a401681c515b62d940e08ad683cf0d2c1e441dd80fa0054529800504b22ba406b81ff074a0f041de83c315ca2b9c5768e0701161aac6cb8d5907c200fc56b81fb15b22e745978e5115c1069e01b82dd05c62b8c573834f1afd02ce12286a6802b39cc00a8ae880cb0a4472d4015802a001c0028e5b0482194c57781dd15aa061c0328ae507520d0c6d64065894a077456a818704820194577856f0ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x16742e6868115f2247a3bdc82b04f224823bac9790b3a224c406890712ce04745e8477385da046c62943299c0a0ca21f1cca3165a32b41f18c988ca710ec32947698ed21dcc1c6838b16491dce64a8391164d1da65948ca7071e325a3b1c5e318ba17823acc2e903ea30ea3a8c213041e03dc040427184ea09c23a7c1bb09351c6e07980a6803b007438d40bf803a02fa048c01d01211be600e86f88657007419540c7803a031a004c01d00111d2e00e8b70805300740144271803a09c215ac01d05691d2600e8bbc8e8f00746964579803a15e22a5c01d0a951d0e00e8d2683d300740f445d5803a17523a0c01d1c411cc600e8b768e53007456245c5803a2e2222fc01d08bd0fce00e8dd084e7007413940d7803a035a01bc01d006d0ba600e8ce484bb39241f94205803a16cc10582b4825b08ac5b1825d0bc1033602c8c2e80df1d7c134406d88f60a92035c58f05d21bac61540699bb22a5c59b40278a9e1bea00ecc69003a1cc43b4401d80d601b400e802702561d3c0348205042501ae3db80cd00de01a4394806b0e821d1c3a48bfd0e8609f43a4801d004e04ac5ee874b0f7d01ae3db8729025a0b2c00e802702561dfc03580690ec61dd4039811d0b890816096820505921eb2399c2d105e504b63ba875118d204b4037806906da1d1c203873317fe1df2096cc690ea201b403487c3080e04b23a8cc690ef61e1c13e875900de01a41b6873318fa1e823a5c751108e1d2a2e2c84d0b8a1dca3c2c1030f090c861d483208f171af46cb87988f0b10dc0b3477380d601a44268a6f029629823b4c7c318d11cee3408752815702ac03b4737831606ca399c42301991cc621480cc8e5f0c1c56144fb895e153c27d472b8b4e140c13447298b521dfa13bc277001d13ae2758ac914be335229cc25d0a7113ae4eb84eb157d1c6e66f83fb06551c561c687048e1b1c340bd817916cd1c36002817716251c1e1cd82928df3023c5d546f781320012378c2dd06c6031469046eb88860eec174428d851a04ea05dc48701750ed61da83248a870eb4122856d0a851b5e1d3838d07aa22dc04f40bf99ca100a059c0bf01651b1e2f0847e8d570eb42b683d885df126c0cf8492852f12a417782968d272c5468084c88d23106c42b468b99d2289a33ac9650d1a281a338c3fd025d19b61de8d6c827b03b41a7813c87c7137c1f18136812302445ba4663810e338205dc3a701d602ec69a4661834605ba2ddcb4d0b750c5e02983168cbf045c3f28123100d19664c188130826266a03ac03d01c6054c03a4655811208fc353465389ca388c3cc4635938221644e28417142d18ce1cf879b0735187e1de87808c3b108c586840507d204aa309ce110b261c6a308c1a502e517c62cd8afa8ba30ef41c145c5829e297221fc43f0fd622f408e894085df154c177459f84fa359a2c3c9051122048c4b445839142048c4c74113822620fc09187fe8a8b160c2a287fa8b07047408f89148ad7143c62f455f8abe223408f811d127d157e42587e70246202215fc11d057e1624612455b96d6358c5d445458a8a228c09087d88a8b048c08e881e849309341248c38850f25b414345398b22165c4444519822236da289c5a90b4a267206ec18501b908c60c2823089df0ecc19244ed81d6395a275c3431c9903960728df089cf0eb454c43b181a20ec2272c3af0f95138e1c5829489bf0ea45cd43c581260f1226cc0db1bc512ee01d8dfa894b052c3d5447d82ee1e32227c0691ac110462d08ce287630acc1d8440d852210421f0c2dd09bd0f2619a839e878f157c10a432f81e21112196c59b0b42254205bc447016d0cae02d86c681bb03744024329825604bc02e8a66813708cc04d431f84be148431e430b867a396217bc1970ba22bca0f7c58d0b2a07ba173c6f10b1e3502170c5330ae10b661b7869106d90afe2cf8d5a855b109453f4105820a113a152c54f05dd0a5e294852304be158a148ccd7104e104c4df414d980e2eb40a68a8e84c309840fc4279823a3162135c5a904d3166c395426587520f5a12dc04705e636fc04e425583b61bac33d85870975093e5a68696848f061c0d9423182a61f1a105c5b308de15642ef420385ce3482100c6d70402047c09188028403211408e893883ff12dc03d87b105ed07ee084817483ef04240cc817483e3015405241ef85ce0cc2007c00f147607bc2868507147107be51d8a3d096a28ec51f4035806a08a4117825f0f7507b602380dd02f218440b341e99a7212b434582a517e50746253830a839315142ba41c58b0629420e0c0f30429060608e8c2482d3166c2038728804b00cc012812a822f045c08f81211115045e45c811d1279044e08988b1023a24d2089c11f0242220a05fc0bf082610644f740c9812601b41318be4818f024c1dd8b6e817f285c20689f48173066468840b38166216205bc1a5193502ce0598cb3108102ce205883c815b182c2ff86710e0a37ec1e7826a80e709f433640658606101201cc1ab08f900a61328b7e802b03a40594013809e0a5a008c0eb063d003e4e589d5139e276a004c05914d5001e2048b82800b001456c8773002a001c004400595be00141268ae1048205a2003c005005203e456e823f15b60914578824115b202e400a8a53000e3a3c2ff4007805203e456e800715ca00141208ad91cee) (q (ReplayFast.packedGroup 6 0x328c19c8cac826b1ecc1c280d3026a1eda1c9c5b704d6196218cc30308650976054825c8623317c13485a918aa106440942cb85da166c39682690dda16042d484b913290a160548c5e84bb144c13441d184d202a612e828503a202a43ff82a198ca20bc49941d18152212c054884c822721d428187de8153074408985090a0602a4142825d08461eac24685b70b361ffc30e8acb119a26ac176830318b210044f187270e220f741f286d50d6e28b43dd839519e10746089850901520a1412e84230f56166c03e87ff0c3a1734340899508022f9c25882e903ae0d8c0fa821304220b2c24d4113891a0a1412e80a90ebe1ffc1508844815302a4089850303a2262c1008c5883a3140c63a88190b3e1f82089c48d02262634424811718b1044e246875f015207442f6841310d6044c43741d1891a1d7c3e2881a822709f42cd8c770bd902a618c80a9115e104c3ee40a9825e0c64188825d17aa07440548393076e316412e831117aa0744054812f104a0c641c983b7080e0a142cd87e3023a1f5469d88310e5a1ce413d8be703ae30cc1768493148211541b98531022611ac3f543b7902225f4471811d0ded0e4e0918413000a31641db4319862209745ea81d101520c64580880711290c660978bb106322b3c1db800486332ec4091883e83a3078c0e84311904a14243ae8311104a14243e143118bf2123459d881c851327cc2098856850b0a146328310850b0a2440f850304ba0f9c18c87bf060e0e4c142889c87270c1c1c98a6713ce101c08d8bb1159e20621f3c31904ba0a2418384a7098e075c3cf83e68633207c28488c30632207c28487cd0efe269a18cc81f0a12210c5d885091676205a144c2890996319a144c31905121f2420589828513225c40a881f0a061a3414489868d1b2ec434688108f7f0c1c5ea87bf1a61207e246894d103e210243ac8d109fe233a426c48d12990e4e2cd82850e2222744d4898111d626c44d186b70725212e284894687270dcc1c94845891a2662421cb01113521062468841091a2ec4580881a90832c0444f483f960220423f3c9ad09fe26ca142c59b0b9a2c0413e8681080e1f9c142482f9c6617b218cc5b701662c02144c2890816264a144c59b06320a2417681d71866265a412c48d133225342cd85cd0d02316408b88c71aea2122150c2a104f2231a150c27d0b3621bc43384a105411dfe3bf8c58903f12343c6448f835e123a40ac48d102a207c2848b3b1049207e2468815103d20b63e68a12904b269c4c4890d0d1a226a40fc48d1c8d12c603e858f09620ba240ec98d0a12262240acce90a121d5a407c30307452036184805b08090bee095803705f602fa404c953081624da2d3c5a90b4e26aa401c4ff10a51fee2f682918b4e0a423e4c8150826261a3dcc9af09fe26d23bdc9a909fe269a3acc3030f7e355a3abc8750f71112e27a8bdf0895132e2db80b28897112c2c78c34887b06e43e443b78eae203a17bc3b705ed0c7602d80368623318c2f642a1863a33da144c1230e5a2ecc13d8288852316a44cb425d90060a8412e82910b361cb4200827b0b262fd45f34291852225d2150c31109fe0a4412e859b139a25e413e82a1063b0f74200431185220c444bd88ab04fa309408e882c8523097418882910ff6141c443859b11ba10f4497809909960d4c1ac831c8997141c3ac443d8a0e143426589568523141c287831114460974188829109961dec283859b06a6106c1ac87e1107210f43f9477b86222cec283889d1032106c5d844cb861a132a148c3110a1a141c50d425d852209722bac8ab0a0622b212ec3110ef615d4188850704ba103c20d884490070c443bdc48d0ff515d659d8311180a25ea12ec507062215d412e87599676243a12ec50706222cec4c5841104ba075c63845758a0e14344d58b0112ad0c462cd85cd0d02200c188857503ae2022188c5750ef61dd42538c3306220c0448f8759080120265f3891e900725d42bac5750a1e1a4428785751c8d1d6603e858f0eb113e627c8a5714d22aba3d1cced15420d2c64e45758ef61e8c24582ed094e30b42cd857508360d643f88833087a1f722bac5750a5a200c53847a39012106c3d14809967614344ca477b8ef6202448e897304fa24744538c25023a2092404c48d0ef6143c4f9477b9a1220243bd891e90132034246850f081e2022406c40f0ef71dec403c41103ae201a404cb3b1221201e4038c3286330c64091890a900f0bb412e477b8eea143c2868a1d196e0a443bd480584b20852401c1d710050e0e2e380a10aaa0e0a401c59b0822252c2f685810bfa245c10e88d88fff0c1c21183e68ff71fec2818c608ff72494283895e87cf01f43e583e707fd1f9e0eb87ca8fcb108c58687cb07cf0f9c3ecc3e9095b12b40f180368fa3043468047cb898e164c1ff47c988da125a206c40d0bd91f1e5d387d48f8738a44f842a385460a4c1b747bf8f3a30623ddc9e1146d1ee642f840b10851ede59b83bb0f670f9470f47b19a0236d41b747ad818231ea3d5c30906de013c20247a3904e143442947a19c6624ca3cfc40708211cd639a8a188f0f0f943c3474f8e9e035a3cac3c304b2035a3c6ca150832215a3c3cc0f1b011dfe08e885e8efb06bc725455387a210f22a8c5510aa6035a3bdc5130bd9147610e851c8eeb209c3ba88a90ef6) (ReplayFast.packedGroup 6 0x2a40e485b705162f9c08e874485970b14284884c846b016c108ccef0255032e10882cb0196142427f80a900de075c17d81f5046a229217dc8d303922352065c2cb019601ba165c211111e0b2c28481f511150b2e135887c858b01bc0eb84e08423169403781d7042202a46e48cf30e3212845da894a84232e84284806f03ae2fdc2cd8211149e22740e4889e8423221c0e4888a838b180403d409998be02643b985f08133166c7138581169d01ce6328e2680df1a3404c806f00e6084465b882d0ea61a04409859b1a7617b437185850b5207141db8c2485471dd420a871684ab169c5e141c5838a24b2108c68d00de0264102c82d0b4e17b20fac63f01510266037807303ea081465b87e103ea01bc63184070d1a383c3ba82a30422106440a8659013220ca102c0730d1a0814054850909fe18fc3f388ff148e257a102c1f50d1a081420c845c840b081403782119c2e2092102c1f500de318a0fac07300de1a3462f80a90a1218fc3af831080e71a340398a210bea01bc34680731059071644281c50efa20020e2c85f11962ec44a94073840a02a427f850900e607d434681c50392240a0e2c4ff0f72291c480407380de01cc10280a90a12071410881c90f1908462cd872d04f613fc284868d042238e44d98be911fd08462cd872d04f61c9c67585b9080e01bc34685770a5a174c22a83290422106422c885c842323043bd886115f22552102cc7f00e601bc39a407398be02a428484ff0bea07d410289b711aa01cc439420581521a340e487b910da01cc46941f592ca07244b041c580de1a3424681c503ea081428487570eba0952102cce9022e09520fac583038b01bc246868d038a07d4284880909ed07d667482ca838b1a343d089131842251a0c0c5a704d101be246868d00de08140c081c50a06143c3ba84231436251c4ca807d0b361cb413d8af70802046c1f48405061212c417d836303ea08441628212838b1a3450e4181838a1424463899904fa060452387f4859717d44b24205891a1a340378289040a1d7412a8946840b1234037868d0512142408b8255038901b6278820500d9095656785f910390716284894c80df1a34377806f091a0714418868d0be2046c5e38407059507163af894d179219ec12a881e80df1a3403781c507262f1a0e2c75d0be224dc4008413038920c6632826880df1234037409983b6026458c481390ce233c4ac8af9135911763fe87f11026214c5fd885485d30c3417442f784a20bda056c03b01590d5e075845c83ff0b4c0ff429781aa0a5a01fc357007d07b60c281ec86530ca452546ef997e09a2270c4e104d112fe37784be8edb39043b646d781c21b5a417c46907021a22349ccdf0d25209613588e88a9706e42a54135804a04d22c1c26b18fe160c2f8468d903629c434646918d22270a40fc8df10f623b457c87f4903719ac05448198b8e1c0c11480d50f01179e275836b0ee908be2f3822e8bfb153c2e343e39a2e178204bc09707c517862ab855501ad087610e8baf050217f2152c057151907562d9854f004e17841528c8c825b07540964817856634f2102cafd08d634640dd8204854b0eec15246598fba106446045ad933616b4512433f8cb20cfa40accc711e5086e6378b85177e313c552821b1925204656180a887630ec430b43eb88ea05b41f5465f8846019418184230cbd1f2e01180a285b3336416c47af860e1f2a2efc3bd0bbd1d6e29485230aae185a131c75b0f5d07e60fc826104c5179e114864301a203542ab86c70bcd068e0b981a3034a178a403c5d91aee148a270c5810fa1127e24f84e08fff26b428189aa8e731f0c59a44f38b66153c279437393b226f41b989c686230c442f644f3895e149421c84f286231e34416850906210a263e185090511156e1448a268967156c39c8a6c86fb35541294035896600d41be47eb955a33141a28cbc8fcb27f45024253842e094c10947b793be1eda3f1c4fd10e11f86284878c8fbf134c51247d18b3a368a1bec37d0a511f361b382148f930d9c1d147c5984628aa3dfc2ab0fd11eee61383451839156e2ad815316911dfe3dd877f06be0d4c1ac8ab08f771dfc3dd8355069a2b223ddcab506b63332323c39b0c8e13aa3bfc77f0f760d3c1a88acc8f772b1c1ab8cdc8f6f276c4de83d113911ce66b18a7a8ce71ce43dd44db837615421d0c7b7151d0ba61ff83a105d10546625815117591356339891901b62ca2269c4d309aa136c65244d3988a134c62847bb993e293455147b7988a1e8e1a28c488f3f097c114477f999e332c1ae8ab28a9706ec2a544f9818603440de4005807a00ec00244eb89f213aa39cca5515420d0454e47118a0a2192376c3cd13d51b566528c5109b632d21cac7a307291ade18387e4867f0cfc1868c6d0746015c05180c5070e34c2355c41b10a50c66525831913cd07160e28bc284c7098c2f040cb83ae032a346c29104d10b2e16584048cbf305c24d4659861a279a2bfc3e519f22cda08bc65f022e2122298c2911785149e07686aa8137036c04d43e781d60f9a1eec0eb07b90fee1fd87d0898f068c0b940ad81c202b20ffc3a71ca9006e030801a807f00fc0ff41c58afe071225cc3c31b29102e2cd852680e716a403940e981d23a12008c18b00210f9e1d48d9a87bb062c70543b7902e047444d43959932))) (q (ReplayFast.packedGroup 6 0x12ec2b78b10800300046248c4d090e301c07a80f90429003638882fb0e0900066268001188a01d458d8079180e03d4008800d188d004607a8a8f0076004462483ab0e221e5c07c8c3d01ea2a3c042806718920eac38880d9018a03041c48391063a310c61c82df047e0e1428b80df1b3237846ea876f03222eb45498bea81bf08cc11f806704422aa40df8c290e96115c06f8191032a2fac0878bac80f302140338c4907561c4406c818b00f20d5c35380bb151e03dc05a8c3c80f3004462483ab0e2201e454780f7187a08fc61c84630d7a1aec6cb860d08921e6462344499892030c290831d152a18f4614431d87120e4433682df188501e60c58c4907561c4406c80c501761af436d83d507120e341c88c47188601e43c040bb80e206b438880c1090900460338c4907561c4406c8c51063a30f407c8c070022311c16a838d07aa02ec35e86bb08921ac429e401198a20c7461e80f7151e03e460380670e223124060801108ca1c8c35e84859b5619d2232c31d187a03e4603818b18920eac38880d9018a14dc29d85831886112435e86db07aa11941c484370f0111263888d9709dd0046603808518921c4406080110bfe1a5a18ec08500ce31241d5871101b2091429386b90dd2198c0ca86fa816b15bc627407581e603bc10a4001989231341d5800100ea311c17180b5163603bc0798a8f187a091411f846318a230e435e866d1b560e6431040b5989a31241d58711016a183c30a8dab0d86118c61e80f901ee301c54784d901ca054c5b640b5989a000403a8c4705c602f405a8a8f01ee03d461e8c07048a08fc6288c390cda14841c489e5152a2a446148b6d1c0a072c18e40b5816a31241d5871101b2121461e80f9180e11245b6815302fa18c426c44858e22118c35e84579b5612ea224c075188e02d462483ab0e2203640628c0701ca17fc30286090db2193c36183d507b20e241c8847b188610dc232853b0f3a115c62882af18961124242817917d5039603887110182039426c407598920eac38880c100061af435d8dab0d62183403a8c3d01e603e407b8b1b180e2a3c1c68a910cb21362072c61b029901d63888c490486310403a8b1b01ca310c25d86f1151d039658784370876131c5f540758e2203bc0788a8f180e039403a814d1bb62db2310c1a71885000e3888c4901b20f541c68b1b01e6012c61e4001989231341d5871100022c6c07780f301e230f40258a8f00c2301c62483ab0e22036435c80030cc605342b2ca9717d5000e03086bd0d7236ac008800300ed118e388804b189100066248c4d07561c4406c808500022eb403181950dd2188435c86e107aa0e241c68c4708f601e621b84628003312462683ab0e22036406280c3017a000460380f50aca2a3c61e803b00f21824361804b9cde313a006ca8f007631241d58711140100060428c49189a0eac38880c300961a5400880610002003454780f7187a1c9c623838d0dae0ddc11b82330a2e30a431e8c388e4f0184547807f0669012e3888c4901b203142ff86b907aa0e441c68c43188e115c19a8c4b06c62a3c01d804a8e23312406283370e22312c1a683411886362c622471b96da1c5e3768c468e2331240628711189e0d3c22b8c428e2331246228343189d1c366ea8185030e1bee5f58a9717590d7e1af8c4e8ddb05e45f5810915751b8e5e68a95046630a418f8c388dbb05340a98ddf16d91a5e5478c070ceb19d426c46598cb20532344ca9116d91a1e6038a8f0ceb05340a986598c362db2319c4471aed17e61fe8d008bef17dc49184fd124117de285850512ad008e0118df88b3b16742fb834b06862a1a2fbcc1b06ba2a0a29ec53d06ed10d62b483d6800f10d400345f583ae17c62cd85cd180209a213cc279123d05fe08e81af02fd09e6454897504f2209a2f7c1d70d19177e1a280048b73379c2494005800a01da2cec7bb151516162cc8d13022a1d2a14bc1cb03c9028605082970c2d160e1c88d0304dd037e06f86548aef0e9c1c5872484cb0ce413240ed81da33d41c48292876735ec35183b310161cf22acc04100ee280c0718c0a8a1b12440ae844c89ef0d741a18aa689e32d9c5438149174912c63de84b1068a1f4a198c3330662031436e43e187c20cc2270c117087e14cc10044b18e1a2f8c38685f716b112860618cc888d31e7434442179b721c6c5f7821688bb12a461641ef83de334426144598e2220aa20cc1e51afa30321f0c02507c10ede23b87c5076e18d42198cda880311a41bc810487d303141bd8632876f1edc51986ed13b50b2e0ed859d05950e4e2a88524861337f46f842fb9b9e12ea165c72d0d0e1f42144c0c70bbd032e23985590df501ce03980cb015218fc2798308819701cc054850d0a12032c25a828905960bec514828900e6142425a80cb0a1a02a416582fb0f1a17d2184c4ff0a120c244d942fb8eea07243ac42cb80e602a427f850907260bec24682ca872701cc284848d0bdd0c2627f850919a6291c47f42cb8cea28d2144c0cb00e6143425a82890cbe1dd2144c073015213fc284828905f612344b289b70b3e281a144c48d00e612d4655871905121a5a04cc761056901ce165809900e50b2e4188e170faa2c2c3f68c7511c50b1634a8d34819712d406582cb058a142403781d70612166c396827b06232f9c4cc43098e76) (q (ReplayFast.packedGroup 6 0xc54780ef163600040068c07009631246cf86510d8602b402282dd05be3114623838d07cd02b66248009001a301c000804b0912000c54780ef163603dc61e80ad038d012e0c48187188214645d6404581de2c6c00085910b2e02f4022804318522db4085844e8013003460380010b2a1644060814f0a222eb2001c00d180e3124060807102ae06d45d681870012312c244804b0c0a182432786c30636000c62380b503822c6a05ac17d0169000e62483a7000500e61188bea8013003460381b5175a061c038815700c2000462480d916e631141d480bb01e630f401c8dab0caa30e40e980e90116021c6238beb022a0022074c00100e200346038b73188a02ec0798c3d00c206d45d6818718920ea406c8157007236ac32a8c390b2e03a4620801518a214e433084b881d301c40068c0716e6311405d80f3187a31241d4815700c203a42ff804a836b00040888ddc82af003400085950b220304288814c801b00042ca8591018a030407a8a8f001a310c0ab8511175a05440a48df709222db41fe8453085d055e0068c43017a03140618731187a030422f8b1b01ea2a3c00085910b2e1c4462484d90bfe36cc0ab8389071a311c16f863318f22fac28b80ad0e2605ec5b6810b00ba00dc19581d318522aa461c40df846e037a0abc71109b21804306800101862f3454a80df846630a461c81cd0451003605e80c501861cc461e80c108be2c6c07a8a8f000216442cb8711189203641c880df17d6003416d8bcd02f608dc5b68c290216016c1958d81059e12d43da400d8182030c062845f163603d454780bd0e6230f400085950b2214445d6814916da003411b86191851003662483910019037e06080c3018a117c58d8c49072202f43988c3d01ea2a3c38880ad0e0a2f3430581570d2a124469480b7086e037a0abca9702a102b600085910b2e030c11980ac81bf2c3c62340ad9bda30e2025ca8f00731c446f940118002004407a8039180d00460008a8f0292004201cc14700232db408585f8800301d405680bd018a000406180df180e1cc461e804b151e00e462587111892055c26c8bcd0c1208dc11986c3185230e4660863d18a2148400881b1874e311a056c0bd018a000406180df180e1cc461e804b151e021403084550e22312406c8a4907120e341c88c4718860b7c6c986330a2e2fac0568c51075a09142b6815709b217fc35786e90a8214fc0c785d682af012c5478039189605440ab81b516d902b61c4800118920e34623839118860b7c3198beb1b26145c05e80c50186037c6038731187a012c547831d187208fc11981b1044636cc05641b58182186a0d8c29b02b30af462040df80962a3c01d8039189600043888c49091204fc0ac86010c0a1824306864f0d8603745f580df188606c41c4838d044106c63888c4901b20304548809d07aa2db41d3871681bf012c5478039189600ec388813f0c121b0c300860d1892122400080c107222a242bb8a910e3502d63768b6c809700e462580010e22312406c80c101de03d458d8c070912012c6218391016a05f40bc8b6d17d61bb40fd8c47086e0e9c1628b0e816b03bc58d8c490096310c1c88039189603d4603848901ee30f438880d91512185436180b507b5012e02586f11889012e0778b1b01ea301c01c8c4b0002312406c804b1886037c1c4838d188e0b7c6f38633086e2fac0bc81850362059c07e81031bba2eb20d8c4891c7e19240da40df98920ea407a8c070072312c000871107ce1af435d8d970d62183469580ef163603d46038a9116da0364060809d040605e421b807983f62faa025c0f5180e03bc58d8c4907220f9c35e8d970f4d00e60008c4901b201e46228067075200e458d804b01ee03d461e8c0701be310c1c8804703623104627856f04ca1af435d8d970d621834137820309a610dc0e141b181ea301c07b8c3d010a1c4462480d90486062405a8cf481bf012c1b380f7187a1c446248c4f0ade15f44e1404b80722c6c6248079188a0ea400080c5018602f454780bb180e1cc461e801100722a3c58d871108ae0e240008039163631241c68c470722310c6c980bd018a030c03c8c450176301c3988c3d0e221af402583d11bee2f143e689c28097312403c8c4507521c4402540bb96362a3c01d8c4907521c4406c81ad0176037c307864d0d661af40ee8c4303620f5406e8389071a0abe5f582219bd2311a0d8cc4901b21204694843704060e34623844717d605e40c281b0840703640608a91013a139438d41dd89b203c62ff80e58d46137a01cc0010e2203bc0788a8f180e037c6f98c49000201e462280f1180e03cc61e83a90e22036406285ff0c0e182435786770d8603941ec8481189e1c7462080390b9e177462884d30a8503960798c3d016a312206fcc070dba2a3a03cc07900eb01d458d4079818a00046278b7318861c4462480d9072201e461e80f901ee2a3c07280fb18a2037c3ce8c89188e17646bf856719fd03ee1d6843481bf310c6248391012a313c000871101b20abc06f8c47073a0e9c1ea84810f5a114c2a780a913b9039660386bd0d7636ac30680e50d11037e1d186ea80f300045b98c4318920e4404a80c5189e1c44133856f00f20d9454780fb0022124468681dd075a311c628879d08860aba03cc1630406270c274857a80231c4462480d9189e) (ReplayFast.packedGroup 6 0xe5a027c5c50429007e3208bac8013007c0278bad0012310c547805102a1007e0018c07003e067c626819917d6034c0278bad0012310c58d8001028a014c0408c4b066e0d8c0a58c4516da04bc1818b370f02311c1c68652803f013c5d6801f0012310c58d8003180e01e4625815102962a3c5b68da7189e0cdc1b180b90586310205ccc4500fa02d403180e1010a064c05c8c4d0e863144269865b1b2e0ed205ccc4501c2021424180b9078a311c1c68e2e81733144269856905ed01e600080091886013c5d68045151e01460a4867116d9013e0018641180d007e0048c430006301c0008215028a014c6258cc9041e007c5d6814b16da0fec095812f00620c1c20c404799d2172c513401f8012310c10a8001199230f4627856f0006301c0a28c4b003e0c1c02385cb0afa1a2a023c3071a0e15f42ad401f8006301c0cd8009188608540008cc906c631141d48c3d189e15bc1078053003e2c6c07081bd090239bc36086771b820a5c61c402b81c222d404e401f80020cdc6644009801200361a78c4e80132c6c1c8804705da0024027800d00a2024c623839d05a60bcc1f6802b003e1dc4098812116d901461338a8f00c20e4402380e10006301c52480b5034e1e5c3008dab090218343828e1b0586060c6208e83019e08e2006c009151e2c6c350800c809f00245478c3d1636115c1c8860f0d661af43828a9509ce08cc6148c511872072c18f825f0456311c28b829480132c6c1c880470012007c028804f18522db462784b7017601e461e8a950eaa183c00c85c280f30e440238003180e02d403c80b9188a1a741b282f907e2312a05dcc4f096e0e440238003180e000466480b50172195c34e8b0701760be205cc39101c2000c603860f0d7a2a241ea817b090202e45f540798722011c16880bd05e901c66438bac801300040408b1b0722011c0708c4f00f2081c61484b7001231442b480fb0d7a365c34e86f506160be428a8c4508260d9462540098006301c627807d0002020403c80b51636081c614800917d612dc0388391008e29243a18c4d0182195c34e8b0705f2006416883ed03be3114090836516da0ac43d840c18722038430786bd15120f540bd8d3b090618e40ad40b5875a0eac62887431899002603e8003180e066400483a504e100260018c070332313c25b8391008e038405a80090902386a05dc0190242077a05ac003180e06641768001037a120430e83d502661af45b6869d023e0be203ccc4f16360bb40018c07000230f4107856f00f22fac0cc81bd0c3a04cc2be811716d9027e62682e3074618ca03cc56f072203840018c07000201e409e83db07ae311c24083ab189a13e406340798722011c07086bd0d761a743068a89013e05ec1198b6d187204bc14b83ed096a0be2001c00100062a3c03c8bad029e051c6258b6d002601140278c45188631241688339075203ac6278bdb17d6040c05a8b1b02f20e440048a89015a07b406084870c2a0f7c61e86c3027902d603c8bad028e2db40018a8f009e00040a78c4b008a310c6248013188a0ce45ed8beb0752061c03180bb016a030603c8bad028e2db40018a8f0002053c6258045188631240098c4505a2313c1038c29160e02f60728698817700041c480a4816b021c6278c3d041e15bc0768243047e31043378c38815b0e4412d4079952e000c547853516da05546258dd900eb00041e5802101020d946228c49075203ac19b804518862fac5b68177189a121c004804b9b722c6a022c36700a61d441038cc8801b182425d400380e206b40a98b6d0a6a0532000c0c1001a011458d80ef0d0e011458d80ef151e03cc61e8003189a00346038c490e22036402580011871012e030818b075619546d58df280030004061804a808b000c626800d180e312424383ab0e22036403a83d50d7e193c1ee80ad16da00346038045018205e403c407598920e4403a8c42815b31240018c4d001a301c24383ab0e220364021817d0012310c03a8cb9013901d60228c49018a0e241c68781188d003600080c50182030c22f80f9163630f406f800c8097074c114400d801a183c06080c3018a117c58d80f5151e00ec0228c4901b204dc38a809f1886311c1c48780801b012c5b680c10186031422f8b1b01ea2a3c00087111b5613640a4800d1759012e0228003189a07dc5f581910002012c0e680c10186031422f8b1b010a03d4547803b01f230f46248003189a0eac38884d5047e08a461c404b8182030c062845f1636021407a8a8f007603e461e8c49000631341d5871101b230a425d84d5046e1804122823f0c1a314461c8715013e0c746234045800600042cb844d000203040b7400d8222321a004c39119722a22001c0010e220034603804b0006310c0048a8f02ae01043e780750006310c388800d0012055c54785590bfe1a546038001189203040bc80b517d6311c08a8175002310dc5874009801a301c00080c101de2c6c0228003188631240778b1b072203dc61e8001001a301c02587111512182c30a8e3f0d86139c62880090a3219840e18bad0f0a2faa004c0f7001a0b32001c00d180e000c547805301de2c6c0048c4b015a0d9c07b80010e220b3428c8bad00221f6a056c17902fa2fac5b683fd026500260018a8f01de2c6c000800d180e0304004804582f205bc5f540098012)))) (q (q (ReplayFast.packedGroup 6 0x310c00182db151e004c5b6813b1896005c1f68143188a0d94004842c82872a2430781419b2e137a056c0ff02021bea00bca890c1e189c0708043015a005c093413b9512183c31380e107e22bd400b80ac826f0d8c19a41338126004c5b680430006136407b838908f618cc04dc43701362faa06ec3a900262db4021834100560e34623838901c2000c24484ed0d7e193c0d980dd03162fac3198c4c82630004022411580061c8c1d9801f180d04461b08334821b187c40c410b80262db40be848701d903e6042801316da000c00080ff032a2adc52c823d0c5e1be43068a91180d026e0098b6d02f604042ff86011c7e18340b3801316da05ec0008191031e313462083bb0baa171404d40bb81fe119c39e40098002002405d80f380a603e205dc00905ba1204624801316da000c547803d01ce02ec69080d3074a313c1ae89d1005902ee6248a8f01ce004c5b6803d0902000c000833706c201dc62785ff0c0a182403e8d7b0c9e1b0c05d802d074a0eb406b880518a100b603e800107b239bc2b48c3d005a314205dcc4b0902004c5b68075189a1264252819b175901d60098b6d000606a40cf81a5175a301c5f58177048d00262408c4900262db40018c4301e601d40c180bb151e280c07386050c9e00241d58c4d092206946038beb02ee06ca004cc4f000631245478a030c121b0c24083510e4a39bc1c48391187a002458d40bb81a600043d2407581e6310c2408c4900ea124462683ab01762a3c1b2843105520cc205dc00300020d4450180e7020e182462386c301261e7439283d90712313c05d8bde80eb03cc6218c4900262db40018c0700ea2a3c50185ff1af636345408bac80eb004c1b28335021a2eb40858a97077e01d2086cc431892311c1c5848100262db4001818714fa1c1c58d410b86ca32a2083ca031bfa15da07ac3bf0f3a1d9c2238e2508fd03ce0098b6d1886312c1f88003107902ee2b4855118a100ee1b780f28027004c05d803b175a197424d40b981be312a01dc03b188602ec62580b901bf0d4c62740b981722fac05d8c4b002612040018c730c6e1b4c20e83ed025d02e60b08b1f017612640094041808204fa01dcc49007604bc1f68c450176312c1a083a9002612040018279083a341c18386cd189e1a8c05c832480bb0eec6bb878307122c6c07083d480770174000810b189203d458d803b01be0b7405d8c4b00261204001835b09b21824361810707120e346238093077211ec5ef810d1c9e04446288569189d04462408001189e39bc61e8259087a035a086c00107560eb46268c5108da15447294107800602ec625835b09b2182436186050c9e180430680db002612041ea83ab075a0e9c6268c51188e2e3c04986e317d630f406e80b5180d03d605d8c4b0006312407a8a8f01ce0d6c184810c81eb017400080f881bf017400984810006000407e810702122eb45f5818d01be2c6c0f88c4901ea04ec31b86c3021a0204547410d989200040f880bb1896004c24080e706b6040a07ac003066e0d8c54780e701e9037e0838bad02122fac00180df066e0d8c5478da109b1037e0838bad02122fac0c680fd0176312c0098481000604ec6c28d1d0c9a181406e8c071b4e2a3c1af84d881770454098810d0176310c1fe82dd0792191205dcc49021a0454000801302222a3c05d83a701bd04c60008d4a822b00040098111151e1204622810d18920e841d480e70176310c1fe811507120f5406186bc822b02ec62180e7002612040018001088a191458d82df09b2311c304838d09a1043608680128177004c24080030176280c6fe872482233554086c423025d042e07c8a8e82070e241cc81b107a903b606d800309b203b43028c4d0c9e1cda04dcc39013630f207cc363010103de26c80db053901ee547800300f503d61c48399188e0e9c0a140ed81d6000c01d84d90c021814306864f013a2c8406e8389055d033e0758003061100461df80b7034a311c0088478802b000400a824318a20fcc62040c3951e000c69740bb80020e240674013825e000c6248013189602ec06c88290186311407682dd1892004c62580bb0906371462640ed81da2a3c6248013189602ec0618c451886299c07480f38006280c30486c30aee037a076c0bb0002355206cc359189d030e0098c4b18920d0413c80bb8026312c624800300020364076830701760d8c06180f30912120c6038c4d033e06f2079c85f00e6218a061cd050b92030c16c84688177313c0098c49000620cc42883d110ae172c42c80bb157a02a2077c837107613fc41c40ed989631240018c4314ce0da423d8c47071620d4074c4890906301c4f48c4c81b3004c18187ab00f1004e1f68c4907f20ff462180d90712004c60f8a8e81cb039445d886881cb13fc3f140138026000c073804114061804304869b0d861ccc17982f9188a0b3c1698c47189e024c3ce80fb096e314461482b109d20caa06fc335188d004e000833906a231140098a8e81b30ff46218c490006000441980cf872207c458d40c3800611dc6508c4c818302a451240bd868e313a05dc8550173200c42c4079825e04ac08683fe8007000c6244009854a084a001c0790012000c60381b91b722a3c6dd8c2f16da00840a48141175901e60048db90006301c00081bd03362eb40048a8f029236ec5b640518492) (q (ReplayFast.packedGroup 6 0x14843e5822a80bb0ce41d482d100ce03ac02486e90d4e33d46b586230d32365c09282f504de0764542405780be013e0268c49000a310c19c83a9002e301c0758389189a121c1ea81410d79012e0268c49000a310c19c83a9002e301c075838900262db400183bb06f23134025818b090e06cc1ea81770d722fac1d98bd3175901360268c49002e301c015801316da007c0278c4508f60cd43b5843706ca2fac1188a8e809f013c1498a8e809f31240028c43000603c4501404d802e301c62480eb000631340c58487036e012e0028c430056000c3268dab14062a3c02580b11889012e0028c430282193200fc00518860cdc19c83351889005e0028c430126000c0008c49002e2a3c03080e7140617fc71f804b003e31141dc82e3189e19045d6804d01ae031c37c8183033a31345f58bb918820eac331825104920a9c628852102d610dc1c3404d8006024c6248017003e31141dc8641175a00146218a8f140636ac0688c49151e039c0308001009e31040c98215016a1d047418c38803f013400f405387122a32026c3a90056012c00180051886005c5478a030bfe35ec6d580e700c2000439e8c4d092202dc0638beb047a021c0c686a68097004c5b680fd01fe01c200bc04b00262db400b805280730cf4627401780560a3c5d680af189a06540098b6d01fe018c04280051886012400180011892038400b83ab188a0ee419a86f9066e0d9411e8d4d00f5005e19c83a90e7a18dc3568d9c800b00ac0098b6d000600e458d8111188a312400b80e102fa05ec6038beb028a2a3c1d080050bfe0a3c5d683b3015e313201cc05900020e64052402b80262db401c8b1b00ba0e646218c49080a0e240158beb02020004051801316da312c1f88049069a000c0268057151e30a450186010d36189417c812903b61fba02ec03916360004053402b8106312401c8b1b06e236e454780e7005500e60098b6d007200ec603403980262db401c805397d605ec00b403986e2014c01c8c4d088e2a3c625805d188a0d241dd80db18921cfc686809b175901761b88053007231340cf8a8f00ba2fac223817280bb0b8c0098b6d02f6079c099405380ba04dc62183b9012a004c5b68c49002e0e440bd8beb00a62eb404f80e1075603e202ecc4b188a31241a08c451896004c5b680031892005c070817b17d6014c5d6809b056e3134241805c8137004c5b6800309020174041cc4d00bf111c308405d81fe0ea40ca83b3051a02ec35c86cd07b235a420f40538e7e124c685404780262db401dc17d002d00e654780db005500b61df82e3070e145c23d83890126004c5b68001066a199419b802d00ea06940cf81ab0c9219445f58c0718821b0c0bb8dd7189230e45e583d5075a3142016c4af01ae11fc1c987291a7900ae6258c4700262db4547803d00c2000c624835b09060eac03b8e4f0bfe181435186d1005a00ac621833b00763112016c6d90d460eac2418c4700060ee41de8c4518a215a41da84dd0a660c8420f85370b7a118416b8663088100ae6258c4909062a3c1ad83ab0006004c5b6803d00ee182436183d5071217fc6bd84a5175a1814368809300c200043c08437149600ac06b823d0cc62fac087802d062631ac3a5868d083d00b65478c4b18920d6c0098b6d000600f403b85ff1af612945d6802b0c121b0c24183ab06da00b4627402b80262db40cd81a10072301a00ccc830899005e0098b6d015a005c624801316da010c001805d1896014c16f808300322a3c07b84d907121804312812707da00ac109805f06da0c52015c01316da010c0018c49002e017462580530106006454784d90c02189409383ed0bfe38fc07b838905be024c1dc8bdf08f6084c6c784c1042a10dc0098b6d00022e5c06b8183095a1de40b68bea8033005c02981371892005c02e8c4b00a6020c0098b6d0086000c01583890032049c311862b1c7e1b4c0238c4d09061072023c2df00262db43198de717d610dc23e8779180e063c0ac40199892123402e8053002e0b7c015838907da011c627831700262db462583ef003215a42b78c51187a0ef41c282070cd500666248c450752005c02e8c4b00a6020c16f8093091a03840098b6d0086000c0008a4907b2037435e86bb180e365c31386cf1b320c941908125083e133426984cf09ae006405483bd0bd600a467b85171872310413f82490449011e1f68c4b09020f44023402b989231141d4805d1896014c04180e100262db40218001013a00ac30786151b2e1b0c1ea83e70906301c6268325018e313c2b784d304b230f2041c34103ce3112029c05d18963124070801316da010c0018c47071a02743078627024e036400b800300262db40218c491896311c1c68083151e014c1f680950f52311416e83631605020e1ad80f680bb3124070801316da010c0018131151e01746238b05164101760988a8f080e005c62480e100262db402180950006044462283a10bbe03dc2ff86010c1235ec71f86250d86049c0768c0701060174626873d003d0176009800301c202540888c450bbe182436183a905be024c248805d016e026a041cc070712044462282df0126101c00083d1022a31340418c4f077637dc63c819f0bc213ec22987de81db31240098b6d002e0bb408580ed189a120405b8c0308fa2faa098c131002f3124621800d1892) (ReplayFast.packedGroup 6 0x2c0048c07000a311c045800300020d846248c4f1886039c5018107071601f416987b50bfe182425b86950d8630a42718b0f027a03ec28b8437187a314462b863b078200a46268c4108b60142008cc49189e0034547835d04f10036005800101e600346258c4900160014623801316da000c621804905a60d341c583f105e61e4434c869f086e1a5436884e30a2e313c0548421090203a2006cc4900160024603800500060d940a2879318861da41ce800d1045002e0048c070c8200540088bad000a311c622801b0f32007c31786b109ca10dc0058c4d08762fac0048c0703320cdc0ba80211a3d002e6228005188e0b541d78bad0022006c193801f0c5e1ac41bb851709ca10dc26680150012301c000819f0016024461c802b188200b43088bea805b0024603801316da000c14d816504da2c6a015c3c30bba33ea005cc45000a311c16a83af175a004400d800b064d007e0028c47188a2eb4008801b05aa0ebc193801316da03fc00180010e7a31cc7158c4d17d6310404783f30015006e0098b6d01fe001462382d5075e000c00086a50d521ac468e83770e7a31cc7158517189a2fac620808f07e6057c0b8858b0bb604b200acbad188a0014623801316da000c547803d074200543cc40118022312200ac6a90d5a347430480ab14b100461c48005188e0024603838d07162c6c1978c42801300040238b1b00121e6c6214009808e2c6c0048c49090e00146238003020e2a3c17687068017134c6274009800a311c00483a7189100260048c4b00160cdc62680111886373400a40118012312c06f800b801631440088c41031200246258c4d000a311c045801316da000400f8a8f007a038c09f801b0c0a0924327809100ea1224624401f8002011c2f98b1a8017002c0238b1a8037018400d4015817a3112005c009189a002c00a8c48801700446208251031200246258005188e022c0098b6d00162a3c030803d01c6006e6a6813e8017002c6218011188209440048c4b189a007c622806718920014623808b000203ac244801b16d1007e1b18dcc801700246258005188e004c5b683f1003e018c0058bad005600b41c58c48805b001462382d300262db4024800305e61a6434f86950c520dd4093843702ee2f4c5f5402b801202e200fc0091896037c0048c4b0022310400f80eb1891007e0028c4701160624128801f151e0b4c0098b6d07e20124353869d05e60e241c782931635007e030835501c6353402040118012312c0028c4700262db400180011892011c075848916360044547803d020e0d6c09f8c430c12006e02c86c302060292008c009189631240008c4d008e2c6c04683f318a200540758489002231140028c4705aa313c2b48a9f1b2e1af42764011800202341f98c510356001462383bf0022035c394823d04ae30e461e85270ada1b040ff86df188614fc16e83631a1d00566258337069a0d046218dcd18890046002800103d606ac394815e801300446268009188a005401c8c42802b313400080110012311402287a3151d0046001801316da313400d8a8f007a038c03b86090d8617fc71f8d7b1b5600440028c47001231141d78067011631240238b1b00b2007c5d680ff030e04e43748015034a06ac5f58c41054e180a00fcc4d0022011c58d805918920024622800300262db400d8a8f007a038c03b85ff0c121b0c6d581a9002a06142b24015811a001462383af05aa1a8c191806701160004374823d002a035c61e83c318a214dc02983d6803700040228011800a311c0048c45075e0b540088c4300361aec00f832300ce022c62480eb071635fc3868567099a004c5b68049000a311c11e853718a20f0c2b085170eea12d43c7401f802200146238009188a0b54352801b80262db40248005188e312434d838b05ea12d43ba4011803600440098b6d0036310c0248337000a311c0048c4505aa0ebc001848108523124075838b07aa1af46cb869d189e09bc17a84cd096a0e6c077401b866e00146238009188a0b541d7806700262db4001800106ce31245478c4f01d600f403b807d018617fc351832309a60fcc62081891d0630e404881a503522fac5d681771bc900460048c43000a311c624838b01d60cdc6228c4f06d600445f581a5002e099435e86bb1b2e1ac41378b0f09a610dc642401780fa00042b78569187a1e54628401180fa00146238c49071603ac0098b6d00920b541d780670116000408081770f1604f407d8011187a3144614825907e62d2c25b8c410d321e3c12585e90a2e30e40df822a80230014623813d040e30f2004c005188e022c0098b6d00062dcc621804905a6312407583a70716002419b8365151e313c0838a030f6a12042ff8609096e38fc34a86c318520ddc008813d0a2e2fac61e8c57020206143018deb0036087c61c400980262dcc1df8d2105ca005c2018008802f058c1548432800b004c5b68017180e001401d8b1a800b01346248017180e00b462684870756001462280eb071200ac00f833507aa0d940678a8e805b00146228017180e3124075802b00262db419a804b066e0d943ce8beb151e08c421b89e5005a120471284768097069407a4005802e301c0268c490712004c5b680051886000c524805717d6021c080818502ee0174027804b0126000411e80d703563104128824918a2))) (q (q (ReplayFast.packedGroup 6 0xb1c0b98d8d004e0c3417f830f060a03340978081003e046401b803d03c207cc106403d83760e7c0638492804f132469983a2803b00142c684c3000a005403e82ff060a00741868003095a007c097849500ee184408c401d8d1a001200ac0150b1a009c0028003003a1a32013c0050b1a29d42db8433000a16dc2c78e11016618b200ec75b07620bac1c1401580b218b2007c0470bc90016039808d0006003c00e848d000a153c2aa85570b4e005403e82ef0e9d001600e848d00e60234002806f03ae01b465f8056800b007403e8073197e1234046800f000616dc1f484f3002a126c17784930e8e1b1c2c78683058e001409787c3170500562e78337007a16dc2038423000a00541fa86cb0d921a0438f896f1c72170200ac5b700290076039808d003a0724102401d811a000c0ea80730b4e16dc2cd872d04d209ec0298e390ffe2be4089401580aa2f0a007c00f004e01f400e80150af9007603e800f004e00742a5857b0586179200ec497004d003e00e85b7001e01cc0c04027803a009c02d85b704ed016e039801d05460952013c073003a169c13485b701522f14007401d80e613cc02f4003800607d400e85470a92016a00ec003004e11d4239807d0af1000e042811b003a000c2db808b06320012045c085003a01cc65f806f03ae16dc00280570b661e1a042c02708aa00740018073197e20b42df87190e3e19ec3738085011625bc69f8884804f0234039801d0006009c102405d8622253202dc0590a6100fe0e8859b0b02168c2d48c6500ba25ac04888e4803b007400185b7085e007402d812f003a02545cc803f0151016e00e805b012b000c265405b850a002431f82010e56045a01fc0090ff500763468c0f148a0f9400185b7007e292c5338e110602130400e8e1f025604d4194805b07d60e042ec85db04e2171c16684f90c2d00fe20380030b6e00fc21940678962019c4104093880e0ba42044087918a25244cb827d184a047442a4083984a162452d4019810612cc2ce835d06860064532404f810e2e2a022c91b126100f6508803d008a013a048c27f0439013e4ae8d43141d011650681f5011d00f650889431a8a00f44a187751a8a271c196804f12ed00f65088045007a1a340eb81e1012217c201ec32d134a024c01e89f719162162049c1d713760cb433e403d807a1eba048c0a9102212a43ad8305021901165088045145e284404880a90a0613cc516409184d62682022c073134a09f447d81db17d21f0433f8679144a1bfc34285b309e628c402289ba811f330c1344043990230545c18b2b0482010c0be8b7880af166c02b40638a0209e202dcb5b00b6018c09780230e91018e09783070412130418683fd0092016c095802519be168c31a848d03fa018c2d9808f0e0213a419a8dc50a46112c2f683b6811f0c1c13c4063860e018c13c4049811e012404786710915023e163849a811b02a404440498236075c02484070ce204bc561805b02560424012857f16b61adc1f08209091a13ac4e1808d1022317a046ca2513b20dcc493852f09461bf428d4049825e2d6c35b8209186e0c3402482788113016462f40878f121ddc04380890cd1022e3fe86671041021614389448107098c27840578b9a09a4340805717ce38e203dc5250ba214a203cc8f900e623d203bc6411bb2125203ac4bf17d101c620b83d3091d00463fc8011112a048443e40678f7e1f5a031c70119a21dfa030cda708050176054805c80b301cc0548059105a1a340eb85f118c5016603980a900b209e420d86ab0ffa17d4346405980b201cc02fc0a90ddd016602c802980521a3202ec5f11295016602c80730f850166054868d0bea1e8202bc7e70a121ffa02ac7e513f627fa029c0e510d621942848a2480a30c3419f861300b60132027c72d0d1a09ec2fd404d80f21012025c2910b59012619b8646808f163440340458a3a0a0414f4031806236f446640318a0214144674013872a09e2002c55f00e61d72001cafd08d6000c68c81b90e8e004c0dd8005020a035c5cf85e30bca03242a6855704b2097c2c78d9102c2057401880210066028c1c28493008a1a3c0f282c70f920832022cd1f08620cfc00782c70435010628185071385000e68c80cb01a6031406a846b080204140538381077a0ee45f88289092608b42f2858f0a1a0b041618031004209840018d1f078d000e1e3836706d6025c00180c0807b109c4a78427007a1cb413d88c915f2266a01ec427007a216201fc03b18bd00f60b4803b00e6214a01dc307102100e63cf8818805b10a453f402b893a0f944f3800b06fd00a618388470846016c03c401f8b5e10c200dc587051500660a38a72802f0d2c13c401588de11c41394013837606e440b820b01ad004608f811d121100363f584f719760d2c5554009902e0022005c05517b5002625385fd0c2e1312002ca971bb20062001c00d16a21b52000c009180e000c1c48001188631240028c47071a0cbc58d4003800600345478011066e004c5b6803d1892039c03b86090d86001462383a7189e002c6258009180e0f541eb8483189a067c00b400180220cdc0098b6d001a2a3c01e8003038a004c5b6800b18960fc4001800d151e001462382d3002200f419b8c4f007e30a4000869b05e60e241c78be11635002e008833700262db40068a8f007a) (ReplayFast.packedGroup 6 0x3614c80028017000c14c80130016123447b400b8006004c53f8427001a16c466883fd055a159c00a8d43061a16bc0078017193a002c00881451b6200ea00bc7fd0fe61fdc2d08016802b000c53f8427055a23d4015801b11e5004e00185b114fe00341fe8427055a004c2468015061a002c00c801f128a011400e401f823a2304017801d807232b200cc94d023a231a00ac0130006123453f84270b6200341fe82ed055a002c00a8019023a25142fb801a80330064460801b805e32b200ac0150032233c44f80751115005608e894c80271234001800d00260c3453f84270ffa16c417680151862214a00ac01510ce018c435401580561162009c0030ffa168400682ed055a12343ee885710a2154c419400f91de007400a88fc801b000c53f8427053216c46a184530b1e1634006800f059a130c201870b046a008c1be400f8006350c2c78a7f084e09d401380031a8616342c785b10532100c2618023046a094a006c0031a86163c14c85b114fe109c1568d25066601840094005800a29fa001c00f004a000c08e800c802f007c17040118022005c01a8aa0802300cc55240018022000400d8c59001d00360068c24802300b415685b105320004097800b970a002c5bd8cd116fa00d45c0400b80622e02000c0010016004471d87fc802300040108d45091a10fc00882ab0b4216c410085ab09c23522010c0010041002e005882080030ab4000802480772eec0a38c128073007c043403789fa021a019c033195900d61a1827880670d1413c4031869e09e2017c3d304f100ae28582788053123c36283f6804f3554201400d84fe09f4006401d879a09e2000c001003900960008858804300042af401b8002266a007c001129d0036000897080072324000c01b001a003c211800305de0002001cb610035000600d8001001a003c211807d0d6e000c037880d0422292c02685b903ca073c14b8e130a560232007c01b001a003c01d872f0111006e15080210d1a075c39d801a804301cc39c401b97ce370c00d40038006003200cc03104f1002e2a288a3024221fa001c2e70006166c00c8bd50076002c02584070c95006632f800f0005002e18183ff00ca01342c987648007002c001865f10b2009450b400f80e620b459a400b804e0064000800b17aa0c0c4f3811b0f660dc400780208033002c5ea80270606279c1f287b306e2097450f8079097a0082005c00b1b720062005ccfd101e0f9418189e7001611443ce85e700fe352a013c30300550066181801906d500964a788c902fe26e2010c94b12b6238428f401d929e04744644019860638b2006c025001a081c1048b571c7a000438582cc801b009401085b7011a12a401984ab03c600346fa804900522b0a006c5b700421234012802f011a00cc25580010142078c5f780350952345c0eb82790a260cd401b801d07ca20bc034800d0b8e14b400c85850b6a009c01c819909b500e6259850f0e420172013c7fd1042093c2dd850f10e500665258b3708aa37dc584801909621fa2006c33517de09e40e58439063e190c01384f5058e16d400c858500ce003200ec4a9003900de05f89e7039601ea014c27907fa19cc01481ee806b009413c841b0ffa17d413c848d0a1e1a42019c9c1091a00940eb8279082215ac4a6402f804211740288407061a204461b85308053348427483b90e05009e5b2861708721282012c68d004301cc4ca85a904f21aac2f6401f8a0a09e200ec07b0072089c30b4015879e09e2002c4070105000e010801f003a0014012800114221694001832d1a761cb4387871904f61ad40138279011e02a4408881b09520bb418282fd03ae01ec10c801504722f9c2b7888316aa24aa013c50f17ae103c1358984803b001446d88e710f2167c4784005804a0004508801f004e001413c803b18fd00162d2850f0052001400e402988162512013c025005209e44c8801f0a1e00940028942804b01cc50540218006283a00ec99f082a2f0a001ca7f000610944a1899113da322c4274003803a09e44a18991141222fc4278003003f1234506401d94fe109c4a189ed080e22fc15f884e802b2264473823b12fd003e5ec89b8801314cc2d5872d1a9232ac2b885d30de61c240cb849f0ae6093402740078242020a002c5ef16a5000e57c86e500e100060028015000a1a3400281e1003a00d40028d17000e1f6400e800509521d6c1bd80091a2e003c1488001013200140f1800f09521a4c013875a8003000c00e8005001e12a40f18a75045e0024148869303f21d6c31f85b7012610ac00f8399004a0af415d82b900022e9c0214007800a007400784a90b320a0c66f893b00421d6c0048291000e009e26180050006003c11785c70bba12a400e8a750c7e00242db8399004a11c41f181bb1a2900960d185b70b361d8c049842b157234ec5e18719008215d45eb88d0800f000c007822f000a007425485990506337c49d8a7500421d6c1bd8d170b6e178c15a876104ea024c215801f07320ae43e38006803f2b0c002401d801e0014001868d003a12a43ad806b0eda344c1178382803b001400ac68d03ae00fa007c0050b4616dc007802f0066009463681e90819003e00280150006003c1c1808c801f001400a868d0006185c53c81cb0f3e0acc0074015800a00542c6800300fa00740dc81bb0592)) (q (ReplayFast.packedGroup 3 0x350c2c6800b025e29d43f882170dee20ca000c00b107a002c457800300160044000848d13de00140978013001a168453f8407023a06bc5c28b5f1a4a13e42b18aff170d00462298002800b002c24689f3091a215c001800d02420012006c48d0006002c499800d1252003c0168945129a0f4400882ed05e2251c561894b0026021c2978d43053216bc2ae8cae80232534001800f0ffa00b44a2800b1266003449483d114fe101c0148880801b00340078947060a0042009c5b1000500460018d430b1a130a006c48d129a0044006888100060aa43fe800b025e047c01b8b848023002c499400f8006002c53f80010859) (ReplayFast.packedGroup 1 0x182990006003453f84070002001c00280010026004400685a1010e216c3ee874d0246002c42984fd05960022005c003001a000400787dd0246))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25400 : (runProg 6 (evenMask 217) (s25400,get4 s25400 0) p25400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h94 h96 h104 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s25400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4793 u76 76) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1002 84),Z5780,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7383 u104 104),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3352⟩,⟨⟨(R Z189 u76 76),(R (R (R (R Z4943 u43 43) u78 78) u90 90) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 Z1248 57),(R Z6783 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,(R Z7693 u28 28),Z2454,Z2454⟩,Z3570⟩,⟨⟨(R u1 Z392 1),(R Z5306 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1746,Z6923,Z1746,Z1746⟩,Z2669,Z3818⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5459 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1911,(R (R Z7132 u28 28) u104 104),Z1911,Z1911⟩,(R u57 Z2939 57),(R (R (R Z4336 u43 43) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4817 u43 43) u76 76) u93 93) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R (R Z5806 u43 43) u107 107),Z1046,Z1046⟩,⟨Z2268,Z7476,Z2268,Z2268⟩,Z3390⟩,⟨⟨Z271,(R (R Z4965 u78 78) u91 91),Z271,Z271⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6843 u28 28) u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z7751 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3641⟩,⟨⟨Z456,(R Z5357 u90 90),Z456,Z456⟩,⟨(R Z1787 u43 43),Z6976,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2761,Z3864⟩,⟨⟨(R u71 Z742 71),(R Z5482 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7192 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u62 (R u57 Z2972 57) 62),Z4582⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4861 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),Z6005,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7588 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3446⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5022 u43 43) u78 78) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u96 Z1638 96),(R Z6869 u104 104),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2596,Z7784,Z2596,Z2596⟩,Z3694⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5381 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1823,(R Z7043 u28 28),Z1823,Z1823⟩,Z2849,(R (R Z3982 u76 76) u86 86)⟩,⟨⟨(R u1 Z814 1),(R (R Z5673 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2022 71),Z7259,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3097 u28 28) u64 64),Z4640⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4884 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),Z6733,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2422 u43 43),Z7622,(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3505⟩,⟨⟨(R u7 Z338 7),(R (R Z5206 u86 86) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1695 65),Z6892,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2635,Z3757⟩,⟨⟨Z611,(R Z5411 u90 90),Z611,Z611⟩,⟨Z1846,Z7073,Z1846,Z1846⟩,Z2874,(R Z4082 u78 78)⟩,⟨⟨(R u84 Z894 84),Z5738,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u57 Z2091 57),Z7301,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4746 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4797 u76 76) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1010 84),(R (R Z5789 u43 43) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2253,Z7417,Z2253,Z2253⟩,Z3359⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4948 u78 78) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1312 u28 28),Z6789,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2472,(R Z7713 u104 104),Z2472,Z2472⟩,Z3606⟩,⟨⟨(R u65 Z418 65),(R (R Z5317 u90 90) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1753,Z6928,Z1753,Z1753⟩,Z2677,Z3827⟩,⟨⟨(R u7 Z713 7),(R Z5467 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1924,Z7139,Z1924,Z1924⟩,(R u57 Z2947 57),(R (R (R Z4387 u43 43) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4842 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5815 u43 43) u107 107),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2285,(R Z7491 u28 28),Z2285,Z2285⟩,Z3417⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z4993 u43 43) u78 78) u107 107),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1565,Z6850,Z1565,Z1565⟩,⟨(R u121 Z2538 121),(R Z7756 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3647⟩,⟨⟨Z464,(R (R (R Z5364 u43 43) u90 90) u107 107),Z464,Z464⟩,⟨Z1797,(R (R Z6996 u28 28) u104 104),Z1797,Z1797⟩,(R (R Z2770 u118 118) u125 125),Z3874⟩,⟨⟨(R u71 Z749 71),(R Z5489 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1984 7),(R Z7200 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3022 57),(R (R Z4592 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4865 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R Z6409 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2339,(R (R Z7592 u28 28) u104 104),Z2339,Z2339⟩,Z3469⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5027 u43 43) u78 78) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z6876 u104 104) u116 116),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7801 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3713⟩,⟨⟨Z548,(R (R (R Z5385 u43 43) u90 90) u107 107),Z548,Z548⟩,⟨Z1827,(R Z7051 u116 116),Z1827,Z1827⟩,Z2856,(R Z4002 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5691,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2036,(R Z7276 u116 116),Z2036,Z2036⟩,(R (R Z3121 u116 116) u122 122),Z4660⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4892 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z6743 u104 104),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2429,(R Z7646 u28 28),Z2429,Z2429⟩,Z3521⟩,⟨⟨(R u7 Z342 7),(R (R Z5215 u86 86) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1703 65),(R Z6896 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2656,Z3763⟩,⟨⟨Z623,(R (R Z5421 u91 91) u93 93),Z623,Z623⟩,⟨(R (R Z1865 u104 104) u116 116),Z7078,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z2884,(R Z4108 u78 78)⟩,⟨⟨(R Z938 u20 20),Z5745,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2119 121),Z7314,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3317,(R (R Z4750 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4803 u76 76) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5795 u43 43) u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2257,(R Z7447 u28 28),Z2257,Z2257⟩,Z3376⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4952 u78 78) u91 91) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1358,Z6811,Z1358,Z1358⟩,⟨Z2487,(R Z7735 u28 28),Z2487,Z2487⟩,Z3611⟩,⟨⟨(R u65 Z427 65),(R (R Z5324 u90 90) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1758,Z6940,Z1758,Z1758⟩,(R Z2689 u20 20),Z3839⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5473 u43 43) u91 91) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1937,(R Z7158 u104 104),Z1937,Z1937⟩,(R u121 Z2957 121),(R (R Z4520 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4849 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z5833,Z1077,Z1077⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7525 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3425⟩,⟨⟨(R u7 Z309 7),(R Z5013 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1579,(R Z6858 u104 104),Z1579,Z1579⟩,⟨(R u121 Z2548 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5370 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1815 u107 107),Z7003,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2827,Z3878⟩,⟨⟨(R Z779 u32 32),(R Z5499 u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u7 Z1992 7),Z7224,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3046 121),(R (R Z4602 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4869 u43 43) u76 76) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z6577,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7596 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3475⟩,⟨⟨(R u71 Z330 71),(R Z5048 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1663 1),Z6884,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2617,(R Z7823 u104 104),Z2617,Z2617⟩,Z3729⟩,⟨⟨Z555,(R Z5395 u90 90),Z555,Z555⟩,⟨Z1831,Z7057,Z1831,Z1831⟩,Z2863,(R Z4026 u76 76)⟩,⟨⟨(R u65 Z849 65),Z5696,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2044,Z7282,Z2044,Z2044⟩,Z3231,Z4724⟩⟩,⟨⟨⟨Z141,(R Z4901 u76 76),Z141,Z141⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z6754 u28 28),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2437,Z7654,Z2437,Z2437⟩,Z3545⟩,⟨⟨(R u71 Z362 71),(R Z5269 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1729,Z6900,Z1729,Z1729⟩,(R Z2660 u116 116),Z3783⟩,⟨⟨(R Z647 u78 78),(R (R Z5429 u91 91) u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1871,Z7103,Z1871,Z1871⟩,(R (R Z2899 u54 54) u64 64),(R Z4272 u90 90)⟩,⟨⟨Z943,(R (R Z5755 u43 43) u107 107),Z943,Z943⟩,⟨Z2151,Z7337,Z2151,Z2151⟩,Z3322,(R (R (R (R Z4775 u43 43) u76 76) u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4808 u76 76) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5801 u43 43) u107 107),Z1023,Z1023⟩,⟨Z2261,Z7468,Z2261,Z2261⟩,Z3384⟩,⟨⟨Z267,(R (R Z4958 u78 78) u91 91),Z267,Z267⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6832,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z7746 u28 28) u116 116),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3632⟩,⟨⟨Z436,(R (R Z5338 u90 90) u93 93),Z436,Z436⟩,⟨Z1764,(R Z6957 u116 116),Z1764,Z1764⟩,Z2735,Z3859⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5478 u43 43) u91 91) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1957,(R Z7168 u116 116),Z1957,Z1957⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4554 u43 43) u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4854 u76 76),Z35,Z35⟩,⟨(R (R Z1098 u30 30) u54 54),Z5854,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2308,(R Z7568 u28 28),Z2308,Z2308⟩,Z3433⟩,⟨⟨(R u7 Z316 7),(R Z5018 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z6864 u104 104),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R Z2581 u54 54),Z7776,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3689⟩,⟨⟨Z514,(R Z5377 u90 90),Z514,Z514⟩,⟨Z1819,(R Z7020 u116 116),Z1819,Z1819⟩,Z2833,Z3882⟩,⟨⟨(R u96 Z794 96),(R (R (R Z5557 u43 43) u93 93) u107 107),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u71 Z2016 71),(R Z7251 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3079,(R (R Z4618 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4874 u43 43) u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),Z6724,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2404,(R Z7618 u104 104),Z2404,Z2404⟩,Z3498⟩,⟨⟨Z334,(R (R (R (R Z5199 u43 43) u86 86) u90 90) u107 107),Z334,Z334⟩,⟨(R u1 Z1677 1),Z6888,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2622,(R Z7828 u116 116),Z2622,Z2622⟩,Z3750⟩,⟨⟨Z564,(R Z5405 u90 90),Z564,Z564⟩,⟨Z1835,(R Z7063 u104 104),Z1835,Z1835⟩,Z2868,(R Z4042 u76 76)⟩,⟨⟨Z873,Z5703,Z873,Z873⟩,⟨Z2055,Z7295,Z2055,Z2055⟩,Z3254,(R (R (R Z4737 u76 76) u78 78) u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4929 u78 78) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1227 84),Z6760,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2449 u107 107),Z7675,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3563⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5283 u43 43) u86 86) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1738,Z6918,Z1738,Z1738⟩,(R Z2664 u116 116),Z3800⟩,⟨⟨Z654,(R Z5448 u91 91),Z654,Z654⟩,⟨Z1899,Z7122,Z1899,Z1899⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z4288 u90 90)⟩,⟨⟨(R Z969 u91 91),Z5768,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2166,(R Z7359 u28 28),Z2166,Z2166⟩,Z3335,(R (R (R Z4784 u76 76) u90 90) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4794 u76 76) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1004 84),Z5781,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7386 u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3353⟩,⟨⟨Z194,(R (R Z4944 u78 78) u90 90),Z194,Z194⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),Z6786,(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2459,(R (R Z7695 u28 28) u116 116),Z2459,Z2459⟩,Z3579⟩,⟨⟨(R u1 Z398 1),(R Z5311 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1749,Z6925,Z1749,Z1749⟩,Z2671,Z3823⟩,⟨⟨Z705,(R (R (R Z5464 u43 43) u91 91) u107 107),Z705,Z705⟩,⟨Z1919,(R Z7133 u28 28),Z1919,Z1919⟩,(R u57 Z2940 57),(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4838 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,(R (R Z5808 u43 43) u107 107),Z1047,Z1047⟩,⟨Z2279,(R Z7477 u116 116),Z2279,Z2279⟩,Z3412⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4969 u78 78) u93 93),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6844 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩,⟨⟨Z459,(R Z5358 u90 90),Z459,Z459⟩,⟨Z1788,Z6986,Z1788,Z1788⟩,(R (R Z2766 u118 118) u125 125),Z3866⟩,⟨⟨(R u71 Z745 71),(R Z5483 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z7196,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3018,Z4584⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4862 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),Z6029,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2332,(R Z7589 u28 28),Z2332,Z2332⟩,Z3447⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5023 u43 43) u78 78) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1640 96),Z6871,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7785 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3696⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z5382 u43 43) u90 90) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1824,Z7047,Z1824,Z1824⟩,Z2850,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R Z5677 u43 43) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2023 71),Z7266,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4887 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),(R Z6738 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2423 u43 43),(R Z7624 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3506⟩,⟨⟨(R u7 Z339 7),(R (R Z5212 u86 86) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1698 65),Z6893,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2651,Z3759⟩,⟨⟨Z615,(R Z5413 u90 90),Z615,Z615⟩,⟨Z1848,Z7075,Z1848,Z1848⟩,Z2876,(R (R (R Z4086 u43 43) u78 78) u107 107)⟩,⟨⟨(R u84 Z906 84),Z5740,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u57 Z2100 57),(R Z7302 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4747 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4798 u76 76) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1013 84),(R (R Z5790 u43 43) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2254,(R Z7418 u104 104),Z2254,Z2254⟩,Z3372⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4949 u78 78) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6791 u116 116),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7716 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3608⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5318 u43 43) u90 90) u91 91) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1754,Z6934,Z1754,Z1754⟩,Z2678,Z3829⟩,⟨⟨(R u7 Z714 7),(R Z5468 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1925,Z7141,Z1925,Z1925⟩,(R (R u57 Z2948 57) u61 61),(R (R (R Z4388 u43 43) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4843 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),(R (R Z5816 u43 43) u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2289 u107 107),Z7495,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3420⟩,⟨⟨(R u7 Z304 7),(R Z4997 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1566,(R Z6851 u104 104),Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5365 u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1803,(R Z6997 u28 28),Z1803,Z1803⟩,(R Z2771 u125 125),Z3875⟩,⟨⟨(R u71 Z751 71),(R Z5494 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1986 7),Z7209,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3029 57),(R (R Z4594 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4866 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),Z6425,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7593 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R u71 Z326 71),(R Z5036 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1649 96),Z6878,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7808 u104 104),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3715⟩,⟨⟨Z550,(R (R (R Z5386 u43 43) u90 90) u107 107),Z550,Z550⟩,⟨Z1828,Z7054,Z1828,Z1828⟩,Z2859,(R Z4010 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5693,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2038,(R Z7278 u104 104),Z2038,Z2038⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),Z4668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4895 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1205 u20 20),Z6744,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2430,(R (R Z7647 u28 28) u104 104),Z2430,Z2430⟩,Z3522⟩,⟨⟨(R u7 Z343 7),(R (R Z5217 u86 86) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1704 65),Z6897,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2657,Z3776⟩,⟨⟨Z625,(R (R (R (R Z5422 u43 43) u91 91) u93 93) u107 107),Z625,Z625⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7080 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z2885,(R Z4116 u78 78)⟩,⟨⟨(R Z940 u20 20),Z5750,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2128 121),(R Z7322 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318,(R (R (R Z4768 u76 76) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5796 u43 43) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2258,(R (R Z7448 u28 28) u104 104),Z2258,Z2258⟩,Z3378⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4954 u78 78) u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1359,Z6812,Z1359,Z1359⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z7739 u28 28) u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3613⟩,⟨⟨(R u65 Z428 65),(R (R Z5326 u90 90) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1759,(R Z6941 u104 104),Z1759,Z1759⟩,(R Z2691 u20 20),Z3841⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7160,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2961 121),Z4524⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4850 u43 43) u76 76) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z5850,Z1079,Z1079⟩,⟨(R (R Z2293 u76 76) u107 107),Z7533,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3427⟩,⟨⟨(R u7 Z310 7),(R Z5015 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u96 Z1588 96),Z6859,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 Z2550 121),(R (R Z7766 u28 28) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3665⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z5373 u43 43) u90 90) u107 107),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1816 u107 107),Z7010,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2830,Z3879⟩,⟨⟨Z780,(R Z5500 u91 91),Z780,Z780⟩,⟨(R u7 Z1995 7),(R Z7228 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3055 121),(R (R Z4603 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4870 u43 43) u76 76) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),Z6713,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2347 u125 125),Z7599,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3488⟩,⟨⟨(R u71 Z331 71),(R Z5050 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1666 1),Z6885,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z7824 u104 104),Z2619,Z2619⟩,Z3732⟩,⟨⟨Z557,(R Z5397 u90 90),Z557,Z557⟩,⟨Z1832,Z7059,Z1832,Z1832⟩,Z2864,(R Z4028 u76 76)⟩,⟨⟨(R u65 Z854 65),Z5698,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2047,(R (R Z7285 u104 104) u116 116),Z2047,Z2047⟩,(R (R Z3232 u61 61) u64 64),Z4732⟩⟩,⟨⟨⟨Z156,(R Z4902 u76 76),Z156,Z156⟩,⟨(R u96 Z1217 96),Z6757,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2441,Z7667,Z2441,Z2441⟩,Z3546⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5278 u43 43) u86 86) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1734,Z6901,Z1734,Z1734⟩,(R Z2661 u116 116),Z3787⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5444 u91 91),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1879,Z7104,Z1879,Z1879⟩,(R (R Z2900 u54 54) u64 64),(R Z4274 u90 90)⟩,⟨⟨(R u84 Z944 84),(R (R Z5758 u43 43) u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z2157 u46 46),(R Z7343 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3326,(R (R Z4779 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4810 u76 76) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R (R Z5802 u43 43) u107 107),Z1025,Z1025⟩,⟨Z2262,(R Z7469 u104 104),Z2262,Z2262⟩,Z3385⟩,⟨⟨Z268,(R (R Z4960 u78 78) u91 91),Z268,Z268⟩,⟨Z1461,Z6833,Z1461,Z1461⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7748 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3633⟩,⟨⟨Z440,(R Z5352 u90 90),Z440,Z440⟩,⟨Z1768,(R Z6961 u28 28),Z1768,Z1768⟩,(R (R Z2740 u54 54) u61 61),Z3860⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5479 u43 43) u91 91) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z7173,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4556 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4857 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5855,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2310,Z7572,Z2310,Z2310⟩,Z3441⟩,⟨⟨(R u7 Z317 7),(R Z5019 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6865,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R Z2582 u54 54),(R Z7777 u104 104),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3690⟩,⟨⟨(R Z515 u43 43),(R Z5378 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1820,(R Z7022 u104 104),Z1820,Z1820⟩,Z2834,(R (R Z3939 u43 43) u107 107)⟩,⟨⟨(R u96 Z804 96),(R Z5564 u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u71 Z2018 71),(R (R Z7252 u28 28) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3092 u64 64),(R (R Z4620 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4875 u43 43) u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),Z6725,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2405,Z7619,Z2405,Z2405⟩,Z3500⟩,⟨⟨(R u7 Z335 7),(R (R Z5200 u86 86) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1680,Z6889,Z1680,Z1680⟩,⟨Z2623,(R Z7843 u104 104),Z2623,Z2623⟩,Z3753⟩,⟨⟨(R Z572 u28 28),(R Z5406 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1836,Z7064,Z1836,Z1836⟩,Z2869,(R (R Z4058 u78 78) u90 90)⟩,⟨⟨Z882,Z5705,Z882,Z882⟩,⟨Z2056,Z7296,Z2056,Z2056⟩,Z3256,(R (R Z4739 u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4934 u78 78) u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u96 Z1228 96),(R Z6762 u116 116),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2450 u107 107),(R Z7676 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3564⟩,⟨⟨(R Z386 u104 104),(R Z5290 u86 86),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1740,Z6919,Z1740,Z1740⟩,Z2665,Z3801⟩,⟨⟨Z657,(R Z5449 u91 91),Z657,Z657⟩,⟨Z1900,(R Z7129 u28 28),Z1900,Z1900⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4306 u90 90)⟩,⟨⟨(R u84 Z997 84),Z5774,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2171,Z7364,Z2171,Z2171⟩,Z3339,(R (R (R Z4785 u76 76) u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4795 u76 76) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1007 84),Z5786,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7405,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3355⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4946 u78 78) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6787,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2461,Z7699,Z2461,Z2461⟩,Z3589⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5313 u90 90) u91 91) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1750,Z6926,Z1750,Z1750⟩,Z2672,Z3824⟩,⟨⟨(R u7 Z707 7),(R Z5465 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1920,(R (R Z7135 u28 28) u116 116),Z1920,Z1920⟩,(R u57 Z2941 57),(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4839 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R (R Z5809 u43 43) u107 107),Z1049,Z1049⟩,⟨Z2280,Z7478,Z2280,Z2280⟩,Z3413⟩,⟨⟨(R Z295 u78 78),(R (R Z4976 u78 78) u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1553,(R (R Z6846 u28 28) u116 116),Z1553,Z1553⟩,⟨(R u57 Z2521 57),(R Z7753 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3644⟩,⟨⟨Z461,(R Z5360 u90 90),Z461,Z461⟩,⟨(R Z1790 u43 43),(R Z6993 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z2767 u118 118) u125 125),Z3868⟩,⟨⟨(R u71 Z746 71),(R Z5486 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1977,(R Z7197 u104 104),Z1977,Z1977⟩,(R u57 Z3019 57),Z4588⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4863 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),Z6245,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2334,(R Z7590 u28 28),Z2334,Z2334⟩,Z3454⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5024 u43 43) u78 78) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z6873,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7789 u104 104) u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3708⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z5383 u43 43) u90 90) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1825,(R Z7048 u104 104),Z1825,Z1825⟩,Z2852,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z5678 u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2032,Z7272,Z2032,Z2032⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),Z4648⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4889 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),Z6741,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2425,Z7637,Z2425,Z2425⟩,Z3517⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z5213 u43 43) u86 86) u91 91) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1700 65),Z6894,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2652,Z3760⟩,⟨⟨Z620,(R Z5416 u90 90),Z620,Z620⟩,⟨Z1853,Z7076,Z1853,Z1853⟩,Z2877,(R (R (R Z4088 u43 43) u78 78) u107 107)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5741,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u121 Z2115 121),Z7303,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4748 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4801 u76 76) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1017 84),(R (R Z5793 u43 43) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2255,Z7428,Z2255,Z2255⟩,Z3373⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4950 u78 78) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1352,Z6800,Z1352,Z1352⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7718 u104 104),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3609⟩,⟨⟨(R u65 Z422 65),(R (R Z5321 u90 90) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1755,Z6937,Z1755,Z1755⟩,Z2680,Z3830⟩,⟨⟨(R u7 Z716 7),(R Z5470 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1928,(R Z7153 u104 104),Z1928,Z1928⟩,(R u121 Z2955 121),(R (R Z4478 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4844 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z5823,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7506,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3422⟩,⟨⟨(R u7 Z305 7),(R Z4999 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1574 u32 32),(R Z6854 u116 116),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2542 121),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5367 u90 90),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1813 u107 107),(R (R Z6999 u28 28) u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2825,Z3876⟩,⟨⟨Z758,(R Z5496 u91 91),Z758,Z758⟩,⟨(R u7 Z1987 7),(R Z7217 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3033 57),(R (R Z4596 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4867 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z6469,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7594 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3471⟩,⟨⟨(R u71 Z327 71),(R Z5042 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6879 u116 116),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2613,(R (R Z7810 u104 104) u116 116),Z2613,Z2613⟩,Z3725⟩,⟨⟨Z551,(R (R (R Z5387 u43 43) u90 90) u107 107),Z551,Z551⟩,⟨Z1829,Z7055,Z1829,Z1829⟩,Z2860,(R (R (R Z4013 u43 43) u76 76) u107 107)⟩,⟨⟨(R u65 Z845 65),Z5694,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2041,Z7280,Z2041,Z2041⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z4688⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4897 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1206 u32 32),(R Z6746 u116 116),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2431,(R Z7648 u28 28),Z2431,Z2431⟩,Z3524⟩,⟨⟨(R u7 Z344 7),(R (R Z5219 u86 86) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1712,Z6898,Z1712,Z1712⟩,Z2658,Z3778⟩,⟨⟨Z638,(R (R Z5424 u91 91) u93 93),Z638,Z638⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z7097 u28 28),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z2888,(R (R (R Z4220 u43 43) u86 86) u107 107)⟩,⟨⟨(R Z941 u20 20),(R (R Z5753 u43 43) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2136,Z7326,Z2136,Z2136⟩,Z3319,(R (R (R Z4769 u76 76) u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4806 u76 76) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5799 u43 43) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2259,(R Z7449 u28 28),Z2259,Z2259⟩,Z3380⟩,⟨⟨Z247,(R (R Z4956 u78 78) u91 91),Z247,Z247⟩,⟨Z1360,Z6815,Z1360,Z1360⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7742 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3620⟩,⟨⟨(R u65 Z430 65),(R (R Z5330 u90 90) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1760,Z6942,Z1760,Z1760⟩,(R Z2692 u20 20),Z3854⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5475 u43 43) u91 91) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7162,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2962 121),Z4540⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4852 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z5851,Z1082,Z1082⟩,⟨(R Z2294 u76 76),Z7540,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3428⟩,⟨⟨(R u7 Z314 7),(R Z5016 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 Z1589 96),(R Z6861 u116 116),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2560,(R (R Z7768 u28 28) u116 116),Z2560,Z2560⟩,Z3675⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5374 u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R Z1817 u107 107),Z7016,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2831,Z3880⟩,⟨⟨(R Z782 u32 32),(R Z5502 u91 91),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u7 Z1996 7),Z7232,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3069 u91 91) u107 107),(R (R Z4608 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4871 u43 43) u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),Z6715,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2401,(R Z7613 u104 104),Z2401,Z2401⟩,Z3489⟩,⟨⟨(R u71 Z332 71),(R Z5055 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1672 1),Z6886,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R (R Z7825 u104 104) u116 116),Z2620,Z2620⟩,Z3733⟩,⟨⟨Z559,(R Z5398 u90 90),Z559,Z559⟩,⟨Z1833,Z7061,Z1833,Z1833⟩,Z2865,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5699,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2052,Z7293,Z2052,Z2052⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z4734 u76 76) u78 78) u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4921 u78 78) u86 86) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6758,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2443,(R Z7673 u104 104),Z2443,Z2443⟩,Z3547⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5279 u43 43) u86 86) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1735,Z6911,Z1735,Z1735⟩,(R Z2662 u116 116),Z3795⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5445 u43 43) u91 91) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1893,(R Z7108 u28 28),Z1893,Z1893⟩,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R Z4278 u43 43) u90 90) u107 107)⟩,⟨⟨(R u84 Z947 84),(R (R Z5759 u43 43) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2159 u46 46),Z7347,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3331,(R (R Z4781 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4811 u76 76) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R (R Z5804 u43 43) u107 107),Z1032,Z1032⟩,⟨(R Z2264 u43 43),(R Z7472 u116 116),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3386⟩,⟨⟨Z269,(R (R Z4961 u78 78) u91 91),Z269,Z269⟩,⟨Z1464,(R Z6841 u28 28),Z1464,Z1464⟩,⟨Z2507,(R (R Z7749 u28 28) u104 104),Z2507,Z2507⟩,Z3635⟩,⟨⟨Z452,(R Z5353 u90 90),Z452,Z452⟩,⟨Z1771,Z6965,Z1771,Z1771⟩,(R (R Z2741 u54 54) u61 61),Z3861⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5480 u43 43) u91 91) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7178 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u62 (R u57 Z2970 57) 62),Z4560⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4859 u43 43) u76 76) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z5860,Z1129,Z1129⟩,⟨Z2313,(R Z7578 u28 28),Z2313,Z2313⟩,Z3443⟩,⟨⟨(R u71 Z318 71),(R Z5020 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6866,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R Z2585 u54 54),(R Z7780 u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3691⟩,⟨⟨(R Z519 u43 43),(R Z5379 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1821,Z7037,Z1821,Z1821⟩,Z2838,(R (R Z3974 u76 76) u78 78)⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z5661,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u71 Z2019 71),(R Z7253 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3093 u28 28) u64 64),Z4628⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4878 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),Z6731,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2411,Z7620,Z2411,Z2411⟩,Z3501⟩,⟨⟨(R u7 Z336 7),(R (R Z5203 u86 86) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1689 65),Z6890,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2630,(R (R Z7844 u104 104) u116 116),Z2630,Z2630⟩,Z3754⟩,⟨⟨Z602,(R Z5407 u90 90),Z602,Z602⟩,⟨Z1837,Z7070,Z1837,Z1837⟩,Z2872,(R (R Z4060 u78 78) u90 90)⟩,⟨⟨(R Z887 u20 20),(R (R Z5723 u43 43) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2083,Z7298,Z2083,Z2083⟩,Z3257,(R (R (R (R Z4742 u43 43) u76 76) u78 78) u107 107)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4937 u78 78) u90 90) u91 91),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u57 Z1239 57),Z6764,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2452 u107 107),Z7677,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3566⟩,⟨⟨Z387,(R Z5295 u86 86),Z387,Z387⟩,⟨Z1741,Z6920,Z1741,Z1741⟩,Z2667,Z3805⟩,⟨⟨Z663,(R Z5454 u91 91),Z663,Z663⟩,⟨Z1903,(R Z7130 u28 28),Z1903,Z1903⟩,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z4330 u91 91)⟩,⟨⟨(R u84 Z998 84),Z5776,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2177,Z7371,Z2177,Z2177⟩,Z3341,(R (R (R (R Z4790 u43 43) u76 76) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4796 u76 76) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1008 84),Z5787,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2242,(R Z7413 u28 28),Z2242,Z2242⟩,Z3357⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4947 u78 78) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6788 u104 104),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2463,Z7712,Z2463,Z2463⟩,Z3596⟩,⟨⟨(R u65 Z415 65),(R (R Z5315 u90 90) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1752,(R Z6927 u104 104),Z1752,Z1752⟩,Z2674,Z3825⟩,⟨⟨(R u7 Z710 7),(R Z5466 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1923,(R Z7136 u28 28),Z1923,Z1923⟩,(R u57 Z2946 57),(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4840 u43 43) u76 76) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1062,(R (R Z5814 u43 43) u107 107),Z1062,Z1062⟩,⟨Z2282,(R (R Z7481 u104 104) u116 116),Z2282,Z2282⟩,Z3415⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4992 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1564,Z6849,Z1564,Z1564⟩,⟨(R u121 Z2535 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩,⟨⟨Z462,(R Z5361 u90 90),Z462,Z462⟩,⟨(R Z1791 u43 43),(R Z6995 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R Z2769 u118 118) u125 125),Z3873⟩,⟨⟨(R u71 Z748 71),(R Z5488 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1981 7),Z7198,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3020 57),(R (R Z4590 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4864 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z6325,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2336,(R Z7591 u28 28),Z2336,Z2336⟩,Z3458⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5026 u43 43) u78 78) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z6874 u104 104),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7798 u104 104),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3710⟩,⟨⟨Z547,(R (R (R Z5384 u43 43) u90 90) u107 107),Z547,Z547⟩,⟨Z1826,Z7049,Z1826,Z1826⟩,Z2853,(R (R Z3990 u76 76) u91 91)⟩,⟨⟨(R u1 Z830 1),Z5685,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2033,(R Z7273 u104 104),Z2033,Z2033⟩,(R (R Z3120 u122 122) u128 128),Z4652⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4891 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,Z6742,Z1182,Z1182⟩,⟨(R Z2426 u43 43),(R Z7643 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3519⟩,⟨⟨(R u7 Z341 7),(R (R Z5214 u86 86) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1701 65),Z6895,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2655,Z3762⟩,⟨⟨Z621,(R (R Z5419 u91 91) u93 93),Z621,Z621⟩,⟨Z1859,(R Z7077 u104 104),Z1859,Z1859⟩,Z2878,(R Z4100 u78 78)⟩,⟨⟨Z935,Z5744,Z935,Z935⟩,⟨(R u121 Z2117 121),(R Z7310 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3263 u125 125),(R (R Z4749 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4802 u76 76) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5794 u43 43) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2256,Z7438,Z2256,Z2256⟩,Z3375⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4951 u78 78) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1353,(R Z6808 u28 28),Z1353,Z1353⟩,⟨(R (R Z2480 u46 46) u64 64),Z7720,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3610⟩,⟨⟨(R u65 Z424 65),(R (R Z5322 u90 90) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1757,Z6939,Z1757,Z1757⟩,Z2683,Z3833⟩,⟨⟨(R u7 Z719 7),(R Z5472 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,(R Z7156 u116 116),Z1931,Z1931⟩,(R u121 Z2956 121),Z4516⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4846 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5826,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7516,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3424⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5012 u43 43) u78 78) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1577 u32 32),Z6856,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2544 121),(R (R Z7762 u28 28) u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3661⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z5368 u90 90),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1814,Z7001,Z1814,Z1814⟩,Z2826,Z3877⟩,⟨⟨Z771,(R Z5498 u91 91),Z771,Z771⟩,⟨(R u7 Z1990 7),Z7221,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3045 121),(R (R Z4600 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4868 u43 43) u76 76) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R Z6545 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7595 u28 28) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3472⟩,⟨⟨(R u71 Z329 71),(R Z5044 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1659,(R Z6881 u116 116),Z1659,Z1659⟩,⟨Z2616,(R Z7813 u116 116),Z2616,Z2616⟩,Z3727⟩,⟨⟨Z553,(R (R (R Z5388 u43 43) u90 90) u107 107),Z553,Z553⟩,⟨Z1830,Z7056,Z1830,Z1830⟩,Z2862,(R (R (R Z4014 u43 43) u76 76) u107 107)⟩,⟨⟨(R u65 Z847 65),Z5695,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2042,(R Z7281 u116 116),Z2042,Z2042⟩,Z3211,Z4716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4898 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6749,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2435,(R (R Z7650 u28 28) u116 116),Z2435,Z2435⟩,Z3531⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5259 u43 43) u86 86) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1717,(R Z6899 u116 116),Z1717,Z1717⟩,Z2659,Z3780⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5425 u91 91) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1870 u104 104) u116 116),Z7101,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,Z2897,(R Z4248 u86 86)⟩,⟨⟨(R Z942 u20 20),(R (R Z5754 u43 43) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2140,(R Z7333 u28 28),Z2140,Z2140⟩,Z3321,(R (R Z4774 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4807 u76 76) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5800 u43 43) u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2260,Z7455,Z2260,Z2260⟩,Z3382⟩,⟨⟨Z261,(R (R (R (R Z4957 u43 43) u78 78) u91 91) u107 107),Z261,Z261⟩,⟨(R Z1364 u28 28),Z6823,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z7743 u28 28) u104 104),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3627⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5331 u43 43) u90 90) u93 93) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1763,Z6953,Z1763,Z1763⟩,Z2719,Z3858⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5476 u43 43) u91 91) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7165 u104 104) u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2963 121),Z4548⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4853 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,Z5853,Z1088,Z1088⟩,⟨Z2295,Z7546,Z2295,Z2295⟩,Z3430⟩,⟨⟨(R u7 Z315 7),(R Z5017 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1605 u91 91) u93 93),Z6863,(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨Z2576,Z7770,Z2576,Z2576⟩,Z3677⟩,⟨⟨Z493,(R Z5376 u90 90),Z493,Z493⟩,⟨Z1818,(R Z7017 u104 104),Z1818,Z1818⟩,Z2832,Z3881⟩,⟨⟨(R Z783 u32 32),(R Z5507 u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1997 7),Z7242,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071,(R (R Z4614 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4873 u43 43) u76 76) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),Z6716,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2403,(R Z7616 u116 116),Z2403,Z2403⟩,Z3491⟩,⟨⟨(R u71 Z333 71),(R (R Z5198 u86 86) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u1 Z1674 1),Z6887,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2621,Z7827,Z2621,Z2621⟩,Z3737⟩,⟨⟨Z561,(R Z5403 u90 90),Z561,Z561⟩,⟨Z1834,Z7062,Z1834,Z1834⟩,Z2866,(R Z4036 u76 76)⟩,⟨⟨Z864,Z5700,Z864,Z864⟩,⟨Z2053,Z7294,Z2053,Z2053⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4736 u76 76) u78 78) u91 91)⟩⟩,⟨⟨⟨Z163,(R (R Z4927 u78 78) u86 86),Z163,Z163⟩,⟨(R u96 (R u84 Z1226 84) 96),(R Z6759 u104 104),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R Z2448 u107 107),Z7674,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3550⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5282 u43 43) u86 86) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1736,Z6917,Z1736,Z1736⟩,(R Z2663 u116 116),Z3799⟩,⟨⟨Z653,(R Z5446 u91 91),Z653,Z653⟩,⟨Z1894,Z7112,Z1894,Z1894⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z4279 u43 43) u90 90) u107 107)⟩,⟨⟨(R u84 Z950 84),Z5766,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2162 u46 46),(R Z7356 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3333,(R (R Z4783 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4816 u76 76) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1034,(R (R Z5805 u43 43) u107 107),Z1034,Z1034⟩,⟨(R Z2267 u43 43),(R Z7474 u104 104),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3388⟩,⟨⟨Z270,(R (R Z4963 u78 78) u91 91),Z270,Z270⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6842 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z7750 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3637⟩,⟨⟨Z453,(R (R (R Z5354 u43 43) u90 90) u107 107),Z453,Z453⟩,⟨Z1777,(R Z6972 u28 28),Z1777,Z1777⟩,(R (R Z2744 u54 54) u61 61),Z3863⟩,⟨⟨(R u71 Z740 71),(R Z5481 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7182,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,(R u62 (R u57 Z2971 57) 62),Z4576⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4860 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),Z5866,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7582,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3445⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5021 u43 43) u78 78) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1637 96),(R Z6867 u116 116),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2586 u54 54),(R Z7782 u104 104),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3692⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5380 u90 90),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1822,Z7038,Z1822,Z1822⟩,Z2848,(R (R Z3976 u76 76) u78 78)⟩,⟨⟨Z811,(R (R Z5663 u43 43) u107 107),Z811,Z811⟩,⟨(R u71 Z2021 71),(R (R Z7255 u28 28) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3094 u28 28) u64 64),Z4636⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4883 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),Z6732,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2415,(R Z7621 u116 116),Z2415,Z2415⟩,Z3503⟩,⟨⟨(R u7 Z337 7),(R (R Z5205 u86 86) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1692 65),(R Z6891 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R (R Z7846 u104 104) u116 116),Z2632,Z2632⟩,Z3756⟩,⟨⟨Z609,(R Z5409 u90 90),Z609,Z609⟩,⟨Z1838,(R Z7072 u28 28),Z1838,Z1838⟩,Z2873,(R (R Z4064 u78 78) u91 91)⟩,⟨⟨(R Z888 u20 20),Z5736,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u57 Z2089 57),Z7300,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4745 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4938 u78 78) u90 90) u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u57 Z1242 57),Z6773,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2453 u107 107),(R Z7691 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3568⟩,⟨⟨(R u1 Z389 1),(R Z5304 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1744,(R Z6922 u28 28),Z1744,Z1744⟩,Z2668,Z3806⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5456 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1905,(R Z7131 u28 28),Z1905,Z1905⟩,(R u57 Z2933 57),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩,⟨⟨(R u84 Z1001 84),Z5777,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7377,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3351,(R (R Z4791 u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25400 ok25400)
