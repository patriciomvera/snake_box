import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37716 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 12348293140) (lf 90117)) (node (lf 11208532131) (lf 8412634115505134338072) (lf 11208532131) (lf 11208532131)) (node (lf 106115691372719) (lf 8634058111277509328950) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018337) (lf 1130507969470382092) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 221195) (lf 918820090991050763) (lf 765696601867157530) (lf 221195)) (node (lf 1515697) (lf 9150449837458353291292) (lf 1515697) (lf 1515697)) (node (lf 8412670170696942895236) (lf 116561118134336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711999689) (lf 138001997414432) (lf 16711999689) (lf 16711999689))) (node (node (lf 1812127763) (lf 900825487650652224) (lf 891813892698193962) (lf 1812127763)) (node (lf 16040452263) (lf 8633977040986658373676) (lf 16040452263) (lf 16040452263)) (node (lf 42336231399437) (lf 9150593979034708475980) (lf 42336231399437) (lf 42336231399437)) (node (lf 925806) (lf 16845881406) (lf 925806) (lf 925806))) (node (node (lf 120407194837147) (lf 1053968763756265483) (lf 122059347443786) (lf 120407194837147)) (node (lf 105015777091735) (lf 8486457135990288580660) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769431) (lf 8634103167064992415834) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812229816) (lf 111059801817096) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1597575) (lf 3162443) (lf 118759604551700) (lf 1597575)) (node (lf 10773348923200854310916) (lf 8486484142194890063896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389105) (lf 136351656640566) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 16845832212) (lf 15504023779) (lf 15504023779))) (node (node (lf 95117487743109) (lf 819749699509993516) (lf 122056126218266) (lf 95117487743109)) (node (lf 129205167038635) (lf 116558702215196) (lf 129205167038635) (lf 129205167038635)) (node (lf 127007083520195) (lf 918844280918343752) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 1103500666968145956) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801187861) (lf 1080973870792310856) (lf 7305766433879904206896) (lf 46732801187861)) (node (lf 12953460909) (lf 1008900880974135340) (lf 12953460909) (lf 12953460909)) (node (lf 7449731147) (lf 1035944469373567060) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 16443441240) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 702645110525100056) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639157) (lf 119858847760436) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930389) (lf 128657893703776) (lf 136904298930389) (lf 136904298930389)) (node (lf 1157561459784024256) (lf 6493929530858903093260) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 2483200005) (lf 702645113813434392) (lf 765694402843901974) (lf 2483200005)) (node (lf 125906229436549) (lf 131951596797976) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235326147) (lf 8634031091878768312378) (lf 15235326147) (lf 15235326147)) (node (lf 15369789637) (lf 1130496975025029142) (lf 15369789637) (lf 15369789637))) (node (node (lf 385055) (lf 954862086109429812) (lf 13556596768) (lf 385055)) (node (lf 26391299260428) (lf 8634103132980131954716) (lf 26391299260428) (lf 26391299260428)) (node (lf 119310502125705) (lf 1053952271081717832) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175177963) (lf 1130511270018580522) (lf 16175177963) (lf 16175177963))) (node (node (lf 819742003734659206) (lf 1117009264881107028) (lf 1071964475802632260) (lf 819742003734659206)) (node (lf 3959873587) (lf 128654404042796) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 675614713043927048) (lf 1728691) (lf 1728691))) (node (node (lf 4228112411) (lf 7822230218754297856024) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 7084387493895012302902) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905995) (lf 131957099724906) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195149) (lf 90169349013516) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 1035911486239457304) (lf 855785094336987158) (lf 1237127)) (node (lf 11879637157) (lf 8633886960198017777692) (lf 11879637157) (lf 11879637157)) (node (lf 117111478853827) (lf 126456320278586) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911075) (lf 138001058578458) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695919) (lf 900819990092513334) (lf 96768163708966) (lf 1695919)) (node (lf 4228259887) (lf 7084369473998944649260) (lf 4228259887) (lf 4228259887)) (node (lf 113813212455107) (lf 9150620998433449492552) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856897071) (lf 138001461477438) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101165338640520) (lf 1053962166686400519) (lf 7969876249829001691198) (lf 101165338640520)) (node (lf 29140413874196) (lf 8412616116499787612212) (lf 29140413874196) (lf 29140413874196)) (node (lf 134154714497220) (lf 1117015860944044118) (lf 134154714497220) (lf 134154714497220)) (node (lf 136356019617974) (lf 96766150443016) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 53330676293661) (lf 864774697110732824) (lf 53330676293661) (lf 53330676293661)) (node (lf 1126002723126591642) (lf 8486421108292781178934) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690034775) (lf 1130507969201946632) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 693636807732150292) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286731) (lf 3309867) (lf 118753161642004) (lf 286731)) (node (lf 11476983971) (lf 8412670144302153367576) (lf 11476983971) (lf 11476983971)) (node (lf 7084410014100092207262) (lf 123157516910646) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510280736) (lf 1130525561656688652) (lf 6510280736) (lf 6510280736))) (node (node (lf 1269899) (lf 85771235803164) (lf 891797393312579610) (lf 1269899)) (node (lf 1400875) (lf 8633977032190565351452) (lf 1400875) (lf 1400875)) (node (lf 47833655337027) (lf 8634058116775067467840) (lf 47833655337027) (lf 47833655337027)) (node (lf 1974501) (lf 138003608223776) (lf 1974501) (lf 1974501))) (node (node (lf 12013723795) (lf 1053947873035026439) (lf 1071957877793341482) (lf 12013723795)) (node (lf 62126769446959) (lf 8633995055385167888428) (lf 62126769446959) (lf 62126769446959)) (node (lf 5167939596) (lf 8855464088253328293964) (lf 5167939596) (lf 5167939596)) (node (lf 16175194349) (lf 16845930564) (lf 16175194349) (lf 16175194349))) (node (node (lf 120407194820755) (lf 1080992560946429959) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841239) (lf 116560312827956) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882073) (lf 8855491117547673960538) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105595) (lf 8191327221019652587528) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335443) (lf 3318163) (lf 999903577189629972) (lf 1335443)) (node (lf 99517413499043) (lf 9150593950447406153752) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115624272048) (lf 9150449853951027707962) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772475619) (lf 134703462531092) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552868493) (lf 954857688331354156) (lf 104465953177632) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 1116978477548617756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035941177416278150) (lf 9150503904843137646664) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 60480320782378) (lf 1130500274633703462) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 47832447000599) (lf 112155958018059) (lf 111062486171696) (lf 47832447000599)) (node (lf 132504104607917) (lf 8265123224305089069100) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893198023) (lf 8412697198885266473044) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 1130525566756962392) (lf 2007267) (lf 2007267))) (node (node (lf 17594132365324) (lf 8855139800492854706200) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115288719513) (lf 123157382692916) (lf 106115288719513) (lf 106115288719513)) (node (lf 136903762026649) (lf 8855473108646722584676) (lf 136903762026649) (lf 136903762026649)) (node (lf 3219847) (lf 6272586616372495335436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 810731504870522904) (lf 6272631657866327261206) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 7822194192156302082076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161633475) (lf 1116994970223034426) (lf 14161633475) (lf 14161633475)) (node (lf 15369543845) (lf 1130511268676403222) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187975) (lf 1008905281637974068) (lf 828755800930730020) (lf 1187975)) (node (lf 130303739125901) (lf 126454307012636) (lf 130303739125901) (lf 130303739125901)) (node (lf 972888033719779464) (lf 8412697192288196706376) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177957) (lf 16845717546) (lf 16175177957) (lf 16175177957))) (node (node (lf 48929945346069) (lf 119856096297046) (lf 999907981276201030) (lf 48929945346069)) (node (lf 12550840499) (lf 7822239241346715402292) (lf 12550840499) (lf 12550840499)) (node (lf 981901281160872082) (lf 126458065109076) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007253) (lf 7969669054559328321544) (lf 2007253) (lf 2007253))) (node (node (lf 6375858207) (lf 98966247473176) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 7379562420672666271798) (lf 1531963) (lf 1531963)) (node (lf 51683154083914) (lf 137997836255240) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162383) (lf 96766418878476) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40133852209157) (lf 1116976279800709144) (lf 972878684648833046) (lf 40133852209157)) (node (lf 12416589991) (lf 8043600157037493141532) (lf 12416589991) (lf 12416589991)) (node (lf 117111747322053) (lf 131953878499386) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 1130514567479771162) (lf 16577781959) (lf 16577781959))) (node (node (lf 2214731789) (lf 100064886964278) (lf 972878685722574886) (lf 2214731789)) (node (lf 7449468971) (lf 8264961094718503436332) (lf 7449468971) (lf 7449468971)) (node (lf 129206375243971) (lf 131954818023496) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 138002266783818) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 972878684850667656) (lf 14630871130) (lf 118760007204926) (lf 972878684850667656)) (node (lf 134152566751396) (lf 9150485879449511854132) (lf 134152566751396) (lf 134152566751396)) (node (lf 48934106488855) (lf 1080989262411497558) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121139288) (lf 909828288926007304) (lf 8121139288) (lf 8121139288))) (node (node (lf 53330676293649) (lf 7527172385566955733016) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356244527) (lf 954863182332723254) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690001951) (lf 16845438984) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178785) (lf 10066509844) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1106053) (lf 3260721) (lf 11140382740) (lf 1106053)) (node (lf 15235113123) (lf 116558433779736) (lf 15235113123) (lf 15235113123)) (node (lf 864796144030826654) (lf 9150611981338590085174) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589668568) (lf 16844587028) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 42333143965709) (lf 1026906486276390940) (lf 855785094605422618) (lf 42333143965709)) (node (lf 58827831894059) (lf 7822338307344378200092) (lf 58827831894059) (lf 58827831894059)) (node (lf 56630687899719) (lf 123158187999296) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081609) (lf 1130500274499485732) (lf 16712081609) (lf 16712081609))) (node (node (lf 945853788618670227) (lf 918844284206678088) (lf 8191210146121038413866) (lf 945853788618670227)) (node (lf 11215908654132681342992) (lf 8043735273822407524396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 129756131049668) (lf 9150621000632472748108) (lf 129756131049668) (lf 129756131049668)) (node (lf 141303419363505) (lf 16443293766) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8043492070650799079562) (lf 16643981319) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802505322647) (lf 1053941275965440052) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 136354072559706) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007277) (lf 101164465160204) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1089541) (lf 3309935) (lf 13556596756) (lf 1089541)) (node (lf 11611185285) (lf 9150611964845915668504) (lf 11611185285) (lf 11611185285)) (node (lf 140750441873584) (lf 8633977048683239768122) (lf 140750441873584) (lf 140750441873584)) (node (lf 15772442787) (lf 2056212) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552966797) (lf 1053936880133685292) (lf 118759604551712) (lf 112711552966797)) (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 8412670170690432434248) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 1130514568285077542) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84023517546408279848181766) (lf 116557292945492) (lf 891817192172601406) (lf 84023517546408279848181766)) (node (lf 16174686353) (lf 9150593961442522431532) (lf 16174686353) (lf 16174686353)) (node (lf 16040714439) (lf 119860995244116) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 630578716770140168) (lf 2023651) (lf 2023651))) (node (node (lf 10537353356) (lf 6862963498122637312024) (lf 10537353356) (lf 10537353356)) (node (lf 136901614297241) (lf 125356405981236) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903761928345) (lf 128658162139236) (lf 136903761928345) (lf 136903761928345)) (node (lf 3293443) (lf 84671790792716) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 954846692946640920) (lf 91269531746326) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 8633850931400998748188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530505150531) (lf 8634058113476532584506) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808365607) (lf 16845553686) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1302667) (lf 1053941275965161483) (lf 12349374500) (lf 1302667)) (node (lf 792728653582860428) (lf 131951865233436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 50032947060803) (lf 119860189937736) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676909) (lf 1130507971886301232) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143619751945) (lf 126452897726550) (lf 14497022040) (lf 18143619751945)) (node (lf 12282388643) (lf 8264979113515059462196) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 9150666041026793046100) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 101164196823048) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819095703) (lf 100065759117336) (lf 12819095703) (lf 12819095703)) (node (lf 34088820293658) (lf 900819986804178998) (lf 34088820293658) (lf 34088820293658)) (node (lf 122610245066907) (lf 137997836353544) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 972878683977744396) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205143287027277830) (lf 774704907143184412) (lf 107762206408726) (lf 9740205143287027277830)) (node (lf 1515687) (lf 8264979100320919928860) (lf 1515687) (lf 1515687)) (node (lf 117111478853765) (lf 109964048269376) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870067985174806694) (lf 1130534358689366042) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 1116992772206690358) (lf 107763280150566) (lf 3288604689)) (node (lf 11879702699) (lf 7084387488397454164012) (lf 11879702699) (lf 11879702699)) (node (lf 129207314800843) (lf 8855392030659290234956) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994799) (lf 138003206307928) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 50031738724379) (lf 15033491552) (lf 8781623061066245931070) (lf 50031738724379)) (node (lf 34638307680279) (lf 8265060178308352278580) (lf 34638307680279) (lf 34638307680279)) (node (lf 4353854988144777773078) (lf 15435874390) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 141303956299961) (lf 1071957875511640072) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 87046201075363972919787536) (lf 8412616101106624823320) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 34638576148527) (lf 8634031089679745056822) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195679) (lf 134699569807372) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178789) (lf 792718200033984532) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3309887) (lf 972874282441244692) (lf 1597573)) (node (lf 55528894341157) (lf 1053925882802651160) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362584112) (lf 9150639002936354357302) (lf 4362584112) (lf 4362584112)) (node (lf 6913040483) (lf 137999849668628) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000833945388945089052676) (lf 10470088732) (lf 972878684917268506) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 8412670146501176623132) (lf 102816082665643) (lf 102816082665643)) (node (lf 98531217785703672605851654) (lf 126456722931776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664420122824) (lf 1130512369127571492) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 29139004497941) (lf 1008916276754251848) (lf 118758665027626) (lf 29139004497941)) (node (lf 132503030849709) (lf 8855392013067104190508) (lf 132503030849709) (lf 132503030849709)) (node (lf 129756131000460) (lf 9150666036628746534988) (lf 129756131000460) (lf 129756131000460)) (node (lf 974931) (lf 16443326538) (lf 974931) (lf 974931))) (node (node (lf 1286173) (lf 6346382606463792283672) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 8265123228703135580212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287234073) (lf 8634112177562782056544) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018049) (lf 972854491231715340) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 83571943604235) (lf 999917870841004052) (lf 4630585349)) (node (lf 15369281669) (lf 126454038577176) (lf 15369281669) (lf 15369281669)) (node (lf 5033746499) (lf 9150503897146556252218) (lf 5033746499) (lf 5033746499)) (node (lf 6778798148) (lf 1130488178931875862) (lf 6778798148) (lf 6778798148))) (node (node (lf 7527046286980976582794) (lf 837768496066019380) (lf 13153894432) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 8634085118581622439964) (lf 26941055082509) (lf 26941055082509)) (node (lf 48383411126280) (lf 9150539933640156676168) (lf 48383411126280) (lf 48383411126280)) (node (lf 9224444023324234498218) (lf 1130534359494672422) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 6715326495144419672198) (lf 1008922873824018516) (lf 999903583229689918) (lf 6715326495144419672198)) (node (lf 3691421747) (lf 125355869110316) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 123159530176596) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 74768938336264) (lf 2056403) (lf 2056403))) (node (node (lf 2214846487) (lf 8486276976612030644248) (lf 2214846487) (lf 2214846487)) (node (lf 12416622745) (lf 128654940913716) (lf 12416622745) (lf 12416622745)) (node (lf 1117012018828214424) (lf 9150639029324633423974) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3227913) (lf 855760899175350284) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 981868287690473483) (lf 93468555034646) (lf 188423)) (node (lf 12282355879) (lf 7527082315773431414812) (lf 12282355879) (lf 12282355879)) (node (lf 55531042054213) (lf 123157785346106) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 1130493676758532122) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 12080701492) (lf 8781505953182282924068) (lf 1433735)) (node (lf 1062946280693858444) (lf 8412526040109193527340) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 99739700883462732043010058) (lf 8634103157169387765832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 16443113520) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 396334361072549908) (lf 1106006) (lf 1071975470918910040) (lf 396334361072549908)) (node (lf 6863008549520194945170) (lf 8633941016587685855284) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48384216432660) (lf 1117012562409111638) (lf 48384216432660) (lf 48384216432660)) (node (lf 7986667575) (lf 90169080578056) (lf 7986667575) (lf 7986667575))) (node (node (lf 35736342749213) (lf 8043618169236979400728) (lf 35736342749213) (lf 35736342749213)) (node (lf 102816351084699) (lf 8633977046484216512566) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126021967331868826) (lf 1130496974085505032) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162391) (lf 8191210129628363997196) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13490135177) (lf 819740903148535836) (lf 118757322850326) (lf 13490135177)) (node (lf 1450149) (lf 102265050841116) (lf 1450149) (lf 1450149)) (node (lf 125908377182341) (lf 954868679890862144) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 138000520839200) (lf 1892581) (lf 1892581))) (node (node (lf 96766755176584) (lf 12214951990) (lf 122056931524646) (lf 96766755176584)) (node (lf 11745452199) (lf 7822320301741961707564) (lf 11745452199) (lf 11745452199)) (node (lf 8634058124478226456714) (lf 13690912844) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080995317913600174) (lf 1130512370872401982) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 85232590831888008332066826) (lf 1117018061242564708) (lf 122058944790596) (lf 85232590831888008332066826)) (node (lf 65425170161687) (lf 112162266251316) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106603593) (lf 16107044950) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018073) (lf 8781505937789120135176) (lf 17249018073) (lf 17249018073))) (node (node (lf 2885984291) (lf 9150485864056349065240) (lf 2885984291) (lf 2885984291)) (node (lf 11732412989545260630046) (lf 981884780365398070) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008928926708908190) (lf 1130493675819008012) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162407) (lf 909811792090447892) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 104457765650452) (lf 155653)) (node (lf 11476967587) (lf 112160387203096) (lf 11476967587) (lf 11476967587)) (node (lf 106115691372703) (lf 119858981978166) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510329944) (lf 1130514566540247052) (lf 6510329944) (lf 6510329944))) (node (node (lf 352267) (lf 954848891969896476) (lf 792718200034033690) (lf 352267)) (node (lf 1450121) (lf 105563585773596) (lf 1450121) (lf 1450121)) (node (lf 8412670172895966150788) (lf 1008911876090413120) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040039) (lf 138002265882656) (lf 2040039) (lf 2040039))) (node (node (lf 3422740499) (lf 954868683179196480) (lf 12349423658) (lf 3422740499)) (node (lf 16040583343) (lf 9150485875051465343020) (lf 16040583343) (lf 16040583343)) (node (lf 5167988804) (lf 123158993305676) (lf 5167988804) (lf 5167988804)) (node (lf 7584202800) (lf 1130525565012131902) (lf 7584202800) (lf 7584202800))) (node (node (lf 102814874558611) (lf 1117019160485757030) (lf 122060286967896) (lf 102814874558611)) (node (lf 135802505339063) (lf 8634031088580233429044) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348761) (lf 125358956118106) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056427) (lf 118756383326216) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1204363) (lf 3195211) (lf 882809985133166612) (lf 1204363)) (node (lf 11611185315) (lf 9150566928849641881624) (lf 11611185315) (lf 11611185315)) (node (lf 141300197744825) (lf 7379562422871689527354) (lf 141300197744825) (lf 141300197744825)) (node (lf 15772459235) (lf 134702925594644) (lf 15772459235) (lf 15772459235))) (node (node (lf 112709673787525) (lf 900814492534374444) (lf 11006148640) (lf 112709673787525)) (node (lf 102816082649251) (lf 1008892084881113116) (lf 102816082649251) (lf 102816082649251)) (node (lf 927851487757353094) (lf 8486421118188385828936) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 58830516477995) (lf 1130525563267301412) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 46732801122309) (lf 1117002667811340360) (lf 8781505959779352690736) (lf 46732801122309)) (node (lf 11879686289) (lf 1053936877918928940) (lf 11879686289) (lf 11879686289)) (node (lf 6375989319) (lf 1053958868151484500) (lf 6375989319) (lf 6375989319)) (node (lf 64877763379250) (lf 16846094424) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 17594132414484) (lf 8412417942723020161048) (lf 17594132414484) (lf 17594132414484)) (node (lf 101717107974297) (lf 8412724202890844700724) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622493337) (lf 131956428636256) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162371) (lf 82472767504396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 702645106632753163) (lf 101165136347158) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 136349643374616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 9150539925943575281722) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 1130500273559961622) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647199) (lf 954862082686615563) (lf 14496235552) (lf 647199)) (node (lf 97318390292645) (lf 9150611967044938924060) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 1080973869248593992) (lf 14564270277) (lf 14564270277)) (node (lf 15906726117) (lf 1130512369530224682) (lf 15906726117) (lf 15906726117))) (node (node (lf 1253401) (lf 1117009265149542484) (lf 909835988728627270) (lf 1253401)) (node (lf 3691405331) (lf 9150666019036560490540) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 125358553464916) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 6272568599774962565128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375596059) (lf 810731501582188568) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184537) (lf 8633913996089433210934) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909905947) (lf 136355146301546) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244301) (lf 7969732107153134878732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 1053925884748972056) (lf 891813891356016662) (lf 1368199)) (node (lf 12416508069) (lf 9150395794262824747036) (lf 12416508069) (lf 12416508069)) (node (lf 117111747289283) (lf 9150639005135377612858) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577847527) (lf 1130507970409906202) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600842271574581133446) (lf 918834388870463542) (lf 891813892429758502) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 7379517379178834346028) (lf 7449485359) (lf 7449485359)) (node (lf 120410416455883) (lf 126457259802696) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 134703329247300) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118757524684936) (lf 1117012563684425818) (lf 8781532989073698357310) (lf 118757524684936)) (node (lf 3557064724) (lf 8486403092794760036404) (lf 3557064724) (lf 3557064724)) (node (lf 134154915848388) (lf 15033172054) (lf 134154915848388) (lf 134154915848388)) (node (lf 2039929) (lf 7969786148149640167432) (lf 2039929) (lf 2039929))) (node (node (lf 35736342700049) (lf 8486367048604578218008) (lf 35736342700049) (lf 35736342700049)) (node (lf 9224227823600260169882) (lf 8855355989767643299894) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034767) (lf 1130512367248523272) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 82465519747092) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 101166075904020) (lf 286739)) (node (lf 12013854883) (lf 8486457120597125791768) (lf 12013854883) (lf 12013854883)) (node (lf 864796144299327662) (lf 8486529194683838267446) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 141302345490649) (lf 1130534357749841932) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1400971) (lf 981870490002604060) (lf 10335027226) (lf 1400971)) (node (lf 58827026571307) (lf 8855337961075482624028) (lf 58827026571307) (lf 58827026571307)) (node (lf 56629748359235) (lf 119859653066816) (lf 56629748359235) (lf 56629748359235)) (node (lf 16711983305) (lf 138004682096672) (lf 16711983305) (lf 16711983305))) (node (node (lf 14161207443) (lf 1053947874981527616) (lf 7231979454286396899370) (lf 14161207443)) (node (lf 62126769446957) (lf 9150503889449974857772) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 9150611993433217990732) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107185) (lf 1130525565414785092) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120409073901723) (lf 1117021359777448042) (lf 120409073901723) (lf 120409073901723)) (node (lf 100617327796375) (lf 981883680853770292) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 9150639022727563657306) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056429) (lf 693631310173995020) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1597587) (lf 3211631) (lf 13153894420) (lf 1597587)) (node (lf 125905692565667) (lf 123155503644696) (lf 125905692565667) (lf 125905692565667)) (node (lf 1153027620231119024) (lf 105565599039546) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007363) (lf 138001997414420) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293049477) (lf 94567328825388) (lf 107764488110112) (lf 95118293049477)) (node (lf 8633913991695816810634) (lf 10469687324) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1035941177349128326) (lf 112163608428616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830449360938) (lf 138001058676774) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 47832446984211) (lf 1053954470104891403) (lf 118759067680816) (lf 47832446984211)) (node (lf 132503030833297) (lf 8634058105779951190060) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966972619) (lf 8486484175180238897236) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 1130534363252768862) (lf 2007251) (lf 2007251))) (node (node (lf 10537353356) (lf 9150287705672744402968) (lf 10537353356) (lf 10537353356)) (node (lf 136902151184567) (lf 8486529193584326639668) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930377) (lf 9150621013826612281444) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 828747003226963980) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 810731505138958360) (lf 6493992586751244533782) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 774704903586414620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235375299) (lf 12482953274) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 1130512368188047382) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302673) (lf 1026919680147488820) (lf 7969759141945038684196) (lf 1302673)) (node (lf 97318390243469) (lf 9150638988642703196188) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 8634058121173113978952) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 1130525563669954602) (lf 16175177933) (lf 16175177933))) (node (node (lf 18143619768329) (lf 123154362794070) (lf 1071965575314260038) (lf 18143619768329)) (node (lf 12148170915) (lf 8264961099116549947444) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 8855491114249139077204) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 8191029983444245594120) (lf 2007221) (lf 2007221))) (node (node (lf 10671579287) (lf 7084369463003828371480) (lf 10671579287) (lf 10671579287)) (node (lf 34638576050203) (lf 8412580088802280210486) (lf 34638576050203) (lf 34638576050203)) (node (lf 51683154083866) (lf 1103464381204840456) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211535) (lf 7969786150348663422988) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9739988966106397196292) (lf 10201653272) (lf 999900282413105174) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 8412535038512355262492) (lf 11879637129) (lf 11879637129)) (node (lf 125907840344261) (lf 136351925076026) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 16442933274) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473613) (lf 981884783653765174) (lf 999900283486847014) (lf 3288473613)) (node (lf 4228243495) (lf 8855256905078282829868) (lf 4228243495) (lf 4228243495)) (node (lf 129207314784459) (lf 136352864600136) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090831) (lf 2007224) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 118759605084296) (lf 1026943869403299936) (lf 122058542137406) (lf 118759605084296)) (node (lf 134152768102564) (lf 109963242962996) (lf 134152768102564) (lf 134152768102564)) (node (lf 52232641372183) (lf 1117018059967332438) (lf 52232641372183) (lf 52232641372183)) (node (lf 991320) (lf 12349145096) (lf 991320) (lf 991320))) (node (node (lf 87045020344130017658339344) (lf 7822320290746845429784) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356244511) (lf 8265096208204882935862) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909938767) (lf 1130522262853320712) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211553) (lf 972859988789870612) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 972868784883023892) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1008889885857857560) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 860289795624386718) (lf 125356540198966) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 17181712606) (lf 134701180551188) (lf 17181712606) (lf 17181712606))) (node (node (lf 42333143932933) (lf 1053928083772227612) (lf 891813891624452122) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 8633995046589074866204) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630687883331) (lf 9150611986836148224064) (lf 56630687883331) (lf 56630687883331)) (node (lf 2040049) (lf 138001058660388) (lf 2040049) (lf 2040049))) (node (node (lf 29138736029715) (lf 954873081225707592) (lf 8781505956480817807402) (lf 29138736029715)) (node (lf 11216124826914795126800) (lf 8265096202707324796972) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 112713499443340) (lf 126457528238156) (lf 112713499443340) (lf 112713499443340)) (node (lf 17248952497) (lf 16845946950) (lf 17248952497) (lf 17248952497))) (node (node (lf 8043618172539944263818) (lf 16644104312) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7010591510958326464662) (lf 1080962874132316212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 8634103170363527299168) (lf 48933972287513) (lf 48933972287513)) (node (lf 140754267570412) (lf 855760899175251980) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 872488965) (lf 3252619) (lf 14496235540) (lf 872488965)) (node (lf 15369347237) (lf 125354526933016) (lf 15369347237) (lf 15369347237)) (node (lf 1597507) (lf 109963645616186) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 134705073340436) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 6346382602072256233604) (lf 1116987274916986924) (lf 122058139484192) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 119857237147676) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964745) (lf 8486457146985404858440) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 16443031590) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84023517546408279781031942) (lf 116554004594699) (lf 909831590682116158) (lf 84023517546408279781031942)) (node (lf 132504104607889) (lf 123156845821996) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040845519) (lf 8412724220483030745172) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 76974940848136) (lf 2023635) (lf 2023635))) (node (node (lf 1286284) (lf 7379472332187444281368) (lf 1286284) (lf 1286284)) (node (lf 12953526453) (lf 9150620987438333214772) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867454554312) (lf 9150666049822886068324) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3318163) (lf 7969687071156861091852) (lf 3318163) (lf 3318163)))) (node (node (node (lf 882795696314450053) (lf 954846689523597323) (lf 6494019608349008805910) (lf 882795696314450053)) (node (lf 11745419427) (lf 9150359765465805717532) (lf 11745419427) (lf 11745419427)) (node (lf 55531042021443) (lf 119859250413626) (lf 55531042021443) (lf 55531042021443)) (node (lf 56631493189671) (lf 1130525562327777302) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433739) (lf 1116991672695062580) (lf 972878685588357156) (lf 1433739)) (node (lf 1062946280693907620) (lf 136349911810076) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 58829979623499) (lf 9150593976835685220424) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 1130512369932877872) (lf 15906480301) (lf 15906480301))) (node (node (lf 48930482233365) (lf 126450683002891) (lf 14899675230) (lf 48930482233365)) (node (lf 12282388627) (lf 8412553066105004310580) (lf 12282388627) (lf 12282388627)) (node (lf 48384216547396) (lf 131955623329876) (lf 48384216547396) (lf 48384216547396)) (node (lf 8121147447) (lf 9127067656) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579351) (lf 7527109335172172431384) (lf 14966579351) (lf 14966579351)) (node (lf 32438948806682) (lf 8043681236124437119030) (lf 32438948806682) (lf 32438948806682)) (node (lf 122610245001371) (lf 1130493675550572552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 999900281742016524) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10268778629) (lf 810733703893778460) (lf 108861718052886) (lf 10268778629)) (node (lf 1368201) (lf 8412553052910864777244) (lf 1368201) (lf 1368201)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175128805) (lf 137999715434528) (lf 16175128805) (lf 16175128805))) (node (node (lf 9731940489) (lf 1116992772475125814) (lf 108862791794726) (lf 9731940489)) (node (lf 11879702695) (lf 8043618180232095678508) (lf 11879702695) (lf 11879702695)) (node (lf 129207314768067) (lf 9150539935839179931724) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913796814) (lf 138003608961118) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 50031738740763) (lf 15033171979) (lf 8781650082664010203198) (lf 50031738740763)) (node (lf 30239992635415) (lf 8412634130898297126964) (lf 30239992635415) (lf 30239992635415)) (node (lf 4353827965996922093590) (lf 1117021358502264918) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 16712130777) (lf 7231979435594699227144) (lf 16712130777) (lf 16712130777))) (node (node (lf 87046201075363972785569808) (lf 8486403077401597247512) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 34638576148511) (lf 8855392018564662329398) (lf 34638576148511) (lf 34638576148511)) (node (lf 123160269373646) (lf 1130485979237498892) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195173) (lf 101165404733460) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 104465953177620) (lf 1138823)) (node (lf 55528357404677) (lf 1116976278525362200) (lf 55528357404677) (lf 55528357404677)) (node (lf 4362584096) (lf 128655075131446) (lf 4362584096) (lf 4362584096)) (node (lf 7181475939) (lf 138000118136852) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000834017446539126980612) (lf 10469212171) (lf 999900282681540634) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 8634031075386093895708) (lf 129204361732267) (lf 129204361732267)) (node (lf 98531217821732469624815622) (lf 9150639008433912496192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 1130514568150859812) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 1026930675263766600) (lf 12349472816) (lf 46731190542357)) (node (lf 12953460911) (lf 9150539918246993887276) (lf 12953460911) (lf 12953460911)) (node (lf 1695823) (lf 136353133035596) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 16845979722) (lf 974899) (lf 974899))) (node (node (lf 18143888236565) (lf 7084252369413516525592) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651826838) (lf 8412697181293080428596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769369) (lf 9150621011627589025888) (lf 66526963769369) (lf 66526963769369)) (node (lf 17248952545) (lf 5682272791614206427148) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 105562176487435) (lf 6051225692985136201750) (lf 1409392645)) (node (lf 99517413499013) (lf 9150638986443679940632) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277955) (lf 954865381355978810) (lf 13356277955) (lf 13356277955)) (node (lf 6778798116) (lf 137998775877654) (lf 6778798116) (lf 6778798116))) (node (node (lf 7527046286980775231620) (lf 864790093561856052) (lf 13288128544) (lf 7527046286980775231620)) (node (lf 26391299309604) (lf 9150593952646429409308) (lf 26391299309604) (lf 26391299309604)) (node (lf 119310502125765) (lf 116561655005256) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224444023324234301610) (lf 1130500274902138922) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 711652314142883974) (lf 1026937272333533268) (lf 1071961177267748926) (lf 711652314142883974)) (node (lf 3959857203) (lf 9150620983040286703660) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 8486529211176512684116) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 101164196724744) (lf 2056371) (lf 2056371))) (node (node (lf 4228128799) (lf 9150359763266782461976) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 9150666023434607001652) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454455960) (lf 128658296356966) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3260681) (lf 891789696731185164) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 1008889888475185176) (lf 7969759134248457289750) (lf 319495)) (node (lf 15503646887) (lf 810733700605444124) (lf 15503646887) (lf 15503646887)) (node (lf 55531042086981) (lf 9150611983537613340730) (lf 55531042086981) (lf 55531042086981)) (node (lf 65427854647335) (lf 1130494776270176282) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695879) (lf 12080021515) (lf 107763145932836) (lf 1695879)) (node (lf 1433647) (lf 8633886968994110799916) (lf 1433647) (lf 1433647)) (node (lf 99740291179273090748661770) (lf 8855464086054305038408) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 16845766704) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 101715094462601) (lf 704523) (lf 1071978769453793374) (lf 101715094462601)) (node (lf 1482805) (lf 9150449850652492824628) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 14630469718) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 91268592222216) (lf 16712130791) (lf 16712130791))) (node (node (lf 35736342732825) (lf 9150422813661565763608) (lf 35736342732825) (lf 35736342732825)) (node (lf 1126004372998078634) (lf 109963377180726) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126021967331803290) (lf 1130500272620437512) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211543) (lf 8781505939988143390732) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7379382255801213173892) (lf 819740903416971292) (lf 122055857782806) (lf 7379382255801213173892)) (node (lf 12416491657) (lf 864776896133988380) (lf 12416491657) (lf 12416491657)) (node (lf 8412670172896167502018) (lf 8412670166292385923136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712081639) (lf 16443179040) (lf 16712081639) (lf 16712081639))) (node (node (lf 1204243) (lf 981886979388424203) (lf 828759099868315690) (lf 1204243)) (node (lf 12819226795) (lf 900814489246040108) (lf 12819226795) (lf 12819226795)) (node (lf 8634058123378647646346) (lf 9150566957436944203852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080995317645164718) (lf 1103492972131467326) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 85232590957989897410068490) (lf 15301927012) (lf 118760544075846) (lf 85232590957989897410068490)) (node (lf 531458844581576726) (lf 954862082821095476) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 66526426882133) (lf 16643981398) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018041) (lf 107761266884616) (lf 17249018041) (lf 17249018041))) (node (node (lf 2886000675) (lf 109961363914776) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405495) (lf 1008906378532274230) (lf 106115691405495) (lf 106115691405495)) (node (lf 123160269275294) (lf 1130494775330652172) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211559) (lf 10334978068) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 108856349032468) (lf 286725)) (node (lf 12013838499) (lf 954846689658306584) (lf 12013838499) (lf 12013838499)) (node (lf 105015911309487) (lf 8634085132875273601078) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332622901280) (lf 16442818572) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 614411) (lf 954848888546885643) (lf 101165404782618) (lf 614411)) (node (lf 1515657) (lf 7822320292945868685340) (lf 1515657) (lf 1515657)) (node (lf 8412670172896167501956) (lf 1116998268757917760) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892553) (lf 2007072) (lf 1892553) (lf 1892553))) (node (node (lf 5570224147) (lf 981890277923356679) (lf 972878685991010346) (lf 5570224147)) (node (lf 8781505959783715651750) (lf 109962706092076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5167988748) (lf 8486529206778466173004) (lf 5167988748) (lf 5167988748)) (node (lf 7584202800) (lf 1130534361105285182) (lf 7584202800) (lf 7584202800))) (node (node (lf 120407060603027) (lf 15436144742) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802102669463) (lf 8855392017465150701620) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 8634112174264247173210) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056411) (lf 122054918258696) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335435) (lf 3244363) (lf 12751192084) (lf 1335435)) (node (lf 12148056227) (lf 119856968712216) (lf 12148056227) (lf 12148056227)) (node (lf 141300197744817) (lf 8043645209526441345082) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 138001460477972) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293082253) (lf 900814492802809900) (lf 11140382752) (lf 95118293082253)) (node (lf 129205167022243) (lf 1026906483659030556) (lf 129205167022243) (lf 129205167022243)) (node (lf 8486430125394151096454) (lf 8633995070778330677320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 60480320979018) (lf 1130534359360454692) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 83418980732527781374738436) (lf 13422878792) (lf 107763951239216) (lf 83418980732527781374738436)) (node (lf 16174686381) (lf 1116987273641639980) (lf 16174686381) (lf 16174686381)) (node (lf 7449731143) (lf 1117009263874195540) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 16846143582) (lf 2023669) (lf 2023669))) (node (node (lf 17594132414476) (lf 8486204919017992585240) (lf 17594132414476) (lf 17594132414476)) (node (lf 136901614297269) (lf 8634085131775761973300) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026697) (lf 136354475212896) (lf 136903762026697) (lf 136903762026697)) (node (lf 3187075) (lf 693631310576697356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 702645114081869848) (lf 10066591766) (lf 4630814725)) (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 116560715481146) (lf 14161600707) (lf 14161600707)) (node (lf 15906676933) (lf 138001058545686) (lf 15906676933) (lf 15906676933))) (node (node (lf 81605370723245044590002182) (lf 954862086377865268) (lf 14898937888) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 125354795368476) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490495625) (lf 1117002666804428872) (lf 13490495625) (lf 13490495625)) (node (lf 15906726093) (lf 1130514568553513002) (lf 15906726093) (lf 15906726093))) (node (node (lf 18143619768341) (lf 14228185172) (lf 13289062470) (lf 18143619768341)) (node (lf 92484965266054652776169490) (lf 136350985551916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14698569923) (lf 8634112170965712289876) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 828744803935240200) (lf 2040053) (lf 2040053))) (node (node (lf 4228112407) (lf 8412526029114077249560) (lf 4228112407) (lf 4228112407)) (node (lf 16711622809) (lf 9150422830154240180278) (lf 16711622809) (lf 16711622809)) (node (lf 52232909840411) (lf 136355548954736) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 828755799320117260) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 1053925885017407512) (lf 909828289865531414) (lf 1630343)) (node (lf 11208532105) (lf 98966515908636) (lf 11208532105) (lf 11208532105)) (node (lf 125907840311491) (lf 128655343566906) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911047) (lf 1130511268944838682) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 954863185889493046) (lf 909828290939273254) (lf 1187857)) (node (lf 3154468903) (lf 819749695953223724) (lf 3154468903) (lf 3154468903)) (node (lf 129206509478091) (lf 9150639012831959007304) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503521126143398363182) (lf 134703463465030) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 118759605084310) (lf 14630838362) (lf 108864402407486) (lf 118759605084310)) (node (lf 1098979476296319140) (lf 8633977045384704884788) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232775721031) (lf 1035953265466703958) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121139288) (lf 855785093397463048) (lf 8121139288) (lf 8121139288))) (node (node (lf 53328528744465) (lf 9150449835259330035736) (lf 53328528744465) (lf 53328528744465)) (node (lf 1564735) (lf 9150503894947532996662) (lf 1564735) (lf 1564735)) (node (lf 53332690034719) (lf 1130514566271811592) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195163) (lf 765694402843820052) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3211569) (lf 11006148628) (lf 548899)) (node (lf 15235080355) (lf 8634031073187070640152) (lf 15235080355) (lf 15235080355)) (node (lf 864796144299327646) (lf 8634103147273783115830) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 140752589668568) (lf 137998775795732) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1663115) (lf 1008892087498440732) (lf 972862187813208090) (lf 1663115)) (node (lf 58826892337187) (lf 9150485866255372320796) (lf 58826892337187) (lf 58826892337187)) (node (lf 47834058006599) (lf 8486511185782886891584) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040037) (lf 1130494776941264932) (lf 2040037) (lf 2040037))) (node (node (lf 12013756563) (lf 12885426187) (lf 104465013653546) (lf 12013756563)) (node (lf 62125695672337) (lf 112161729380396) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886871693) (lf 125358016593996) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248952559) (lf 1130534361507938372) (lf 17248952559) (lf 17248952559))) (node (node (lf 120409073868947) (lf 15704580202) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 1026919677798563892) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 128657491050586) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105589) (lf 76967961591820) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1597603) (lf 3244399) (lf 13288128532) (lf 1597603)) (node (lf 125906229436579) (lf 8486529178191163850776) (lf 125906229436579) (lf 125906229436579)) (node (lf 140750441922744) (lf 900822185827434554) (lf 140750441922744) (lf 140750441922744)) (node (lf 15504007331) (lf 138002265882644) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479093893) (lf 981879286095626284) (lf 108863999754272) (lf 112710479093893)) (node (lf 8633913990596238000266) (lf 8412697168098940895260) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646665) (lf 954873077937373256) (lf 1646665) (lf 1646665)) (node (lf 131407546245347) (lf 1130507971215212582) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 84022336846697872777953286) (lf 1117004867103031372) (lf 8191327243009885143088) (lf 84022336846697872777953286)) (node (lf 12953460881) (lf 119858310889516) (lf 12953460881) (lf 12953460881)) (node (lf 16040714443) (lf 8634058127770183745620) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 630578715964833800) (lf 2007219) (lf 2007219))) (node (node (lf 1286298) (lf 85772107743256) (lf 1286298) (lf 1286298)) (node (lf 12416639129) (lf 8634103146174271488052) (lf 12416639129) (lf 12416639129)) (node (lf 123709622395033) (lf 126459138850916) (lf 123709622395033) (lf 123709622395033)) (node (lf 3252619) (lf 7010456379322219577356) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 837753102903230488) (lf 90170020102166) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 8412490002516081475612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8338874188302428700867) (lf 8265123232001670463546) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1130514567211335702) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 1026919677798285323) (lf 96768029491236) (lf 1433745)) (node (lf 130304007577741) (lf 128653330300956) (lf 130304007577741) (lf 130304007577741)) (node (lf 50033081294923) (lf 8855419050058031251528) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177901) (lf 1130534359763107882) (lf 16175177901) (lf 16175177901))) (node (node (lf 48930482233367) (lf 123151745466379) (lf 13557497930) (lf 48930482233367)) (node (lf 12148170899) (lf 9150404814656219037748) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 9150639019429028773972) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 693629111553441800) (lf 2023543) (lf 2023543))) (node (node (lf 12819095707) (lf 8855256894083166552088) (lf 12819095707) (lf 12819095707)) (node (lf 32439015923739) (lf 9150449851752004452406) (lf 32439015923739) (lf 32439015923739)) (node (lf 51683154018330) (lf 1130485978969063432) (lf 51683154018330) (lf 51683154018330)) (node (lf 3244303) (lf 882806691430170636) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760533807327459983364) (lf 10201686040) (lf 1071957876451164182) (lf 79791760533807327459983364)) (node (lf 1450151) (lf 100066027552796) (lf 1450151) (lf 1450151)) (node (lf 112713432342661) (lf 900825484362317888) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 16845586458) (lf 15503777959) (lf 15503777959))) (node (node (lf 2214731785) (lf 1008906381418037302) (lf 7231979452087373643814) (lf 2214731785)) (node (lf 7449468967) (lf 9150404810258172526636) (lf 7449468967) (lf 7449468967)) (node (lf 120410416439491) (lf 8486457149184428113996) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192090799) (lf 2056376) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269787) (lf 1053965467167572064) (lf 130854635290686) (lf 1269787)) (node (lf 1499191) (lf 7822338320538517733428) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 15301640278) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018103) (lf 972878683709308936) (lf 17249018103) (lf 17249018103))) (node (node (lf 87046200935750735069642768) (lf 900803494129762328) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356211759) (lf 8412670160794827784246) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756454942) (lf 1130525561388253192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244321) (lf 738675003700232212) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 101166881308692) (lf 1204357)) (node (lf 1351717) (lf 1026904284635775000) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 8634112154473037873206) (lf 1581121) (lf 1581121)) (node (lf 17181712600) (lf 137999715434516) (lf 17181712600) (lf 17181712600))) (node (node (lf 42334217805837) (lf 1053928084040663068) (lf 909828290133966874) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 9150503880653881835548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630687948871) (lf 125357211287616) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974473) (lf 1130507971080994852) (lf 1974473) (lf 1974473))) (node (node (lf 29139004465171) (lf 109960223178824) (lf 108863060230186) (lf 29139004465171)) (node (lf 11216124835161333678096) (lf 8412670155297269645356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 129756131049612) (lf 9150639015030982262860) (lf 129756131049612) (lf 129756131049612)) (node (lf 1153054011731837104) (lf 1130525565549002822) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 8043618171440365453450) (lf 16643981323) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361651925158) (lf 1116991671688151092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865689) (lf 9150612004428334268512) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018097) (lf 891789696731086860) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 14898937876) (lf 1409359877)) (node (lf 12148056197) (lf 8634112137980363456536) (lf 12148056197) (lf 12148056197)) (node (lf 4765294659) (lf 7822338323837052616762) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 138003608223764) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 11543085067) (lf 882809985133166624) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 8412724189696705167388) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166948361) (lf 8634031099575349706824) (lf 48933166948361) (lf 48933166948361)) (node (lf 129207851638955) (lf 16845684774) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 100615582834835) (lf 116557561380948) (lf 12752191550) (lf 100615582834835)) (node (lf 8855301943827497320592) (lf 8634103141776224976940) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1071978770998051014) (lf 8634085149367948017748) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023603) (lf 675614712372822024) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 7822194189957278826520) (lf 1302559) (lf 1302559)) (node (lf 106115288703129) (lf 126455917625396) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008925627771322520) (lf 131956697071716) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3178761) (lf 765688905285763084) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 954846693215076376) (lf 7010528442413815775254) (lf 1105927)) (node (lf 12282290339) (lf 94568469331996) (lf 12282290339) (lf 12282290339)) (node (lf 46734412161093) (lf 8634085135074296856634) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780423) (lf 1130534358420930582) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695883) (lf 1116991672963498036) (lf 999900283352629284) (lf 1695883)) (node (lf 1062946280693907596) (lf 7527082324569524437036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 58829979639883) (lf 123158724870216) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855504637150434525356) (lf 1103492971191943216) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 48929945329673) (lf 136348502523990) (lf 15973417070) (lf 48929945329673)) (node (lf 12550824099) (lf 8633913994989921583156) (lf 12550824099) (lf 12550824099)) (node (lf 48384216547348) (lf 136353669906516) (lf 48384216547348) (lf 48384216547348)) (node (lf 7986798679) (lf 972852292208558088) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966841503) (lf 7822257240352062128152) (lf 14966841503) (lf 14966841503)) (node (lf 105015911276699) (lf 8265042165009354391606) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 1103473177297993736) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 1071957875780075532) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13490004101) (lf 810733698323546123) (lf 7969885235038023893014) (lf 13490004101)) (node (lf 12416589989) (lf 8633913981795782049820) (lf 12416589989) (lf 12416589989)) (node (lf 117111747289221) (lf 9150503900445091135552) (lf 117111747289221) (lf 117111747289221)) (node (lf 16711999717) (lf 137999849668640) (lf 16711999717) (lf 16711999717))) (node (node (lf 11879456909) (lf 12214919222) (lf 111061815083046) (lf 11879456909)) (node (lf 12819243183) (lf 9150422824656682041388) (lf 12819243183) (lf 12819243183)) (node (lf 8043708269824413548682) (lf 116561923440716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080995317913796782) (lf 138004682702958) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 50031738707987) (lf 15033524320) (lf 108864805060676) (lf 50031738707987)) (node (lf 34638307581975) (lf 8633995059783214399540) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 15704342614) (lf 1777753) (lf 1777753)) (node (lf 16712130745) (lf 104462731952136) (lf 16712130745) (lf 16712130745))) (node (node (lf 1335331) (lf 8633977029991542095896) (lf 1335331) (lf 1335331)) (node (lf 96111964126363120197550110) (lf 9150539923744552026166) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708908190) (lf 1130488178260787212) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227941) (lf 855768595756695572) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 108863999754260) (lf 1204359)) (node (lf 55528894275589) (lf 10201251864) (lf 55528894275589) (lf 55528894275589)) (node (lf 35738289045536) (lf 9150666024534118629430) (lf 35738289045536) (lf 35738289045536)) (node (lf 6778806339) (lf 138000520839188) (lf 6778806339) (lf 6778806339))) (node (node (lf 81000834017453136398098442) (lf 10470121500) (lf 8191210137324945391642) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 8855392004271011168284) (lf 102815948431523) (lf 102815948431523)) (node (lf 98531217821735768159698950) (lf 128655746220096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801099) (lf 16443015204) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 46732801155093) (lf 1035937874518523976) (lf 972878686393663536) (lf 46732801155093)) (node (lf 16174686383) (lf 116559775957036) (lf 16174686383) (lf 16174686383)) (node (lf 5302214727) (lf 1008922871206690900) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 1130525565817438282) (lf 811091) (lf 811091))) (node (node (lf 18143888236557) (lf 7379400274593406222360) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653868811560468630) (lf 8634058110177997701172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 126458870415456) (lf 66526426767385) (lf 66526426767385)) (node (lf 17248952513) (lf 6051207673089068548108) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 9060401163) (lf 6272586621870053474326) (lf 2483134469)) (node (lf 125906229502117) (lf 128653061865496) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 8265096210403906191418) (lf 13624713411) (lf 13624713411)) (node (lf 55531914428452) (lf 1130493676490096662) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 253969) (lf 900818890580885556) (lf 972886377069330464) (lf 253969)) (node (lf 26391299309580) (lf 123155772080156) (lf 26391299309580) (lf 26391299309580)) (node (lf 13490512069) (lf 1008916274136924232) (lf 13490512069) (lf 13490512069)) (node (lf 9224435015574619766954) (lf 138001058709546) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 819738705199775878) (lf 1035944471588290644) (lf 13154844740) (lf 819738705199775878)) (node (lf 3557187619) (lf 126455380754476) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 8634103163766457532500) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 9126969352) (lf 1859795) (lf 1859795))) (node (node (lf 6375612447) (lf 94568200896536) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280857) (lf 131953475846196) (lf 136901614280857) (lf 136901614280857)) (node (lf 9150593986187708924056) (lf 136354877866086) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3293449) (lf 9395503116) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 1026904286984699928) (lf 8191120063133374562326) (lf 581639)) (node (lf 127005875298467) (lf 8412526031313100505116) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042021381) (lf 125356808634426) (lf 55531042021381) (lf 55531042021381)) (node (lf 531485236082262086) (lf 1130496975293464602) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1433759) (lf 837769595577647158) (lf 108862657576996) (lf 1433759)) (node (lf 3288719403) (lf 9150395803058917769260) (lf 3288719403) (lf 3288719403)) (node (lf 99740291233316286277107722) (lf 9150611991234194735176) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856929839) (lf 1130525564072607792) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 119307280507017) (lf 1138774) (lf 7305793463174249873470) (lf 119307280507017)) (node (lf 3557179428) (lf 105565196386356) (lf 3557179428) (lf 3557179428)) (node (lf 1098997070630109380) (lf 1026943867054456918) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130743) (lf 7969741112153366380552) (lf 16712130743) (lf 16712130743))) (node (node (lf 53328528777241) (lf 102264782405656) (lf 53328528777241) (lf 53328528777241)) (node (lf 1126004372998078618) (lf 7822338321638029361206) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1126020317460381850) (lf 138001058430984) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227927) (lf 108861046964236) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1138699) (lf 837755301926486044) (lf 130851950936086) (lf 1138699)) (node (lf 1515685) (lf 8043645193033766928412) (lf 1515685) (lf 1515685)) (node (lf 7822338331541218279556) (lf 8634031095177303195712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175128777) (lf 16845832224) (lf 16175128777) (lf 16175128777))) (node (node (lf 1543675923) (lf 1116994971498381370) (lf 7305703380186586021930) (lf 1543675923)) (node (lf 16040452267) (lf 8265042159511796252716) (lf 16040452267) (lf 16040452267)) (node (lf 8634058124478159274122) (lf 119860458373196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 1130514569895690302) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 87421711769747) (lf 15301640203) (lf 122059079008326) (lf 87421711769747)) (node (lf 531454995955236886) (lf 8265096207105371308084) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 48934106603545) (lf 8634085152666482901082) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956054201) (lf 108860778528776) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3422871587) (lf 7822338305145354944536) (lf 3422871587) (lf 3422871587)) (node (lf 106115691405487) (lf 1026920777310191670) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610177917086) (lf 1130496974353940492) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227943) (lf 972862187813158932) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 262164) (lf 548869)) (node (lf 15235063971) (lf 8265096191712208519192) (lf 15235063971) (lf 15235063971)) (node (lf 105015911309471) (lf 9150593966940080570422) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510329888) (lf 16845471756) (lf 6510329888) (lf 6510329888))) (node (node (lf 1155211) (lf 954848892238331932) (lf 855768595756744730) (lf 1155211)) (node (lf 828759099600830600) (lf 8412616103305648078876) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630279) (lf 12885606464) (lf 1630279) (lf 1630279)) (node (lf 16175112393) (lf 2056224) (lf 16175112393) (lf 16175112393))) (node (node (lf 10403111059) (lf 1026926277217255488) (lf 999900283755282474) (lf 10403111059)) (node (lf 1450033) (lf 918828887755554860) (lf 1450033) (lf 1450033)) (node (lf 42336164282380) (lf 8634103159368411021388) (lf 42336164282380) (lf 42336164282380)) (node (lf 925744) (lf 16443277380) (lf 925744) (lf 925744))) (node (node (lf 120409073885339) (lf 15435874315) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841255) (lf 9150539922645040398388) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106505241) (lf 126458467762266) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056379) (lf 130851011411976) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597579) (lf 3277151) (lf 972881979022753812) (lf 1597579)) (node (lf 15369281699) (lf 8486511163792654336024) (lf 15369281699) (lf 15369281699)) (node (lf 141300197695665) (lf 8633941019886220738618) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 134703328296980) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479126669) (lf 918828887084204043) (lf 11811553312) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 1053928081825906716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035937878814244998) (lf 8855355999663247949896) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 60480320978986) (lf 1130496976098770982) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1237015) (lf 13422911560) (lf 108863462883376) (lf 1237015)) (node (lf 106114751766673) (lf 11543429164) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449862223) (lf 14227783764) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 16846274670) (lf 2056437) (lf 2056437))) (node (node (lf 15944663597068) (lf 8633778871607937433624) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526455) (lf 9150593965840568942644) (lf 12953526455) (lf 12953526455)) (node (lf 119311307448473) (lf 8634112179761805312100) (lf 119311307448473) (lf 119311307448473)) (node (lf 3195139) (lf 6051225687487578062860) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 774702708119928856) (lf 972859988789952534) (lf 9463472261)) (node (lf 30239724199971) (lf 7527046286976412385308) (lf 30239724199971) (lf 30239724199971)) (node (lf 15235342531) (lf 1008908577555529786) (lf 15235342531) (lf 15235342531)) (node (lf 15906676901) (lf 1130507970141470742) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187979) (lf 981883680853491723) (lf 999917870841004064) (lf 1187979)) (node (lf 95119232770189) (lf 8634112140179386712092) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270217) (lf 13422477384) (lf 14564270217) (lf 14564270217)) (node (lf 15906726061) (lf 16443064362) (lf 15906726061) (lf 15906726061))) (node (node (lf 13745439023113) (lf 119852807929867) (lf 972886383511928902) (lf 13745439023113)) (node (lf 12282405043) (lf 7379517383576880857140) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 9150621005030519259220) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 82472499068936) (lf 2007269) (lf 2007269))) (node (node (lf 6375596055) (lf 9150395792063801491480) (lf 6375596055) (lf 6375596055)) (node (lf 9150449853405433594008) (lf 102266795671606) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 50033349713947) (lf 1130480481410842632) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 7969759128750899150860) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 1116976279532273688) (lf 12349259798) (lf 1122313)) (node (lf 1368229) (lf 819740899860201500) (lf 1368229) (lf 1368229)) (node (lf 125908377182403) (lf 9150666026733141884986) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911015) (lf 1130512368456482842) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957193) (lf 100064618528822) (lf 12349390886) (lf 1140957193)) (node (lf 4228243499) (lf 8043600165833586163756) (lf 4228243499) (lf 4228243499)) (node (lf 120410282221763) (lf 128656283091016) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503516619794991923246) (lf 138001998348358) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 972878684850667656) (lf 14630469643) (lf 7969903271426765963326) (lf 972878684850667656)) (node (lf 134152768102578) (lf 8855337974269622157364) (lf 134152768102578) (lf 134152768102578)) (node (lf 52232775720983) (lf 1053967664244621398) (lf 52232775720983) (lf 52232775720983)) (node (lf 991350) (lf 891813890416492552) (lf 991350) (lf 991350))) (node (node (lf 53330676293657) (lf 105563317338136) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356244535) (lf 112162400469046) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001999) (lf 16442785800) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293467) (lf 101165136265236) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 101166210138132) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 9150539907251877609496) (lf 12013887651) (lf 12013887651)) (node (lf 864796144299262110) (lf 8855464076158700388406) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101313240) (lf 137999044263956) (lf 15101313240) (lf 15101313240))) (node (node (lf 1155085) (lf 1026906486007955484) (lf 828755800259641370) (lf 1155085)) (node (lf 58827831877675) (lf 109961632350236) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630151028807) (lf 9150593972437638709312) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876169) (lf 1130496975964553252) (lf 1876169) (lf 1876169))) (node (node (lf 14161240211) (lf 12886040640) (lf 7969849217236121141290) (lf 14161240211)) (node (lf 62126769446929) (lf 954857684774584364) (lf 62126769446929) (lf 62126769446929)) (node (lf 130305886822541) (lf 8634112166567665778764) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194289) (lf 1130514570432561222) (lf 16175194289) (lf 16175194289))) (node (node (lf 6862900449933387776138) (lf 16107044875) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802505322663) (lf 1035926877187522612) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332377) (lf 131956025983066) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105581) (lf 765688905285664780) (lf 2105581) (lf 2105581)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 972886377069330452) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 8855464059666025971736) (lf 12148121765) (lf 12148121765)) (node (lf 140750441922736) (lf 8412616119798322495546) (lf 140750441922736) (lf 140750441922736)) (node (lf 15772442819) (lf 2007060) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552835717) (lf 1053936877918584843) (lf 1507360) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 8634058096983858167836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933166964805) (lf 8265096218100487585864) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407546245323) (lf 1130512369261789222) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 84023517438318590189256710) (lf 13690830859) (lf 882809992917844030) (lf 84023517438318590189256710)) (node (lf 16174817457) (lf 8634085127377715462188) (lf 16174817457) (lf 16174817457)) (node (lf 14966972615) (lf 8855419056655101018196) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 5682227753418909384712) (lf 2056439) (lf 2056439))) (node (node (lf 10537353356) (lf 6641602569237720039448) (lf 10537353356) (lf 10537353356)) (node (lf 16711622839) (lf 9150611980239078457396) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930329) (lf 9150639028225121796196) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260675) (lf 7305604284502109274124) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 900803497418096664) (lf 7010510428015306260502) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 8486276978811053899804) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 8412697184591615311930) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 16442900502) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1695889) (lf 1053941277911760948) (lf 7969786163542802956324) (lf 1695889)) (node (lf 130303739076749) (lf 9150666010240467468316) (lf 130303739076749) (lf 130303739076749)) (node (lf 58829174317131) (lf 9150566955237920948296) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906676941) (lf 138001058758704) (lf 15906676941) (lf 15906676941))) (node (node (lf 48929945346057) (lf 125351037157387) (lf 1071967774337515594) (lf 48929945346057)) (node (lf 12550856883) (lf 100067638165556) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 128657088397396) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 84671522357256) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579355) (lf 9150404799263056248856) (lf 14966579355) (lf 14966579355)) (node (lf 34088820293674) (lf 105565330604086) (lf 34088820293674) (lf 34088820293674)) (node (lf 50033282596890) (lf 1130488177992351752) (lf 50033282596890) (lf 50033282596890)) (node (lf 3260687) (lf 12349177868) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740205138888510980100) (lf 774704900767711243) (lf 104463671476246) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 8043618171436002656284) (lf 12416508041) (lf 12416508041)) (node (lf 125908377215173) (lf 8265042170506912530496) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 1130525562596212762) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473609) (lf 1053942377691824182) (lf 8781505954281794551846) (lf 3288473609)) (node (lf 7449600047) (lf 100067101294636) (lf 7449600047) (lf 7449600047)) (node (lf 129206509461699) (lf 8634031101774372962380) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994831) (lf 134704671424600) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 50029725442067) (lf 1117015861950873696) (lf 8191327250706466537534) (lf 50029725442067)) (node (lf 34638307680295) (lf 918833285802065972) (lf 34638307680295) (lf 34638307680295)) (node (lf 4353854988144777773126) (lf 1053968763756265558) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 141303956299993) (lf 999900281473581064) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 87046201075363972919820312) (lf 8265042148516679974936) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738356211743) (lf 8486457137089800208438) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025195727) (lf 1130534357481406472) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 765696601867108372) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 11811553300) (lf 1335429)) (node (lf 55528894275619) (lf 1035911484024733720) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356162593) (lf 126456051843126) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 134701314785300) (lf 1859683) (lf 1859683))) (node (node (lf 80999653353768227677749252) (lf 1116978478823964700) (lf 12349292570) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 112160655638556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98530627489893313900199942) (lf 8634112159970596012096) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040009) (lf 1130511269615927332) (lf 2040009) (lf 2040009))) (node (node (lf 46732801122323) (lf 981894678989979720) (lf 8781541985277836836906) (lf 46732801122323)) (node (lf 11879702701) (lf 8634031084182186917932) (lf 11879702701) (lf 11879702701)) (node (lf 1062962225558880396) (lf 128656551526476) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974947) (lf 1130534361642156102) (lf 974947) (lf 974947))) (node (node (lf 8043618172539877081226) (lf 16644137080) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925142) (lf 12080300084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 125359358771296) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018081) (lf 9395404812) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 15972810772) (lf 2483101701)) (node (lf 15369412773) (lf 9150620972045170425880) (lf 15369412773) (lf 15369412773)) (node (lf 5033730115) (lf 8043699252721969889338) (lf 5033730115) (lf 5033730115)) (node (lf 55531981545509) (lf 138004682096660) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7527046280383705464964) (lf 819754097556504628) (lf 12751192096) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 8486511165991677591580) (lf 24741897609229) (lf 24741897609229)) (node (lf 48383411142724) (lf 8855392028460266979400) (lf 48383411142724) (lf 48383411142724)) (node (lf 9224444023324234498250) (lf 1130525563401519142) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 100615985504407) (lf 981901273039798283) (lf 972881985465417790) (lf 100615985504407)) (node (lf 1466419) (lf 9150611975841031946284) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 693629111150739464) (lf 2056419) (lf 2056419))) (node (node (lf 2214846491) (lf 774702704563159064) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184565) (lf 9150639001836842729524) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117015867454554264) (lf 136354743648356) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211529) (lf 101164465258508) (lf 3211529) (lf 3211529)))) (node (node (node (lf 73735) (lf 83571944112152) (lf 7453250300183650320406) (lf 73735)) (node (lf 15503515811) (lf 7379508363183486566428) (lf 15503515811) (lf 15503515811)) (node (lf 55530505183301) (lf 9150593969139103825978) (lf 55530505183301) (lf 55530505183301)) (node (lf 65428391780391) (lf 137999044313114) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1302663) (lf 12080021511) (lf 7231979450987862016036) (lf 1302663)) (node (lf 1062944631225090188) (lf 7822230229749414133804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 58829979607107) (lf 8486529204579442917448) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 1130514568956166192) (lf 1957999) (lf 1957999))) (node (node (lf 48930482233353) (lf 136348770959446) (lf 999917876880851032) (lf 48930482233353)) (node (lf 12550824083) (lf 102266661453876) (lf 12550824083) (lf 12550824083)) (node (lf 46734747664404) (lf 1053962166686400598) (lf 46734747664404) (lf 46734747664404)) (node (lf 7986798647) (lf 7231862342004387381256) (lf 7986798647) (lf 7986798647))) (node (node (lf 999903581552459926) (lf 837753099346460696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911211163) (lf 8412616117599299239990) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331868874) (lf 1130494775062216712) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293461) (lf 7231979437793722482700) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10268844169) (lf 810733704162213916) (lf 111060741341206) (lf 10268844169)) (node (lf 11879620745) (lf 9150422815860589019164) (lf 11879620745) (lf 11879620745)) (node (lf 125907840311429) (lf 112163071557696) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023753) (lf 138000118136864) (lf 15504023753) (lf 15504023753))) (node (node (lf 11879456905) (lf 12214255627) (lf 118758396592166) (lf 11879456905)) (node (lf 16040468655) (lf 9150449846254446313516) (lf 16040468655) (lf 16040468655)) (node (lf 8634004080183119200394) (lf 1117004865827684428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855513644349823500462) (lf 1130511271360757822) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85231410240267290920763402) (lf 1117018060974129252) (lf 118760409858116) (lf 85231410240267290920763402)) (node (lf 65425170161703) (lf 9150503893848021368884) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348821) (lf 1117024657037197398) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775325369) (lf 7969849198544423469064) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2617548835) (lf 8855337958876459368472) (lf 2617548835) (lf 2617548835)) (node (lf 11732417495893667069982) (lf 116560447045686) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123160269373598) (lf 137998104789004) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309861) (lf 891797393312530452) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1507348) (lf 1335431)) (node (lf 10773132750418740527108) (lf 8412697165899917639704) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362469408) (lf 131953610063926) (lf 4362469408) (lf 4362469408)) (node (lf 7181492323) (lf 16443179028) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000834017453136196747268) (lf 810742500255236140) (lf 108861986488346) (lf 81000834017453136196747268)) (node (lf 129204227498147) (lf 9150539909450900865052) (lf 129204227498147) (lf 129204227498147)) (node (lf 113812943986883) (lf 136352327729216) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076801067) (lf 16845668388) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 29139004465157) (lf 1053952273028038728) (lf 1071957878195994672) (lf 29139004465157)) (node (lf 132504104607919) (lf 981879282807259180) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989323) (lf 1026937269984608340) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 1130534361910591562) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 7822122132363240767512) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288719541) (lf 9150566944242804670516) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493385) (lf 9150639026026098540640) (lf 123709622493385) (lf 123709622493385)) (node (lf 17248821441) (lf 6272568601973985820684) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 136348770959367) (lf 828747003898052630) (lf 4630618117)) (node (lf 125905692565637) (lf 9150666008041444212760) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161584323) (lf 8412670162993851039802) (lf 14161584323) (lf 14161584323)) (node (lf 6778552356) (lf 1130494776001740822) (lf 6778552356) (lf 6778552356))) (node (node (lf 385035) (lf 918833285130780683) (lf 999907975236206624) (lf 385035)) (node (lf 24741830492172) (lf 8486529180390187106332) (lf 24741830492172) (lf 24741830492172)) (node (lf 14564270279) (lf 1026930672914841672) (lf 14564270279) (lf 14564270279)) (node (lf 9224444022773874507946) (lf 1130507971483648042) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 819742003801809030) (lf 1053958870097805396) (lf 999906881764573252) (lf 819742003801809030)) (node (lf 3557187603) (lf 9150638997438796218412) (lf 3557187603) (lf 3557187603)) (node (lf 14698586323) (lf 8855464092651374805076) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 972852292208459784) (lf 1859763) (lf 1859763))) (node (node (lf 2080595991) (lf 7379508360984463310872) (lf 2080595991) (lf 2080595991)) (node (lf 12953526425) (lf 136351522422836) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 9150666053121420951658) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 972854491231813644) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122439) (lf 1026904287253135384) (lf 96767089967126) (lf 1122439)) (node (lf 8486322024707295297670) (lf 8486313007608072929308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342723) (lf 8634112156672061128762) (lf 112713432342723) (lf 112713432342723)) (node (lf 531485236082262054) (lf 1130500273828397082) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1695903) (lf 864791188308672523) (lf 118758262374436) (lf 1695903)) (node (lf 3288719399) (lf 98967589650476) (lf 3288719399) (lf 3288719399)) (node (lf 99740291233317385788735498) (lf 125357748158536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897103) (lf 1130534360165761072) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 119309428007063) (lf 1008926169741606923) (lf 107764890763326) (lf 119309428007063)) (node (lf 3557179412) (lf 900818887292551220) (lf 3557179412) (lf 3557179412)) (node (lf 134154915848402) (lf 1053965465221333078) (lf 134154915848402) (lf 134154915848402)) (node (lf 16577781943) (lf 93467615510536) (lf 16577781943) (lf 16577781943))) (node (node (lf 35736342732817) (lf 7822284261949826400280) (lf 35736342732817) (lf 35736342732817)) (node (lf 1126004372998013082) (lf 918834385313693750) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 1103486371437723656) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 122055186694156) (lf 3277079) (lf 3277079)))) (node (node (node (lf 106507) (lf 900805696441352220) (lf 738675003700281370) (lf 106507)) (node (lf 1351817) (lf 8486367050803601473564) (lf 1351817) (lf 1351817)) (node (lf 8412634141899923931268) (lf 9150539929242110165056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1974503) (lf 138001460477984) (lf 1974503) (lf 1974503))) (node (node (lf 1812111379) (lf 12483387450) (lf 7969786166841337839658) (lf 1812111379)) (node (lf 12819226791) (lf 8412616112101741101100) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 8634085144969901506636) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 16443228222) (lf 1974385) (lf 1974385))) (node (node (lf 102815008792731) (lf 1053968763756265479) (lf 8191327255104513048646) (lf 102815008792731)) (node (lf 105015777091751) (lf 8412670159695316156468) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348809) (lf 123159932829786) (lf 53332287348809) (lf 53332287348809)) (node (lf 16711884985) (lf 8191246156226359771144) (lf 16711884985) (lf 16711884985))) (node (node (lf 6644097059) (lf 918817892639277080) (lf 6644097059) (lf 6644097059)) (node (lf 106115691405471) (lf 12214517814) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 1130500272888872972) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 93461307195412) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p37716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aec169808324e21cbc39b86711e4e3a5c3c292b51d6a3c4c0fd852504fe49e493381731b0d4aee938872f0e6e19c459e52b98f9220d43df52af8f0e1e0c04582fb05564abc92e52b783a21e243c38ec905f6103c20983810861297e04380470165293e5278a5f04322afa95ac78718c149f602381b0903f14842928f0e8f671fe440087a50f661ed440f927ca5671eb4958c7cd01894abe04381d10f0e1e0c17d82ab08260b1c1c08286a55b03143e487cd0f4a1eb43da881d24fb49f403752ab85f63af2954c8011052207a952c05b00ba3aba950c1f5055d4a4e0fd824a9d2f3a5c9498ddb252b03b473c5293850a3b3a91cc7890f0e1cec3978399244b10c42055215887215ac24e4e979e4e4a749388ea905da3a5c0da81d1039a397c04092929d2f4a5404392711d523c9c95292391d763a5c0709215244a4a8290ac1fb05da016c3c287832532397c90a824b0cb23b4c8e18ed70d424a5c76e92a78b8a363290ad2991cbe4a74176805b0ffa1eb43e680c503864a5c76e4e97a4e23aa4793929524723aec0fd8087254a4a74176805b0f0e1e143c1873b0e6e1cbc2078413074e0db490a8e970732092407192990ffa397c3d687cd018a070c76e852f0a5619c47698ed70cb21a8462f81731b0948e63c4878705f648e2952c7870f0602040418e5f1d76483c17d92a380520aba950d29d05da4a4e767827d050a4a4a94fc2fb055d48960439224a52b3c9c94e92711d520bb402d878724ba37fc91b807f1d764a5494f92a32542031420980d3244b39e40db81b91cbe489472152a383f601fc176805b0f0a1e0c3e587cd0f521eb440287fd0496196476991c31dae1a8414a82b71d2209f4767529fa53e37fa94ad2711d52497491b8ebb03f637fc793929d05da016c1b682490ffa1eb43e69295254301fc0da92a0a52b3aa492e92371d7607ec176805b06da09243fe87ad0f9a37fc03f929d252a4a86062929f81d239e294ec7850f061484292929b9dae470c7695295a52a4a6472f81b71cf14a660449224a52f1e142fe52959c8606e473c52939cf23a446ed92731c854a468e18f14a51f399c8e18e68a51b01ac001812ca5171a847745289812e0c443e0883710194a1e94180c4a4ff49fc062528590661f72941c7dd250320cc3e6527f8f9e46ec09648138f66204a93ec007093149ee04080831cb949e60778de8a4ef39740df8e409d273a4c1598ebca4eb20d43ec527380b200dc076814b243b01ac062921d0f6949c61388eeca4df09c475e4e978f121e1c06592129ba73a5c6e984b11d3149b63c3878304120aba935c64d093949a63c3842106fe102a933c2df00b61e1c06292230f9a10543d6840b0ffa0db41245265a45210541b6840aa47b48f43fc5263906a1fe2930c7890f0e48e62099239081d497e41b87e4a4bb1e2c3c3878305aa0b6404582fb24b1496e16c925984060aba92bc52b0bf9495641a881aa4a720dc3e552518f0e103c07184150a3607ac062921d0fd1493e3c38785032702240c9524d88260bd421852158e761cbc030806307324852925c7a50f6a01aa924c1cd241d491e02d814b025a491612492438fbe20bc3ff5241825a01ac91fc7d9247b20d43da523b906e1f5291cc3a7086148de3c38783245b022c916523581c217f28d9c08d236548ce3f081fb04921ecc40052318c361a92917c801018a1ecc3e852258f0e1e14912522d85f60aaa915c089244948a60fd8248a44f17f47955225820e065a911c3112443031490fc80b243b20d43e4521b84f210c290cc7850f06148c28f92179e2e470c78f52158f0e035c06c8412a42710c420752118aea1d928e0c2372381483e3c38785241b02240cb520b8a5e17f2904cb3d240f1d3c3b3440d8b0a2c9a205c40d01ba102a902c7870f060c0c37e80df081d480e3a484690ab90836105820d0e8548061968430a3ff1d3c3b251f78e9647da8fec30708311da62c08768a3f714e42aa51f98eaa12442b751f7868e0d9a8fac5830c0947ce0ea840f23e303842fd51ef8eba1d143cc83ab0f0118160f38604a3db081c01751eb83ce106a8f4c74506920ef41b351e78a7a172a8f2c1e10835478e1dc874906920d9a8f0c77f0c29477e3c383dd07be0d541544333a3ba1d0a18fc333063e038a384c7090f254776014802b0c65476e05381aea3b31d642c191d7825215c28eac7370e521e4a8e9c2fb054d474617c82a8a39f1b3c2398510a39b1b142758510a39715e48e4c5390aa5471e102820307c147161ee83e10116080c17d82a8a3870234294844309f947063a583b306c946fe3fc91bd906a202a1f0c78707c1128e03284a2a37720bc3ef51b986920d928dbc0d501b600ba103c205040e1d0a8dac0650a52128a8d9c52b09f946c629980e2a35f1e0c3c38c64a35b0bdc37d51ab9bca17146f645f78f3e1e4a2f9c5f701be17ca8d4c241045a00ba8d3c7530b361da28d2c72b0f25468e26985c8a3430824153519f8da61e4a8cec7410e66072c0e68396a337134c2e75199821e06b28cbc7510b121da28cac10f0321464e3a98768a32315042a1802ea31f1da438d835ca31b1b6c36e80c4a3170c2c383518986820f9c1e7518784120be412f4c838bc231be29e85c898db31b42c0858518dd31b6636859719052f565ea8bd10b2e2fea5eac5810b0a2f528c2c30b0575) (ReplayFast.packedGroup 6 0x20cc3dc4c1580b64aea3d6c7850f06148429287a59d62470c757413380b20314941813286e71e142b585fd1d6d0c361b9927124423ac47938e97061a48e43d28ea701061e0c3c291c31d5e149471f82e3250239d21b9c30d24e248e413e83728f4b02343c387850f060bec157802d09fa037c371c40f074e104a1b9c05b06e648841868f271d2e0b8c3c28783050a1b8c8e18e4d1d3637940fb80ef006e325c3d683130db21e923d6c05b101e1eb43dc8c14992f0ac415992371d891b8e14286e31d3d1e9612587f90f4a1ed460ac06b02963a0a371cf27061a394496383730f161e2437186590db2378c38a8c1514811b8e74b927903ee016c79382e30dc6092a60ac14b1d01260621e85188dc737a43fc87a50f6a00dc035849d82963a1a1b9d2710e5e3a5c9108787093a102c39d830d07320dcc79387870f0630543718ec51d62022c17d82ab055e103c15881f51d0606d40ea81cd01e23c7473485270102499a371c0590f0e102c1b68f2705c61e143c187370e5e02348e186711ade038417d84fd1d4e3b0c01585250cb2492464b8981049e49dc3fe87ad0f9a20b4062830f0dc535be3c18785238602343c3840f01be075427e802d055e35bc7534c158f0e1e143c18e4d1c82023417d82af081e00b406f84fc893b488418692710f0e1e143c19265093a3934720808d182912769329221061a3a5c9388f270f0e1e143c187370e5e4a9c04691c30ce212747538c1585f60abc016923909fa0e9c51ac0df0825127639d872f093a0e6495592bc893b1e0c3c291c3011a016417192c7074e4af407082fb09fa3b0c73b802b0866149432c80f10372492460a8a350252127440e927b25654af63c18785238602343c3841301be075427e802d055e35be7618ecb0cb215ac6b752a78f0e1e0c7628eb101160bec15582af056200a40fa92391d0649241d380f1037239a4209808103aa499c2938f1ca4cb48841b98ee924e20dcc7938e971d561cbc39b87830f0a470c33882e31dce196495e8d88a4bb1e143c187a9a3863c4a1b9c08324420c347938e9705c649c43c2878306e63ac471f8e7523864a042928eae86e73a5c142927904fa020c910830d1e4e0b8c3c287830f520acc71e8e9b24ca470c0dc8e990a4a0dca910ce97258a4b24793925d0d424a9c96292210a42021474b82e306e606e43d482b324c94b2e3c18c9ca4cb09f473947a983f6016c3c38295100620143d287a910161fec9328310a58f1e1c1df83ad08150dce0fd805b05c61e1c3c19267018a0acc3e687ad0ffa48a41b6837308160ecc1ae8bb8a4bb4a9c9628f270a42021474b82e324ba48dc73b92c7050a3762963c1b924e609f4747525da58a1e2c92e827d05a5497692e808705624a9c96292211e4e14840428e970f0e1e0c17d82af005207d492492c724ce4b2607880ef050a3742963c1b9037e395a953d2c524423c9c2908085061a3a5c3c38783254e390404582fb05560abc158802903ea38ec92480f11c7206dc93352a78f161e0c14486a104fa38f416992a6a58b49c41869238a5870acc6fc5221a4e2488475552bb806a01aa910cf2724e23a5c18692211d4e1a843c5878304fa0b4c74692a785662d02940c1b9050a09f46eb92731d19488671f8521010a0b8c3c3878301160bec15582af0052088c9248e8d1cb606fc91c8e7524e60a146eb430da4e24a0418643cd9d621964787430d861a0f324bfc8370f8125869108312879b49c475a430d9e4e49c418683cd1d923a5c3c2878312c2470c4bf82b31d3609f477449619e4e1964789465586da48a2327c7850f06396c73486592386399a1e6cec903a24a6493d8e9724e23c9c3c587890f061a841e68e5b0c9e0acc72c827d0caa1c546e046558f121e0c18584311939193e0e8929903f6016c17187870f060a5440188050f4a1ea440587fb24520db42058415062203bc5a089611b9d0f367938ec903a20c3493892bb0d424a9c75b92c11d5e195432786a107994aee7938ec90d420c3432b8651079b4aec2e38723079a46ba95dc7850f06363295bcf1325823c92953c7850f064a9a957c04d01650c36938830d1d924a063c3878301160bec15592af12c307443c587890f0e09fc14282d305f6484a186c1d1256e4b0494c8f271d2e0b8c938830d12fe1a846c48e5b12c23ada6c4c08300b607ec94982950ff6322641b880492c33c9c9388e97256e0744186897f0d421484144808305c61e2c3c28783038617144b08b2b05a609f413f8c89018a1f343d68eab0ffa4a4a644c0ef1bb925fe04181d125821e0c3c291c3253239a47588f1d038607ec29392bb24cd0c3604192c10f061e148e1929905c60acc4bf830b061a32247348eb11e3a070c02d92930a4e48ba6c2d2810ff932263c287830d423c94644805b258a2582644c5210d423c943c487850f0636143d687fd2526396c74685c504fa10c46444d85905a1b9a4bfd2c125320b8c96185210d421b8c41687ad0ffa25fc75b898980b64a4a4bfc7850f06262433f897f258e36124c4c7850f0626246c492c7a5264b162e28e5aa587020c96087830f0a470c94c82e31cd23ac478e805b2526149c0e187fd0f5a1f3495d80c4a58314bc94b52bb81e23a0a95bd2710e6e1cbc33892b7257a4aea95fc4570c7d4af63c192b5051e36ea95dc1d1253239b43c592b70512)) (q (ReplayFast.packedGroup 6 0x392c0168433087a097c724864d1c8b12c424c43f7a532073c7298e01039a391c05f8e3f262e39041738e3b01da06d402b8083018a1f3c417881707ee105c72282691c8523de06f80dd0f06237e33386fc817f073c0e69299036a037402b80bf11ee38ec7238e5301da0bac70088df266a03143e688330ffa037406887830f0e48a412492a11c81237e94c81cd11ee391c1758e3b01da02fc39d872f048a0e740b686e300ae1e242178e43082e237c99c48f780ce23dc9a080ed24f239e29a0c0bf253206d49a082eb24824abe957814b1c21490e06e80d10f061e1c9148249254239da920c057251a20a440082490016001492048f7817e073c0da80dd01a2015c3c1878726820bac92188f71d12052c9468829100248a412492a11d954a3602b87bd0fc24a32921d34105d602fc0da80dd00ae03b40738df7264e384473b814701fa48a4921812c91ef4d0417580bf036a037c06e80570f0623dc41787cf0ffe092412780090c9a031437e918d8a4e486247bd34105d602fc94c81cd0e761cbc122839d02da1b8c0da80df01ba015c3c19343267a23dc9a283250df2307c74586d9231a36166c2824ea68b1e1c5e392dd15de0a3c73b5343817e4a640e6873b0e5e09141ce933ea68302fc94c81cd0e761cbc122839d039e015c3c292db1cfe3c0c076814b00d61eec417933d18054cfe3c28c02a67b1fbc3ef81b501a2015c3c28787029604b409880fb0bc206540cc81eca67720bc40b53379cee4c5473940bf817e05b437181cd2532015c3c48e3b1c8e03b41759337085e4cbc20b890d26734a6471d81cd1c8e105c0e78e531c0206d43c3922305624b74720828f1855492e92587c8a66f4a640e78e531c02073472382eb1c7603b40da805701ba4cd406287c9106a1ed4706803502a201aa99ac08300fe3904999d3271be538063c287830a3e148c72691c31c9502fe0e680dd01a2015c3c287830f0e0dd496d8e7f01da052c03587b50f6e20d441b87c90fb21f0499980bf05be0b947688ebf25ba4c9c15782b11c0200a404b819903294cce0e68e7f029603b40e78f03036a015c3c287831c4a03f4097856b1df2470c77e80852663147c06252e98a3e148c974532f9da20dd4721532d8f0e0bd496f532ba35e309a929c00f018a494c3d352598f061e1c7488ebb0116496298ac20326294ca603081d302754c9e04387830f0e0b1415553258f06146c3d68eb926470bdc990c70f0df14ae695c80c4a63f1f2c062531d81da39d298dc0ff01fa396c94c8e3ea6333aec1e58ed0a62f022c97e53158f061e1c04582c305594abe0a392aea62735bc0f5531180ae039c04b806d261f325c3e1530d820204b2985c53d0bc2172a984c787039a4c1e17a840ea60b020c14952fd8f061e1c97e5303a5320582980c05701da06e40f5812d250a1fb297fd299093a3834957c1511c7520262ba86108f8f202441487c68597021c07a82cb255d4bf610482f9055d269e4d38119023a2a6a4d3ca0d0242269a97dc8290f614be641787cea5ef1b5c33852f58f0e108420552e18fa20312909ce632532391a458d2991cc11c9e19d835e8dc71c9c97086e3242622c478052ef8cfe1bf2976c2711dc149b67709205850a37828dec2af1d7d22c694c8789237a22c421792f0916322c439d872f0f160e741cb825924da098c16992eea37b22c439d872f0f164bbc8d7839d072e09649369204a35f105497691ae9007200c8de8310a5e31e0c3c392f0a5e70cec1e952138dc64b843c4842f24254bc69768c2691631e2c3c1808b010e0b5445852139cae4b8472f86e31cc61e0c20b8c9c8dc74b8437192131cbd481613182d28dc74b6439d872f25324b9c0e686e3240a0e62970c72725c14bae2108e60a5c34b8496c873b0e5e1e0c3c38b410642102c20781d1050209b41cc52e1a35e1cec39792eb1cc64bbc19092ed05024b82977c78316814bb63c192ed07ce3272976c78318354bae14092990f064bac1908b40a5d71e0c64e873b0e5e0e5c8d787831dc20f9c60d47278e4e46ba130c26107294ba692e8efca5bb02243c1878725b94b9e3c392d925bf073420952dd855a0aac01480dd241d1c9e39383e525be0f4c1a08e6d25324b72970c26d07294b7e96f92e125cb09f473052e19cb20acc72f82811cc14b7e1f2878325be0f9c64e92e10f124b8e140842ea5c31e2421652dfa5320f9496ec73b0e5e1e0c60d839704e20e72393c7270e761e0c1e883410676306c5dc83a106cd4a660e59298a5b700d471252d986064b5e17a830c8fab1f5441b87b6a5ab0cec1e852cd9cba1a8473452c38a761c8a8d5d1ab1b9d48962698f1aa4274b0c18387890f0e489496192cd060e0c34181873b0e5e1e243c3839903a2484a969c6650df94b463c192baa59f0b7416f8ea6a59b0c1c902c30d0f1210c43c3840b04b648123d2c5230a3e1e92964c0f314bd4b163c392c49c2b38540a28e3ca5874b0c95952c588260ea420752c386061e0c37192bd81be4aee37e867f0df11b8e3c386e2a55701840e892aaa5670c1c18652ab870204e2953c33b06b94a0614a80c524a6201293bc8351005378e6f192c31bf9499e0a5806aa4cb1e143c18ec523863b0a924c08b05f61e1c3c182ab055e0ac40fa9266a47320cc3fe52219c82386c6ec8e97828e04b26f1c2b9056a3a3a6b7c7ed192f) (q (ReplayFast.packedGroup 6 0xb7c06f80dd0f061bf437c864d0dfe092c3dcd1bf06291b7e1578e76849b1294256806e80e301c4743412b8f0a1e1c99f83e718a5049e3c28c8a80e3049c1268eb503aa052c07680571bf649ac09587ed0fde20cc41787b90fba1ff43e7881100d6052c0da8057000604bc0a580ed01be037406b805700e212b436f92591dba0b94949856b0c9a12a476946df800a000407681b501be037402b878305be0c54062824b0dfe1b7c37c8f26825737ec0a580ed036a015c0f5819902561f643ef8835105e1ed440587cf0ffe01ac0188001000a00cc76d81b501be032c06e80d10f060b7c1888315018a092c15886ff0dbe02cc37c8e0a825706d4076814b03d607c43c4878702560db42058dfb0862075405f8057249639bc723812f01fa383a935c7890f0e04ac1b6840b1bf610c40a580ed017e06d406e80d100ae1e0c13187b50f7220d441987d90fda203c0f881eb2496397c16f831105620acc1558e5ca49707540da8101033604bc71a8e478f0a17849638a249bf704ac1b692f51dd9098e02b8e46824f3c040da812704c6052c07682eb2481098e09380bf049a052c72d810104c64c0224bc3cb07e9049e09380bf03ae49ac72d8ead04c6125a3e2cc97101d125e3e28dfb017e396c126814b01da06d406e80d10f061e1c0f584970fde0fc41e5882f1d4e2044155932705620c4475447c5817e396c040824d029603b40da80dd01a21e0c3c3819d03d6125c3f783cb105e3a9c3e282ab056200cc04b4497820202049258176849b1e1c20a824d06da102c9358496a37b037406887830f0e07d40fd91bca4d70dd4780526780ae01c2925c7850fca20dc3f581ed0bfe17ca24bc4150f0e09341b6840b017e3ab41f381ad017e396c3c38a7904c7066c70c424d829603b405f81b500ae098c0958e5b01024c343ec87df106a20bc3da87cf049a031424b8e8d1c8f00dc035449781da032c068805700d600c40198dfb059602cc75482c7259d0fde0198e46849b1e9475b81d51d5a105c9928ea88257052c07680bf036a3a940958e5f049a396498a83f71cb909360a580ed017e06d406f80dd00ae1e0c0fb9241251a0bb44148e7110020932095c1b51d4a04ac0a580ed00ae4c343ec88350f6a125c6ff803300d53a960a580ed05be490224bc057029606d498687df105e1ffc3ec88350f6a03b406f80dd0f06125c920806b05da001401b866f049b093432686fc9c8f067404b466f9d9a4c547524497829606d407683f785ca4902131ceb5017e06bc095c057029606d4095930d0fb220d43da87df105e1ffc0a580ed036a037c06e80570f06490403582df05ca0bb4002803724b20934993864d0dfa3b32095c14b01da02fc0da80dd24820b7c1728e5f264e397205fc0df01ba03443c2873b0e5e1e0c3c39299039a073c05f83f70256098c1ce931d1d5a3adc73a88f71c8e3a9c96e82af056200a4016819509fa06647588085092e105c99f8ea9267a4c9c4178dfb0f8a025a24bc14b26024c6c70c4263a62e098c90c84970cdd48660418ec88cdf19bc74ad3171d9119be1fb9299255e09a409583f7039a06d402b866f00064b6c09682e7250d206e02b921c8f830b9c16e8ed08cdf07340da805704d2126c06282e71e01126e02b924a84d303b47434263839e3c92095c3f7017e073c0e681b501be037406b80d100ae1e143c1836d04d23adc7818e89262e03b40a58ecb1de6020c17382631d4600dc0fc927300d61ed441a881b0f4619bc78e91c309fa3c540168433087a097c0078f0b0c9a04ac258849a8cdf037c06e87830a3a148478a8f2b07db19bc37e426987ee02fc0e681b501be037406880570f0a1e0c3c38269263a3ab473a814b0f4a23dc7238ea725ba0abc1588029005a065427e81991d6202141f688370f82025c6fd93271d52105c170922287db1f2c3f580c507da07aa723c0bf11ee1e941fb8e7502960734756931d036a015c04182e7243923de01a8e188f4b1e143c187a484d309a424bc52711ee4862134c3f7039a015c24b881b106a1ed4723803704d23a5473f42699c8e00dc24b881b106a1ed498b83f700ae09a473b8e9581da499a747c2ef1d9909a624b881d10661f340da805700ce020c173926b018a03b493c82691cf1391e24b881d10661f340e681b500ae49bc1318e8f1d2a39cc04182e71c8d49be24b881d10661f3498b81cd036a3af413380831d2a49ae02b82e71cfa391e07680c49ba7105c18a449787ee391c935826701be034402b80670f0a1e0c74d91c309fa3a64219843d0ad6374c24b4e8fa62e3af41318e8ea4d70fdc02b81cd06da391c9359317254249ba935c0df01ba035c06887850f063bf48e184fd1df200b4219856b24d6097a950c08307ee06d4173927304e239f2723d31707ee05b437181cd036a021472386a11d7e39dc1778ebd04c649cc7474e4786da0fdc02b8e472542193490a93350cde3a641318ee6a66b3a941318ef4a543037c06e80d70f06097c37e82011d49391e042931707ee07340da80df01ba1e0c95086fd010a4c5c02b864d242a19bc77c8e811c8e3b0a950cf051d163b34723c2e724e50fde05f816d0dc6073c0e69299036a015c71f8e3b1c8e394c98b80ed1c02390404182e7018a1f34419881d07ee0db49508e4d0d4223dc72a52a181be037406b80d100ae1e143c191c309fa) (ReplayFast.packedGroup 6 0x93602b87830f0e022c97e82af1d62007c01681f504060bb474d80c5006e1f2472488350c9a09341e64f09992e201a701cf2524ba0bdc16d80e101a617140e1808100ae1e143c18f1b238613f421e8edb1e263c2407785231c052bc62588af0a48f01c43c3841306da3b5c33382dd1d6207ec9238e82852f0ad414b525da4ba49ae2e28f1aa4bb14b496852598f0e022c3c182fd055e00b43c2852d09f9492e3268e48a45f0f2c629521f87961e0c3c386a118c93c1671c8f04a42f1e143c19216a37b1e143c18ef91e06470c2e28efc9e2b49942e28eca9e0b3afc1748f049e1703143e488350f6a01ba769ce770336386a751c147025d3a3e02b814b025d391e37192cd1ce139163c285c5156538e61738e8e9c0703143e488350f6a015c6fdc039096201ba1f6c78307d92bc602b92ac86f30f2c615437186f20dc4391481fa3863c723ecc14b26011f4640f8f170a3a3c7a2e1c19d082e2a0a1fbc7c901890a5e20b83cb15e101c69388070817f1f041708ebe80e302fc0da80df01ba015c3c18e470fa2074414b86f90dfe0fdc0388e5b1cea3ab475b87a5010203b406287c9106a202c2e18dd31d51170e6fd829680e303743c182971c8e034402b878700e2170c74480ed1bf63b7420b87d903ea07ec1578eca8b870fdc06f80dd0f060a5c37e864d017e06d406880570f0a1e1c2e18e5701da37d470182af005a07d427e8e49010a39a2701d27b1cba37e60fd8e489beb1e143c1851f0a464a3a2e1c5c31d0d1b7e06e80d10f061e1c0fa81fb0dbd170e076808100e20fdc06f878301ba0a5c37c86ff036a015c6fd8df50b86031420b921f062937d606f80dd0f061bf406887870a3e148c40884170fb207d40fd82af24c920463328ed28b870a5c6fd8eda80e30fdc06f80dd0f060a5c37e864d0fa207447238071036a015c9098e7f237a3c0c04080ed25d239221fbc0df0f06037414b86f90fa2074406887870b860bac16f82e51d7e0fdc76845c381be1e0c06e82970df21f440e880d10f0e3ab417382e11d4e3aa41fbc32505550a5e3e881d1052e0dde1bb82ed05de3ab21bbceb905d63c1214bcf2704d21f440e88e47017e1e143c183771d6e3c0c73783f71d960f2c14b85210a4a4a4478e429787ee3b2c0fd80bf1cde02040da80df01a2015c3c28783018a1f2c3e688371066201440e82970d423c748e184fd1e2a10cc21e86591c8a3c2a1fbc0bf1cde02040da80df01ba035c06880570f0a1e0c3c382af005a07d410184fd1d463c7401b85211c92031432686590f923c5441a824c86ef09a43e881d1036a015c3c287890a4e0fdc21783771bea020406287cd106620742e188111cea3ab47588df91d51380620b8c8a902320443c481d1085e037406887850f061e1c0fa81f7237a0abc92c8e771d8a37e620b85c51915204629381b500ae020406287cd10661ff43c481d1085e3924124865906da38046fc88111d0617140954e018c9a037c06e80d701a21e0c3c38ef91d7e0abc01684aa9bf3204420b8df90255204604085270f0a322c4088df98b8a3b5a6fac7890fa207442178527017e06d406e80d10f061e1c72d8e631cae397c72e8417055e24340fa881086ef1e243e881d107ee10bc29380bf036a020c1bb8e5b1cc6395c72f81fb082e20421fbc52704d202fc0da80df01a2015c3c2878307ee1b8c72d8df524f6397496680c50d42470c27e87cd0c9e399c219843d1066399440e8e449beb02fc0da80df01ba035c06880570f061e1c1579327005a07d46fa807f0066031472487c90c9a196441a8e67049b1ed412643f78a4e09a43e881b501ba035c06880570f061e1c04080c50f921f3441a88330f6a1ff41bb83f71cea39dc99b82af04c600a4921814306da04f21fbc52704d206d402b8081018a1f34419881d06ee170c3e7882f104e1f2441a87b50f7e037406887830f0e37e42e28ec505564c9c15883f71c0537e613481b50bda3b2405f80dd0f0a4c9c98a81af156607740ce82631bf1170e06f80dd01a2015c3c287830f0e132c27e802d086610f41578ec11d4e1a7c93243778a4e09a40da8057010203143e7882f102e1f440e887850e6e1cbc3c18377238619c42e1469f8cb239122e1c7d103a2149c0da8057010203143e7882f102e0ddc3c38f010796318492e83f98cb23ad21bbc1b50f0a1e0c1bb92871df90dde3c287830f0e0f2c62983f918ca17142e1869f1d620ddc1b787228fa3391c03880bf036a037406880570f061e1c71c8e3f1ca602049258e010fa23904157802d245e3954176926b1c9203bc07393331c8549ae06f80d70c9a19642558e4aa45f01c405f8e391c8e394c06880df0f061e1c06e87d11c8238fc1558e01249602040da80570dfa1be4326926b1c920b7c1928e429c9348bc12547d180e2391c7298e011c7e492c05f8e39010206d406f80dd00ae1e0c1728e491caa1bf4326824b100220a43e8926e9c9301c471f82e51c8e394c70080bf1c721e143c18e491c9a4a1e2e286a11b19392605f8e39010206d406f80d100ae1e143c191c309fa392c219843d0cb239242588499103a20cc3e6926f818a49ae0768e3aa497037406887830f0e07d40fd82af1c81391e03881d31ca11ee63dc824e9bf7037c3c180dd26412046176805701de03143e487cd106a20cc40587fd062a092c36c92ca8fb3)))) (q (q (ReplayFast.packedGroup 6 0x3143e688330ffa0274911824906da04aa8decedd0ad6390a722d2cf05ca3aa21fcc61f0d4d05ee0bd83f91c893c8e2998f249c8b3c0404e87850f0e48bc74a817a9b0b1e143c38c5298d302744b2c7850f0e48ba40fcf27231a149495b417b82f61e1c17a8071246919be6c280c4849b0b94914417b9e020274038878502f6146c2fe851b0f0a1e0c126918d1e561494290881f12c9093628d8f0e82f705ec634809d0f0a1cdc397852f0a663a348de92871d6905ee75a81c10102015c0bd8f0f06ee031404e87850f0e19bc793922f0f061e148e18487038202047928e4524ca0bc41264e4580ca0274038878512d2391407182f11d9139160b680f51c0e3a1c0d787f1833a3912337c09d00e21e1439b872f0ce2259493d866e82f7070404e808100ae1e143c1878701aa03840bd8377018a1f2441a87bf0f6a1fc462983cb1d92381c98a82af055600cc74f81f50562098c10f8097023238c2337c09d0f0a1e1c917866e82f703840e0809d010201c402b852d0a623c6c7928eb51e2610e417580c50f961f3441b88330fca2074769921509323944259817b1e453b4e3c18ed2a52b022c17880e2a523023427c49658f0a1cdc39787830f0e3c5c3388d8718a636344b286d90796363c76182f10f061e1c04582ab251f0cac07152878ce249ee32c8d869da7193438786f482f7036c39d872f02f6050409d815f072905ee0e080e101aa02043c18787005203ec157817b02f20f2c76952619e4e2046181807124c11ee60629283025d194603880570f061e1c181840f08261be437e841506da1bfc326866510221ee4757409d813a1e1403886510bf949ae1c68412a4d31e143c1924b811a13f2328c651013a14cc780830d00e203843c386511e0248d620784211dd92f0e3508bc2a37b14bc789465184d2194278ac06305e6038a62fcf1b1e4e1a8462f4e079c0e2bc47644c5f890e1cdc39787830f0e317c75a46518f0a027403892570ca10fb618083ec984f105c6134f0f8f064c8a46fc78311bd3aae02b924a8ca319448de921f1e3537e61e68df891bf0c0446f4e998f0a17f4746c5331e4d194604e86510f0a01c492b4651813a01c47558f151d2a1942634c071252d19468de809d00e21e147648c690ca2482c7874651813a07040408e8d0b8e1942746c0710f0a482c757465185de015c06280710f0a48d404580710f0a1e0c3c382ab055e0ac40fa820324161f3441987fd0f9220d43f882ef00ae3a6401b821f0496092419c865098d3022c17780810382015c06287cd10661ff43e488350f6a01c43c18787090e3a3475883cd0496093c0fa800506da0dd4157806b1c9a03646344e8d8102015c06280710f0a10e4934923501161f2c41b87a70102015c3c18787055e07d41018e8d006e003c07f8e18a4d3022c02b80710f0a1e0c3c386590bfa038415781f51c9146f604e8eab1e4d3c5696087d08cdf1f3441987fd0f9220d43da8ecd01164bf475c83e506ee01c402b87830f0e19bc17881f704c60abc1248143003e00a41b6837502723952786c37524813c2e789851d1e353bd617082eb1d513b063c182fd25a53aae3c280711c0714cc2fe4c69828604fa04ec09d1e49317e338865918bd2bc617893268d3f1d64391409da4e202721fcd2691dd9027604e926b1c060fe4578869f01de3c0417a8eda8d3f380c935809d07f22bc404687850f06038427e843d08660b6c8c681c30102015c06287cd1066207496b8e031e4e015c8de8ead0d3e3bda578c7850f06470c14483e507960c1439787370ce21e0c3c38af118c2319436c831d18d10fe61348e03231a02040e1809d07f23c9c1748057018a1f3441987fd0f061e1493591c31e260ba403880570f0e3ad478081fb0cb2104c1b6825087f3380c935809d07963c9c3c3878318ca1cbc3c291c30e6e19c463086d918d21e243c583f90e2937ee21e80f50a310fe63c387830e5e1e148e187370ce231841fc82811dcd2bc61408ef4813b01c43c3809d15e24c5c78a8ebf05fe104c207836d071a10547208e77020215ac3ec817118952bc6701809d1e4e49ac046918d038602043c287831d9237ec07082db05f60bc427e91bd1d5a3b4421e865901de2bc477b4dfb9d92380c793926b00e21e1c93d8dfb06ee0b8c176840f1d5210847554dfb8f0a1e0c0468787055e00b427d84ff05560ac439791c30e6e19c48c681c30102015c06287c9106a1efc9378e070a164c9c786409da4d60234701918d0386020402b87850f06027407082db09fa10f46fd931705e63c547608ebb007212c40778f0a9bf749ac04687850f06027407084fd005a0b6c3c38ec905e20ab46fd925d81de4a526fdce030e5e1e0c3c2926b23861cdc338808d09fa10f427c918d0386020402b80c50f9220d43da8dfb1e1b1e243c587830f0e146438a80b11e1a05c46328c610db231a2786c78324b937ee02b8f171bf63c3204ed27b1d2a027293dc0ef01ce3b2476d93271c0d027670183e506ee1cbc3c1878524d6470c39b8671011a46340e1808100ae1e243c58787018a1f2441a87bf1e4e3b2415582af056200b427d84ff013a05c46328c610db231a438a93271c0e49be019809a813b13fc1588057018a1f2441a87bf0e5e1cdc33887890f161e0c04e8e07264e02c438a925d95a22b3432bc6d91591194632b86510e45) (ReplayFast.packedGroup 6 0x193e2e08089253249743c2878700e2065c01480fb0cce121c3e880570c9e3c3c79380831bf1199e3c1878701c20abc91745c1890e1f440188e711cd2396c2e081bb1cad170632c80850062397c07780571c9207dc9728e5886df199c46f86670f52199c03887850bfa13e43338dfb06de4a6492e87c105fa3bd402b85c11d4e23dc71f8e191d6e020c0a387a52439170627c86671bf60dbc044929900e249743c28787032e00743e082fd00563bd42e086a309561f7c0fd808300ae193475592930a3e20047298e3510520dd40a3928c8f833bd43c186fd0cca3abc3d486a39c961f0471545c19c361f04720436f9dea00c403887851cd2396c2fe80311cce3b0472e81fb0dc61a8c0428e5f01de015c3c287830f0e05ec7378df51c92031475587cd0de620cc37f87fd12c248a4147875706de314c2e087229bf7199c46f8667246a4a643d484f924ba3bd496882fd0c9e207675887df9c9a38b43e0c375028e49023d4c03100e21e142fe817a8c9f10e428e80851dea1e143c3808900e2065c07d929900ae03143e487cb0f9a20d441b88330f6a1e9c3ee87fd0c9e1ea41b9ce3f1c320dcc75147a98f0a1e1c0448071032e03ec94c805703f6003c01a8e0d06ea48a2327d2991c3639043278ea68ccf1e1c07080d50f0a01c491a819700524a6406d87a90cce1f7a05fc7c1017e3aea3efc73b0e5e097c13883968f531e1c070878301aa1e1403884f9246a065c01482af01f64a64018853302f609a428d80571dea3a7c04180c50f9220d43da82691d6a3944718864f828e305227ccf011c0e01c43c2878b0f061ea4327931705e63b4c723808d09f213f46fd8f148c9f1ea401880710f0a1e0c3c3864f0fbe02348e184fd1cce00ac0cb47df8c9e381c1bb87a900e21e1439d872f103a4a64769839d0bfa1f7a78bc0571caa3b3475c81c506ea48cc91047df85e21e143c3808900e2065c07d929900621b8c02b817b1e4e39949328eb11c9a38b40fd8375028e2f1c096828f0fbe2bbc41783190ffe307c36c82509ccb1e143c3808900e2065c07d929900621b8c02b80850a421a847538e1b1c82051c1ba812d0fbe20bc3e780c501da39da40ec03100e21e0c3c38e671c8e019404582f105560c8c071464f8f5201c43c285fd0e5e381c39b84870ce20ddc3d4803100e2015c3c2878302f63c5c265808d09fa00ac219843d241e3994738864f0962149424c8987103a20cc3e6826901893c5e3978e070e6e121c33887a900621b8c038873b246a4a64769839d05e23c3c79386a1079a3c7478b8e4c9da71e143c38ed29c8f00c472347a984da1ea293dce410fb239da91ac0311cd91ea60188e8d02f6038406a8e0700e21e143c1878706ee48d47369299032e00a407d82af0f5209a49174e8d81c2035401886e300e21e143c187871d1a14ac7368f1b032e1a8401482af1d9148d63978e070e6e121c33880311e4e39b475a8f250cb24a647288f178ad635c2787c72f0e6e121c3388f171e1d48be28d80310dc6015c74f8083018a1f3441987dd24421a847588e4d1d2e38b2910c0571caa38dc74b8eb89d3f146c07080d500ae019c74f8ea71c8202141ba80c52506488290bc1c51caa3934791c6a11c813a5e1ba8e969e2f3b3432c8ea69e1f3a9c7208375182d381e7038f009da702249278197003a3b4c0714e0784d23c3c018853302f614c428d80d51c0e0b9c041807100ae1e143c380c50f921f3441a88330f6a1f7478b8e6d1e464a640cb8e5101f648562b58ea31c613c5e01880571cce4a647258e2b1e1700d474ac14700d5381e74a8e069da703d40d94ec3a4aa1ed2408c03100e21e143c187871cc63afc04488109c0f3c3c70382f70062035429685330a623c2c7618e9f02f60bac7694e0781ce381a769c0850a360bdc0188057018a1f34419881d1cda3c8c7699299242a3942761c03100e21e143c187871cce20447614f0b806201c43c287830f0e396c4088ea69d3f00c403887850f061e1c7348ec510234a8c0cb417b838a072472992991cdd00c6134817b10220c3401888110f06146c18192ba98d3105c61248118062146c038878510224ba440fc5fd1e0520466348810824f04ac0934811806201c4408881e9d03105c0934e0b875a0e52411d29d1dbd20460188ec9013b146c92c8ec11e1500c60bd8031061a00c40bd881080633c046348e95006231a478040319e023ad491a922f0102015c74f8377018a208c04e87850f061e1c943808b1c1649ec06c80e10c9a00c47408d8d0db2363c4b086950562129401682ac9d031f2441a880b0f0a1e0c6c686d91ba63a02018c8230102015c06287c9106a1ed490b8f17006201bc25684a8a50f208c0bd809d0f0a1e242178e011ced49ee04580c50f9220d440587830f0e19bc724836d03ea04ac15682b10621382e04588230f061e1c7055235813a3a7c91a4e0b855e382c15552358e5e1cdc24386710f0a3ad493d8f26a45f07040db8e7e9d3f48d40bd87c1104602743c2873b0e5e1e243c38eb51e0207ec0e083cb245e0acc74f827d072a10ac0958c24a46b208c3c187871d6a3b2478082eb01160bf415782ab0382382e0fa82b1245d208e0bd8eda8fcb1e143c1929a8063020402b80c50f9620dc41187e5013a00c40038003000a00cc26c8179245e382c27f8199056202ea917c08100ae)) (q (ReplayFast.packedGroup 6 0x13e63e780c4852f1e2c3c382d5035e13e41e584fd0b82171474482971c1117063c28787184a2bcc20b82b51bed13f63c287871cf237fc76e819d0b8a29ba27cc7851d7637f473b8ecb033a105c2e28a7c893b00c43c287871bb2376c6e891ab079631a2038c3cb00e23ada1bfc37f1d4e0f2c16d8ea90f0a1e243c3842f1cea105c61285c51c063ada24dc5c5050a108639d872f0f120e54215812686ff0b6c1348ef50f0a0dfc701829380b607040408ec9079607ec24387cb106e201414982b10841121e76d8e871e4a03c4998442181e606b452f437f8f120b6c21787850f1614540d78e030f160b543c287890f0e184c76483cb1e4a17145378c37189a3094579809503c237da1b7c031235637b46e889651bb22bc40d787f11b8d0c762d68614861b0f2c5e142db850609a2148c53d23450a2e29c872284d300c46f4417ba572026a099c31b01c504ae18e80e280e317146c24031a4e248d40bd812b061a04ac03887850f0e0c0c2078413082a0db470187850f0e0224038819701f6493c0cc9299006204cc3ec81c71d1104ce71d81bd1ca500c6938803102f604ac099830c806309a409582db00e21e1c17f8413071a0dfc98b836f0f0a1e1c91a808900e2065c07d924f033204ac209836d081e105401886e300ce4bfc981927b03660a4414589d9136202c491289d286df04ac16d80710f0e0bfc209837f081e1e241b784310f0a1e1c0448071032e03ec927819902560bfc209838d06da103c20a931700c6015c76992ff24f6033c28d808324a20314708803509350dbe09582db00e21e1c17f841306fe00c473042db82561cec39782db06de4a6492e9309265a10841cc436f81da00c472b42db825601c43c2873b0e5e1e0c3c3836f05b6103c209841506da121c0449299249e065c1cc8199005203ec21082af1c8a49ea243c787025601c416d840f0062396c16f92eb1cbd0dbe09580710f0a1e0c3c3836f0112065c014929f02f604ac18684870a361e143c3836f011201c40cb80fb249e0664095929902f61e0c18186fd081e104c20a836d24f6194428e92471c99121e095836f25b21e143c3808900e2065c07d8029249e066494c812b00ae1e0c2078413055e10541b692ff24f6020c06287c90f9a20d441987e90fba07ac0968e3a86df05ec09580311cbe39a472d836f0a4249821b7c0311cd20214095807100ae1e1c06292490f9a391c72e883306061ff432a841282f704ac01880710e761cbc3c382f5081e104c21088b1073104ae018807100ae1e143c1878709f204ac731921301124a640cb925d005200ac07d817b1dfa470c27e8ef901c2146c296852b10220abc7828f030106071c24380c482f700c409592131c4a051c27c925d25b61b8c042817b1d5a4c5c75f80bf0d423c9c1b7881b038e3c0c1bbc53311bd0dbe28d851d07da3be20bdc0310256484c0bd81b91cfd05ee27c812b1da200c4909878500e238940a3925d182a1ed441a87c905be021402b80c50a36147c40f412b89f200c4038878502560dbc98b80bf02f61e0c3c291c31e261e0c3c2808d00e2015c3c38377246a065c92e802b01f613f428d852b090e4864062448780ae1f3441987dd1ca248547924377a53248d21b7c785025600c4038836f02f7495c0bd436f89f23bd43c187850256470c265803106de1f947338eaf01de4a64351436f82561e0c3c2808d00e21cec3978787246a4a640cb839d005613f42958e511d6a3c941ba856b17fd04ce01880710a5a49a4015920f1cd904ae01886e306de04ac98b8e472532485c1b7812b262e391c3c2807109f2497494c8e3900ae04cc7268e2d1d8a00d40a380830936031428d918d0bfa3c72099c36f02564c5c723878500e213e492e92991c72015c0428133018a146c28f8521244d04ce01886e3262e0f3402b87c9106a1ed409986a11e16386a099c7c9106a1ed402b8f0b1c6d04ae099836f09f200c4038878506ee121c94c812b038a05ec9058e4a825713e41b7813306ee121c92e9299103a0dbc1bb84f90266121c94c873b0e5e0e7424e812b0a423c9a095d2dd010a1e143c3808900e2065c07d925d2532015c06287c90f9a20d441987b50fba48842e0812b11ee38fc74a8e188257021402b80c50f9a20cc3fe87c9106a202c3df82b100621b8c18992230db204ac724824f09a600140fb8375013638f41638df28b83015c7218e1d1d2e3aa224ec7850f0e0224038819701f64a647328f16890f00c40388e711cbe39a47338e5b010a148424392c102f5121e0778057018a1f2441a87b501de00c47078c1502a2395a099c36f09f200c43718133262e391c94c925d06e6485c72384870fa23c6c71c8057010a03143e488350fd200c43719299079a01c492781991d921a8424e8e8b082e07aa1e6cf231ca90dce76b8ebb0d423b7a099c031026605ec74687a8826713e41b783770b821e143c3808900e2065c07d80292532497433385fd06de0ddc27c85c101124a6492e87850f0e01c40cb802901f6199c24387d100ae0f3406287cd10661f741b9836f09f20ddc2e09299079a1e143c3808900e2065c07d873b0e5e0e7492e84870fa2193c09992dd05621e921e6c72f090e1cdc33880851e3e393478e83cd0ad6254a3d2c4870e5e1cdc33880571e4e488c32c92b507ce19ba099ced7265e390c8de80850265) (q (ReplayFast.packedGroup 6 0xaa604582a88557022c15546bd81164682156c08b05590f763c383dc8abf1d242af45d98f0a176235dc7830d79176e3c285da8bbb1e142ee45d78f0a175a252c065094904e60308138828301840a0407b80be01ea05ac087016902ce04380b28173021c05c413b80c204ea325c7470c95158e3a485628abb1d242ae45618e92158235bc7830d751a8e3c186be8d3b1e0c35b43678e960d9a1b5c74b06d50d963a583648ccf1d143c043e38f0e0f8a1efc78707bd0f6e3c383da8cab02248ca4191811206420c7c089031d06560448194894f019425344a980ca12a2328c74b2371193e22191b48bdb018c8c345c7806237b22e1c0311bd517060188de48a3f00c46ed44fd8062376226ac0311bad12ae0188dd0893b00c46e6449b8062372224bc0311b9d121e0188de08843200c14a43ed8d9e1e4a1e6c62508990dfe989806a86f3020407f819b02ed0dce317802e827b018409e436f81de305209fc061027d0c1636982d285271b4c288427b80ca12aa137c0cf0bf5078e36382d482f720a440c4127a1ca0dd483240c5838a490205fc8350fc501c60bd8ee902f63b8403882db02f60dc4042816d0e761cbc94c83970dc61e24215812709aa031498b8265017e078c05f8ecf1cfa071402c80f1082e3a4c91141e3810a4a6471d8e4306fe105c18240c580e205ec16d837104fe03120cbc07f01d60ae401e809682f701c416d817b006237941378eb104f63a6c0fb8efd1dea4a64726805906ea09243fc883510161cec397839d1dae05b437187890f0e10bc74180f1082e2f04188828f05624b74762417b850a0de2062c789085e4a64149873b0e5e0e741bc808502da1b8c77a812709aa135c269837f032e037406580c51cea39cc1ba86df2486200441487b11c2203f41b940c5838a3bd494c829302f60f340788417018a488c3e482b1106a4b7452f87e903320fb20bdc36f03c605ec20b8de3244505ee6ff8e911d760adc01e817a832f4a641498ef506fe02243c28787032e03ec2108e751ce638441ba81f70082092400792fb100110869278199038a3bd494c8293079a03c420b80c524461f24158883525ba1fa41f6c1eb028a38541598e1a879b0a4c7548e1d1d224cbc0fb924506ed0dfe94c8e3b1c8638f40dd80f1082e488c15882b325ba39021bcc0310f1237846ed82e1085e0de2182d3170f0601744848e4b060a0f321bcc085253200c46ed92791b9a374402c81c5082e372407e814506f2073c6f6851f018a1f243e6883510661fa43ee81f1025a04bc1b685e1024d0de601892991b9a01640428785249e06640f587ef105e1f3c062851b0a3e17f46f6437781fa051409643738082003a1b8c0311bb90a4e02c805b1c7d01c601880710526373c1378e6085e70cec391429385264bb403842938f120bcc2178071262e1e1c1498ed71d063b1420b837886df03c40748dfe852701c41798789085e09cc98b80311bb612741bb829285e701c4018837300e200c41b882f300e209ac98b80311bde487c6ec42f380e20bcc3c1836f0a664c821b7c07100620dbc1b9c26b1bc10dbe038803106de0dc61358de486df01c4135836e860b14c41f6407180e2398401882851b9d01c60388304861b00c49024305806249b214bc52f0ce1056e15c80eb244501c678d807101ba03443c482db085e0dfc01887830f0e056c2ef81d3052e0aac0f183051ba20a1473e430585621cec397839d024e171c77a81c101020c1420b80f125e213541b9869d061a38fc1b88bce86e73ae4186c05b24450c1639d872f073a049c2e387871d524cbc5e791af23462f1c093817114da02c45f342978e761cbc1ce8789085e3bd43c18787052e0c1473a8e771d1638ec1ba830c860b049c0e08081082e03c497884d5079a016406287cf105e205c18286a11d4e0dd45e7430583823ae47668375092d0a5e3c1878706e64c64995415b8f120b6c217837f00620a5c6ed8ea91cf2208c76e805b02b501c678d82db00e23b6c14b8e871dea3ad40788417038202043c28e990a4217f402d808b0f061e1c07082ab0562488a14bc78905b610bc1bf8785052e108420b83051d721eb475b85c5120a056a210c49b1d110c163c4842f060a016c2908789085e056c79243059e561714740429780621e146e891ab1c01092e02d824a83c7022c3c587830f0e496c155415b9dea070404087850e761cbc2e28421024e322c1ce815b144a079c0f185ed018a4be441340718f120b6c217837f060a121c038829300be0a5c04380f301c614bc76483cb09f90a5e16d837f0f1210bc24381af052e01c43c285fd079614bc27ecc5f1e250a5e73b85c31bf90a4e01887830f0e37bc6ec8dd10d420f2c613407185b61e242178ec9052e127477a829300e1121e3c1878706e64c64632437f86fe1e1c17e878301160aac15882db1dea070404084871d623b5c741805b082e03c404e9222890f0b6c3c1837f05fa4af43c5878301160bf43c382ab055e080c16c81f5003e0ac477a81c1010200c404e84870a66038c07984fd1bb5121e77a81c101023b6c27e80f301c614c49528eb50102070477a84870f9a20cc3fe87c9106a202c3c1824b0c9a1bd437f849b1d1203c46e944fd8062375c6e8927900b6105c911437f86fe037c3c180dd25750dfe16d837f1d8a0f2c76b8789085e3a0c20b87871855) (ReplayFast.packedGroup 6 0x21a446a81191f163fc415a8fee80fb23cc1a083d107e20fcc1df88b3010e022c7fa8869116620fc20a808d010e01f4045808904ea08bc16a88d50d8e1b4c08c898b125a3e2c7fc8ff10122133c9114ff586420b427dfc5df0b95198633087429f731b3416a4fa9851e0f4a487c087011602247d4908103423fba47cc8f907ce243a7b4c3411ed13ec630d863a9f5b021c0448f179e2e3c5678a9003033e3ee278bcf17210d3e4e3a587929ed305c41e84f2b810e02240d74f25804603440a04f238b1a464a78fc1a103363ec278ec58d1e3714ec2aa4f179fea06847d64f15833606747c94f13833e3efa787d23f02593c2e02780b68adf1c5c38e856e9e130a3c1e74f058f1a1e24107c20f04221d0a1bfc05b03ee0dfa080c10100b13c0e0fb821e9e0307341eb818e9dfb1a6c1544ef98a6212a277ac203054d3ba6024807a9dc314ec2e54edf8c3618f276ec05112093b6e76980e301120f8276bc30b08313b4e04582fb01c53b4636286b89d9f03bc0354ecd821a48323dcc7810f6d016602c87b89d973c249824ec983f64c12762c1f9056e4c12761c62b1d831d7c3a14ebf819e033437c4ebb864e1b4c05482d49d73192c36786d101753ade16e81f905660a5275ac1cb020e050273ec5291cf93ac60e683d705f61022757c75d074a199a756c0950a113aae1f2828907b53aa616680f5016d3a9e1fd834f07b53a9617a84129d4714cc8d64e9f8a7215dc2aa4e9b8c321c8a74cc6190c753a5e19084309d2b0eec1b343bd877a0d9a749c22f06c93a461da83669d1f1e643c94e8d88d2158a745c53f24053a2617d84109d0f14fc2ae4e838d821e4a740c5330df539fe1e186669cfb110c2524e798a72155a73bc7850f2539d63ca87929ce7162c2ac4e6f80fe020c242c219057d11ee23d8019090939b6027850b1ccb10f423e4e638e7e192a730c53f0abd397e22785069cb31c7c31c4e5786920f8272ac53f0ac1394e11e83689ca30d241b44e4d816206ca725c3b506d5392623985609c8f0cbc2144e458b1a1d92721c23706d539063cd87929c7f11cc3254e3d85420f8271dc57b0aa938e6311869c9c6f13ac2eb4e35830e1762718c081010a37aa716c79d065e10c2715c79d0f2538962aa8e1d8e321d9270dc1e70c11386622786389c2b189c312802e9c2314fc2eb4e0f86324a3a15ec30b0579383609081a69c1315ec3b246af8d5e1e4a703c3bf0861380e15086b89c031d443b24dff8e921e4a6fec2a107b537ee10182a89bf3021403f85049bef02140418dec9beb0c842154df3810201fc6f7c1e1034937b630d86aa9bd714ec2e74de985f60f5c96f4009a56200241254de5810a14841fb4de3a3b6038c04381ae897710ec25d84a29bc3013c05a4ddda52226064c0924a9bb71264761806e87eb0b8420b83f49bb318a434e4dd7a5c205ec1fa4dd3808e02d26e8c1cb020e063a6e7c6d30a2d37362e886549b9316b43074dc7821a0d240c74d89882e06ec1734d85838a0dd409648358d8620d2634c18f0326043c2eb4c5f83a204ea629c03700dd0dce3188372989b16fc2fa4c378b7e17f2615c6330e85309e22384450e85049e093913283834cec0e04c2585063da260ac4270f252f1e0fb8263247a09225e1c34706c92f0603081d101c52bce36286ba95e3186431e4a7d81ce00cc0354a6f8d961e4a52fc40f13b310444e9c34f07c126c636682d692cb0ffc07148b183aa22c24b0c6fb0df2254e31486ba92131bac07147eb83da02644bf87ea920b1fc424048f78a66207246fc39107121d0a458c303236120de29784a8906b188c35d48338d821aea418cd6f03d920be21d88298a5e128a3e3c2b70f8d190e3218742904f0cec1e74823819a032c2074821859e1e4a40fc02d08fd207618186fa903310ec13d4817856202da40ac415082120461038242900f1d2c3a283c6900b1b1c16944bd887612f424048038d8a1e4a400c02902120d9c12147fd8c9212023fccc9700d51fde0db819b006a0b9a3fac43b09011f1e01e81f9012e1f1c14a47f381060acc0fc84208fe3110421f87428fdf0ac405947e5860610423efc33906b91ebe10f87af100d0e6e16f80eb007a0ae43ef439387261cd41cd47e3849e4aa424c442185ba10823efc07f2511056e03f815a8fbb016c724466f80b619ba3d9c05d0f651f660dc92728fa31e7c8f047cf85c2374a3e6c07f26211f2e3c391c486ef06e41bb47c983723a3a3e0c1b91d491efe03f926e8f630b946c4406f80ae01ba035c05700d501b602b806c82ef02040bb424980b6092204dc07f0135027e03f809e852b020c14a4179810205e224cc05d0931025e03f809689b7021426d425180b60942127c05b049d04be02c812e82630164098412d80b204b226cc08509b1137604284dc813301fc04c44df810a137a3d1c8330f451ebe41987f487ef20d41fb437f906a0dfa3d6c83510411eae41488308f5320a43fb4345905e0d123d3c82f0fdd1e0641b87808f4b20dc3f94345902a0d12007c7af001d1e8e3d5800e8f031e9c007437f8f46003a173c0ed00ae0dfa0e0c3cb03820b9c1fa424d80b609321bcc1b706f11b7e04591d08d7f022c8e944f5811a13d205dc087017502de04380b686d31d2c1b444f7811a13da27dc08d09f51ae63c186b884bf018c12f42af81160aba153c08b054d))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4a2b6c56d0ec9196e2ff91948ca709f47ac410585023d82081c2df00aa4c7c80187810cb6194c08181050e4546e61758f0ca36b0a0489551b18f3a3e9a8cac7d9232a180a806c27d201940de031901105be03bc0fb80611fd2035c803903d03721f041318f0d06da1ed481292630fca092c32c90369c4f008400887490e8e120471351afa0d2052c85851ab8b2e1daa844c4b122791ff601080110ff93eee092854b0b653ebe7d79089033e3eea7d7c1a103363eba8d0c4eb0d3946562cb857f12a9461e2e985f89e9b1b4c79bc0b10a3106fe06d8021230d04060df81009e6314ec2a94f2f85021c52796cf2f1e723cb40ce8f369e5f3cbc798819f1e993cbe0d0819b1e5d463610c863ea30f1b2c36084f69bb720f402c4005801a00146ed514b867222b28a0c06100be0582847c4590ab1421e0308160a0bb018402f905ca08300840088645090140fe36887929eff04742ac486190c215dc2c5891490c324642bc894a8fb3421c1e290411efe421c032806300c2017c34b828104fa1a0c8478f8320f243dc8bd90df218644ac0a5903f05be20e4430848f0fb1423e84791411296166448a51418b06161c48c508f90b6213c2bf88569eff0f048434f4b80ca018402f8f891e9615a47bf508780be42047b79041210201840329157229241ac259856921071a5c48a508181b6035c2fd507f9eda05347a2505da0b6417479d806100be41960a28f44a0bb018482d805f1ea1416e82d814b02a23f9a82dd001028e410a82bcf47028a3cf2820c0d701b617ec3bf9152a07f246442781e7120140f60a581511fd11f5609287d500d5210646088409cc7398c1b2503b8eaa3a6a1fac1bb07e9400e16f87dc8f671ecc1254fff8e7a1d041094ff9855e3fd61a783dc9fe30bb41254fef808e03cc03d4fed80320084013802d23221572252c53109493f9617f926a8dfb033c06686fc9fc3142c21e84f48ba317449064fc5810602047af83d71e9d094617282509f73042c0a04851874e10b2424c84910a2268c08e8a9890a304640908a089093271452e811b16fd2106420885102422122460c8c110e6047444148c1823604644604fb582e2172a7d3c7870f253e962b1854108fd3e6e3ae83af0ccd3e4622c8f8f8c3618e21d1c3a323ed3e2e22b86389ee318ec7a1c7170ecd3c563c18f2706061bd272cc71d0a9e18f24b1c6190c71255e72c835e92a70d341b449498db2187c35249438da602c416a4935809e02ea479c08d0116254a477c3070e0523b68a08f710962452a474c8e900f923ae043808b0da208f416b48e9810e022c19088e5845e0b42471c22f06d523763cc85a90ccd23162ef860680fb01f447f48b98bc2212a423c11b099d01f6423807d132d22b63ab861f0e4522ae15c8fc49153023404485da91433e8c280907090f710e4929484b825241aa03ec79900fa034c06884130859211e03e88c5108e212c795888910f623b445088e511d222963a88e0891431e7c3a4809111d605c4043808b0112423c7d5828f012a23bc40188e2913f116c31c489d8d921e4a425c087011206bc425889c9117134c641484b9096222c472809111d605c498588e89117212c44591930b0224d2445c0910ea6222c0b8889e911702443a9888b113f1da44a4488ba6162572438c6bb0d461b0437d484b8b1a464c2c687650ea223a2423c8a1108e212a426d0011fe606747c8484b917222a2423c8a100fa3c944258091115a02244238f2b10e205c446e903e90971d4c3b28575115605a42c28079114901f679283c100fa212c426888b11420ecc44f83bf108e0d0447988a9125b04741af48f39e56024445683b3113e0efc423808910e204640b88fe111bb04a445548b98ea61d942bd88aa916f1b2c487488b8642021c045888b05a122562cf855c911708541d987670ea64a9c45b48898ea61d9a43ec08701160ca47dc48558672215242fc33906bd212e425884d91ba0efc1d9884d11720ce4795887d10ab04641af484b9e560efc1d98f25011a022c425887b10ee211442f8855051e225441a889110cb08649534855908a022c42a88891fc9215642280d501a2031c046801301162154048888b10ca4104444c129111121960a2815102a6415c7a1905b0b8a01ec82e859f0be9217e046808b0112217c41a8895051e40f47f781452101217e43b82b1002600940448243112208647f6907f028a40ea425c3bf00260ecc1588f25011a021c0458025011223cc1478957125a250c7cd8fa5028a219442588350486217c10c8fa692af23cc06980d1010e0f2c2098f1489a31334268925292870ad415b81a1210609d483f492d810e02247c582b5056e3fc413a8fec921f0234043851491e7022c48788f3033a067c7ff48f3921e021c0458f8f03363ed2462c0d301a202342098070910f1634712486989a61a92048c08d0112024242ac869110e212c0908854910f046c08c88c490d3211443b811d110d133e29c857d0aa901f647e807d1e56225c0b8896311e60d0404680890bb617744ab85df0a6e14fc4a184cf10d20ed446a883f82420d7a267c759025215f42b843f389a61aaa1f8c53b0b1e04742aa407d810e022403e81af112d0f4610a92a6812314fc2ee407d80fa0244043808b01120efc1d9886911aa04647c58fed056e3fba048c087011602241df82750766) (ReplayFast.packedGroup 6 0xb7c8e980f10372050c07e80d700be00740f88d8506ea1f84942817b0fda0fd40f583c90332066c0c78f4e83e3017c7bd8043086a474c1bf81431eea0efc0dc80fd00be015441d849b03e207ac2ff87ef0f723d7c90a931e83db017c1bb806909f2036c06c81ed0a4a148c28e8f871bce09a47c28f810f72182c35786f883db017c1bb90fd00d23d8427c82470006474c20b837f05be03c43bf81b9028603f4256805f00aa3dec7ba84350086102424d931f242a3d7c3f781ed0bfe1f223f7c05f003a06640cd8f011e9d102620a80d901ae017c7e283ad08111f2607e83f70fa63eea3dcc05f01b6035c29185fb1f09126e3f687e9250a0fdc097c48d025d0dfe031805f1eb50dde0348003006a13e4123814309360304076837706fe01ac258806321e200d407e84ad01b6035c3da87b724ea1eb491d81c70f923c3487c8489091a13fc28585f521ea16fc26c437f81da12c401a8055001209f403581ff00aa0024256803501fa1ed43db927524761f2478684890a160a0489490cd010a0dfa004c1b901da03f41b782df0f6a325c93a92630f921244246800886ef09f407e837701da036c06b8fc104c61ed493a81c70bf63f7a1bbc77f01da12b401a80fd034201ac3db923b1f75030625684b1006a03f40318055217242941bb8fbd00fe039c13e90a303ee030413184890f710dde1bb827d21450dde03190a5006a01540fb83770a160a0486090a7010a10e43dc836e818307dc03f80e704c61ed493a926306fe04bc24580c10495126e2d185ff095a12c40a18839050200d4064806300420044853912521c203b40dc84810ffa18d4866826303ee126c3db819903421e947e487ef044120e60a185a304fa03bc01a806b0f6a498c93a80fd095a018c7ae900d10713d7625890f12172436c16f8f5c907303f4077803500d61ed493a81c7006212b4031904110723d8c87c4839838e00c46c288391ec7182c3c94f5d8f9207dc248824a9073184c862916b0f820db48de44f9907201a427c84b300c643dc30a80690966430c8da4f4b8342066c7d94839800613e40a38069048e3d2c7ae856b10713d767a584f90006051c030805f0fb2482a7a5c4f900d212cc3b5483992aa0f1442b44f989f201a42b48958902b0f144aa44f980d2018402f909f02c613e4246885689f3427c02f800300c2058c41c8f5500c63d74123806921ba0db41ba8f770372018c02f8f5d01fa036c06b805505023d8c16f80f109f201643d3856b1e9617ec06c80d70bfe205286ec8390372017c07e805521e649fc07890dca1fb0a0412350f380c6017c7ae82df21bb0a047b1509f80be000c0a28f54848f417412350738b46215a123c2472389205640a81f0848f091c3ebc0ed215d0dde0648021002211fc05b8f0d0c6a0ac43eb87a90441091e001803500d6017c001806102c220e43da92750f6e01a401a806300aa42bc83390e706ee06e407e812f091212341238780838f071c2b5812e848f091c1fb4f0d8192008400880b508fa066478640978572025a765c5750ed53b2613e83688acf0c2c20f4103838a46e2034c06900ca42ea034c06500c23b247658069037241ca034c069000605440768035095a01940318061228a43cc839912701fa0dbc3da87b7093649d491d85ff0f9204942b3854b020645ea786c54b02493b2e032828122893b26034800302a203b406b80c900ca018c030801d002206640d0819b21e641cc7ee909f037202cc0c782b107923b2416582c521ba445413181f705ca3b2a764c01d01ae063c1e4806100ca41cc03190f3224e43f41b78f0d0f6a459493b8f011d92445287ec065003a0b7c17582e522423c0487e521d837203b424d5219a61e0dba3fcc7f90fd902660d08098a42f032400882c70165485604181fb0f01484e01d809981d20262905c16310cd48163658e408fd706843f551e18e7a15822b3c5670afe16143ec896ea3a7017c7a951af80c2017c7a3483186ea1f0224dc14b106201aa04dc2b9013507fe14091248007000c80f877f03fe126c2ba80611fd215ac3b58954a0c71e6c309483d83ee09222b2c28f2311040e2d983c50b69000e0ff805f20c6000c7c180690bbe017c2b2860f235e252a034c06500be3df2001d1d30bbe0194030800300d241cc0a7856710ae0f144aa860f0b2e252a034c06522f5000e8e9806300c2148c25990f720f244ac13e81c70ad603bc00190df107a01a40fb90030916040a8dec0d901ae1e7c20840038a4601540e3856b107a03bc16f83f700b21ed4001806aa35f18047a9506383fe0194030805f050246f4032806100be46bc8a390630ace053c0b48856a35f018402f84b320d215ac0b491af10ad474e03291c5228a12cc8a851d184320d8a4c4c2e5131146d625991b522a1430e3cf80d901ae018486190790f820db41ba841122d1471602f8f6aa37b3d9c7a28f6d1ea205a48de480d8f4a203281bc6cd0f25403601080110e921d1c2404e279f021404799485b895a16e21f6c74707d9196e38d835e83ff07fc24dc065205907fe0ff865b093601847f4901f1c4e216c0a590069c4f40341df8281206e405a24dc4ad03fe12c471384b300be126c0309035203e40ac819877f0c16401c81e91c50b4646528e2c0611fd2215c2b6886683ff017c79e41fd83fe07f439151bd829a15a442b5195a082)) (q (ReplayFast.packedGroup 6 0x26320c4c2110e621cfc30b87470baa05b43c28289011a132c46c802f031a041c0c483771da60be479986ab16b13c360478f5d1e193d8e2aa8f618e420d7a7afd2f314f129d69798a749ebb05b414484cb1eba38349798a751bda29ca7aec16d0512023426582990316038c7ae8e0d1bda223a7aece0d11253c4e17e86f89e1b023c2ea816d0f0a3c4c014801d031a041c0c4810d1da60abc17c8f0d1e662d746f78a6496b329845ac81e11eb939c673891790c0242e2799c799177e3ccc7674f5d834a29827acc753169d3d3e5dc8f4b8d561c7c30d83d316a53cce3a9874d073a2d3a786c7930e8a1c947864f13811e0234789878d1e662364017820f0e9a3b3c3b6c76d0f413b3e3cc8efd1d9d3cce3c6816d05120234265879d0f2a3ccc017820f0e9a3bf45dc87651e8b1aac30d8bae9e6721cc6f788ba9e271e4c392872d0e8a3c0404688d9005e082414e8dd11e1b0e7477e8bbf1e07464c5a74efd8b1a2efa767c765177d39c62a890350c02401a737c1e10c1139a60e981408843020c210409781e2025a097c0e9025d399e22b896282f31b1c0bc409b807a026a72ec0371e051fde0a887f68f9f03c43e747cd80661f321b7c1cf06dd23761e188dc9cb707447f24e398766390a3dfc0e70f7d20e604087830f0a021473491c31cce020c72e93171cb6496473887370e5e20e26fbc7850f0e065401587830326037c92581cd00e137a61a483da9bb71b0c71c44f9839e13e26e6c1cf1b991af617c86bc915f02d402788ae914f229c4c380b69ba701341214bc7a52213dc29f8a47887a15824c3c01700320aa407084f6800b1964002497d8e3a173a495c1870bb523460c388cd8bb21d041f048bf8102020c97948af8032395427d48a7819a033c154802d09ed219e299885b85fa038a41dc61f0d5520e632c8671130d1f863f087d2902f08647b847fd88b6141a3f5c18708691f866fc87e10d9e24ba3f0c97d1cde1fac36386d30fc11fae45386c50fd51fbe1a783948fdb047426747eb9bee22ba3f0cdf712551f4e6fc87d28fb7168433347d3917e1b3c36288d11bee23323e4c151006a36223dcc34907b91ece0b5813e8deb14b417e86b30ded001600287b284a307ec12846f388b63b7a36fcf4b1e26423235ad05b1ed91abe3aa87511b79194e82d8f4520b605347a8460b8ebe129a2e8cce30db2339a2b6cce308ae344a2b5cd4708b6344227cc10f0ba1126e0798dd288fb291c526845b149110d629f85d888131d0c3f8862d005d0fd63ce871486ff082436f4377841e1d0c35a82ae86df14ac8c34247820e4aaa0ffc6c50c5e13a434e41f18f3640da0f6c0351d9d071e0e8841082f71bcc07086f482f30a841694105809e02ca060c57d0b06162469b40998096131403d406980d224e42c0893080d316342bd894a80ab0ce439140098cb23fc2001c003001201a403091af096641e2021c7970f25000e004800300c24112001c0c100c2002412380690006018c082803502a205e427f804320a23e8c14080992432417a021c17909fe0544076806101b6035c031805500864144285828120ee417c042851d08720b7c1b787b50f5a0fdc26c81bd0b7e17e483d4179895a0544076803500c2032403180210022010c828847f0c6a1924140904d20be07dc13187b712fe1e9404b8221102e3e8a082c05f001201847a340978342025a060c0610012017c7a384ad00d20024021857500c2091c00180d900c60084008801f006a41443bf9045207a03b406085a3090211f43fe863509fe41340fb82630f6a1edc3d6897f0f4a02641108fa305620a04736905f20ee0acc28e843909b63bf482c40c180120184123886701820a0482f40c1801201840319051048e0b7c13e904d23262f1a021c061235e12c4838400980d2030402184b12172091c03480430962030403190f10006051c02a800903fd010e0018043028a474a021c04309f2091c082877f10cd041602184f90aea01a42b68856818313e4123877f008612b42dd80c1000613e4123877f00860514433857500d2041427c82470efe010c42d40c189f2113c2ba84b9000601a412380c100be051c7a9412f80761faa082c56d20e501663fd8248808701a4001824709f20ddc021812f02f6017c7a98105095a06e402f8f810a3a02140318f5b201a050c07e805501e20b7c02c927f0ad60db41ba8f851eea42042d191bd232904be02183770286000c07e8069095a036c064806300be0084008812f08fa13d42a58f5b1ea606e487e8f6102f20b7c0788f33016a06b42e98f850a4615ac6ed4179807616fc07e8f530372068409287d324ea02fc0e381791f0a174c7a7412fa1fa010c285837700be04bc03f8f32825f0ddc02f8f530086142c27f837700be3ccc0dc83770286000c07e806900c6017c02a81a101d2484c4bf812f1eb60b7c7b04059837203c402c417b81b2035c9628070808701a41bb837f00be43f47b082df048e474c07881b90286000c07e805502f63dec21a804303da07c424d812f03d648543c0819903423d7c0fb8f33242e3d620f8c05f0106020441d8f5f1e9e1e741d48de9085d07b61bf82df01e2036406b805f082a105c7ba81ed1f8a103a0f6c05f1ef6010c21a81b906fe03f402a812f0f0207dc329412f8fb604bc98f417b80d20ddc02f90fd1ec2091c00181ed06fe) (q (ReplayFast.packedGroup 6 0x48474f4b51855e036401749858b561832443c121110d25b634a848088db17642a387410e7a1ccc395853709ce1e14144808d09960a741ee879312da11b43cb898509ce0234265893b16a200bc4608ddf90f222946eacded1b6d30160908e3a927724ec0908acc927735d471d8dc288db0a7414c84e3051224ec78984e7011a132c23689859a9e21844608945005d11b627184e7011a132c2368c05118200bc03180650ce21aac30f8984980b37b4539898d90f23a7c0908ac490f337b46b6446d931a00bc057846d157221e409080e3080e217c602446d815e2b34090846d0aaa162c2bb8cc088db11b428c4dd19a6a2a6c8f28c7c96af048442f493b8f2a138c04684e71276132c5ab802f1db623042038c3d1a9737b46a18c559b6e365c7918c12987b2d646a74c298b1a04842aa4b599b8636847918c1a96af132c001898d1bda2494343897a92db176414e85470e7a0a24273808d0996236401788c112632ee4465cded1761230623b887f847e192a04fc08d099600bc465868710c5004614484cb02da0044460809f10fe24c45678f5e90ff0a2443f409f89960a2404f48c192da0a740c684e309ce023426588c105122d464c68899128a2b3e09086ab0e3e0d7a460c88d005e02a4460496d89c6139c144808d0996236444680a90a3225b422782110c1e3dc42ba871d0aa529c656781211aa124f643f8ded25e6317249dc0c901522d640174427884e263204fcbb90d561c7c1e98b5680d30ca41fa401182da0a242658069002224ec5a8809f14e24bcc355893d18792d46265828916a22e94355871f07a524ee273808d127625c44b6c29d031a00bc23b85189277138c144808d099625b449d888d14e621e669a8ab9024221e25acc32b0a3229d602882d890f321e410a836294e737b46cb496d8512132c5ac496b9bda1aac6998ab5127b1c7c41f493b92da37b44b5409fa5e63152008c0690022027a489c5771ae524060908362917b08cc3254893977a223e4a48bb48efb1df42aa487fa5e63192431c003117921866f68d428edf162c2c68cdc8edb37b464a44279bda25ea07dc58d0aee255200ec4591dbd00460b68289002224f40088ddf011a138c6ea801d0a321754273878501f6109c3b7876d10bb1c4c3e6c64905b11df638e86aa8edf1dbc3b8c32108511dbe3c68c150c8708cc16c44278f1a3c1415780d905e200bc16c810d0c8503ee6e8844f0baa05b43c282890996109c3be88610ede03ec3b88ded0f9a04847c08c288f9b4bcc539477196fe29d23b7c76f0ee2059442e87cc90c3109c6ef8481011a1e3479986950d021e8242ecded109240cc2c7857714291df6265816d05123d3a213c4270e9a3b3c3cc816d0ef91f364d3901e8efb113c14480fb16fe3d7a213cddf090202343c686851e65004628c84e309ce0a24046818d053a004443089131f450046008874d053a063428c816d09ce0234213846b08ee00bc3be8003117a21fc7c089008efb1e646e5879900061d9449144278a32138c273808d1f0e004414e83d7031a14640b684e705120234265846d005e109c3e688cb1f02223c6f68892884f0a24342879900c2017c3be842720ba05844318ded10b91df6031806105b209f41c9876080230a741ec818d0a321e342ea84e309ce1e14144808d0e86185c3be88610022244e23b802f1217000c48940118512023426584810022014444682d9060e0cac35587071a95218604684cb08d611b4017893f1bda24ea3bec29d031a146427184e7011a242c7d18477005e017c0308861108216cc2da877d02c12106030805f02c621048194fa3811a3e1e240801100a221e44464f8182423dde0f081a29ee31aac31c8bac92171e143c683d90baa1d0c14e851909ce11ac34286328f9b241c6f6890a813f1f346ea8ddf013d2a1e2488a869ebb01e40b14c29a5e6221c6144f33841e0abc31980d90e86043401742f984120be41574f0d824207848004f01824207848044ddf802e005415780dd031d375606680cb055e00a40c74dcb8b1616342bb8cc49893162c2bb89ec96ff04842ac409f89c601a43e684e70f0a13fc04f46538ca6283c467c581140903ee2c6857725e6312204fc08d02da0a243c988cf126200746e882b101f60bc415782091c0a38bc01d811d0242045c04f40fb803a374415882d904060abc06c82f9005e03ec7178123023a0484702809f813e1f0c9428eb31dfe361472748cf8f2638bc7028e85034229923e6c06909c6139c3c28289011a0ac40c683d907ae0a743c987cd111a00bc460c51900a221e619182d88f9b1c94265806100c60e7428c900d095a233c7028e2f11821f3409089448f9b018c030805f0f9a21e46ef8dd506ea372a467c7471197232c6f688ce80d305b427184e705120234047850b015e02a40348189111a2ea45bf8e0d14e12dfe9798c3c94e34bcc5384b59974637b45d2488d8532062c071418991922234706893880d30b1c047816d05120624034893d971224c69798c4486ef0bf4977401d85f63c040e6801d01c508465bf8ded170501a60b6878505120234265818d053a00bc49f88831bda24ec3a3864b0f26188449e89310eaa01a46f7890280d31e644a080690ec90626163808f02da1e141448f0d0e8e192c3c98189042238347af42118c96084430b8289011a132c0c6802f0d56) (ReplayFast.packedGroup 6 0x2342658427111940360018924884f14fc2134ff98006248a7f2c003123d3eee2348560884f3924213488d831a0a74446802f01523e0623a85189e9748340d74f45805200ac15780e12495218606e80df10c13cde17d8f33839a103a632cc651b6236ec6ba833b207538ee6c684cb1f01377e0b692f29a5b3d145db4d298d2636da628d1ff17690046726801094bb0ce41b0402180422972021c7450085313e1448dec98831e6c3064b9d899637525cdc5771ad52d560b68dea955f39d46e14aad864a0b62498c44f1f1d075e14e81d701623cdc232893114bb036c9254931811a119423b8893805e223e0c181ae83af0a242658930802300440eb82890996224c4478a5d155a2abc5aa8ad10d521aac55086d90e2e2b2433a867715a63f945474b5591961aac0b8871f107e3112557cded1f76232c0b88c5c955b0a242658aad155e1aac6c88d311e661c5c33b87650b223342557caad0cea3cca556cded1b0529760eb889314ba2b341448b5318c9297600881d714ba224a447c28909961a245578ded155a223c61f8b531531223e3448aaf09960a246f68aad158a132c1448ded111e3172556cd29155a25f46274aaf851229745578c4115362d4e0b892f2955f297456684cb111e319252ecc51155e34b44bec1210e4d24ee29682fd10c1232e4be86aa912700440eb88cb0d12132c5dc86791125232e14484cb0422232c6f68f4b16a62e6c0b88a5c91972d545ce8a61111f05c46f54861855e00b492541d791960a2426581d71aaa353c7a186aa83af223c0eb80111196218414484cb1bbe38ec49d86a90d561b6438b871f0eca16447fc8677107e2a3a7fcc83f15913fc62bd8591198138ee6c78ad10a76048471d8d789bbf0a242658dc30d562b4c30b871d0e3e04846ef488f9712132c14481d7119621845df8bb9177a223c35587170cee2dac7f2c5910ec90e5e1cb8fdf8396041c0c84fc982421aac30b871d0e3e377e1b08557042a113c32548619196004414484cb1f92377c4304fc9977224ec6a74fc58a5a1be2553c57b154d3f062bd8b909f7737b45624a739bda1aac5398ac29f6716343b54e458cb61d9a539c7171c89232e0088f010d1a232a4c6cc831af1232e3cb87990512132c7d98519011e3eec4658a7310c237b44c64fbb9772353c64e8acd1b4204840f081a89f67132c2278fbb119621846f68ac51f66360a7ddcbb91a9e113c6c68acd1f67048429d85569f0336846418d749e6720ec6c346438642190a786c53b00a93c063a28fa69d732b346a78ecf1ae93126090811d13591f362c78c4883af00443e681d69ba30c9438a4c05980a34e26a5c5810b2e32b2699cc831a4d25ae6cb8cdf1b062b146b68dad0bc2078424890be8f9b14b427080db064a1e1c73a8e8f053a023426587150f361f3428c80af005e1a244b54c059afe36946b18c0515792f2e6c88dbd19d635ec24885e122fd26065d08c83172d25ae1ab808f05122f2c1ee83e512d630a46f689811a8530a649d8dd097970a240b68d33126126066c18d6d0a7630a249dcd8d0a7624ea3e6c50b0f9a0b64028896c83af0c94008924b087a112c0eb864b058e14620ebc01103ae0b1c4c0496b9e663e8a0ebc4cb00223a3c9258021087a3ae434982d9011a0a6405480e320c60a240eb83e5080e352c64e896b16b234d24b5cb5923ca2a6a0ebc29d05320a247fc81d7126230f44b58ded1b2e350c7388f0d078e057c7808ac492d725ac7c08e711bda2f2c8c98c92980b14ec6024fa3973a2e946418b909e1b3c345624f819f0231f275cc0111d7226027c3c53918093e066f68c7a9e6737b45cd8ba319062e3273ac7451ce93ae6008924b02da006421e844b1d1e0a24265808f058e3ae479990631a673e046f68c951f0e34cc6f78a989f0f38346f58aac9f0332747c08a9b1bde34d27c0ce0d1bd62aba799c28912613a3e14c879d065211b49258021087a3a3c28c832908da1e1c04680a901c638ac1ff872d07b93a3e1eb842e88db14b41fa4011802202c40d7846d09c6139c0c281811d1d1ece3d981689d1f02c47478f3305b13a3e0468e8e9e673ccc19192949e67007c06c82ae9d1f080c1188b508d031d14747446d8162027e0c381ae802300442ec872b0e661cf42a3846d013e1a046a784e31e260be42738289011a132c43088c116a2080c325846b094619c46a986a91db71b646a44d1f90c2353a5b3c3e5104d1a062738289011a132c6a78e770f361e5434088c11e662d42340cded0d023504699885d8ea21da2340cded1a3d1976248865c813f004423682f90bb2151c39e87330e5614dc27184e7051202342658edb013e2174789868111822d44101864b089e11ac251867116ce155c8e58121151d2d9e6bc8b671ae11a061448ddf0d023dc66f68db51b5a2d9e36c86a890bb139c3c2808d16ce23045a882030c96142c42e879296cf0a242658e771bda1e543cd8b67185336dc6028ac496cf2a946b58c291ab9027e17c84e309ce0a2404684cb013e3c4c46588c116a22d9c5c9c2030c952d9e227846b094619c44478b9323962d9a7afc7650ea22e5a04fc4e71cee0a2426588cb1182027c799c2030c96142c42e4f0588b2472a76dc0110bb214dc5dc8f051db61e5c49d4edb9db62ee2340c6710d02128a791c32105b13c163958e769db735d46d08acd1d9f)))) (q (q (ReplayFast.packedGroup 6 0x2d20d4c693127e26040d48aa1127e26040d48b9b12762e2464090631f0d39e60f08913083e0cdc1838e7906b93e1e7c3833706ba08541698307083e078469c4f87922634e27b8c32505a533fe18382d296e320243b541a9a0c624fc4c08b9b12762dc40d4493b8f3a0ca470482d305aa013405a80cd12752dc619288bc922707841f083db02da0f946f7841d011e0c1c16a41a9973624fc4c084cb0352244c6c98ab919fe2e9422d896b824230f2489c9131b2a3dc46804913922625ac3b54913922604841b1835f042a0cdc16b83e1011e05b4706491397463dc45b841a9927e26040d48fb31b5e2edc68a8acb0242116c489855883532e6c49f898109963ecc0d48ac31ee22a520d4c1a919263dc463a41a983c23f040908f77035205b404783df05aa0f947c34fc1975e2ddc7b8c45b0a0e3dc476f4fa38c36227a7c3c30708393dc610a808f05ad3d863798f01864a39e610a82d297371a245cd4e71842a0d72715c79b1f4d382629687149aaf151c0c685d89a77132c6f64d338d5620ec38b8d3b0cf61d9c6a04d1f842a18fa672cbad10762eaa61ecf610aad2e6e14484cb1a3e1e1c73a8c3d051224fc4c084cb173637b46728d33159634546b9812108b639e2699c57514d331045344ce59bda2b340908e251a2a116c2ac4b9b987a24fc4c084cb14e61e6c4048b9b02422b0c7008aa4973738948fd8d6a94e72ad41448a7314d22e6c6ca4ab59b5e359c7c38ac094e70a245398c651b2a3b3c6b54a7394e62ad2632c1211c4930f63c38e75099624fc14482111a5a2d645d68b9116ea3f04614c539180b116c2a94b599bda1aac5c687171c112ac63c3834f1d852a26221852909ed29a62c6857b1abe37b46ae49d98b2247fa4c0c1870bb223342a38449053a13dc8db80ab035d24fe00888d101f71a2407d48bd84660b4a236c43d11790c660c889d881f7418c07d84cb063211b469c49038a7a1c8a236cd331a610c66008831901f6037c925843d0f0e39d4265846d120630143c38e7512721464738808f127e07341f0833718aa186c4c0853b19061c8c82c8d7a9303300c8c98d90927f24e41ef816d127e30124b5c57b154524fe7388e0d1bd629a48c98ab0920700444818939869e101c1ed49038f0e39d461e446d81f6132c48143198f0e39d400880fb08da24e41ef83e1069e104418c82d3042a24fc6a78fb11a8524fe5ac8fb118a924e63c38e75002203ec236819106ae0f6c1f284cb0022470c4818c2912720c9416982150d2a19fc7d8896a92730c9416982151f623252481c981175111b63c3879d06520b4c16a846d1042492c396802b11070f84102c3db031307340c840fb8022023427384e3119a06340c581890e8e3e9c3cd82050d0e210407d890a9083000c48c40fb8e8e023427384e3119a06340c582050d0e3e9c3cd87871cea03ec2d98840840b383c618822b05a5062600888cd031606340b684e309ce023454490630312081449c8b50840b023449f82051206220c6328d7c840b02347078c3105a6081410a83db07ca3ec454c91e518f524fe49f8b5083130044466906302da33946be808f0a1606247388d569afb0c9416a4d578f0e39d442086950b653396046801109c623340c5818d09ce2d42665c3030e2931960478dee9863383c0178b9d815e0b525a8ce0f05a60b540578223005d2a2627187871c561cb41ed83fd12774bbc03448938f323c023b8ca3b0b0e3392357c6710d31109e21387710cfe132c1448ded0aea35b4357876505122e723b8c771084f224c213811112760be48e182890996157c29b87330e7a19c47b88c651771224e21381110e920a242658a890e721e4c3cd87950d2a41c47d18dc3112640dc3b54aad9afa16046ab4a89884e04447a28f4f011a157421e850b16a2080c556489398622a24665817120750446213811100423d3c14e80b11e9a21e6046843d112504462138879022141663a98bfe90f30a7404680211e9e464472441118f0e0a24265811120b2010c307857510f141660888427051241ca088c7870222010c30787718aea1dac6e1411182221d243c3879320b21e843b8829d084e00847a787490f0e1e4c8468425053a02340108f4f23221584227850b05b2085431f8db0a11b02348c883dd06ae291e523802ea0b341643a487870ef21e4a82cc29d011a109c0108f4f2322157a088c29d011a109c0108f4f23221d243c387930f360442747c1dd0c11044621387710abe0a6414e8e8f0f0e3d3c73a8021011a1a542dd8a47249600bc06f835707ba044409a8410a0a302a407c4f4f88ea02bc28c495781be10423b8c29d084e00840469051232239242af85750512132c4ab87710b4221e66ea8e0110f11dc63a487870f261dc482c8f4f0f41255e3b88f4f20b21d243c387930f422ee430785a312ae41ee227856092af36c45668a3d0232255a82cc4270f0e0a2472487490f261e6c82c9073899641c66f6905f9b2e35b46418d82a0b31d243c9879b1c75414600a80192083064406f924a8ee33d3c3a487870bee3eec2af83d70b760efc3b84f4f8e921e1c8208792927b11d42b044278a7e39247a7853f0bb2109c49e504d874e0e4a820c7790abd24f60b68289099624f27a7c53f0bb2109c0b68289099639247a7503ba5e630c281bc5970b0a357a446c5812325109e27184e70512) (q (ReplayFast.packedGroup 6 0xc6626587951f92375210dc4cb03324a44296806909f600ac06f80e1057e0a2421e844b0242086c3cd8e090586192c6f68e25107616446d6867d19bd086e14484cb1f921d8c1448ded033229ca0b7c11b1391003e5ba81a30996003c20a816f0c3637b4672828904350a365aa83e084372e845a7853b1bd61d4c391816d066e0f820b7cbb10ce61a1c5da89d916d5003e0cc81a30792132c18c880901f63e44007867d16d5003e56f8ded051a020c30d8ba111ae2ed429d8deb0e9e2c24391816f1f623e3c1a2821b08a6003a404c19909964a4427d80e101be00ac6f68289057f064415f43198d122ec215fc31907bd068e40481a30d961b24366878f1be226045268cef15362c5c04a8d3d04320afc1608289060e23340b681a7134e418c69a8def1c0e31f2526c9811012068c3648d4308fa1b3458e4981971220260d186cb0d921b342658df1101226045608a6114a2293454949818d961b243668ab1130204848e8812115312ac65d681211ace3a7c8318d929013132c55888090f5e068c36486cd0d9637c456288091562025454bc4cb0a0920260d186cd0d9637c440486cb152d202656a8ab103461b2c364812110112ac60d18ab11f4636aa705c34f1d4e0fec3ae83ab06fe0e526d5c6cb0d9a2c32558c6c90d9a2ce24c3c75f0f0e02345cd8ea70baa261c1078ab1005d2b566d581a30d9a1b2c6f881a30d9a132c1e486c90d96291456c809315a937c604f88d09baf1d741d583949b57132c0d186cb0d92357e5bc87af1761068e34481a28353107c0d482c0989f0f948fe41a983420d8a0d1c1a903462e243548d4e96c3061c2ec873d0e821f2c325850b035d068e34481a2959f162c2bb8cc6955f15ec2c88cbc954717543a141a395461e1c5578aa3034606a42658acf16c229945b8c47d14a92b3e3c38e751b6d2a8e0d18aa307ea2b32551c1a315461e6c5b84aa389962b3c5518b61989e2342551c76b0af616345514acf958a0fd60c381ac86631a545b541a383520cc40d183f5159e2d84620c21912012d863498b3e910f0dfc3f743f58242221c71285750af631046af431f865e0fd20d1c1a903460cc40908b61063e36ac8e8812110be2bba6d5c31f0242217c609431f8242132c18f8ded05123a9c6d591d10d262bda6d5c34f1be21a4c5a2431f8242138c3c3808d1b56375c7058b9b07f639d40c58977063e10ba705c6931925375e1a784cb1bae37c6090836306be1c7c3558289056e0acc706841902da0f941f14dd78d262cda6d5c79b0f2a365474f8d6a96c306a4198841d82423912198cbb9083a2d843cd87951b5504ae198812a9b572efc699cba90b1a3c0a20ec41d16c133966f682891d4e2d725b0cbb116c22dd63498bbe96c32d8433e8f9116d52d865b08ba90c1a15d46284b618b1a31425acc25b1c1510763ce8b5d09962ec46f68289119a05b41a7828907b60f943cd8adf175207846f782b508392cd610c835c96131d5c3b34adb84322bc2567c6931b5d068e0d18d4f0d12068c0d48aa6956b013405d4aa797121aa658e8d4308fb08647d841a3834623440d486a914ca11f45498a51149a1a245604a4d8432116c5268acb0c7a186433d8ac6949b18f438e8aa70aa511f634481a903462344354847d09962a5c3d78ac488fb293423e8f8e914f08643ef47fd843247443b585511dbd1ebe22d8ded0a0e0adc37946a98d1206a435487af0996229c09084cb15322ad404a87fd1b5e141c22a869119b12ad63498d1495332c2459a845b0aae14e459148a78ec604840cc88a715320254283845b15692a668e88d06914f04845848b3508b615642bd8b228f5f132c5ba8adb012a260428384550d0e2d92354c6890d5206a43d781210996202404a85049013474468647af96723e8c58646a98d121aa40d487af0c36227c5bc47af89962ebc5b98ad9012a141c22a869116c1024e0498dec8d53132c5ac83c917622de4049c45b24620ba428386f3012a024c0fc87af1d89027e453809e842346942ec41a383521a240d182111a9e0a242658ded114e027c54c4211834606a434482890422202414484cb0d51084626582890d12068c1084809962e33bc7c38d3c8d5337b469941a390121e7453481a303521a241bf8a890d5229845288a931582086422d863e94d3061c7d3872b0bb11aa614484cb1f4e1cac39287290bb2061c6f6883b0d524bdc55f41a3901206a43448289034629a456787870d023e32567c28909962b3a534c4cb1302132c6f68ce50cf62eba0d1c79d0512132c5348121114e0dfc54481a297370d3c1fd83dc8a471d7c3f741a3882a0f247d3872b1c52385c7198df10bb20174291807f02da0f5c0d18e2310be06f407482eb1bad29a65ac8980901306a434488a706fe0a2454484cb0d2620245348b9b013e2b2a5cdcded0d561aa456186170c3e1b5c0c38b9b1b5529a63448a690ed52e6e33887330bb1202634986890512132c5cd8809193637b4649480983522e6c34986890512132c7e088091f1b2cfc68a8f871b5d20267c6812105121e1c2658e751bda36543cd88090ef93e360f084cb051237b409088a70f0e39d47c68b37012a342a7e0cd2d130237b433d8ce49f0f086404a82be97371a245cd81211c4a29a61448575099629a25cdc28909962d645dc498195b62eb45ba845b127f0254283493b809a) (ReplayFast.packedGroup 6 0x15042a1904107c5196e0f0841e884f1b2c2858d7c837f1cfc1ed41a5801e1d24265853f0fd606948d886cd0d9606fc2138a6316ee1a4456e4427837e003c29f81a50e9246c436486cd0fd6109c5298ac304321df2213c1bf001e0694213874923621b345a24427801e06940df847d084d179683d863c884f1d248d886cb0d921b3459b8d0b012a2a5c68543318232069a0dfc00f0fd606fc53281bf034a003c29f874923621b2c36486cd0996109c3658b790c363e2c1984427884e19ec5b941bf834a003c0df874923621b2436687eb0bc906fe0d2800f0a7e1d248d886cb0d9206fc3668d5709961b943b689870c36196c23e8f8b0cfa2c123b6c74923621b3423e92088dcb34343488b388cb722245f343c98cb61d920ebc74f1a250696344800f0fd6075c29f85d90eda069441587ab0dca14fc83183c91662086429f877c907714fc1e4482b8eda36da0d2c16d09962b748318a63175e2d6c5d38d2d03c2069415b877da0f63b7a3b6c00f0a7e3b2c2af4713938a465c5c64691812a19ee83d8506884f2dcc04a8ad883af075c27184e70d9a003c29f85d90316355c3f584270cf61db436687491f4e1df438986cd0d2120261a7840507b51df6366808d120e2d423b6c6cd0e92138c2738e2b0a7e17640c58d570fd602343b6877d0d9a22645a8476d8d9a02344b8876d1b2d1df63668e788cf7138c27386cd011a19ec45d8b508cf7138c27386cd011a19ec4398b508cf71b343a484e31c56023433d88c917461db6707869185a61a1e10a8fb08cf7138c273808d0d9a236461883551225075e366800f0e9238ac3f581d7193e14fc6d28ad30793157c1a2c5751cdd0ba62d38cea83af075c00782e9068a132c1e445578b4e157a1e4c6cd179e1db419c82891e020d721a2c6cd001e1d24715853f0fd6132c1a28ded240e0a241e4867f1b390f2673c8a6d23261604555434598260c7c8c942e989960ba43668c951bda0a247808fb085d31b343a48e2b0a7e17640b68d570fd60ba218fc5750abd0ba61a784cb05d237b414483db07ca106418382d5115e033c5e342e98e920d3c3c3808d099625ec6cb8ac51cf237bc0f08289011e107c1a28561060e1d7c53a840883af003c3f587490d9a38ac0eb42bf80a215820ebc6cd09962efc5ae8a6517622ea46f6828912260d3c33f8b4f16122ed2007c693001d068e3a28787069e1d743a1401190120aa2007c00f0022355207dc41107b500460078010812714f469240118cfe481c6a4400f801e1e3c309801080d3116c7984011801e1b2c36480690cf600440d1800f00d21b2c36686c90996155c948867b01be038426581d7012614ec1748e0b0d2203ec3d78be72296344a0ebc31f1b2d01a60d1800f0d961b240eb81a3001e1b3436486cb0dfe01a208bc61b00aa2ba2034c4cb0aae4a4407080df09f600ac01682a900d20f243438ea718aa024c15f81170ef90afe59987af1a05024e59687af19f901a61e48199057e024c034877c81272de40498bb0801f1a4c00740118d220042291c45b08b23292008cdb11a2e36ec7338ce6801f418c00780110d12148a404c6271725148e6d88bb91682370c41d8da083af36340eb8db080231a240d1800f1b6200446c681d79b86368468b853b0b1a3012007c693001d03ee5828b3d1cce2c32007c6890346003c07d85230f3618342ba81d68fcf11642a947ab94a611f456141d78cfe075c1618db68dcb11f457b45e596e22b12291c00f0f36068c306857517622e8429d855308b20cc207dc00f0f36068c2918dd10a5a377405880fa8bc7014424045238f364a441928e0885d30d141448deb02da297c1ef428d82da0a241f041d78996075c3b287170e9e1d4c355828d182d075e8ff8d86801f1a2400741c388aa162c798417784b6148a08bc58d0a7648c46f682e923fe15542e48deb022e178c2f286e502ee497c415400f83ae003c0d184cb101226040e18db7168a375410c82890fbe37ac610816d13a5070e29d86ff0792269c9188ded1c8a0ba408b85c91bd6149c0e181770fce1eac90386e4934f365c2c687650e2e1d4c6f586ab182605b414489d2930335fc6c88d83165a20ee2c68219231d20265d88ba1177e37b4699828d85120d3c1464687a522038427d802d0552037c04684cb0d0e37ac0b68a5f23bd1df66db8b450f5e346a343ccfd1b061ebc59645579abe2b7a0ebc1a303ae155c008c0fb00220c622abc4cb2522146c2ab8db71a3637b41448f608aaf1bfc1e485571b2e340c6bf853b180a15ec6b145578aae0c7a339c11d1c49155e158858d1bda48c417491ff0dca20ac644930503f2463a18fcd831a1a14ec8d185e11ad9075e00781a314ca2ec45d08bbf175214ec2c68c0516f2075c18cc3251285003e344800e8437038401682a8801f003c10d8bb9024236c48e88b4084371a240d1819901f6003c6c68db11772345c29d812108b6155a034c12100d2217c8e88c131b062d545cd4069965a3c74599400f8d12086c0cc806901f6003c6948fb11f220864582869116890b0e23e8b4484371074007406983464a4427d80e10a5a00b4015806905520c7c06f80e103320afa034c1a309f610f4225802b252214b406f80e1001e04840cc84cb00d20afc1448ded04360c6470482c30c96375433d869110761df46b2857919ad0d166f6883b1b59))) (q (ReplayFast.packedGroup 6 0x17cc0078021157200443ee83e102da086c3d083db0846027c27d81e50e9a0df47538029027a3fbc36485b30d6a1d943f5ca232616286a364c5f3001e0df410d87a10d9e1b2401586250c9609f413387d9158236923eccb9b07f605fc3bbc13b07251b263678519010e02b401085f91571008601085108bf3189c113864a8023004406c82a3157113ee39e87410a92192c0c187ca86fb027c2d986cf06fa1894325827d04fe05aa1bec21b0f42027c36780c90a221b3c28c85f9015a021c0108ab903ca19e43b040c9a3321522007c09f0d9e003c288409f89f611cc2338479013e0d241b4822d0191027e27d847308de1fac1be847908ce027c2f98ba916561f643648b512306156c7958ab903ca1ddc8a946c98b5206b40d98f0b01e61b240b583b11d691fae27d837d08f211bc23384730fd60d247958369045a2ae40018911123e246448b84d3190624523f5c4fb17160df629f87eb030e1774295837c9717027c27d846f17522cac3018b7596ea165c2bf8b9496eb2da42c08b5e96e72e7c2c08b8a96e314f48ec4b598c3e1b6435344fb812213ea5aac52b0bf52d465a889bf0b062d7a5a8c5990afe270a27dc68d09f52cae5d085e1172d2c8e06c82a88c8f166c2c089c289f7158c27d86891656158439e8741035a2c8c2b18575013e191c1b4876b177d2c8e3a387870f26192c3d081b3009a17e405b8eb5019a03cc0b0801116452cae344821b0f422cac367809f0ac615842dd8f2b0aea1cf42a085430cee38fc2888021235231445df4b2b8d9e15840d6873d1c7e09fc2fc8eb504fa0582591c42307b517e61d485f8961302dc0d94ad987ba0f7c04587dc95ab022404583de959b166c2c0859713d92b064e285e695731f740178a99830621e24e2c9c50b12167465e49c593de161450940c99e5606cc0d68f0b0306032401748c9a2d6180485b47dd86aa0d5c01745e78bce1d92364c1b301e6058a2f4cf89218e1f2489645e78ea21d4c5fd409f813e024629f80910fd6061c2ee852b0eda17ea1bec473087a13da0f2c7470f0e0d543138742813f271404f844f08e6079467e81fd8a12023c0d941e583fa0df42378473089e07942f0853d0afe468c655437d88de339c2bf8d7483fb113c4648ab103cb2a5c2398cf8813f2a6404f86c91b22356c4b88a250b0636346ad89670c12180c2f385e903ce07946458e0b18060ce43ac812906f60df452882eb03fa22b43ee46c994c21b244648ab119f2134c6bd8d79129219d46b84ab1a6162aae0b681ac8d931e1c3648d1b1b86134c6418d7a813f027c8e74a9b8d1a364254cc67d08de2a4c3b54a9789a6140a549c5810b2e331a464c8c90c0529d62cc8e1a94e7169c2b14a618aea158a528c5370ac127166d08d7f013e1e1c4c68da50d92368c8e78d0309a625244e24a4d8db21c02364c6c91ce9269e3af8b58931b0b0c6b147ef87f60d3c1ce87ef075204ea44cc5370ab917e675383fb00220bc4214409f811a027c295836f0bf21db606e81d523bd027e1ad809e84371d1c3678fa6813f22643f5809f0222132c4c68111013e226410d87eb09961db46418d91111a300a3b6c7eb0222132c6bc89490eda1b3c2398a510c9608543ef8679182d086e3f584cb0436263633a898d1292361c6418d70931b26346c7421b8436269a44cc1110fd6027c526821b0996226433a8da31292367244ccda51112302227dc68f0b75086e75388992522086c27d4a518e7a392244cc4730d9e00845cd8ea70306004407082a32496112444c4a4d8fd61a344d349c58cea36724d3c7470f0e1e843c986cf0ed906963ae834f07b60f741bf817f030606924b8c5a90ac5027e4e2809f12e2353c5268a61134e2942530c971013e27146a78db1043224045664a4d965e2ae46208d9283530c2c0d44a47811e06c24ecc5510ed527161fa8e3a934f3b3c591465b8616196a4c3c3e51fe9027e6d0809f12e23ae24c0c30b0e05027e71d88d1013e1b3c5b0497b84323a62204c787005e0d5420448879d4e0fec44349719c7614fc4b88561089e36c48c68b4092e338ec265890712e2113c2818d1692e3395471d49078a7e3922464c5e11ae922ee21e84fa915f16046ba4691965636044538c008cfb3b2c2b142c38ea21d9a088d063022238ec8318693001e044433e82c30fd62b343a491b10d9a14fc2658d170d222d02161c11105862ee2415c6cd1f4d0b0e088800f0a7e17643f58acd1b4232740b68f770232398451e85a705851b964538c188cfb0444007853f1f760b0c6d04319a31a2cfa161cdc32356339a088c693022106961ce87ef076204ea088d063034a20ac3728111174e06945cf84cb19062e52088c111058602c4365800f034a3d3c01083191e990b0e00786e5034a0b0c45787410a6e132c33e828d851a37b2457c6e50d1236da33ec5cf1b21109e10c8b4485871a246db861b168a062610c85e48223003c36586e5034a19f416181110312109c2b04899811a24f4523487987c20f7417d82a890e7464c60946e5834a1b94415c00f0edb13ec21e84490ac11b96372800f034a186c2658ded05121db43d5ce190ac11db626585370e820f840b685cf07c70f8c3b3431990f20a7418c43e38ea2356a0c4c7410a860f8c0c483e08dcb003c33e86cb0e9238aa33ec1a509961a2482f467b8e9e1d446b843e38e82) (q (ReplayFast.packedGroup 6 0x2ccc60488a71751159e5d48da304320b0226cc0ad03650fc64538bea87871db45c543438ace382c007834311720fd46b68d831b622ec4609853d0bc20ce44568dad23b21d6c51988d711ba350a1a1c3430ace382c1fa83c30cd20fc46c68d751836245c51e445d8d06361a1f8c61b07e2117429e882508fa2bba22ecb27114e2ffa1f8cb2d114e300a1e1ce0b078636346ba8d4f0bc2235a1e1c7990c36117422983f1078610c418384d91dc205b446b8a47164d235e2bb860289b3349c48f8bf687e3136429d83f1143a2744412c3390d3d13666938bf716e2284222ec61b08a6178423e8b2688a7356c6018d3105170ce43ac828a8687159c7058ba7172e2d3c1a18ab117410d0e5cb87591772186c46d88d70b7e061c5b285370e8214fc1f0887917120a240fa85770aa637b4391845b08a611741a186a70f46148441284d8974f159c48cc349076e0d9a45cc5671c16003c8f483b712322e9c0c385f31b0635b460988b914652e9e75a813d00521ebe1ab88788cd323743998ba28acf0fd40078ba70ace360c6868db1111635b22b3cba707ea159c50187af0cd12eb622c8cf48f5f1ebc5d78bad0d2637025d6c4d3190611f45cb47af97b21d145bc87af19f2345c586821926161f7c76f816d17ce113c1a7875d12e21522501c3491d291ebe67c8a030bc247d2334c56707ea1a4c6c74567974e0fd42b38bd9175a30c41858c150cd22ee46ba821926160aec3ef816d0512274c60d46698616134c64185030f5e113c69389710cd2287260acb7919f2086498591850fbe05b414489d317cd2eb61fa8567175a2cb22b3cba707ea2f648f48ba707ea30542b38c31961a2ebe5a0888b164d159e37f856702da2ebc3dc4c159ab62894600c1e70b0618225eccc77190e322c4458c9c979f17842e44bcb823a3d8a5d7c3e51dad0b06265830b0582023c76f844f0a252eb65d78ba0974f2e9c00783f5035a05b46b6930b1b052e9e5d381ad02da0fd45d691e917962e849858b9697972ebc985847d1ae92ebe23e8d8c974f06b40b6878717260fd45d68567174d2eb6593930b1659159e5d6856703ce28949858a1c975b363c9858d78974f322c9858c86974716a42af4a478432291c1604b9f8c361c8a5c9c6cb1ce92e360c38b8b9a76176a5b2c1871c6a17740648b5496c30ec43334b51830e0df4485876d0bb61c8628681ae8b97172c390835c96930864591c35d0e3e18ea353c61b0d4d2c062348a7295831a4c36a4ab997b22c044538b64955f162c53ac4591e61288e08e885e93df1b543c9491f867214f434f45498f0e21e41f08029005a1524107491986920edc53a4653923232b42c189ea8bd3247c65e857d13dd003e1fa800e88472d542ee41e59d920d9a0e1c3a106cd027e1dc8366801f1a3c346800f069247043468653013e070c69c81c30d1a07920e1c09f0d1a003c511868d038633f46c88cd108aa165c2f441c38d1a2abc0e184231a352abe2118cea94eb1f2c1b24a239aaa32ec640859714ea464c50883a317ed247e2bc8593142524662bf85991409245e29e85e123b1242e1f08e8907b9232e36c8980911b2d244468b7a909f1e3c21847ef8822477a27bc52b09ed1d3622a91ca8ce71654339400f8d1e003a364c3bf02d519a60f3841e8bd338742a941e583ca3692007c00f0bd219a2335c11d13f119a604f8d55035a05b43348cfb199e11548e58d588cd337ac68d84d31b85182e29d919a8bd3027c488876a88ef134c465446b8e8e188476044239f66079666a8d7f03ca164479841e59a06115466a40a78ea61d3c5f7400f8d9e003c04f80a7030e03242fd80c509c617742358537089e24443b585531aa90326068876c818b138c28840a78d9e2d8449540638006213a007c09f001e11ac48885b304361b3c3a380630d122ea459587a10be606643c39039018a108c60a916f050a17a200dc08900362b62031cf2b0c16194c2f9800f08ee11ac232821b013e190432480c9084606b40d9806302fe029c73681e50e6a1d84331866907b614d448f891683cb027c2d981e51572242c0018911077e1b2481940c9801e182c3a386cf0ca646c404f846b0b661d3406441e5805215240f2406380c60dfc204c7dd07b5032604f846b0fd619243208f2b0be616cc23b8465035a03240d9817f03063ad40538e6d1fde1ad448c84090e6a198c334866b0a6a1fbc48fc01f04260a8c07144098e8e079420491b700c6019406c86f90ce124663b081e50fdf21ac55c47eb8fd6372c5668a0f018234923a6c1ad1d6a0592305c653013e003c235846517363a9c0bf818306fe1fbc30589110e99245e5918ab892231fac6e58d4b1aa91fae3f58aaf1b491fae68e8d370b0a32ba3a6cb9b02fe060c753837f0fde1d7c3a687eb0be616cc3b28bca8fd72e6c0bf81831d4e0dfc3f7874d0eca3692364c11d109d194e10d86890f410df6044802510f103162f98ba91656455a008c2eb06ea051c07780c4801f1a3c2f9809f001e0df436480111b962b34692857f197100462f9800f06fa004410d87a10d9e1894325827d04ce09fc33c809f0d9216cc01587d9027a06b435a816d0fd613ee3b280218ea61d3c60b40118d9217cc007837d04361e84367809f0a32021c0568fef002200847538ab90fba00a41ed813d084613ec6e5865289f71b3c28c8087015a) (ReplayFast.packedGroup 6 0x183a00ec76b003907960c385dc803b1a7c6e1801d0d3e079432e8bbf084e2fe23b4c78f0c291b9600786a98f2e3e6a34fc00f0f2e197430a4691819a032c208465d803a003c2d081e51b86003c2d0853a8ae71b9459f453b95322d121f8c43b094d07961a481e485830fec428428d876638b2145c2f5082100763b5801c834b2e9c1b2418988b60fc200ec189003a0d3c1a48b64803b0b0400e834f06921a5c3fe828b051a0694348428d8d52003a145c34f06920a2a0d2c53b03490a2e5c8853903490076007834f06920cdc2b986a9003a1a5c32e828d0d3d007630d8ba1111a007458f828b15cd007610c801d04321f7c5e946a98f0e010c3a081870e42177234fc53b0c363cc422c8afb104a2b8a32ec53b0c3629d45af869f168d179e36c865c8ae70d245c58b1c8a932d0c10c8bba834b154c22c8ab8831306941608d5507ea06240348d1a88bb2d1464f8ed71b890b0600787871582010a0d2c1a50581114e0bf80c88583370c160800f0f3e35ec6aa8f9119d6184c30a85df0b5a290c2298c210eda1fb45df44538a721d648eb42c19b86003c3c38b451af6355429c82c10f361b2c7c98bbf0432114c3f38cea88a7003c4c9879b0d96114c3c38f930cd211740bf90630c2a17f429584c30a2111765df8d55001e1f2c75085ad148604747094453830e29a41ee83e123b617bc2f88ed285832d1464f8dc508a636440d6816d0b9e0b0410a821906d22efa229c00f030e0f741f0828905f60df42f88b8c87ff0edc21641a5801e06941ff8e0b08ba114c4468d4f1aea306c6738a3d0a761d64094857309221a0c6dd4453801e0ffc44687871726114a22ec7970b5e1852229c45d0a921d6c2298f91160a02446714549801e179c7c88769198e27ec3f68b6a88bb003c354876917110ffe0d283ff001e353c4468a7519cd114e7c88ce887ff1e1c0078b93034a114c1ff888d14ea33a2229c3ff001e3e44229875b08ba2234582445d81222234671445387fe16fc3a2800f0a9205b44468f91160a14ec7c8879708a63efc4c244538a7631c42e782c1042a08641b48b6a87ff1e1c5c98d5307fe1d6c58e80911a910ffe2df87450a9205b458e8c811a4e14f42e782c1042a08645c483bb06c906963c3800f172606941ff888d1b1a114c22e8f91199922363cb85ab0c29117622e8b2c88a7114c58847698f2e0edc90d83648d0f033c2fe45e78f2e16bc73f445d81221172229cd2f01221a0c69543ff830e0f741fe83ff06f906963c38b9308a606941f28405080e0df46458b2d1dae363a229c00f0f0e010c5a88d8d0c36003c3c3804316a2114c74a8ba086fb0df4007818710f2476c00f80e309c617bc49543f188b232a20c4c8ad1ab1015630d8054822f245c1ed40938a76024a048c6d911b9003e048800f1b2e1a1c048800f10ba35b2048c091066e0d240c48117174a2cd4597411781221d0408b831f0d0e0624048834f0bcd045e3b48b750d0e0624048834f131a0fc45898ae916521d4c29d811687e3235c1f847698d0e186c0c48091069e0d2419b8b4b16fa1d4c4c692c317310626048874103120c7c3b44189831202441a783490d0e1da42c687fd97062fc44538b168ed302441a786870312464c60d464784323b7a146c337166906263fe898d0d0e186c048834f0e820a343b48189140615d42c085970b362c1a146c7fd131a1a1c048834f06920a345b986471e051ff63fe868701220d3c23e8aad14051ff63438091069e0d241468baf0ffa22324c6cab101232a5c048898c952f0a340488da49133113c44c48af8b1228aa1e1c4630ac102460488687115e2dd2048c68716ea166c2cb85810aea2a5c04883c3182a2c1e57d89b7160206b42af8b0702da14dc8cd4c158aea08645fccbd91dbd2dd63b58686952f1a1c0f28bf90b022e443438bf9012207941468c150c8f16043238b7514c22c042278a9716dd30563438bf903ca0a345d74bf98d0e07947af4887874e221a5f3c3a71c8d2ebe2c08efd16f52ab62c0858d161d02461e180910d0e21746ad4769975e2ab43b48b1e955b1dac23e8aac96e72dcc3b54b65977e2d945a24bd9889e158a5d7c7510ea62fe25d3c225046a00ba553cc1b114e2ee2501d19315dd0f0e1e18fb30d0d0f0e1e18687001e353c5538e910eda280a1e1c68707863ecc5d347fd9e06464c3fe8aee974f2c745d38b890432463c2c08d26974f34c45d3816d2616349a5d3c7cb06d1280e5fb91a714210f0e3438fb3030e1f2c58e8d4f07862fdc5018b8b88fa2e221e1cd4f030e0f84144837d06da0f0c4854687851a003c3438db696e30efc7164b65914e3082343c28d0d0e2d12558c74116c91a1e1468dc3051a1a1c54cc47d177d1f6636585188edb0d24748876d0fb1291e1a483b306cd070e1a481c294070e843284687851a370c3438e509233290c8f58c9e8fb33a9c1cf837f0fb11b963728bb6922f0a2435348dd9f621c0c15986a691af086476f855106c522e62ca857b142522b66148cfa8cd31b2c7d345679dae26ea1d2c45b08b2329a1a1c3a506cd0a361468343001e365a146c3431b420d0c1468e0b0cd22464146c3f50686159c456834f1afe358c681853d09a60a32456c343140619a22b3c34314060fd42b3476d80522a622b3c669069e1e1c5c98c911afe2ccc6b185670a7a0a3614685ce8cd3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9a6b2c7830d8a1a026afc289104d356620184289a970c840bc4d35846e34aa699c4f30bad34be1d484289a5b0e7c8fb4d2b873e2f0a67cc61b19f218ea4acc7851f2525560288b40928b2d2c35f49258d663c4a47ad0e906ea44da1bdc34106f52366077806e90af0fa420c416792b2059a35ac6291979059e0b389550006420a0b3c8d90d6a059c03088570252000c4c989250b4a251408e877f1fcd215e35a899311ea0ebc82e46b590d6264c0b385b12019059e420806100be34ac0b3885710d6160c35a485780c2017c0b3905d10ad34ae6958959078a264a4acc95910ba2102695c9591082018402f886b0b062ca2694c4cb0d39348e26185ba9a2f05c4985406d81da07ac6b7806c92970efc0b448419082252a689c2151d3125be39f873107312106420896f0ea221043b3896e99f7130c2b048418d2e210267cc6a7042a0a241694ce5854237a2667c6d123c2192a666ccbd054206fa65ec6c71c05025e01d809697231b045c84cad8162373a654c79f0c25230636988c0994f1b3c71f409b81d6026a63ec75d0f2e0ec463e44d1810a1342080c0810201012602491ec877b28141de4c85860e1c1a63ec5af0ccd31e61a6836698ef168c2af45558236155262fc0dd01be1be262ac087011a145a52fc089011a177209ac1350731006e044808b01a2034c52f801a81e703cc05b4c519af633ac2bc8d549883189c113825506a2084a618c255042530a62bd8cc6982b0754207498d88f226325fcc53f0a864832560cac1005d2fc61a9920c95d32ba464f46fd8dfa1c525e9d05b1ea2419479d4acd959a01c25dbc4911af52ebe1598418974b119c5ccc5410ac12e4637486b8971b022404583e0915743ec45590c89717441488e82b51fa12d060468b40970707541ee4b7d96fa43fc7e582b7219d2df65be82b305723f1a5becfc3056a432a2b9c1850ae52dd62fd85da85e30bc417b86b896e70bc41534b65a1a63f4415c911c96a3072c09d4b4b86920d9a5a3c1cb020e04e25a0c43d005d2cbe07082a696532ca48048f3f02963faa594cb1f1e9205448234b1f828a051c7aa4b1785f60aba588d26900e12c1e22484f4840315842b187330e82150c8c885a304022bbe1cc8c5f0729114e31184528d0f032c343417d82fa06b251eca3d16892ba663583e718412b9e2738510830306042ec4acd9c124a42560c18303591f068348f6d223a43a43e090b0957328141b34ab18ebe25943a14aa78876281254cce6902c1271656689c4952f0e64534c10b0e8528f66e1828f18d5286635d86ed054d28161a5834d005d263623388cc92cb0d444b2445388a61ae24b2c353005d245e2f08d2691af17cc15185fa919b254c1b4834b005d0a8e0c081ac8387070c15148ad816214523f7d137223a105c85847cd87ce2772329c7cd0ca51dc6512876d8bc22872387c75d06a60e52229c6230d8e1aec296823305a61c3c22946e58efe44f22bec0a5035d15ce2a385d88a7719ec3b3445385a619e48d643f58c461b1c15086b907ea114c0c388cd07be0c0c0ea8a5e88db11542c5917687eb188c36382a10d721aec0468747064e0fd4229c45305421b1c05882d70c921462229c2a10c461b1c35d86b90a5a11b427a440d87fa25921fac319030e23341ef908111610d0e0bf83de864f1b1c3c185f68633029419382d481930c6406485930af2287218ccd271422161c65d42a3922e31fa0e1c2a30af60a8c2ca89e08193331c2be89fa803b00742ba876d003a15d400780c9084e070c502801d0aea0fd40e180c9001e109c1a783430dca2edc2b1844f06310d0e1a183a30ee235ca0e1c01d0aea0fd4064800f084e114c0e1853b0819114e00e857507ea114c3728b448a7711f43f7445388a60fd454c8a690039114e0e183f4819300742ba83f50192003c29d88d7168228f46e1898d0ae60c746e4878f08a617f429588ad0a21235e00e83f50a76286446b8b1d0af62c9a46bca750af6235c5cb4a758586349a50cc01d07ea28645a28a698aea1b9250cc3f5003a28f4534498d931a15ec2ca8a1881930d3c0644a69953214ee1d1853b06fb0df42bd859514390df650885891a4d0a8e63c858913bd03260c383e110f20324151837c947b00742ba86e507e928366a88a3f0afa35da48bcc850afa279229dc575001e14ec1d18d55148615f46bd453b8f2e3aba206c40d16090fd600e85750a760fd40078427122e281667385851ae9245e2ba87fd9262158a3f7cb6b0b0a2e5a1fac53b0ffa1fbc1fa8b410c362c7456f8aef165a1d4c78647ef8ffa14ec00e8aa70fde2e2c2c8847d16d51fbe48b857507ea003c6e484531e5617f407087ef1d6a3d724f6ca0d13da16442ce8a0493db283465d859513d928362bd85851975280e501857b0b2a26da501cb0f0b1226d248bc91713092636691858914192616161888917d1245e2bd8595143211f44e14769842a113c31f45739fe232d42c28d228a771ff43b4853b0ae5032600780c90c1d1da600e85750ed122b6227918d17711da600787870ed2010a213ce8b084d2236456888d1217164c2be8cc6915b34945078587197122364fc857914351ff600e85750692003c30784531216061c2fe80e106d210446fd8de88fcf2c6c592857d13751db6007869f8f3e185232eceb50359109e23492030a8218543c785112366) (ReplayFast.packedGroup 6 0x1b0c8214aad955a16346788af90aee2c9279fc54d0e452be634b8b04955b33c457c8697155a2c6a678c58b0afe2c3a553cb250d2e2bea419d07f0e7a35da388c37310650e961d28cb708ae33c2385c7110e161e4a1ffc79907fd01960328aa69063409c80c8feb1e7e40244189012a093063c0ca81cf0bad3d5e0478a4920920ae4829403f811e0ad44554033806600f401f8f56a1b7309c25150d38f3e3e9a867c3b506c943361f38c7090f7021443d50cb851e2d62861c3b90abe1d042a085430349220e1508f5f07ea220a860c6c70d0142fe70a823d213d056608c8158a16f309c2534fe18f3624222f8c6bb05ae14b47f041818be20602854c6c52341429e01682a7055a0bf40ff50a58c6241fa851c3b906d53a0e36382a105ad24263c18e828dd31ba435a45958dda24222c7c22f1d110e7e36982d884c30d1c695839f04c210aa11dc23b1ca10306060858f0b2a166c68e4bf18f1e10aa2c7c0c11ac203042c78d24917322e45148a0f0aee286a467c34f17e122e646788b9140d233e2c688ce9ea31e7c2164e479c8e1a62764c6290c461a626ebc7991d92375a793c78308a23c9a714ce291ea138d61a78e34a13f1b44325508d8b76157a32ec65d02c138d671a81e50f8a2d52842c1d50bf5420e36382a10d7542060178631054a41fe2758af2a0e708ec1b450718f1e1442456c6d3115941960e681aaa0bf013c5a0505b82f61bec29686baa09713943628dd8825b04b491f8262a08f199477c47098e1a1c22159c2dd05651ea63d487bc8717082c1c5825ea087188c32550418d8e0b6281dc6b31cd140c600c807aa01b083c1575005888a15827f1c1d1028129a60848a6885c306ec17083f68493092491e92669f43002c12442b385660c4a127d1bf049d3e7615987b08cc3198c3304c99a2ee12c47c1484d8d9a0c9479d400d801a2132630cc9918c20f9c60b49e7982632541f38c5c8f9b27443e689e69ea342c47a8814f208531fe0a7815502ae3f8a524ca49056e0acc7d04a499f3a0ad48254a4598fe2a040908b5a935f31245084999933226bc524811d148926be08c811b15ad26664da8999024226ba7fed0310a023e5a098c1b90ad204c2241c04f0e8e1d2421e84829f773eec16b47f5809e1fd27fbc3e1039a0f6a624cc4902de29927f8c4571d593f9e10a81789f9704340c74fc997ee31141f38c809897312c5ff83e7190d3f1e00b8fc3805a1202434c61f10d13f06046808b106538fe3678fc08dbf1b7c71f43c982320f227e0c47318a9190e36886429363021c04589b09f77004c0128fba9f7f167c2af4fbb864a090a5bac0d501a202340448b749f6f0a3c3534fb38d8e23ca7d7c027094523a672b88e892c3258435b4faba152052c830487b8a3a21ea4e9c08b0112274a71dcfaf1c753e6e04680890e661772438c0d501a6023404588709caf022c0448e569f3339f428a4359805a00ac1ac4e758d9a39d27cac47323c2329a7c6c02b0a8a37562ee8dd50bad3e1e16282f507c207340714f6195b20a742044ad9805e063456c4f5f8c4600ac1508357197a20d41f0852d031a13d27aac08b011a20d243fc6d108f221fa7a4c2a102f20b5c07a80b49e87189c1158ca69e7708bc169433f867e04541af4f31837a0b9a392c7470e521c943a2869904da19c2789c52d10391efe98787be9cf33c4c5c34bbb8e8a1d243a58bbb1cf2354278ec25b0d313c4e22d8b769e1b03bc76c4f038e3e0d72780c18717353bf67a18638938716544e14ecf85423a9a764c26d08553b1614184309d8312d47834eb983ee092e16f824a9d6f02a416c44838a16120a757c25f050d3a8634a87450e9224423b7cd410ede36523fac7470e921fd274aca9f023a298a745cb95023a286a73cc11d147d28de51b811d17651dc63b88a2a99ff0f9c8c48419051233fa719c0a505b10e7653d839c99f30c1c67c4b91872a0e640e88a9702751b96372917697070a741f0481f802e207a551c0ef04c525e6239855c925713ac495480d8a6614ac6ec47c5839e2e0a19ec33d06bd07e607782dd03f200dc1598311101a087a00fc02d004a007c00b840881e71f141314047808e03ca30ec78715460f82228c5331c5508863148b90801b39e44bc8e32800f0ae400680070ff625fc3d2809b04421874228863893133adc36c89889d130e845e14e7f8dd2376273cc1a11c6539b6175824e800b14940024e6985fa0aba71dce3b1f2938fe7cc8ffd033a402271dd005033a3fda719cfb703363eaa4bcc19f210923564bc88b304322352715c3030df138a683f8157029641a2712c02708fd388e10782a69c3b07341eb8c688ff31fe40f941918b7e064270dc2b505ba0c42709c6491add382e10786be8f8b1f141884e098f3e10ba24cc4390a3a1262701c7530ea22f426f8c18f1b9f00546e74def8056005436286c308fd37560e7818e9ba3074c09f4dcf805611fa6e5c02d00560d643f84dc98d8e010a55bc6971fdd29fe55b89a503ce29fa5a8c7970c292326464916894f7041c5a849e1827e04f4065801500f509ee294844304f526864f081e703c226824f0c9e103ba29ea6d5cdab1922279c0ee8a829b5736ac55e81db145536ae0f381e11359364e21e84f69b031e3c1694d7d9fde0a1a6bcc6cd05a535de27585dc9adf01441214a038eca1c5c31d47e79406)) (q (ReplayFast.packedGroup 6 0x38a017c003005d3f96001919093d3116c4f44e1d86e632f26bbc91d22ed34ce1df85b899f3193c3384cdd8e9624225d7c12123f52c86369868096272aac96a4a69911a1daa4ecc6d301620b5a4c9ccf90e05260e4ec8e4492ef24443b2491588ea24524a8c0031aee063471b84eb0d820f5c38886b7116225060518514837f0a840df908291ef23dc1eb8d7691ef1b14275907f0d6e18a447b49219c6e24ac39e8920924714cc2fd492189d641fc70e85da923b32e40c48cdc9237000c2a38d33005d2456001847f1aee0634840437380060dca0d2c0030349239e0528d0491c32c4c88f48d98d8e1e4a469c4630ab904b6077812c8c3f29a409d45e78c3e179a451cea9036521ae1d9886384f20daa420c3b51ea11bde362865283e719ec3b241ef96420d9a0b3c79f0861036e5908368817b07cc05e81ee81b3498c3da88d880c716fc27a406186d21d042b0405f816e06aa001c00300be036448e806100c5036602f86970d0a01844c140638d061a1449140618006017c16189510d0a245202fd20713261a5c42092070c9a017c435800301b603640308ff900c6246c34983bb075e248443188e11d320864451891502ce04a46e48fe50dee1b6483e4841a40e1a3c3468ff8902b0f9c5d7918880bf21ac1d6886b0006017c82e83c51245017e40a88e710d60f14420806100be169c0b14841911225021cfc0b1073d205643583b911ce205483d884110d60f1429c875910ba234c19c868513061a3c74d8976a0f716b402f806102c5205682e881510d5417644488e691e3085472848e791ce417416188f0a0bb0f14435d05d228221aa47ac8f520d13fc62b08e918e820d9a678c61908b218e23adc75b0ccd2f7e854873d1c6d2f4615283e095cb0a8471e83df0e7e0d3c0ea87e519790ba629f865480930efc3a48e911c9646943a0873b0e6a0d341748ba70092421a174c3bf11c63a443a083c319e246842d48ae505d2342c59b8ac320f63ab2174d1a10b52392c74887410786085417492bf1a350ba68d085a905d12b961df88e31d221d041e18cf12342169c8fb91a70ea21d4c5fe8bd117be2b947f88a66a34f48448d051a5876a47dc47451a19d222c863a0855e95fb2c842c28afc8d5f099c35751818d3a1aec17e8e229f7b03842094cf1876a47dc0d681b31d6a33c25b0c75d16c12cae595819f033a401a595cf9703363ef2293cb2b175103ae7e780eb2235148629385212301426e8598fd3033a426a068c0d11cae103a82cc75120b146662cf8562a0ef46442b048b988b61422060c0c11171151e2a38545005d22864509076a32f0ed42144f279e4e01c28cad0830a5a32f27f3c3071fcd464e2488e3aa31f105c3f94d058542078a676c6bd245a0e52433c08b10cd328e0e683d51f9529e66518ced08b234124e3c9c714f1461e2f08cc6a30b0444708517f969647dc2055179972e15ec5c451758c5e13cc351514b81aa13c42ed85dd11621cf4351512d84fe3daa894c79f0855449e34b85b681af3f2c08680d71c36281222fc45f15cd449601a80ed02a201aa669c27f06d52c4e4e28cd30b0627e2556caad162544863a085410a862e9c1b4511f938a286c66285991ac13eb628a81050a2130c614f863118613cd603b828694a3113c5284e958afe14f42f091f89c4b004c71242dd85ba03c47ab46218c42427a665c52d09e905360a68f349893103c17a8cca912f3eb444b49af989226bc550811917112a0e3788dd8897b014432484bc94db088c118802e938f29b454149ab93563a5408d8119170d26ae50789ab0242271a536c3e714d9445622a858b0ab218240d08508925b0cec49643339f960ccc0c7410982123f8a086c10d032943762ba8e008f57186c3d54e019c0241643b24a6f8e9229ba7c6c75918412c9659290dc826305340984e1b89ce3e3239bc0eb1c35007631a801c884f167c21347298e521cda860c783218125663698958a2130ee447150ff8d9614426e4c7831b9143f61948d78924b14b4492401b804e006a73fc6c11cfd43ee0e5922a8093017c0244a9786a62a5a50cc6c114312c7e2d1869e9003005440049ed82922c7a00dc013003522364f6888ca00b10ec802485b8d3a1aec298885aa0e300ac09e4fa1a0e218526c2d28524723e846c250f98506447287ac04f087a142c23f50f3884a1e4a7bec5d323651f8e17687e299333df464c84b3095e3dea7bed17b22ea12d47be47378e621cfc39b90b6a1c31d9438b8f8a8dc30c24370870286f70f9c1bd50dda032003a5b0c5a916c12e7636983d9173a1f7244ec7471139414e3bf90ae84bb0974109504d8b42157a821c13b18fa05027dccfb90abd1be629986f8994f1884653503f84b64132813cc85086140663698fa69fab1d1c81f4fc38a7215521bdc75902520dea7d5c6d31bfd3e7e3a48e40917b1b4419088bc9ecb3f0c12147fb88f6120415ac04f0a29087e8848fd5056a447a0cbcdbd1b8a1b646e1403d9f563d92003c1f700b60ae401e807f0ff6001c4bf87a50f02065c19f821e8fc7149432c87e29a3b18a431682ae995f1aec34e82fd0df5194e3cf8f928bd3194c2f48caf140e161c68e4f5781064a02524cf5714923e7a613c359184d0566094815885ff0a1c17f825ea02707342084feb86ca1cd43334e199c321572678c04702c12c963628fa695f3) (q (ReplayFast.packedGroup 6 0x154c38e86389e870edc752c7990cce359e39a83669a0f3a940ea86128e9b341c6b3874d19b12e967ca8e3f08e61b3c5d28519009a000c7a180b3019e492c8e751d3937a162459351b39ada16245195081945e179c5164f3f9e7e1d922c6c8890b193eee01087669ca7113c284458d8b1a1daa3a9c7530ac538ce7ca84731e8608fc00149b18d9a022c0438fbb05a925e64d88e0f1c66038a4a9cd430af635b2095c12b0e2923ae71f8f4323a625e244cc61b0c722264391423d91d608f44a98e53174a11e4502507b805a0c9453686cd23b53e960d980ab1c9a31dc2d18fa4a0e73e341b347698ed20daa82fd1b3022133be7a68b411159205640a8e98996b35146778e67196940de0bd91589ff30c943668c0c827f163c27d405f827e3ad4065805e9c831d2c7204d7da1021582116c2370459303616982d90bda35f20bec13d02fa04fa605c8370c25254e4a99037213e1cfc8394bfd981e302c60685e717f93e363a0922a813f0e8c04f498d8ea23e32116c98d1e5608b26ebcf2b24411bde7958ff887131e0c37b4109871204221e1c541078517c62f886b887570eac6eb487b80ba21ea3fcc0ed0ff13e1e0438f869b1300dc6c4403f860e00fa170c0f105c141665fc855e95b32b5456c4f498d8e3d22079c0ef01e5382e91b8e0a800b0bb400244538d8e114a81bc8eb20bd3d8656a8f6088132b5420445e78eaa179a415c79b105501261d98e4300913ffe13c816698f331e409e498d9e5626327cfc6cd1f3d0c5e22b8cee81f73fdc07d42d785b20c5c16b4e4b93b20e7c18bc317055d27f632780708b2f116422b89fc8b1f163c2cb4df181be37c22c7c58f17d1165e33c8596912b392c44a4c3588b2115c61a4c6d815a014a3b4c7691fe1034606980d098533ffc61445978b2e0d1c3af83a104b60e041ca45978d0a380c636905920f6165c0249036a0f7478c81bc7651fff16142c88d268b2f41643b285850b22165c4ae907b1a4d31b63428e030ed616142ce8a1c988f3ffc0174bd5846a0daa57ec741078648aa2cbcc6d17aa16142cb903715fa1594623522d8a1e06ca5d3cba706d548ae49e8a04a4530ee455c41a587661d042a1854103491d4e22787529c9711c47f28fbe8ea71d9c38b87510ea618e45fe4be9a0b21d9a12bc25717d131162ef86028cbb0efc32e42419a9e31146408565163908b60308561048208b25f6c13d0a86157a4a5c3b916951ece1dc88410f6607444a54beb846a392a5f4c29d042516362c68bed17d516362c6858117d134f619091c098f707343f24bfb830600ba5f6c57b17f5176e0c58bed0bb61d043e24bed83161772053c0a70ec91c665f68c3e814f1c643a9874f014e48a45f04bed97da34f458a856518f548a66028c0aa44f04744e847af831a1eba912cca306cd48867f88367243f11c42308a04a0270dac11a8ab89bf70d243288dfb20261f2a6fdc3490ca237ec1ed4e878b4e3a1a905d20b05a508b61168fe49ff32e9406d855f0a863fe2343c6870c25428e11b90a29533073c2fd409f87721d2c04f873b153125962268964a43b0fec214521b8a8e175a90cc32102cd485e2998612a42b11bc5394137826e101c1c943a98752100c09b8392a4271dc48ab4a2794fe076c0f08a26a42313dc088520b92760b52904cf6d2042054485852038bc236728fec26f1f59250e19282a112852f9e1fd8be6a3f3005405b4df19caa37c421a438187020e628facfe50e8547b65628b39012a3432137c0cb04dd08a68398228a3d31d243c2853f0e85477e0b8919a9a3b0bec68e51db853a0b4a8ecc405080e038a1c0c34707020d9a8ebc55f23a73f9423a856296f717ec0e785dc938714542eb80a30a8d27062ce8cc6915f22bc4e0858916f522be2bd89c28b3722bc6b1859b143922be2c088ae872f0d3c1fd8397173519ce3398a40a3970fec216413586a604d28e2c5ef1951470e03c85a70d9105de1fd83a702ed47061df816695330d340d981f1240a011c54c9062a1033cac84051b99e5646e28dfc6cd1ee146f605881aea37342042af51b5864235f479151af8766238a8d5ce0319d530a66148cbaa34f06b487d816498471bbc37880e29793469c6118bc8a353102c5ed8c23226d433601b921c9847469c8668c22a34f30cc1f38bda99f333e46ec420f841e0ab21e9c16d07a541ee2d1907a82b307742c1815894c3113c5304e039c061d9a8d2c3170646038a7bdc04f1d51389e7138f7a8a033f3c8a685012279468601b806ca323157c2b18541229711fc8a0c04f0365181e2f08606845308a47f24dcb9b9611fa890ca7b0359447e13f865ca1b70d6486d50c39fde06ca85fc1cd035904ce1968132a10f03d405c507783b60562001c00320ed219e00188668a8f000c2a3508180064482536c00314d941f6001914a90b7000c42d4b9d80062e72095c00302551c460018710a0f7000c861505f800642fa2cac0030b294176001905e92ab000c4aa4f8780063e1a7b0c0031ec12ac60018ab095b3000c56c4e1580063852099c003026510260018408877b000c1de4ab980062ae2560c00315812d060018b408403000c100440d80061032502c00314092636001898c919b000c4664965800625925d3c003174d1f7600187dc9da7000c7694e0f8006383a6f1c0031bc522c600188b09ff3000c8d440e38006) (ReplayFast.packedGroup 6 0x47dc0d981ad17aa4cb42fb8a1b1d5110962d980490b750d1e7a1834687033cac50d43478ca60ecc57d8c3b01921b241d9869f11c2170c3298bd5051a1a641a38c7911d22754809843f088210f4212822f0bce0e04220843f005600b43a581ff198619841a490a687030e0452145e7851a0ecc3648699068e31e4714442591d2275436491ab1c52109436283810bce28ea212ce2906ca1cd432885c30d921d2c7c986bd064209b4212918111ea0e044e746bd8ca210541ad8287073e1af486f8a31225530ee06483b30ca629bc57dc64906d52b8e09e8e2894df46e423d4a319f0607e488c46538ca60ecc2b1879f15c525167018d768ca7158c084888d07664542064c3b3019117f62fe90628aab29bc23f45138e820da2064c74b0a26242406443ff8c7e28c21c4cef507fd0b2e5cd83fb034b29ec1c940c986d6032428981a505960e2411b855511d22752215c63f14650e267648783009216ec1c4879f0ca623741b58d2d235e2d2c71c8e251bde089413c8955085628d44a241a586d60b2c06482370aaa23a40d2855d019201247ff85ba95a3193c65b49f58c9e3be46ed45138a260daa4f9c79f04da10c24d9c1f314850d1e12d834680fb395c03e45139ffe144a2aac69904ce0d1a289c36b051a144c2aa881c8b1f26cc4fa45138b1e2b443ad8ceb0b1e144a470c9f311c12b4606480490aaa16ea3adc7990eb527ce4e289f295073a442ae4513882a144c64e40c987660dac13f80c893f302342749228928b103435f83ff909e1aea064c0c90e960ffc484c79d12110ffe1d983ff06d5207611b869887ff08dc1ff886b161e1a621ffc3b307fe0daa3d9c6c71e450ffe1ff8683111a03246968679076608d4112822f103a1ecc70189f8903b18a423d8481087a1b145798a8316960a9a3d9c22f044a0ffc34185b9019221ac1d98c990c9e18a43328dd90d4625145f843ff876630ec69590cf06960ffc3ce8afa87ff30ec69590cf06960ecc1ff87b30f321a0c17f43ff81922fac61d90cf0e7e0d341a583b30ca20c845b98ad1198634ac1ff91ab0d32207464c864f0cca1a8a40ecc3b076619441ff8d2b0b6620744204ad195f22d0441a481d8f3e341a1ffcc3b06422fac19680b307661944867834b16e634ac4748a05069a1cfc3a080c90d061a348f183ff15a232fc661844d09de2072661c47b16822bca65fc1ff0d4645d423d84ef210a28a45828a8b1fa6435415b9106996f3be43514c3b84f230ec3d94c3f993246aa61dc279161d30b67ad84b521e11ea63d48e5c97df416c35c4bd785fa0a9a5e1cb15235a416c31791b6962b1ae435b808d06e52c3e1db8a6a95f70cbc33f82fe876b0b1c1f04109876a042421640c9851a0322571c91122a12b4651a84a8955344e4835837521d52a366a684551a290326064813f87660daa064c41506b6032411b813e92ef2b2c6318f691b1504fe1c09036819303243b1813f111a0e042c78d3509f504fe09f83b501921d8c5468bc30b1e0a0c01091c112ed2a3613f813e8f670ed40b385b302d50e5636784651cc504fe06483b5072a2f0c54687b30aea04fa546c3b517861d8c4888e00872b08dc06483818ec6163c34c4347868e1d7c1ca83470ebe0e02545ccd1230e33524fbccbb19be32ac0348cd082130d9c0848160936726cc4fb42ff85fe10aa535c7990861144e06485550766144a517cee906d523763cf92008a2723743cf8ec511ba1e7c1b88f93235e28bc514864f14d6144c71c86d494d7021c0d28560945f19145a591f70daa01f450d4a29a28a42247b54a1b88c641ca46ec04911ba27ce4f985990afe286a4f9ca290b0e35824ebd155229a1a8488149d5834a157a46ec3b3009216ec8a8424b83ee001c12548638d9e37fa423c5d119d115561db82cb8f32218c21842618e7e1132064c2cb019215544fc83b3151a15542dc879f1b8219e442383470ebe098412d8380908f31e483485e7108e34940948bf48bcf179c5074847908e04a46b548479f2230422aac6830aaa211c1db8d2d18f205ec2e8906d0ba21a348d78a47136623740948cbf185a3edc57d48dd95c623745eb49b393e626cc04889f08aab155442345e79f2228ca2aac68302f61a341db8d2d18f246bc52385e713aa15547c88d6c8aab1a3429c89d71f22155453549d78d1a04a483686d91f2236b24eaca8b13ad179e1db8a470d0634b463c89d5155228bc09485e6955305ec76d906c93ab291c4ea49d7942e26dc86589d695173e448404a2f98761a0c8d78d2121962c3a505cc3f051e2c522f3c5e717dd27564ea8683235e282c86589b4908f28bc4fb8a8b1986211c65b4a2f9aa628bc3468f911ad128be5688d53108e1a347c88a2e951b0ecc54649f993f23312546ca8d0bd216d48588a431b4a07745694a8d8b6a3a924fcca8d19723f0c4fc4657943635840ee8aa885970b2c32b4d6b9f2235aa165d1e310820ed40b382cb15a548961478b1aa3c70ed40b3879f18fa16bc7f582770f65195e32b91e319d619e46aa92219f2236da8f1c3b50b6624446e04657a3c6195c33a8a8f15423e44562465782f6478c1da8ad10cae45528f1c3b523c528d60708a349f7b07547de9084a3c71e641ff82cb086140de64e8bb89b83065c81b42cb86d64894165800c9ae73c146b94c9d993a370c6e083b70f32409a8edc4590e3b)))) (q (q (ReplayFast.packedGroup 6 0x45a48af88a30edd275611a822513f21b144e7862f121e2ae24e7c6c515e62f5c34e49cb947a444a4cdcd1b012a2b4a469c45508b2342a451c45708b233ca147c8b3051e23f2439c21f2442228a3f3c10d0b6516c662d8f09166d159e2b38b1a89db43848ed8cf4821b012420580d106d60d9c3a0834d0fce2e8c5748897174e0f0c2768ab5021a2b342f9909d20523f640cf8ad289db0f0c2d88dd509da2f1a3f3d0dd03dd070e8ff8c6081a32d2c06841398986183a068c0d10d2e238c068869502720dac10a82370386290c1be8a0310e5070e024813906d6085411b88d317d2266c3f381c31dae28324cdcd7b1aaa3f0c56948d393ce2ba41be8a02908b05ec46943b395d2481c630413981a21a541b5827f02720344024836706920ecc90f8a8282730d9c1b5822f00920d24068834d027a16942ba84c7108a2f4c09c43ff898a15721d9c40b07650a36423913a81af09fc1b240d199a62d2c024840b051a035c06883670e6a0ffc3cb866687ff01241ff80d7081622345f48ae9226d21b68b3910f0d4245c22b3cd4d1e12310a06bc8e301ad0d1e5f48ae881af01242ba83ff081603443a5836b06ce08541128237046a1cec1a6802f10da1e5c349813d0d062f4c3e683471336159c06b844f008618fc2878f171345159e3cb856693371d0455a899b14621b5473b499b821a28cc78b91db133d200e3c1880291ff279c47ccc610c3218e47338459186a2f741f38c7291df2ba4469c197227521b61ff85b8908b1dac57448018f2e3faa1ffc1ef01a201242ba85a106d60d9c7f88215046e0d34227813d08161dac574803d07fd159e6058a2882731dac51f856713c903460248139018e395c0688a2f07673c94436803d11f223fa146cf25010e02245e987cd1e2e211209cc8e316960a34400836b06ce09fc11a834d0092102c13c826715c604e42f4884082732d1c09c80cb01660eca400c28d0b690ece20587cd1e2e26b2146cb4b07660124146840b11de1a4c1b58367046a1d0439d8337069a2814469899b017604f4470880093372fa43e689bb13b63c2451d48ef87661a4c2dd43b396960dac13f836b044a08d455c802b1fca012447783c317a602ec1d98e5516823752477d07115710d1e2058346851b238c14640f78e9628bc7f780f7019a273a146c36b046a0a3403e8366868f2f2401e89fa80fb0d2450290a700f90a361468693068e0dac11b8235009223bc36485e913362ae24d4c27f1931266e05d878300560d9c5a5917f0e82200451883b291df0d1c2da428d80921e0c1b58237068e08d405d86c90fd616f45a5917f10021f34146480186ce1cd43a08b4b0e962f4c517827704ca03343f788f51c462e2c57046c9900204f21a3c36b04fe1e0c364869306d608d41128ab90c5e3f943a5834706921d0c474c67f0ec10d1e364869306d6089411a8ab900563f9402485b1027a0d1a435c6c114321a72364c36b044a08d455c8fe516961b22420c7ef11ea272a364c235009209fc2d8802b027a0f0c5e980bb076516c60158a30868f102c47085bb1c521f341a343b38f9a102c0ca89bd1e2e266c8c589a88713289c4f143478be61dc48b7428d8b7a1fac8b441d1866a3aba0b4c4a9165e2b4203ec73f196e2812024c0c9076601f403c80490b5a21040b381690636074413c8346809301f44a58d2d0091087e70d8b75005d04fe0cb915a8093032403e80790d9201f45f588e9245200b4064828d00920ecc2ba85b110d604fc11782ad0712386c55a8e0111de28d4715868504f2087a477c07d051a03242d880490aea38046e289d5032e23bc8cb486b80fa03242d88575071238046514389819201e432e4049948e0ecc8fb80c900fa01e41d9816b00fa012406488e90d1e0ecc34b8beb245200ac016857510d60e243628bf11f7a246c662438990d615d403e8049019223a434783b306d6238c5f59229071227e41c484f30d2e33167008068994736446bd8da515a6345c6354c9d854e2fba518c4f31ba901f61d9807d0f3e28c42184c798d0a3eea10fc21f168928c613c807d07663a24328879f1ea2341c0b3407d81920ecc34b813f1a5a31e4342807d1bae03042db827f1c5226ca03ec3b306ce32746518b4b1a5a032409f822f00fa08d41128fbd18f21a5c3a085d9198a157c5184cc58b6e130c0014c9d8766327409f4a31818228c413f8e2880d3364468d8db700d23552587c5f3161d07ce2f981f3161d330e13f84c8997f18bc58a91b70df532de2748af2993b09e42144c3b8a561ada616c62f0d450e26317838898331b646d643898d3a1aec17e83888847108c2ec4b0f959a455a57dc45b1aa1087e0cb821e959b36946c885e11af528c62f99212943723d44e849d58d0a03224e7c2d105b21b1c806497789d220d2451c97718311af6833913506ea439a24ecc2d21ed125e0db81b9092e4a6424e465395fa0da22f3c785159910968af84139eea12c48b243b79ffa40aa084c02b0901032608480c905062c3a064c3b3021203240b3827706d5032621283b302120324696836b06ce09dc1a6842903663f8c0b28fee868f34ac3288412821303241a385e70ca61e6408483b70d7a16d47ff83b706d51af67958a1b1fe1194e06485e70f320edc1b3873b1f262f544518b0e8bcf0d1c064874b07661094795879f02ce3d4408485b91fe2) (q (ReplayFast.packedGroup 6 0xe04390869709011c86016802b088233bc4e7470d8d8a315465690130c5e429c65b456d8092102c034807100be1d2c3d088031f26317c2b6850f01a201a47959013035e00ac21f83bd241915b606883670e821cfc795844d202501a602f80690e960d9c39d870881af1c347c9406981a2023480984e917d2139c015817b18be035c341804908162ba43d080691f25035e906872080d31cec06b848680bf01a4349805e877b175c2ee85331531017e034868d00be03442b68bd506ce1d0439f8ba30d2e11ec2268f2b077915b603486970ad90f9e62c8c9107ce30222b6c8e300d21a0c38b80d10ada1ac678581b28adb01a434686830e2e28bc0bd805f0b5a1ac41b28c99042a15b466f4717819a033c37d46b19fe216d2356c17b06e61ac435680d3197d16b63a0873f0b591ace537856a8b5b1134438901280d3034403484c5a23e0daa03ac6951ff101a60688069098a01d2264c62f10d513168dc86950d1211ec2b5836a85ef0bdc19a407580be16b4342817b099201d4262827f06ca1d0439f844d10e22ae2264c5ad0d1e01a434284c9089e012406891b90816030418b91368b5b034403491b90fd601242c8c40b014f0d1c8b4406981a216ec6eb85b680bf01a402f80d122121a4c0469013003214b434186fb019a2c22034c36b011a404c21e856b00be428c0469013087a3fc42ba85b30d0a1a540bd84f3014e01a202fc5910d2e017c0469013005a40ec426822f0a5a16b40bd91ad0d8e30322d6c6830b23017c0469013005a40ec4268e930e6a1cec21e822f1fe211242c885bd01ee30fa2c8c0490f423e4c363868502f515ae66189a92355017e2b5805f011a404c21e8cc306d5017e068808d202600642b5805f005a16b421e8ff10092102c2f48591235116b635982ac8b23012464c8fef050609cc13f87ef11ea2df457040218042279a2b5c08d202610f47f891270b69159e3e285fa8a47354c76d8d4e821b32ec66f863f1d32116c53c40d1821a252c06844ed88f62512086c8e302190e5622c831793ce258c63042b78ef23e4a112c9e71f922f246788c60841f16cc48885f3159a45ba0cac9e71f920c5c84741899146234c6a0410d83121a4c3448189021a012420580d117aa1d2c0ca88b7240a275436592290f0a01c45f484e11bba2ba49648486832b01240688bd5021a06540c483950d2a46ac23d80bb0816148c5f4822515d2228c7eb84ed11463bdc3a5836521ae1d0419b8735041e159c88582b71f222cfa291c10d03121d2c7f043958cfe0622112cbe915d216c20c4c0d100922f540c489d517d208943468237072a2ba41b29229066e262c47e8f0911650896068810d031227540ca8049044a148c2d788010d2e08542a6856b19ae33646178aff2196336a2b5cbfd192a36c462e8565167115367d8863f0c76339c22c86191a89148e0248be9032e2d146e28981193d0896341804901a206241128be9021a2ba434285b1032a2fa48d5836b042a3ec46b98d4c844b2f544fc862906d608944e741899c86062211ac19713950626068810d17aa062429187970b5e200433382250a9a1e5c3a58e771f3608d436a454d8092279c6098ac518ba3da46c14523831236dc4448c1289db08540f7cfb10c7e148c65a41d797d2370c6aa8fa31a3506260c480d1021a06540f7869706d608540eb423590e648a20ebc63f0c763a6438b871f0ad61d944c2854d08b6075c74d856b11122f820ebc1d70ad61d5c5f2402195d231847e480210c323cfc4b141ef831208d408681ef100208542b6446d9a3e0daa11ac0d1021a16b42d781ef83121a620cac5a303dd0626342823503de1a0c8d5836b042a06542368591031218fa236cbf71112355218bcae90b22261211ac0d1021a16bc2d691ab0b4615d41b58215032b13b4451863e821b1dbc349876f0d1a06540868db50d06087e3808c191b6104360ca810d0ede012434b83170d0605ec205836b042a089411a821f0be611b45e4874d9516211c8b9446d9d3235247c88dba848309045fb43178ede1a340ca810d0092102c23d836b042a0c5c349868302f623e43a68d970e32343423689e28e9b1d347d88ce68e9b18ec74c861b158e366465a91151a1d0c5e3b786930ede15d40ca836b156a0854346810d0092102c47f87e702f60c5c6da87191b5a1d3436c91ed1fb50c5e0bd88ff08160c5c4f1c84722d923fe5e489e7062f18ec30d863f23b60c5a47cc8ff17911f9e341876e832b03443f389d503291f9e34b876e8adb18fc74c856c832b23e43b7868d021a11ec02487e706d608d455a8ab9004603542518b750d0606523f3c76f11f21a34086847b009200b401580190c5e02ec1b5868302d2065427985450899065610a840b032a278c3f38cde93c7102c74c8f17159123e6086876f0d1a01245e489e70d0623e23b7c04908160dac11282350ede27945f482ad15d2087c4f149e58ede03444eac9d506d5278e56685f3147a44422d8cc5b182236bc1a085b08edf0dac086876f046e08544f186851b6e18fc74c856a93c731e43b74873805613cc2a38dd4843f087c70d802315711f9e13f84248edf01241b582372356043411a822508162fa4574876f055a1f9c1b38ae9066e0d3443985668fcf11ec8af910d151a228c4698a0a8edf01245f48ae906d608dc8d5810d081603444ea847b0fce) (ReplayFast.packedGroup 6 0xcdc0b6803d13b628ec7d489ba80fb04340d94069969603443b7804900fa2fa4034869715d2102c053884480d301f4053802101a21d2c0b4868d0f2e049c2a28e7700d2238c1b386d509ce48b4116406980d220dc2eb412782d2008406881270b5e469a093c02102d21a34015807d0092102c05380d1027a238c1b58367036608543a0873b1fde413402182670daa0894286850f045a12a441b80df241a00f44e89091024e2aa42e28a1f1d3228820b4c0a700fa05ec0248be9081623ba03ec36701a2131406880a70e7e21c4809801906961d04010836b045e08dc0e8807d09e6075c34b904d02d211ec2d641d781a2029c39f8871202600641b581d109e60d3409e80490816075c6eb83b3203607bc1be8a43029241820f7c0a704fe099c0f78e29143507be25f84c30b59075e053881d06d50746117834d036601f40d6810d816e032c90640a796960d9c0688683098a029c80980f797d2265a053c6850d060d34024840b027a029c21d866d1fe222342dc88f501af2fa461040a78d0a1a0c33c804906d609fc1b58215069a04f48d5840b17a61f34209842a80eb03844ab405f9c522102010cb4b01a21dbc01086930cfe1a245f4805f089e01c66db89631b79017e01080f70d96034401680750092017c34a80a7055a2fa403886890d2646ac33f840b1fe236dc0868d5508b21444221915d084a035c32c827321d904368b1911308b2074207bc0d1004201d402f8695014e2fa43448693235619fc07b847b0ed236da07bcbe91fe236dc451896301af3e3c6dc40a7803200ac01681ff0d82132458a84f3014d01d633f8074814f0a9c06680dd016e3d2a038c0490d260d1a010c02100be07fc03880a708ca0434053844f08d9029e06b802101a200b402f81ff014e429c038804917d2102c07b8697046907466a69225188503de068802100be07fc03881d10d1a03dc086c21f1b6903de06b8049081644bc07b844501a201a402f8071004207fc7f880d7005a029c024840b106e175c12084590e9903de07b822d06cd03de02f8071004207fc06b84e700be012420585f30a9a1d3206bc07100922fa4574868d01ae113c18b40d780922fa4574869717921a344f380711fe20e547e440a7845e392a038c0210cf20344024805f03fe2fa420586830d0a46ac574807100d210ec6568ff1122216cc8538db710da458422c8d4c80e30124068802117d21a0c5748685081601c41c089110b6645a2038c6850d0618ac00c8027005a3fc4038844d0a8e083a038c6850d06139c107402181a2008421d8ff1088e01a402f80490816029c038849f0d2e035c5f48ae9077901c6068805f004201a421d8ff1014e0124205810d03a21a340eb88f900e244243468ff10b6a337c8b48d430b2628ca038c04901a20084222843b1fe2017c03480a7021a074434681d7221223e42058071045e3a4c39a80f7056200b40f78feb0f1e303416b826d058a0a3421d840b22da127429184591f22442c4b187b083df23e42058575051a102c8b691db0a45075e02f802100d210ec7f880a7021a075c024840b01a2017c0e8868d1fe223e41b5821503de337c6cb87190b1645a20ebc0d100be0084034843b1fe2029c024810d03a21a3436a840b00e20ada086c447005a1a743638168814f012420584a10d0624442d980a681af00640158027005a1a7461686c7054e033406e8364804301240108be900be102c06b86970d0a23ba06bc0490816035c038802100be03443a5810d03a21a340eb8a6f0ef2238c4f7422d8e8209820ebc0d100be008408681d11fe21a34024840b11f2153420589e283a301245f4840b15d21a640cb822d214616f43f59170821b18ac086826706d5035e06b869700be035c341843d1fe21124010804908160744749822f22121cec39a80f70bd216d464c8bc9108e45c20e8c05f01ae1a0c346843d1fe2132c0108049081607440eb844b0a9b334c212444b8816211c65d8cdf2462458c22d8ca483af01245e48cd31931074606b868d00421b540168683087a3fc4024840b0e961de473b929111f2334c07080cf084a074410a854d19bd035e21e844b01a2017c01080d70d1e01245f48ae91fe2102c342819703ae44242db80c122e1075e5f48ae903ae16c206bc04917d22ba420580d7077b065c8b64021803200ac013802d00be034431780210d3a30b436382a7019a03740708365816e3d2c2fd891a821b359c338402180421a0c21e856d0d2e0d946698ff119320dac10a810c86cb334c21e856d004215d434b86831fe213cc024840b11f210944fb402181a210f42b6805f06ca3fc4279804908160d9c1b583370ad615d401085f309f62b348b54365887a18bc34280d79fe219e406b86af06d5035e39a83650b661aca02fc0d100be01a406b8f2b202610ec7f8870d21fe01245f48445081605ec250868315d20ef206bc0d101ae1dbe795901281af017c034843b1fe2035c34980490d2a2fa4574844508160ef203ac22f221201d206bc05f01ae1a5c29886830951035e02f843b1fe2111403480490816035c5f4817b15d212841dec3bd041d15b611b8af881af017c223801901a201a429886650e2e32bc3638b0880d30234221901280bf0124205805f00d201c42b686cb01ad1c862ac8e590aa515b6034805f01a215b4390868302f51c86346870d17aa))) (q (ReplayFast.packedGroup 6 0x22bc3b544c980423d643b34375804a41ea12bc62d04ad0bae1ba82ea84bb18b412e44c58e92200a261c62f196d0cce6fb8332818f031c4e144bf8042204212bc35504ad12ee20a8a26894b22a448d44a192a223dc490449f819e41f2175c2eb1b0912760448b9c890f03d47c3410d9e564714086446d85423d241d0801500323954236873f040a38f2236d083232a13d2193c749064d119601588cc88bb1b1c1508cbd1fee308c5f743cf926a02e472a83ce88972b145d88d4312a63192224c45b08ae32ea223ca65012a2de2221cb4124350e761a7839d07b910ae38085030dae34a2212c4250b1216144fd442593822872209c59f0c290f9e33c853a877b2a4c1de8cd4877314fc1dc91e886ff47e40d941a5869e0fec753837f03490f3e3cf868684bb0d4412e43bd8b0a358a1ddc6c30f061d1c2fb43b99f96108a1dbc2a10be10ece3df8a7c87433d240278e82872b07dc003800887031b5c6ed436b899624fa103c7f1040d0da673e84a50d6d081e1038c2a86cb1b344bc434d899620d21a5c907174901260d9804903590d064d18a2d2326285218bcbb719d50c36063807a85af34946a38491197100f60c4891c804300f48fb8020856f2bec68c428da07a415a130ce551a4639820d2c1a507b9097e2ca86b8846f1a5433d8c290ec908b67998c150bb101f603e8fc0841f00bc279871083f33cd407141d18b0a356a0e1cd750af6353a0b4c533195d01f639e8a5e80d327143b5403d874200f2024c04f00f900f601e8689009201a4116803d00420eec57483b90f9a19fc34a91ab0b3a070a034c069009208b4205803d004205a436681d082d300f4034879b009208b401083bb19ba05a20e8c30d1c8101a601083bb045a074401e8069109a0a240248c9f18d6462461041d180420ee42cd876a80d300841dd8049045a01a41f38ae910ba312a034c021077601a4024822d007a0ee433f891918ae301c6478d951b362054598406980d200841dd83b903f215d48dc80c0830347ac521406980420eec024822d007a01a434a91ab0cfe3eec57481811b6e399c6de4069807a1a5401083b907762384034820f009208b401083bb2356102c1dc81d10b7a45a2107c049045a00841dd827d041e0da20fcc06909f506066808a9523ca31d2034c67f007b00841dd8be91b8a012401083bb00d22fa40c0803d046e05a436882b6830307e40348be900420eec0c0819713020a345a2423585122d62117c28907f107e60248be900420eec64f41818cf200f2034c021077608bc024818100420a041dd81f915d231ac64f8c2106823b5c5a2806905120f3a117cdc503f300f433c8fba830300f411b8e50807b00841dd8be91b8a0604024823517d200841dd819704be102c574817b007a098411790d9056212b41ad81f9050209c4142912321de3de418780370f5201ba0fcc3bb00920d6c64d8c930d4e0a04142912303f23de2130cbe904c10a361178e50846b08b4024802107760a3411786c7046a0ade6358c9f19fe3082146c021077608b4024823504c32ba422e425f830200841dd82351b7a36dc30c88f10c7508d60c08fba845b008413e8e50844b1e8440141818d0a00f2086c18101c503de1db8e27028e228201ec021077600f434c40698d8e3cea032c72915a10186070825e807b0084142803d00ca08bc1b4834d009200841dd8e51081601841dc8281073e11ec8c88575027a380457480d120dd019601e802107720eec024827d1ca201948dc85750ed62d146e2918b193d01962058be915d20432030c03d044a01246be802107720eec13e8e5106d22fa457491ab08163cac2128a4300c231b450284430b723e82030cae92356102c0c4828c807b00841dd80490e960a0413e827100d239442058261056e2ba4243822d00c2156c01e86d70cc2317c75f834b1b8e39a40328de111ca3c5c6e18a7715863edc5294065878603dc7c6403d80c208d42ad8e511b9e389401e90491ca22ba420583690e6a1cfc3388065009e3c5c5694235878603dc23a88cc845b0124010827d1ca2102c1dd82b715d2121c130806904e20a0432683b90e961a6c030844f0ab60b5c6e7813d046a198c378822d0d8e0b6404785091a3508b6574840b126a388c068822c846b156c728874b046a1cd41b442358c5208d433842d787861b1423a88f311990ade86e8068846b18a43c186650c9e12ec67c86a301c208d2146d0231ee6054485a426180420eec1dc85b900d10906057802e81a335ec1208a4280d3008413e804907760ee406d8e51235601a420580d0848304a461042358d8e388a112c021077601241dc827d044a08d472887eb0b7a164211ac0f70ca5089601083bb077208943f585bd08f613b43b5818922ed0896010827d07760ee4112422da09e29243d89054844b144c846421f805a1322107c40b15fa2fa4574889683df38443b841d793d627a44f841d19f920e544f34195809601ea04fc631013d05a65f48b4517d2370c6358c9f0aca3082093d1fb142904362dc80d1911a45a2034c9c71f9201a40ca40a788b6328204fc3730d5a022c58a406982361f3201ec8bb1b2637c45e3402180921d2c068802100d23f8401e83490ca220ac3e58dfb02fe061c07085fc807b01a434a802101a21d2c0348fe106d608dc117809f0d920124349840b17d22ba41b381ad2186) (q (ReplayFast.packedGroup 6 0x1d3436a40e5880647bc2da83a70eba359436387b105460a1a05cc3a70eee1d742bd84030e8a1a0c05c8753075647bc2da83b9032610542fc82830d0d026604c85608173430434d83ab08060e9c8f785b50eba0ee40c985f3080216b434184150d7e01943df80e5065a0a0c6b2870f017228a454590eb1ede441c7e990d521360b9407387c681cb1a6c1d583a723de16d43ae83b903261a4c3418415050e2adc4278bef0e7e2bbc00a800d00f60394868911b0fe622ac52a46878be61a1a3bbc26d0bf30e9c535457b874e1dda147c28f131513162ba869f0181097614e825c83f707ec1728f56894b2cac8458b2b1e3e3fea228c6d10c4e08ac32544458e7a21fc7f244238da208cc3a388bd236a4c5c2fb437f84660f9c3688679064222f432191b506fe3564055825504b23c042a38423055e061431184a5005d09ee41b827b094e11142eb432784f60fc428842ad8eba1012100c79f23963d4434683270401029e34f8451014e16e2100c57b032e3c5443140ad8d1a19e436784730fce0f0c2fc84a7015a065c0bd82ad19d635ec6de8a3d0922445a056c47315f208e410040a7814e02b2228c4c5064e11423f3c74921a61b140d243f99b8628f41fc8dbc8fb700e417347cb8a52216a3dfc75d0b5a1c446b785608f631d742d68dd303651ea687d81ac8eef1e642164769958a1da45d84341868227c23b4c1211a850bc61788bc2894b1b1c279816909491c8629b8c768ca746745fc445d9636048452944058f2e1f6a1e4d1db1339097e22c8720821b0d3c19286cd1a0a37f471e82a1014a101c086825e86470d3c6fe8e3d080a043422e832311cd0436317818306e629b40558e82815b1c6405640a78f3e3a5c3c18d65021902468f785a10aea1a5c3418021014e02448ed91fb0ca6330423e8b5e812302448e88b1c814f47bc2ba869707921dbc8ed91fb014e1562329d1db23f62a9a1e4d1ef0b4215d434b86830e8a00843b483c9163a0864329476f8e8a1da63cf88028cd719ac5b4409197722e145c0809115ad16f63f585bd007a11ec8bb43c98c7e18ec30c83c88ecb283c69b81dd153d1d4e30f91dd02750eae1a783fb07551c3e2f98dcf02761a1e5e98771218a428481a87f71f090ee63a983b8854716b40d6826d14f60e6446782a3228239522cfc3510d0d0dfe2f98acd11c216ec8c142db8e1e1dda056c79f0b3e1d74341874502ce3d449008663064209b409981b306fe02b4654852b0a5e0b6c2fb87110a1e1d944b7896507311d963a2904323ba237a38cc79f0e311d4e39e896f14f6108a3a6c3c3127a46da2cfc3fb1bea0692228c79f1c5a059c34f8f510cc6472c190859f036604cc2bd8ca908a214bc34c879f0ebe096c338873d23aa143c2b0410d8f3e059c900866323960c6c136837f0e22043238cc1670cc6471409944c58b4247ba193c3270f3e472c262857a8cc7100c21642a39e02129415185fb0a663954070866308fd15ee3cf81671ea2480418d84030af60dfa389ca1d13f63c1450847118eba1d14386c73d0e822e42378c1d712c507560ea90628d930d3c6fe46b39a36116c6aa46af88922eb217bc71705ed0f2631a8a7908b60f22356c79b242e1c521bac375005d1a1e1118c308ccb0c5c6de46378cda19943368e990c6e2c2c22b8b028cdb19b44b18b3a8c6f086431b8b771f162da233ec6c51c6e13ac0b4466da31a258c5d9466599c2115c6884663854e45d2329cb890ca3476c5b5462d98463b42276c78309d9185614e801e8bfb1e0c46c4517815606ca039c0730a2d093e12783108be3004c013848118a9145e057847500a513a6261846309d20b1c28b45b19f622ee22d6c02906a2095457742f985a60be4143459d8b3e3a322cdc3251a09165e0c183e08b173f24898416982d21a722c4cd0504f23a0a2b9c58b0e7a1622252c5730949164e926842c8b2303bc7b5458b89d607922c4c4eb215224ac2ed892286330c642064585903e373c82e4247848e06b22c0c5b90d3d15ee29f810c86ff06b41bf920c890f0a840bc8e830986021c05787dd081201d4243449d8542130c3c18ccd1bfa0f7c385849c8adb0a8407d456b922a47322b2cb75094313ac84181bf0e7a12822a6c2a11bfa465475d840c8a270a8435a86f101f513261f38d6c88970f9c22582c31ad911c623885628897112c01084c91dfa144c2a68e45024233d22a6cb6d114a2dba289ca5913062a4227dcdfd189e05e2276c6291561132677e844f0cfa3bf422d8a7488973bf4530876a846f112c3428237077a1daa225c76b089616049038d70889708dc9038d9c883b21745cb43c988ae32ca1beca01141211544f841d78b2e075a11bc41d046e34ac1f3837d163e112a1bec41d046e34f46958b1f09f645e43b54237846e107469583e70e262b1451991b3079108de11b841d07ce1d8c1be84c9088f1a1429d437d86fa107469584ed088e205c52a89bd23a60f22223c3a70b3e0f3c56f89c9172e111c2c48fd089db10943b5437d89da1a1433d837d0ec913b63b18a6889930e9c3cf83211bea23741fd84c91e3a0a1a264c321093601ec3d982d1002e2c5a11bc67f09922c7c11b44c98cfe1a5433d84250ec9107620e83e70ed615d43a9441d87ce13b469e84c909f6350c20e8ac489f7205c7228b1d02422952276c02109da00844d78e4489db) (ReplayFast.packedGroup 6 0x195427642a78da2188c1fa82a115f20edc83f83a085470ebc1564297934e0e7213dced71d560aea130c013061909463b3874f19c5093e32c8525200508e602e80850a3a4ac2116c2df107907760a18a7f0976077464640499cc2157c2b185430091089e00782aa84032fa456641f39c7a1cfc84141ed8e5a0f820e0c6d91325065e10c819683471e7c1f6419da1b6128a0cbc021169905366148c50828f0f54766413f965231fc09f89ed02a63d0209fcc7f029a3ce2093c9a11425042666f84491955039600a81088173401c7a98147208902ce25484a7019e40c2053d005094d01a603480a6815b27ec51c84911439029e09380a70d060392053c127015a014c05388e1027e2c3a053c75d0e22199c3c7855f0bd240840538fef050609fc0d98b6505b22662053c55f0bd2408405380b3224202e471a8393223a0bd411640b38bd202ca093c5bb0d06049c05680530b7616d4388875d0b5a1d142b0804b00f61de406582db10460d3c0d18aef0fe218cc4018dce824f014c05685bb0b6a049c3ae85ad0e221d142b09121072625bc1cc90bf03462a5c0d691f3260e233c7088955050d049e0298126827f09ec8a38e6105ae40843358a3709223a2a056c05304e609b41338127224202b2096c5e922a1049e6d590ae8173448483480b9037242c2056d01f06da42bc5e98f6b2236434483380fd037204b201fd11b007e3f3a029c0650d1e01941f38065027e1a342c083a700ca1d1c0298127027e02b446e8098815b0e9c0328053027e1a3421186790d1208040568ad3032e089c11c86490005065e1d386790d1208041e782870e8e049c2b0864521e60e4c53d800c80a709cc029413f8d1a0e9c2dd80e591c24542029c0650d1e019434683a700a616e444690210ed61a3444685b904b6096412a83a713561a7c34480a71b823c0431186c306fe3272029c25b0a760e9c03280e50846096c0298e2d0401014e1d3806501ca108c12a826d027e0e1c1c7874704ce3e541e780530c8211e48fa405380a6000a09fc3a700ca44a4072c25b0d1a0e9c2dd88e11cc207ca032c06d00ca0a0c0724065874e065c165813f00da019434b819d0e3213143d48bd30d0a26ca0cec13f074e26bc80f419780da0e9c4f9413f80da019409dc79f082501b6032806d0d2e04fa053c5f322ae1dc4293811d1a62245c69c406d874e01940368749014e049c071c4c707fd029e139806d80ca1a5c25683a701c603042db8f6d082a408401a90b12412029c03681990ed626aa071c06501c60e9c09d41939ede42cc875915b229203b400240e384da019434b80e3027f03042db83a722a1038e03283a701c604ee3a48091024f1ccc38640e380ca1a5c1d380e3018216dc8a8410b8a76065a074c5750ed62b32071c0e300ca0e9c1fd8e5b08061a5c07481ad0ca60242074c3a7082a09840c9868681cf05ec2f98acd027d038e1d38428817341a47b6836d1c5240840f680fd1e1d024667d855e80cb019414183a702ce0242032c0e3074e02e43af80910f3e096c20180e5026601944b786130a660a5a032c3a70122038c201806501ca04ec08580e70abe22343b592091485039e071840302760e9c048879f1d2e042c53d80650b721d242b090f3035a113c6e7850f001a2954562918d14c902e60488065017103961d3816681730e9c05c816681c702443cf885081730cbc34c40a7837206dc8348a7b2131024603288e10b760e9c20a836d014e3fbc7e8809108020fec85880e9017219343af825b0b5a43a407182b10642447416f824e81c70e9c20a836d054e44141289239101e1cdc87c4091874e23842dd80911c8d029e03288e10b760e9c05380b99c5a1a62059c9af2041029e1d38eef06da1d7c12d81770b5a024420180a7220a1afc68e83210c3e1f02053c3a704b643a47b6836d049a498c3da90b1224a4082048c3a704b643a43af85ad02ee193420a836d226e40fc2148e6d14f60c845b987ff213207048824065874e1e6474b80650eba1d14341857b08060e9c05c80a7055a0eac20a8091156e0a0c13f82730e220ccc4d79015201e3fcc8058f97200206741cd409187561a4c1d380b9014e01943ae87450d0615ec2018753055a47bc2ba85ad0eee1c441998bd30b1e039404884a9094e033c00c80b3001a038c4d140e59ade11ec1f8828721e6143c1a0800d0792267a048c3a70d261a0c0bd82ad23de15d44768523135e038c09340658d260e9c05c80a7055a1d742d68683075615ec20090c10d7e01940488ab7050609cc4278bef12de29ec00680e310922a9455f8a872039038e1d382ad0d261d8c0724091817215ec1d3875d0b5a0eac86086bf08061004151871105ca04cc04885ef09e2175a048c3a72182029c3b7857b0802100c3ae85ad07561afc151868300ca0b9484382ad08f6064c0068a29074e1a4c8f790c1055a15d43b180e301ce2a1452b811d01210b961d3875d0b5a1a4c3418287109e090c5f78015027625ba151c57b0756396c1d380a7055a47bc2ba8bd3054621240938a0885470e9c156871281cf0e9c15686930ec626744df89f113d6048404840e5935e0242071ccb110923c6c66440b9874e1d74341879923de1d142da857b0802100c3bb8711017237fc90080e3013203943a98e9701cd07ee02d81fa81cf0e9c3ae839906a61a4c8f785b50b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x118c29f847308d215ac23a82db0d9600848c280c723f901c602f812b0f360b6c038807d89d601f413782ca80e31b2c03882b500e204ac3cd8b7500be079434482db0d961a547d68481019e00b42a2832d088501c6010805f02561a243ca844f09ce031c08880171efa21e41a78be90cfe01c20f2c0290f5d031e095879b02222dd427584e309ce3df484287dd07b901f6095879b16ea1b2c275807d17be176c15280c70b2904ae344812b03ca01f636584eb00fa20cc85286b70416062c4a0859483cb19fc0f6805f0d9614541638fad1f4e1cac0f242c781ea1bf20cbc197182107b6365812b0f0a3e4c08885d303da19a2108cacb177220fc6a6412b8f0a1b2c16384eb05aa1e4c10884e30e5a022c3e286cb06ee04aa108c78504210b563c285d30f261d2c08842c78d961e143c986cb0a2a1cac0f285dd031a017c96483d701161b2c37f85bf09fe3eb428880cd01ea028c163869b054a00bc2198e8505aa379c8928e2e85ab1ed43de87ad1026137476a87cf1df50b1e3a482a9005a25b202fc6cb07320d4c2ed805f064a0b1c16c82d30152219c38a42c786a61b2c3c2805f0f2622744ac839905aa0b1c28a42d5864a1cb44d886cb05aa0f6c05488b10e29017e1a9879b16ea0e741cc805f016202bc1cd8dcd0659017e192805e818b327c6d281e115a5017e1a986cb018a0384199879b16ea0e74057839b0bb61e743c28b93060a09fc1c284111d6a3d8422f846304fa099c48885b302c6017a1c2c6cb0f0a2e4c3cd8b7506a60e74057839b06660c140628649004209fc0c68a6d0d2a09f423185b302d601a2199c3530f362dd43c6839d015e0e6c0c680b10aca1e145c986cb053a0ccc1ec82c5005e2b9c22f84630fe2008447485b3122245441388285075a0e144d78830873717743a08b830a8d0d4e1cc86cb0f0a174c271835307360ed43c9439b8e5a0c943e283dd07c23b4c054839a876b0c941a984e7011a1b2c53683a185b23604057829d005d0d4e1cc84e709c6174c04686cb005200541ab8ad90f8a0f847698e0f01520b643ec83530f3642121a9c0150f0a227434a8352873322a41cc8d571152175c2a2839d015e0dd21cec6cb0a290e6e36582d505b21f6414e8954873312840108110872f1e846ff439398461ad21c8c71314650e3e2ea8654847f188c841822b047e3d7c279802e85330a641fe83de871b05b44c342ef81620bbc4ec4389983e305c36c8c1a82cb3f8c0b2437f81560b521a9c5550bc50d360a185e886832c8c2d8433387ae2c5a170c7cf05c2202a196cb7b0be50c6e2df924a861b1a0c41b4301940e07844cf42ef83620b961448dde849b061c150824c85b715cc00741dd83ba0e2216bc49709550aae3c38861241d094e1fa82aa849b2b94468423784760d240c1888f076a1192107d2a7042a10644138307051235e2105c18d041d07ae1d38e9683a70a241a685ce836f01b4443413797d226aa07dc17b060217b45f740c38c9211ea05ec4ad094e00ac09e907880cf094c10580fa800b156c2404001877e42bc141832d000a12b4000813700ce14bc7d780bc80cf0efc196800514520c843588005077e0cbc2568725000228a41b8922d21e500061df814303321054033851b0a66030c02b80ed036e06ec0f582e70fd200041fb82ef22a906de1df913481870efc7b54067877e3d4446b4005800a0efc03382831ece3cac05e4067865e0c6c19683bf00ce030c21c8005036e0a0c32e41b786da3dac8aa826b0fc6439a061c0c3026f3cac45840c39d4610b437c878f11e608dc61140bd877e14bc0e9813280cf001416b83bf1849001616b83bf02860664196831b082a019c17287d724ce1eec3d3830d03d606ec0db80bd212a44cc0448bc1116214bc8a79143000a19741c690e4817b050c1df82d705b61f5c93387bb0f4e10540cc830d017a17fc0f580c3036e06ec3da87ad24c64954172832106360cbc09b8439093219342f98ea30b7e137c34d822713ad04de2ff8067077e19741b681370bf614bc89890931dca0e341c884f91c16438c1269100861b0efc85742e580ce0efc0b042db80ce0efc0e9c1d302c10b5e046852b026608de0e781ac83f32fa460e41698b7e17ca09bc06d001d03a609981f880db0fec1d38f5102ee14ec1d583fb17ce05dc1d380e900da3c04216878f046e188c0b48136846f10541d5834f07f62e345f38177074e01b47808429033200843c18053159a050c2f9913921661a6413c8283037612b486a91a11edd01b61fd83a700da10a209bcacd22a501b61d3813722a63b3c1d58021046e0cb41a78b8d17ce03a40bb8b9b0f0637347518ddb059601b46db86370aae1acc3364237865a03a476782cb04f208da165c6c51f5904de13c81368583117456e41378bbe0cb418380e9074e2f9c76783fb075610b43c781370d3a1b5c7d69087046e0b043828b428583266c7e741378e7a1cc42eb839681d3064c136819301d20e9c1a78b8d17360fec09b4193874e4872074c34f171a00841fd878305ae2e6c0bf81831e020d3c5c682c10f3e0dbc7538be7124a0e9c15283ab026614a4277802f04da0a0c1659141145205ac074819285af34bc029413785960e4c09b8fdf09e204ca15dc5af0d3d0ab63b38751198d0aae31188c10e8e12841508cbd210625dc20487dd1e2638f42a68ff70a26) (ReplayFast.packedGroup 6 0x192108c1e71a710696781863c810b0a84314839306320d0a041c48f092a331a021c0430ece1d444ad4081854e08541ae833704ae01fe10888828087020c0428081121a37cc4b9835b132a01fc2018042810b01fc44d40838042236a03fc9950102021448688b500fe020c34982bd131d021604281b282df027c84140b1814a02ac058824d02fe060c150817907260a7c04f82f0810b02c46fc892e81030fec4ca812d0b5616bc06480812186100404280831b92010c3c38785107213f42e08f45034902061fd8995025a16ac0648331080602043e986808103100c0b7812d0b5603242d785750f3e020459083ff07f90206040807f1c1a21ba201cdf710710ffe3a287e11cee01f4718885880fb047403e43fd810201fc706888086630fec4ca812d0b5e16842d580c9010201fc461833110a505be09685ab019216842d7808100fe05bc461885307fa0cc6198888487fb04b42d580c90b5e0ac4201416f856204b42d580c90b5e1d140b783fd0fa621d42fb90c307fd0ff609685af0b5603240b782b107fa100c42143fd80fe020c24283fc8807430c200c3ff00871f8402143fd825a15d408e8e310b561d143cf807d099e0ff21ffc08310724b7427e43fd928e253c49486cf1ced05be040807f1c1a05bc0d34319a32a1b1c150831887f70ff41fd899500420ffc0428c8312b50ffe4a388c70802231c1ff88590fda24dc3cc87870fc237fa1ffc3ff12cd100645f88fa87ff04b42d48081010a37ac641893287fb0fec4af894d0a7a020404285ce87f7265401087e10f0a1a021f6c87d01a50f3e0f990f512aa3a0a0f9c2a10d8e06fc0f98c7b0d6d0f262a1853f0a820a7c28b802e878f205c010841d175102f62d08bed017a41d21dcc6cb0e290e6e1cd8ba881a7022c04680d301aa2582146ca9518ea078468040b9851a02e21dbc6a71b850a7e01686c70c620a7a1dac08b07690a7e14f83b58d72332c35d43918c2a003a1c4ce1f1c421e4a1b3c98d1af50b0e6e6855e825b0f04096425f8c923b720b2c4a707e23fb2096c6930042097c8f78b4f0d2e097c09689c90d1a059412f8799172e2dac16186670e621ccc3ad8bb106ce2ea42bf8e67149a2de45dc867d0a4e17cc8c1436784be2ec45cb8b1f1e0a2e22096c25f02ca04b43ad91ef0d2e2e5c5b58143025212442c380bd205d0b0e0108bbd04bf1a4c12f83670d1a36d212fc367025a47bc12f869305864744575436784be0d9a011c0231b9d0d9e34691ef06ce113c0b2896318250d9e3cc86670e6647bc12f8bff06ce304c1c4869717b50e26782838886cf097c3cc91ef17fe1bfc0b286670e661d6c3458bdb09220d9c2bc83898aba2fda1b3d1471df227d41c4915884bf04b442f4061894e12a4016806082cb1a343cc86670e661a7c1b381650eb61a5c12f8e971679097e6b88dad1b3a338c10c857f04be15746a443678586113c0b2875b0d1a36b48c68b3c85871e6474b416580421d6c5da412d8f32199c39a8367025a1d6c16181650d2e2d8a0b2c12d0f32199c39a83670eb60edc1618b8102ca15e434691db17550b0e16183b7025a1d6c51c811d1a91059609687990cce1ccc3ad81650abe34820b2c7990cce1cd41b3875b025a2e3c08e82c3142d04b63cc812d0722199c399855f1a4d04b63cc86970d260e4433387310e661d6c34f812d0abe34e465d8d53149a353c74a867d1a6104b63468697072204b41dc8cba825b47bc3cc875b0cce1ccc1da86970d1a1a7c096855d1b9e0592096c12d1cc215741f88dcf027a0f1c24885f3228e45242c38770878f17cc4fd8a8b10950ee66a18e6719e90e462a583b9023a1a5c34682c307210ee63cc86670e6a0d9c5cb86970d1a2dac7828bb0876f1e6433387330abd0ed63cc86670e6a0d9c8f78b4f0e66157c161922717ed0b0e3cc8ec502d505963cc91ef02ca10b20e1c2c307ce070c2ba8d750ffa35b20e1c2c300420ed40e1917912a6349c7c785511c890ed661487670cee19ea1cec02117790e6e3938c588733180c2ba81b30ac6023c72943018602277a1c2c051097d0dde08e8c3c83374b540cd8726804700a401191d701c90ad636382b486cb00841e34353875e008434b8068866710649538307042a357c16942ab842a0d92108cf550421031e0639210846f008c11b41a58f0a0aaa002c43f000901b603681a485b71b4c27442d58d960b52038c74f00e1095e71f8e328447088c12b4147839a051a16cc6ef20950b563cd8f2e813f18a404f42cb84a2337a163cb8d17f621e206cc03701b208b2128c68d04a10ab61568cea84a333ac33c8250856b3e2c22b8617085508fe8ec86c8835308640d441938642064a108c23f054d082e80f877f206507b659f86d9168507964dd8add023a2c6a0cbc19715d904ae76585a50b4e290a063c01720bd028e56e8b1b058230f203ec4cf1efe115466340718eaa35ea02fc6250c95005e02f802100fa031c0518017069e21e403885d3022101c603890fe80fb017c095879b05b601f2051c12b00be1e6c16d80710d96031c0518fad02561e6c063805f03ca008416d86890f36044400c8f7d0f2a1e745f4801710f20cdc2658da503da0f941ef828917d236dc6f6821083db2fa456991e5193d028e05187d8818f008403880c683cb01c472a40c78d96031c288407180be04ac3cd8b7500e2)) (q (ReplayFast.packedGroup 6 0x3c1a016c109005a3c1c2588f10805b3c443a3874901ca1e442f8805701b201bc165878d07723a1407c87fb1e3200b4219851d03f23a740af814302964ca472741f9805a3a141658ed901b201bc37f87470e9635bc828804311623bfa0afce8505963b6478684ff00ae036403786ff1546010c3da87bd1dfe1eb440988b10606136c15990510d360aa476340f99d0a0b2c76c80d90e8e1d2421e84830bc6381407c8e2f1d3a22c40a881a11b123bfa09bc69500dd036606c806f0d2a3c843c687450e92184c2d940d98f1a15d43068ea100dd02fe34a810880df057c6f382cb1e1a04dc0a192670f7a204c77583bf075a04242118389055a02fc03781f901b20c4416f8e1681b31d1c18e83c7192901be0af82cb071210ec05f81371bce3c340a192670f6e1e94037842306163a7475980d910be39720fcc7450e9610745ad8a5d179902fe775827d02be042416583890d0a379c78681370286499c3db87a50f6a498c05f92771dd60efc1d6806f08463acc7428e9d0a7607e40cc81ad0f923bfc7588ec713121c020fcce9d05961d143a487910e96291418584170582397477f82d31d6239ac1998378826f3bac6f3815f08460e243a287490e9638bc01a827d1d663a1474e815101b2290c1b68365026e163420a81990bfe1fe2037c2cb1bce3c340af810908460e243a387450e962ef40378287042a1a1487382df04921d2c73d8bbd06260a9c3ef89cc80df1d143a58bbd0596379c786815f08460e2475982df056e10541d3831503f2203c64b8c5300de00d452e42b788460e240af8de71d660adc40383138e962ef41b680d90e920c4c3398d5286271d2c5de8bbb06c50ade1658de71e1a108c1c4815f1d660b7c0a192670f7a204c18983ad056e1d143a58bbd0e8e307440b8c0e856f1d2c5de82cb1bce3c34211838902be3acc16f814324ce1ef440983130e8e0adc10c8db4856f1d2c3ef8bbc8493050c93387bd10260c4c158853b1b660adc0fa88a70491098e520811d1aa5057e6f384ad08460e2416587470e8a3c3475984251d823c8434c864d1dd609f40af8e9d1c9e3ae493187b504c6052c7424425895a109478884b31e4210ac21dc27d1dd510ae3a387450d3219341c48eb305963c3421187491d3a3ae493187b504c6050c2dc44258e8e1d2423d83891d66108c3c8843b0fea178c7cc8e051d3a1934125442385963b6220ec7490b190e261388eea86ef1a6c0bd431d8e8e1d143a5831d19250ade3a287471b661d243c8874b1ade374c7718519056d057e3a2874902be16e218ec21916b50b2e1408eea855b1e3418e42a78f1a1e440a88388854736c436c8db484a3369c60c8da882b3008402941098846338c165810919ce0ddc15182ad0d260704674410986ee1074638842502120d3c27d82511a26337a084c41d00422dac1288cdf124e0ddc619833b1d32258c10a844f054e0bbc0ac8108854f00845b582ad151e0a9c41f89fb12e232ea212cbdb00422dac19c875704a2337c4b18e9b10be113c2a785370ac232ea20ec2ad025a15d43cc82510f060a8c3a2841d1cee37fc4fb441d9aca0ab21bbc25119be10940108b6a854700845b582cb05462d2458242a3855a1e2c73a82a30d8e10746388cd5198e0ddc60089fa86ef33a415683c50d0605ec2e8915485470ab4369842b18fa27ec65582a306ed10ae3698cab055a10ac2d085af13f62f6c5118cba885710ac30d8bdb087e112431c443f8672331c3ac889886ef32ec224837688571b1c673441d855a1e3c1e0841d204e33a2212c97b1609108e34182ac883b1a4c15644038f1e409a200c0a501561b241a791d91c7a46540c1837287ff193c42d86290e5104a633c8129117901a61d7806887ef022c0468af287cf0d545e840018002381a063c017018e044427087c50be90f361958eb6877b070c5f442e1876204d202fc46700bd09762a083cc84571114115825c83871dac0e184471851070e01084470ece1d445cb82e1164e0f9c4ae876b038615d421283bd1f4a112c2cf91d685c31d9c3a88817099101661fb80588087010c170424f8086093a1fec04310350fee021925287ef010c3c043e380864c7a1a1c04307ed0cc602192b08633010c3d142bd808619ba15ac043244505865e9816114850a9e6388a8f02320d7c393833709f630ca0e9c17103a64bca0e8c77f145105f62d0812c82b30f242b04129846a36f205ec3e31b2202f434b8cd0817b05646c8812902b2364405e82a7056a34c42278970817b02f46c8815983a21daa05ec0bd1a620a9c094c68d1b0502f615e80bd1afe356c0108a25174225a41e086831c5a361c6c78a4d1b1a1e0c0298c0302520564559817d20cd02f62d080bc857b322c18c85a11afe322c15e8a248633289405e8d7f057b079c15e40bd8d061aa46ad8d87092228940e88c03025202f215ecd7f0c12074615e8d8303a22a6a15ec2bd144a161c6ad42bd857a07446c88c7d1afe15fc6ad42bd857a15d434182a71b0e34c4178cbd912c50af65f48d90856b0ad477e8d90856b1a0c4b18d86854f0a9c6c888a51ab50a9e3498021056a36442a58ba1054e205c5968efd08b6393467e42b58d2e0ad40108ba0856b363c66884590c7e085410c8b2d05e20af467e8f91056a3632178c96b15650af6642839e854f34c45598ba1024239146c8429f8042) (q (ReplayFast.packedGroup 6 0x3e410a8021002e120c1f283f70d12031c10d816d030e02f4223860b08b5086e1f083370651051e1ab8596818f0ef414686f30435005e010801705660f348de8147018d069e1f2834f07c210640b684270946069a1e6c695079a1a241de43cd8212005c05e8483056603e427e83f7044213e426a423f8d9a0f3411f848689f30f9430c86350c72116427c8d3889fb0acc1f280f91f22086e10d8d3889070a841fb82b307ca03e434a810909fa1a241de861b09063e2c14644fd85660a8427dc02109d913e61de8aaf043732048f2821a89070a84274428d851a106c24144ef9fbe09f40b043b79f1e0fda194c35d07710b1e7d883bc818f250c06388ac81f338b407c82c706521e7436687150dae0a2434483b7077910be832842e89cf112434483f7077a13b427c861b09ce0424277857f0c0513e62ef91850959139e27684f91cc2139a27cc5750c0a04aa277cf8b0909139e256844b017a139c1fb44ed8d120fdc1de80170be60444498829289d339342744185830a02f2274c68907ee0ef422d81891f1d139e29e91a308b50e863698a6d234a0e82270c6790779137e5a483bd877a36da012c3bd004904a61de812882c30ef40b044dd877a290a1b3c3bd06cd0ede1de83b6851b0ef41464197877a065a0f2c3bd03c9028e1de80a2818b0ef406244d5877a36f2267c3bd0cc90fe61de83f889930ef435944c7877a1522262c3bd0b7912fe1de876489770ef453844b1877a39e218bc3bd062d00f61de803c895b0ef456644ab877a195a251c3bd1489024e1de809289430ef44cb449f877a264224ec3bd172912661de8be4892f0ef4585448f877a2dda242c3bd19ed120e1de8c7489030ef455d4475877a2d6a235c3bd170d11a61de8bf488cb0ef458d4463877a301a22fc3bd193d11761de8dc488b70ef468d4455877a31aa225c3bd1af511261de8da4888f0ef46aa4443877a30e221fc3bd15e910ee1de8c66886b0ef45e2442b877a310a213c3bd150110961de8a7688470ef4569441d877a2b72209c3bd14c5086e1de8a9e803b0ef400e821b1b6d0fde1de8dc287cf04242bf860887930784303883b01790f1e1de8b4487730ef45df42a387ae3cda128c2a304a10ed629f80bc86471e1c1a78052821b043419141818f06014c8ca9083160e420c1508180853718a41fb80cd01ba0a6c31643898a7e150439e86c7076a0f22045c78301160c421b4ce5501790c264ec829d853a3d34231838885af3154001423f8da6274c37482a1047e0ab4261836909ca1bac29a42b5898629b214bc5d7017909a621a80bc848f0c2442b41d1825a04243c582bb052e430c0e8409d813a1e241428e96813b091c3c5832105a64c5c3c482b1082a147c26a805b05be0b5c21792792566027415a424784fe09a20f5c79f03d62fa469e83210772382490c8247078202e452143b9850a4862114c5790211036e39d878319da3af2024c56301b6157c0248a6f243e08a2126c187054209341ef857d093e10321c4c47515810c3614e8c408457274c1a78787045611aa0e8c7970c2612b418681d0870b16ac0848019105207421bccaa514ce229c52543659346258c4d2402d805a0e12199c02d1b95097e016825e840f00b4103431d805a309a18ac02d0e110676016819c862700b424e4311805a13b2165c02d0bf90b1e0168908858300b485b42b7805a200a159c02d105507c601681f0851f00b48064243805a2c92112c02d21e508360169204840300b47f041ed805a1c2a0e1c02d0cc10606016861c829700b48cf4117805a2412073c02d2361038e01685f681a300b4106408b805a3b0a036c02d10410196016879280a700b43a140138d2e004a012cbbf067631aa009c59d08d2158429b85630aea004c539802504022fa41b38d7b01a215c2012c4691ca9004e0e1859d004200943c184690026315453980530d2e1a540168224804b2c04234801318aa1a5c21380650d2a0092032c021074e014c3c285f3159a3bca012c02d0d2e109c00987a11cee109c34b87a10be62b340098dff0e72038c2e3401383861a1436986c50f1e104c36586cf0d2e00846de8117002600940368065001e022c6df8d9f0cb62b2a045c6cf0d96232c159406d80da2ee48658bbc80db01b44bd8dae80db432c23e8db280cb1b2c3628c631196319a012cc93193611f45ad40138d8a1b4c367878b0d2e00841d380e700ca01b4012808b0026235414782432191039e362878f08261b2c23480e6822f1a1436986c50f1e104c365878b0d2e008423488b3022e2bdc1d3805301cf3a1c07341178da61a5c3c78413166211a408b8a730301045e36286d30d2e1a146de86cb03da2cfc3678b3707ca052c1a7811682971b4c3628697167e1a146de84ad154e1d543678b3700422b7457a833b02950ace6d9847d17790ab636389d30d920a8411f88b1187501fe1a7807e85531abc08442a7805a0afc25f4297805a48b42fb424994520422102c599021107e612d875f069e0a5a0c4c457017d0156390805482bf1164084414b9f1e294474d4137805a406207cc27d21f903663188029054a0d541f3907f040901be31191e10c4a189c23c82c6805b3bac142813700de00b40848de709663c42016cde7005a01be03782cb0f1a1e448238714805b04243a387450e9200b406c876b031103663a3874908f6) (ReplayFast.packedGroup 6 0x17c795806f0c9611e47ca823b0306043400780e307ee00bc3ee86890cf213540858067045e084a037c73f00dd0216010878702fe038c0d6816d047613d42e58ba9010a12720bfc1470d1202c41dc845f08ba1f7c06b834f02fd07c610c832a83a30ee410c8328830f2dc426e41478042051a0bfc30b04f5051e28b80b0821b00bc1528b150d76018e2968062803b1e3c00186c5003902f603189608163000c1e3409389ea3b82042c16d2616061a032c53d00ca134c2e488250bc2118a032c8250931007e30d8ded09a6006e24c891f0909000e03281eb035a05fc0c180030546007c1fb810d0d8e006c14587e50625007e0d68187089614f40b6919b1c9a116a001c1ad030e02f403281eb012606b40c1801b0f0e07c415b83bd010a0f6c00f8741066e0d3c44a8367173e0fdc05883cf057e000a042c06503d606b40c3801b056e0ef414482a107ee186c14e80848127051c6fe83db05120adc1de81ad030e024c1fb816d2336186c35584cb115a116a0a3c1ad030e024c1a483b9035a0f6419b818702da051c1fb835d233608544ec845a828f01941a483b9066e06b40f5878703e239c4058c6c7003602c474141118e4602f629e844a814b088422d408587e6116a032c11100ca1ba4274406583a202143d0878700ca02940a3845b0892112c1468487017a14ac84283df059206ba146c2b7077a14dc1da84470aee3012042c1d1014a051c22d811109420adc1de857d010a0fdc14683b51f46111a146c2990afa021424380bd15123f1427b852b0c5606bc206856707be1cd4162867104e210a20e8c14708920a340e883f683c7112c1b3890283a3116c2698c830895029608884a102fe074415086290726465405291a503c507460c3814708b60fdc27a82910895051e8de816d03a21124985844a822304440c382b7077a0aac22e8147065f042c38042ab802e0f7c1ee828905421d041fb8d3b090d044608883f7051b0a840a3828d002e37f466683df066e1bac376817f05560ca20a3c4a108ba0a840a386c70e021c1c36b830706270dfc70e411189aa0adc1de831308b61b4c08881c108b90c4e34d82b709a613a434d83bd09aa186408586a4856f08ec34483f507ee393433c851f09a908ee0c381ac846f14448a64111826e1e5400b83130722044411b823b19dd044609b8795002e0c4c456811106de46f20ebc6d30a2907460c391bc832f037c06780d50f9505de11491fa82cf19fc25b40db81b6059c1d380d70042036c0eb83b882cf059c01080db0772036c19081d10172217c05c872706c619e41de819723a205dc21f41e590be035a026c04d06bd075e05c885e83a3074406d832f03ae07941dd810a83cb0a048aa41d79d4632a20e8c0db0642008426a83b9077a25ec1e3413383ae0df206dc0b9025a15d410540b981b602e409982bb039f00844d741338266036c01081a38772048421141338172111a06dc79f0c2614940d6816d0f3e073c06d81a325c63d4206dc79f000207ac79583a702ce04cc29581590e5e1b8c793928b01b5068e3cf8001035a4b9c07181d109ba2d1c0f581b30346011c09f8575004202e40f285b900421a3c1de82b7023a127425891c8856f11ac45384688347038c0e8879f0002137401081eb0172079415b81a3003a0ef41dc8219023a4a9c21541d18f3e00040f581b3078204b434b920103a23fbc05b8f0b070914963cf832f086202e434f87d10d2a34ca28bc3bd02772d241dc40b982762c7c0be84dd0172145c0be81b3163e3fbc0d68a7b02c102e63cf80b90c25147e085886908b514667c783bc81730efc05c83a71ba102e61df817d09ba0a1405c45178042144e1dc811908450ae67e7911b057243420a2d067028a42ba288d1530b8a425a27ec16d090d13e61da855e89eb11242f0844a89e7123c5a4849689e3123c34484ef83120ef2275c2210a11138e1da8296896f258c26a4109896e042225cc4b90211122e245810889131224084448d891a0422259c4b3021112d625a8108895f12bc08444ad8b0e0422248c4910211128e2bf8108893716fc90640bd8bb202f2243c5dd0179120e27180bc88b313ac05e418b831602f222bc4f3017906360c680bc830f061c05e43ed8a8a02f2104c7850179012637b804882531a3409440678412019a06dc78701b50e4e7d98392821b274c086425d88ce0972170c75d05c1095636383ec80cf09540334435971a15320ebc63503ad094e7aa8252872f1b443448396884f258c1de4407888e10065ab80d6871b3ddc1c691e48237046c1d184dc879b113c739810886eb31dc26e432b80420ee2146c01719c9093673381088443115c084421ba15a1dfc85e41f3898220da05fc459017d013619d83390869005e00b804d0566008407c84e708bd013615984830d9a07cc4e98407069e0f840b6804d1a0a0cac70785950d6e132c27880bd095a1732026c2b30906005c10d81f3069e0f844e9840108da08fc026826f044238440c684f306e9088600b8483043607cc4e9840108da126c1a784ef07c107ce2418017043603e436680750d22166c043823f049a07cc11084f4847f24ec23642218f0e00ac00c83151629086e07c822109aa004c11f82150d123a641de40c781b202bc28582d6802f120c3668f71002e120c0638689044213541de8619042a132431e40c78566)))) (q (q (ReplayFast.packedGroup 6 0x3c195804d08ca022c215404d8656013422e8015023a061a026c0210772017c00a83a700ca0204007804c81030054032805f01020efc2db80c1201212fc8fd84aa8103008402f8015077e26ba032c0db0029017e22e8e2d002b0204032839d0142017c040806509761c9c00a843a815f2c8c1de409381260ef2054cacf02be1c72032c45f00be111c032832b084625f422a40a3861e077c20f406580be108c0108081002a01941de809f877206a41e340658042111c347844b077205345d7405f8146117c02f844708b6027c00b845500420ee401292a7042a02a4183806507ee201414483d3035901967d183bd0da219e403282d28153005c22a802107724a9c10a84a1036606b404780ab02da4bcc05483f70c1606147d183bd0da23854325844f0e061a8428340a98512114c45c83bc81473934050c05f08be027e8c583c6803b39341de801d012708641e3401da54e007422a405f8102117200ec01d00bd02060408093088e112434a8689159e1c741de4093888e02040108093093a14e42a986950451024e34483bd0102024c4b592a70846085410c83c7035a0b948df40938d120ef4040809f028e0284049843e81431a241de879b05960eda049c6890125027e040802112d606942128219002e028a049d18d0779022e34480928103111c34480bf077901fe029872680e705b42658486801748ec6448727254e010409584dd0676152c0cc855f242a049429b83bd001605d48cd8b35052a4bca033c491021101661f583cb00b1019611a84d480b313442e7405380a60ed427c85610aea113c28485030342132c2408c45052d014e304860700b1014631d8fe70e0d003e0338003001d00b632480510d0600b2028c05100421e3c3698b611ec900b6324826705c201441d883710eba00b439e873f013e081a016c0530c92099c170835112aa1d741d883710e82075c01640538c9201441d883710eba014c002816a80ab480c6b840458042005c6a583b9002e064c00b80f908ba0fdc0018423082a0ac406b80e310aa13740228055077a188433b844f0e021c1c41f835d0dba03cc22384b900b30ed418f405587ee186c34282230c72113c110815f08b6111c369807305ad011607c801f865e117200bc015003e0acc02283bd00aa0fdc30d80170006117c22480c500b20ed42738de905121aac26588c5052d016601084490306111c22f800308460e3408d810c803f00543c3801f041a015427d401f802a005c02c834f07b60a2400f816d00aa0fdc23b845a80b3008400183b900b20ee402283bd00aa0fdc30d80150f0e3e7c276806509ce321a00fc05507ee005400b8045077a1e1c3dc8ff507be0ee4144807f1f3e13b400f407f802a000c00b87b907720f7419b810d06bd016608681e480ab005400b8ad500060a846668dfd06ae015402c80cb056a1b34192920a80b333343758ad50b2a383c03f8d0480ab0a843c381ed1009005602a80151a0a3a0c13a8055002a3414741827702c2015400a8e8300b20d3c71e8003020e08c4040401580aa016415086c90d8e000c047801523ee022c05780a1047e482c18381a68117000c02a8059002a0d3c71e82a110121b1c0698081021e041c0458bef12de0584135826502f102061a78e3d0542202449c86c701a60dcc0b78bef071e022a00ac05500b20d3c71e82a110121b1c069800301020054015818d015202d406780bc8153015436380d300b20204015834f1c7a043c00a86c9008a02a48ec82ad09ca1b1c069831105960a4c34c81390f41020615080030102036426182408103000c1a782a10d920e0c363818106e60284140920a80b3000c02a805900420ee4203842280ff0a841ed835707be03340df405985421b1c06980590e7e0d5c35d808107be162403f80cd819602840c884570fb9020615080590e7e1b1c35d86910b1201fe36380c7047d016615086c70ada37f47fb80cd05160c0c9058d05018e1ada02ac05906ce015202cc34f00fd015602c83f701ae0084225800308be108c02283bd0772215426e80550792112203fc04500060ef422f842300b211741fb836d01020a243538b5902161b6c36e825b03f20f9420c841b061e076c0ec82bd00fe1372040c00308be108c49c83e107b60ba41f2841b0346031203fc3ad21cd016622e804507ee0ef402c84d512c6070436984c880b3008402283bd00060ee4223810d187a1a140af4045865601142a586890101011600184230d1201fc1fb819f088e11741b68121107e24044b5833f067a1c7c38d8215008a113c310845f093e135408589490cbe1b8421b8058833f0d6c0c1c183088d01fe1ad868904a601fc0cf4081888e00841dc808108ba0fdc001842308be1284368835b033e0d3c186822b088a13545ac828907b6244c1f284490836068e63b81db09b9067e0c180030772108c22380d70672112c04083f703ca1f7c289821504ae137422d81a303c614f426986172336427c0cf8e5e83471e1c1da8fd518ee1e820c1c00307721004211417f86c2085434783cd15f104360d1844681c70ce406b40d19dbe0fda014c02906aa471c1018ff7032102c60688286812721941de40858a6e2f3c1da4067828e1b0c02fc78700ce038c11d805f088e06b40b6809280cf019c058845f00df462c22e40678d12051a02fc1ad0f0e000c0a38085042a) (q (ReplayFast.packedGroup 6 0x135c7ab408d801e005c0388423008a1152045c051000600841dc800f003a005c1da845500ca108a040c051001e005c04086d3000600541e1808b064a0b543568b110629022e00180131f3e27f477340818f361b4c00781d51891007600e832a804f03f43ea401b809a4a9a00ac01b00a2393401386950029009e267867f002b003c0138051077a1e8416583f70896116c224888b0029009e001801b028e014403980811f7e133c1de8561089e112c244848d062e003c22f84dd0656009c02e867f08ba4a9c10b821d0e4e044c18c882d16263e3c38083e90dcd020600d805101023934001805100360ef422d838904420eda040c3bd0006006c028801300f346641c4844f076d01ce2d181ad1f4a41640e58f5c804f006c0a384548037006c34a867f099d006e007801b002e01c401083b9084611541de805d08961174123804507d6009c342848d091200a2038c00f08bd0196001833b06be04641ba401b877a003c00d83c7007a00845a48474807b00841de803d1692104a01ec3bd013e1172013c05d09aa125424980268037006c01e83bc80a713bc22d403d88b6108c1e3804d031200f2026c3c703e20ef201ec3bd01a200f457884d4807b0dac73f401b80a2006c01e832b0846003c22f80458336106a01ec00f0006004c02e80210772006c22f844b099e108c24684890cfe00a61f483eb077a1174013cb23042e0874051833f07f5006e007801708a9005600183b50f55003e06d844b002a003c27a8065089100562258003001e13d422486030b06470c26e400f8006003c1da8090801f006c001800f002a0fdc013844f08e61462013c3690005003e013800f003619e4039402780060ed42b0844f0036009c23983bd1f1e00541fb402780060ed42b0844f03fa116a00fc3b509c62034196400f80361384007845b0442142431f808f1f1e08543d983f6801f082400d80031f56003c00ac2d9004d003e01083b9001e000c1da83f70c36179410a83211b020a243558455099613f4979400f803e006c0108003001e00f41dc80150da6243c026802900a6011410a91cf05260ef422780d080a70fdc001836700a6329c1de861b01c60442029c3f7001e0854163834b000500a600180150786132c001801b001e00f400a86d3121e01341fb878700a601c42418029194e0ef46f682890812089418240298006003c10a80291fca39241fb80030efa0ef2038c0030da6243c3c380530fba3eac18d856704d2062c0c683a080a71b4c7a7404d8da618a41509083086a130c3ee80c71f01005600a803d003618a484184cb0896013401e8003002a003c2368255003618a484186b50892132c22580850f0e115c15f87dd038500561fb8021007a0ee400f844b0892116c071801509ea0a4200ac00f0006014c00a403d8042006c0018071077a00f400984490772112c1e384a308fa0fdc16c860309ea009a01ec071077a003c01e4073877a00f600d845b078e108c04a868509d5007e00d875f003e064c0db401f807a007c36383f70da6006c33c83bd0d0a02947c7401f8036007c33c83bd004201cc5de84c7254e10ea039c03d074e100a032c4a30c05017e2d384711fc900f61d3801b0ebe000c0328209076a017c271803d065a203429983f7051e275a02fc0030036017c1d38065076a01c43af808d00e6155c12d83a9026a01e45aa826880f30ed40c785610b0a06ca039c06504120562032c3a700c901c633c801a80cb13d40b4915280bf006c33c80030026243c1d3805f053e16ec4708ef080bf000c00d890f04b60e9c02883a90ebe04d402f802106420ee41de8341042a0c141448d2f07ca209c22a405f85b20a6c07482db14d901461de83c7004204ea026c4f518dd007e33f801b803603e41e3801f0d12006a00fc021077a13544bd83b88037007c00d86950042006c001868f0026017c190845b08ba112c1dc804d09aa0ef430c80711d3208540288f23100a1154047828905e6141497985370a7a01ca02fc05f0771013600d868f077a008436383b916920f1a013c3b508b20cb422c84e28037006c2538027077e135422584912289009e06d85bb11c2133c8bd401b800618bc026801b004e169c03c825d00ca1a740408caf01f2039c10f40818dd61a62032c01b0006009c2d3804d0c5e01e412e806480f327d4254819700cb1b0434c4027800615042ae800308ce0ef422784b680370134013878309aa008400180db02b2006c7f6844f08ce109a00dc02b000604f426e862f0a8200643c184d50b76004c3478461077a11343b0861909820c74007908301760da407b801b091d013621e8b99000500f606e91f08007000c195401586c2085402240038006108c225844700ca048474f8448800702040018455010239341e8803d010200540018321011601341df8079109e0be2045c081002a0c84402828915564bca026c4dd125a111a01ec081009a00540f5808b077a0c841588415098a02bc01e847b0e0e0efc10b8f8f217203c42108b670851022e00a804d1c9a08cc321812901560fdc3478af90e0239941c04081802a036c02f800f010219e402686ff02160fe2040c08b0676020402f8199002a1054224844702fe2b3c49681230126180c3048215037a0b9c57c844f0971024e953808b801e1152040c68f00bf024c057404d802a117407c80650102) (ReplayFast.packedGroup 6 0x57c6ae402581720004014800d1a72048455e401f82be258a00cc15f0ab100060018799086209e4001879908620c84001879908620a0c001868d00061e6400f800102860114012843100320664006841508f63dac0248fcd215644fc0198f3080933dac8a98051215d007e022804c8033000c07a80b71e16006400f402580061a5c001802500061e6421690bf00061e6415d82430092164a028c1bd0fb501260018799000210b421882f50092359415d8227048613643ae866304f209b4141813506e21a040288053093606bc286823680a70354241829707da311a028c0030f3210c413682790cc610b417a8de3011203a2026c025000501260018799013a052a014c029004200fc5d84025801a009409640298052011634b80028053000c010802913920aec5d480a9004200345c44029800600340968143004b036c2da400d80060f040018029004a05f40068045126a0414287850b0196224c1378c69046e138a022c003001a1e6404e8681059a10c2006c0030f323a5c00180450d0600340018029089e04b42d285a90aea01244dc8067136d0126001812d0b4a16a40018575041601244f0905302a23daa006c003008a009409685a9203e26f4006811914a901160018029025a169406485a9008a1d741d5868d0b5a384c02689c913ba2194519404d801a000c346812d004a16a42ba8eed041643440ac811904322242006c003025a00942d280c90b523bb4024815914f6003443b404580061a340224049800615d40a2820a808b000c09680450ee6169406480290d060fc42ad802502fa15d40248eed228a0a9c8688a4f09220de452d40498092046480f40499d1e2ea2022c045000604b42d485a50052113c06489c908e646345194045800604b42d485a5004a00a434183f1089e26b40228a3909223ab44ff4045a05a3f740d090ba807f1a340014029800604b401482830efe29aa014c0030d0604b43bf85a5014e092200fc683003d00960018799025a1dfc0148dff0d0600942d285a902fa48040228fef01320a0c13f827300f602cc2178541076a2fc493e8bf904860f5c00182d102fa1a0c096877f007e439c024806322aa45140b4865900aa454a024c501161901160018045025a1694012877f0d061dcc3cc80290192092425382c1063a10b41ea81ac808b000c09680290b523cac0ac4029804a1ce42b04025800604b42d285a90f320094340877f240206541b8402580061a0c09687730efe1e2c795855b0b4a16a43cc920102b206540148025036648b47bd4029800604b42d4878b1e56056432286830ee61dfc2ad85a501921e641538231059e43047d58df5066606c41ea8206804b000c3cc80b105fd007e2538248803b1db4515401b9902084418040178d06000a00ad17d230612cc7c240138d26000a007c0030b42002e5a88003802a1124010800b0036004c0078003002e108c22a83b9003e13742d188eb003a116a00fc0130772003c00b84550036144c393401d8016000c0328537076a477c0e983f68037004c00582b71c9a116c22a80030016004c11e83b907a2333c22781fc802b004c005800f000617fc00a8e4d08b60e5c22582090bc20e6200ac0130016003c001801508de114422f84a1084611141a2855c802b003c2ff844b018a0f9a009c071078e002c344806e8017004c00780030896116c005801d0892031400a801b0c0e0f1c00b802108aa01fc1dc40158006003c00f83c7002e11540058423003a11242258d17076a024400a401f8016108c009845b00a63ab200ec0150d2a002c211800f077a004c22d849f00e2000c22e801b078e005c0108455077200941af92a700ca011408f8115042e14dc1da83e9014601645a9401b80160ac400e400b828e000c00a80130016112401083b908aa0ef4953804d00f23efa005c07108963004005800308960054095860709f1002e0a3800f00360d1c22a807107d20fac009845b0006112c24f801503ce07a426e812b0aae0e8c27c80850772002c26683e28037051c03883bd08aa004c22d85ff0006112c250849f002a006c26e812b0aae012427c808500be0ee401284f50522479c26681f50832106c41381d102e60b7200dd1eb00e10056014801b003e13d400a83bd0c72112c22484a30add00a600980a50779007e010801f00260ef42798221009a18fa00fc01b00260ef4001845b044209347c7850309aa0fdc26586c7003d006e014800300360144009879b07ca1b3403983250bce3e7a039c003003601443c18f9e80a3006c10083c707ee0cac00983bd08b60884323403d8c9e138a014c01b0cfe006c0108029002613c425b83bc805300a400d807100260ef422d8221034a083c026402988aa00841dc84df001e005c009801b077a125c11081668037003c00d8017028e0f1c00ec03d00e1006e010801d00a2006c014405180e210748c58bbc8053004c1de843f088608848c6401d80060ee400e807309ba004c00a83bd0896116c2568221021100760098071077a000c211833f093e116c22a845d04424a9c0228065048e028c10b821d07d60ed426885028027000c225801300521124251801d001e108c737845e80530cac0458081003a014422e800f002e01c4158808d0846028c225853d00523ed422a402983920ef459182170a7a17ac24f845502e22d4c1f480290b9e))) (q (ReplayFast.packedGroup 6 0xaa017c0df227a0cd401d86c707fd00ae0018007004e0574833901f01fa434402090af0372008c8a6800503ee016c88d82df01e21a0c43d91451df207cc25391550a4210cc1fd400989fe3dac8a691450872147401e80ed00d61ed493187ad0012136c1bb91548047009c003864f228a434400281f7048a005c011911b050e057483390af037203c4127915502f63c4c37a869b226a463c88140238006000401380070c9e45142d4803d0d1a0a0c7b5824921ea11ec7e784ff076629f415887b505ee498c0049154800b439c139800321a2009c00385a9007a3dac02b877304da1a0c346911b0b222a8c3da87b70f5a25fc01191450492039423d8fc709fe026c7e78087009e43d4287802f000a453421984410a3a136c01580fb0bda275a015c69b04b20c8c157817b13ad008e7768ef90c9e01841609155229a09641c5838705c6379483381c52269001e001868322a2008c00380351ed5001e000802304e6439c13f90d1000e0db425484a701be01d401581410d79001e001802302ca1a4c021804b22aa0bb441e84a901be0fc489e868d050600ec88d8047000e3f3a025c5310df5011e043802700ee39f4253872903fe0ffc35182c9008d010e07084a8807709440af85228047000c8a89145096612bc7b5913d0506446c01d868d04e609fc87a90e721a245340218023045a014c89a830305f6455488189d70cb23e72011c003228a45442598f6b0d1a09cc13f90d1095e44f487a914d0086037487381f700460a0c88d836d215e050407890e720ce1af40dc8303049e4552021c00100960db428e915109663dac141911b21ce0b7c01e90af01e2010c83386bd0ad2040420881cd212d010e00080f10a3a07dc16f805d038e44d4026804300121c02025c001000645442598f6b095e44f4141911b21ce0b7c0258eed045a1ffc91c91bb00a644d48578b5101e204c411c9067036a06f40e3840f22a61d741a7816909f2045a029c2df009a014607890ae809b48e411c8049837642ba01dc00322a212cc7b58693050603ac7e7911b00ba09fc86882b904e6439c16f81f70496001c41e8009010645540bd869b00760bf41819103226a07ec1f787f2807700041b690e705be1bec740807522a644d40e4815b082e42ba013c003004e454400b803b228a12cc2578f6b227a3fbc0ca82831f9e1a4c139827f0e2e446c87390d1072a455201dc017007602cc7b5403b802e009c8a88035896a0fc489e40278006009c01a803b0f2e184c02481990bfe42bc80f803d00421a340728fc708f64ca427f8e4d20ce384c0dc90d1025e43347e78ab71ed501260018035002e1e5c01d8613106e430c124403b804e073c80f40358b6a009e0018001002e01248a285a1007a42bc0138199024e12440ee402780763dac85780ed203e00d42a5803d004e425c07f87d4804f00f4857854b00763dac076901f006a29ec01390668077000c00b8049228a01742d0901f1dda09847f7827f05063f3c346827321a2446c857803b06a6439c04b89e103ee092c3e19067091603f418c40498006193c2d0803d106e07bc8a9403da15e00f47b58151203d00f601e8145203d00f60018697007a00840a1901f14f63fbc0d589ae807b000c0a1803d1dda16842d2826113c21a341a9403da15e45440a9901e806720bc01e403180061a4c0108ba9007e365c591803300a2113c01f8d971b462ea48c68b33042a00c40558707060e4104026403180a2113c01f8d97175200cc0248053231a2ccc40f8dcf08fe2d04220803118b2420c026cf8f1b4100c600180490066014401f8ba91b2e014c40f89751fca2e8c2278001000628ac0268d63192225d41bd84b9181200c40344053889e25d431f821504322ccc18482ef18b101460008da3192201448c58b3280a3000c01f8d97006601244b8804d1e9a340c11086e4809300fc69c8d9702be000c34189631b3900ce5d48abd006600a40908f630452358a019cabd0066000c3418d9d0d1a000c2d482f11b2d00ce00080331b56012402880531b3a000c4ba811910aa0e6c60487870cea01a2029c04d0c1101460018683147101360268a1d094628aa026c4ad00a101260008dab0c9a029c024804d015a1244028c2051ac501360008dab0c9a029c85d4049809212443048d628093086c0014033800600cc4e4804d03b62e5c00b8bb5008a12b42488048809b00045ae403380061a0c00180330d1a2ec2019c00300022ed45ae804d03c22ea401980030c3216a43998e18809b18640268ba9000616a431c844f0aba1ccc019c3c5006501360018b970d2e0f9a024c0a7043500ce2028002805300046938025005234e2012c003004a349c34b800300422e245fb80330d1a0f146a186831a9212444538b1d0092093467a4049800600043cb81370da60c9c205858a806700046408a11095a41da012c001000600840198c7d075e32045c48025142100ce69c8d27000200a60018697094639bc640402583b60464800400d875e000a000c0030782000c34b80330052057c012800d0002008401f87691d3e35b2014c0030f323a5c0068b1d0092005c0068d4912f600a2019c00d0066349c0018033001a005c096857500ce3522024c68d1a8500ce0128003005204b42ba8b7f00061a3400080a915890096001868d0006036c0068d39004a04b42ba81770ab2) (q (ReplayFast.packedGroup 5 0x26d41cf847b026645da007c007001e229c5fb4009808a002c004890b003e005601f8027146500460138a408013001c01f8d4312f6001c01f8d43009600b40228027001e0d345568009073e1bc2007c007004a2c741cf82a912c5002e0038045004e00fc4e48bb11712242c32840098046001e022802b09f2002406580cf000e30dc01c4007805613e406780cb004e00345f68049005a0014626800b0076001a005c0050056005c0b28015004e0072004c02b0abe15042b1803f001e000c00d800b0486452a003c00900220524003401b8036002e015800a803700ac27c801702ca009c0068bed000a04fc00d82c3003a005200dc027005600345f68005027e158c227801702ca00fc0078003003604dc08283651e5a38ec25986de8037113c6f084a506c9003e0068045005600c400785ff003600bc0198169119100ce0178033000a010a00dc4f9000a003c02084a30bc217fc0b490c720723ca401b8021005e3e240a8803d02c63ee406f801a8063003c2ff802f0aba0ed40b488c90082128c2f09182801f003c0228030800b0a1400240038006001201bc0370009012e13e8004805700ac002404984e2001200dc19d0035009e0138004801b00340024025804a2a82023c15f1efd006e021801500360102021cf7522ca12cc8b440398072184200dc5e100610006000801a80830004625403d80021f3201dc0010d21000e3bd800280731e5c00140378eea000a01ac001190100be000840a80571dfc0014009800a0a1400180050efe000c000802d202e3cf40778005075e0f1481980091fd2053c13886970d064044015810300ea4092016c281000900268198dd1200e002481a860f0c0228aa015c003041612d4259902b103240b2014c0291539009e1e28002804700a44cf4011a2d244ac87b90331f06004483c400982ae0554803400782aa3d1a002c0030d2e000c7768021004e001c2d4800500460024349802b04921de434680c31f8e35bc036802c805709fc0024009800a44b4001802b2236014400490e705be001401380070b5200f434184bd095220dc89e851b22a600e41fe81bd215d008e002827f000600ac0118005004e001c2d48eed00421de43b986830d1a12a412480c304be3f1c2f18d6f026e0d62015c2790009008e000851b2236008c03a91348047014400490e705be016c0038027007a01241a183310f6a0bac833815d1ed6407c89290ae8013099c002c0030d26000c0008027000e16a4002824500560a1c341868d0012411c25483f122aa035407080cf005d0026001800500561a34341800721a23dac01b802303ee009c2d4824908f60024857402b8506) (ReplayFast.packedGroup 3 0x45004200fc00b800300020012001c027001600046d68003147100160038d488007047448580188003001c01f800d001600ac00180450026001400485c30002003c6078bf30c32057c44f8adb17c6052c575400f801e0004004804b005a004c022803f001600446da88a7008e001c014839f16310046003800b001e00040048013008a00fc0088d3f00fa3422008c0070016004c0228001074a00240138d5304c61562007c00100260042000c009009600b4022802b00160004003800b007e350c5e580148003001c01f800d004e007c01a800f1a72462c30481e70002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37716 : (runProg 6 (evenMask 217) (s37716,get4 s37716 0) p37716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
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
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h58 h61 h63 h64 h74 h80 h84 h94 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37716 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R (R (R Z7072 u28 28) u74 74) u80 80),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4853,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1584,Z5484,Z1584,Z1584⟩,⟨Z2461,Z6068,Z2461,Z2461⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4079,(R Z7295 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4989,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1762,(R (R Z5616 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u116 Z2700 116),(R Z6324 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4422,(R Z7645 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z5254,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1931,Z5736,Z1931,Z1931⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z6584 u40 40) u104 104),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z629,Z4695,(R (R Z7834 u40 40) u104 104),Z629⟩,⟨Z1373,Z5377,Z1373,Z1373⟩,⟨Z2248,Z5824,Z2248,Z2248⟩,⟨Z3120,(R (R Z6869 u40 40) u104 104),Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R (R Z7133 u28 28) u74 74),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),Z4878,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1637,(R (R Z5508 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R (R Z6132 u28 28) u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z285,Z4196,(R (R Z7389 u40 40) u104 104),Z285⟩,⟨Z1058,(R (R Z5020 u63 63) u127 127),Z1058,Z1058⟩,⟨Z1794,(R Z5654 u107 107),Z1794,Z1794⟩,⟨Z2735,Z6386,Z2735,Z2735⟩⟩,⟨⟨Z459,Z4502,Z7698,Z459⟩,⟨(R u84 Z1219 84),(R Z5278 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1993 7),(R Z5756 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R (R Z6674 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z663,(R Z4742 u107 107),Z663,Z663⟩,⟨(R u84 Z1422 84),(R (R Z5396 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2280,(R (R Z5849 u63 63) u127 127),Z2280,Z2280⟩,⟨(R Z3315 u127 127),Z6906,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3974,(R Z7190 u80 80),(R u1 Z43 1)⟩,⟨Z910,(R (R Z4902 u63 63) u127 127),Z910,Z910⟩,⟨(R u65 Z1695 65),Z5547,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2589 116),Z6188,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4274,(R (R (R Z7474 u40 40) u80 80) u104 104),(R u7 Z314 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5043,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1853,(R Z5676 u107 107),Z1853,Z1853⟩,⟨(R u126 Z2800 126),Z6464,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4582,(R Z7747 u28 28),(R Z545 u107 107)⟩,⟨(R u57 Z1248 57),(R (R Z5309 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),(R Z6749 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4789,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1438 84),Z5418,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2306,(R (R Z5870 u63 63) u127 127),Z2306,Z2306⟩,⟨Z3373,(R (R Z6954 u40 40) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4030,(R Z7248 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),Z4948,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1740,(R (R Z5580 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u116 Z2640 116),(R Z6256 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4322,(R (R Z7583 u40 40) u104 104),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z5209,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1898,Z5700,Z1898,Z1898⟩,⟨Z2832,(R Z6536 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R (R Z593 u74 74) u80 80),Z4633,Z7772,(R (R Z593 u74 74) u80 80)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5357,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z5800 u107 107),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6834 u40 40) u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z774,(R Z4829 u107 107),Z774,Z774⟩,⟨(R Z1498 u94 94),Z5459,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2402,Z5996,Z2402,Z2402⟩,⟨Z3428,(R Z7037 u74 74),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3524,(R (R Z7078 u74 74) u80 80),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4862,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1600,(R (R Z5493 u63 63) u127 127),Z1600,Z1600⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6092,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4088 u107 107),(R Z7300 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z4998,Z1023,Z1023⟩,⟨Z1767,Z5628,Z1767,Z1767⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6340 u80 80),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4453,(R Z7651 u28 28),(R u65 Z427 65)⟩,⟨Z1191,Z5264,Z1191,Z1191⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z5740,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2905 116),(R (R Z6612 u40 40) u104 104),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z638,Z4709,Z638,Z638⟩,⟨Z1379,(R (R Z5381 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2252,Z5832,Z2252,Z2252⟩,⟨(R u126 Z3195 126),Z6878,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z7142 u74 74),(R u65 Z31 65)⟩,⟨Z895,Z4887,Z895,Z895⟩,⟨(R (R Z1653 u80 80) u94 94),Z5519,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2544 121),(R Z6142 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z289,Z4216,(R (R Z7444 u28 28) u80 80),Z289⟩,⟨Z1072,(R Z5027 u107 107),Z1072,Z1072⟩,⟨(R Z1816 u107 107),Z5661,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6408,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z503,(R Z4519 u107 107),(R (R Z7718 u40 40) u104 104),Z503⟩,⟨Z1223,Z5285,Z1223,Z1223⟩,⟨(R u71 Z2016 71),Z5762,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z6692,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4748,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1426,(R (R Z5402 u63 63) u127 127),Z1426,Z1426⟩,⟨Z2284,Z5854,Z2284,Z2284⟩,⟨Z3320,Z6920,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3986,Z7203,(R u65 Z64 65)⟩,⟨(R Z938 u20 20),Z4927,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5557 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2602 116),Z6204,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4286,(R Z7502 u28 28),(R u71 Z319 71)⟩,⟨Z1112,(R (R Z5050 u63 63) u127 127),Z1112,Z1112⟩,⟨(R Z1866 u104 104),Z5681,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2809 126),(R (R Z6476 u40 40) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z550,(R Z4592 u107 107),(R Z7751 u28 28),Z550⟩,⟨(R u121 Z1268 121),Z5317,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u107 107),(R (R Z5782 u63 63) u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6760,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4798 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1447,Z5431,Z1447,Z1447⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z5960 u74 74),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3382,(R (R Z6987 u40 40) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z156,Z4044,(R Z7253 u28 28),Z156⟩,⟨(R u84 Z1001 84),Z4958,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1749,(R (R Z5585 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u116 Z2647 116),Z6272,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4336 u107 107),(R Z7593 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5215,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1903,(R (R Z5706 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2852,(R Z6548 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R Z597 u80 80),(R (R Z4648 u63 63) u127 127),(R (R Z7787 u40 40) u104 104),(R Z597 u80 80)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5361,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2198,(R Z5804 u107 107),Z2198,Z2198⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6842 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z778,Z4838,Z778,Z778⟩,⟨Z1555,(R Z5464 u107 107),Z1555,Z1555⟩,⟨Z2408,(R (R Z6012 u40 40) u104 104),Z2408,Z2408⟩,⟨Z3469,(R (R (R Z7048 u40 40) u74 74) u104 104),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3548,(R (R (R Z7102 u40 40) u74 74) u104 104),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z4867 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1604 u127 127),Z5497,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z6112 u74 74) u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩⟩,⟨⟨Z262,Z4100,(R Z7353 u28 28),Z262⟩,⟨Z1038,Z5002,Z1038,Z1038⟩,⟨Z1773,(R (R Z5637 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u116 Z2709 116),Z6360,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R Z436 u74 74),Z4470,Z7657,(R Z436 u74 74)⟩,⟨(R Z1203 u20 20),Z5269,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5745,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2913,(R (R Z6634 u40 40) u104 104),Z2913,Z2913⟩⟩,⟨⟨Z647,(R (R Z4729 u63 63) u127 127),Z647,Z647⟩,⟨Z1386,(R Z5386 u107 107),Z1386,Z1386⟩,⟨Z2256,(R (R Z5837 u63 63) u127 127),Z2256,Z2256⟩,⟨(R u126 Z3204 126),(R (R Z6891 u28 28) u74 74),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨Z35,Z3824,(R (R (R Z7158 u40 40) u74 74) u104 104),Z35⟩,⟨(R u84 Z902 84),Z4892,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5528,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u121 Z2551 121),(R (R (R Z6152 u40 40) u74 74) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z293,Z4240,(R (R Z7449 u28 28) u80 80),Z293⟩,⟨Z1076,Z5034,Z1076,Z1076⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨Z2758,Z6428,Z2758,Z2758⟩⟩,⟨⟨Z518,(R Z4554 u107 107),(R Z7734 u28 28),Z518⟩,⟨(R u84 Z1227 84),Z5296,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2022 71),(R (R Z5767 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),(R Z6716 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4770,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1430,(R (R Z5407 u63 63) u127 127),Z1430,Z1430⟩,⟨Z2288,(R (R Z5859 u63 63) u127 127),Z2288,Z2288⟩,⟨Z3325,(R (R Z6927 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4010,(R (R Z7222 u40 40) u104 104),(R u65 Z71 65)⟩,⟨Z943,Z4933,Z943,Z943⟩,⟨Z1718,Z5562,Z1718,Z1718⟩,⟨Z2626,(R (R Z6216 u40 40) u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z324 71),Z4299,(R (R (R Z7526 u28 28) u40 40) u104 104),(R u71 Z324 71)⟩,⟨(R Z1123 u94 94),(R (R Z5055 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1876,(R (R Z5686 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u126 Z2816 126),Z6500,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z557,(R Z4602 u107 107),(R (R (R Z7759 u28 28) u40 40) u104 104),Z557⟩,⟨(R u121 Z1276 121),Z5333,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z5786,Z2151,Z2151⟩,⟨(R u57 Z3021 57),(R (R Z6783 u28 28) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4812 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5445 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2334,(R Z5972 u80 80),Z2334,Z2334⟩,⟨Z3388,(R Z6997 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4056,(R (R Z7267 u40 40) u104 104),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4972,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1753,(R (R Z5597 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2665,Z6292,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z342 7),Z4362,(R (R Z7607 u40 40) u104 104),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z5222,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1911,Z5714,Z1911,Z1911⟩,⟨Z2864,(R Z6556 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z609,(R (R Z4670 u63 63) u127 127),Z7793,Z609⟩,⟨Z1353,Z5366,Z1353,Z1353⟩,⟨(R Z2212 u171 171),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3104,(R Z6847 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z783,Z4843,Z783,Z783⟩,⟨Z1564,Z5469,Z1564,Z1564⟩,⟨Z2431,(R Z6030 u74 74),Z2431,Z2431⟩,⟨Z3488,(R Z7057 u74 74),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3611,(R Z7124 u74 74),(R u65 Z23 65)⟩,⟨Z882,(R Z4872 u107 107),Z882,Z882⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5504,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),(R Z6120 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z269,(R (R Z4118 u63 63) u127 127),(R Z7358 u28 28),Z269⟩,⟨Z1051,Z5015,Z1051,Z1051⟩,⟨Z1788,(R (R Z5646 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u116 Z2713 116),Z6376,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z452,Z4486,(R (R Z7678 u40 40) u104 104),Z452⟩,⟨Z1212,Z5274,Z1212,Z1212⟩,⟨(R (R Z1976 u104 104) u110 110),Z5750,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2940 57),(R (R Z6654 u40 40) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z652,Z4734,Z652,Z652⟩,⟨Z1391,Z5390,Z1391,Z1391⟩,⟨Z2260,Z5843,Z2260,Z2260⟩,⟨(R u126 Z3303 126),(R Z6897 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3895,(R Z7167 u74 74),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),(R (R Z4897 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1672 1),Z5540,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6172,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z297,Z4260,(R (R (R Z7463 u40 40) u80 80) u104 104),Z297⟩,⟨Z1088,Z5038,Z1088,Z1088⟩,⟨(R (R (R Z1844 u40 40) u52 52) u164 164),Z5670,(R (R (R Z1844 u40 40) u52 52) u164 164),(R (R (R Z1844 u40 40) u52 52) u164 164)⟩,⟨Z2767,Z6448,Z2767,Z2767⟩⟩,⟨⟨Z540,Z4562,(R Z7738 u28 28),Z540⟩,⟨(R u57 Z1239 57),(R (R Z5302 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R (R Z5773 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),(R (R Z6733 u74 74) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4779,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1434 84),(R (R Z5414 u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2292 u107 107),Z5864,(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3353,(R Z6937 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4019,(R (R Z7233 u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),Z4941,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1726,(R (R Z5571 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2632,Z6240,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4310 u63 63) u127 127),Z7538,(R u71 Z328 71)⟩,⟨(R Z1128 u94 94),Z5202,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1893,Z5694,Z1893,Z1893⟩,⟨Z2826,(R (R Z6514 u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7765 u28 28),(R (R Z569 u28 28) u140 140)⟩,⟨Z1282,Z5348,Z1282,Z1282⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z5794 u107 107),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u57 Z3034 57),(R (R Z6801 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z761,Z4818,Z761,Z761⟩,⟨Z1490,Z5450,Z1490,Z1490⟩,⟨(R Z2344 u110 110),Z5984,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3422,Z7006,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4062,(R (R Z7283 u40 40) u104 104),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4978 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1758,(R Z5608 u107 107),Z1758,Z1758⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6308 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4368 u63 63) u127 127),(R (R Z7624 u40 40) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u71 Z1167 71),Z5248,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1921,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1921,Z1921⟩,⟨(R Z2875 u127 127),Z6576,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z621,Z4688,(R (R Z7809 u40 40) u104 104),Z621⟩,⟨Z1360,(R (R Z5372 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2244,(R (R (R Z5815 u63 63) u107 107) u127 127),Z2244,Z2244⟩,⟨(R u116 Z3114 116),Z6855,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u1 Z817 1),Z4847,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1579 u63 63),(R Z5473 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2451 u127 127),Z6048,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3498,(R Z7062 u74 74),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R (R Z7073 u74 74) u80 80),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z4858 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1585,(R (R Z5487 u63 63) u127 127),Z1585,Z1585⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6080,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4082,(R Z7296 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z4990 u63 63) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1763,(R Z5618 u107 107),Z1763,Z1763⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6328 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4430,(R (R (R Z7647 u28 28) u40 40) u104 104),(R u1 Z401 1)⟩,⟨(R u71 Z1175 71),Z5256,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z5737 u63 63) u127 127),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z6592,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z631,Z4702,(R (R Z7843 u40 40) u104 104),Z631⟩,⟨Z1374,Z5378,Z1374,Z1374⟩,⟨Z2249,(R (R Z5827 u63 63) u127 127),Z2249,Z2249⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6874 u40 40) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R Z7137 u74 74),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),Z4881,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1639,Z5509,Z1639,Z1639⟩,⟨(R u121 Z2538 121),(R Z6134 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z286,Z4206,(R (R (R Z7406 u40 40) u80 80) u104 104),Z286⟩,⟨Z1060,(R Z5022 u107 107),Z1060,Z1060⟩,⟨(R Z1813 u107 107),Z5658,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2738,Z6392,Z2738,Z2738⟩⟩,⟨⟨Z460,Z4506,Z7704,Z460⟩,⟨(R u84 Z1220 84),(R Z5281 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1995 7),(R Z5757 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z6676 u40 40) u104 104),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4745,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1423,Z5397,Z1423,Z1423⟩,⟨Z2281,(R (R Z5851 u63 63) u127 127),Z2281,Z2281⟩,⟨Z3317,(R (R Z6912 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3975,(R (R Z7192 u28 28) u80 80),(R u1 Z44 1)⟩,⟨Z915,(R (R Z4903 u63 63) u127 127),Z915,Z915⟩,⟨(R u65 Z1698 65),Z5549,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z6192,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z315 7),Z4275,(R (R (R Z7479 u40 40) u80 80) u104 104),(R u7 Z315 7)⟩,⟨Z1103,Z5045,Z1103,Z1103⟩,⟨(R u116 Z1858 116),(R Z5677 u107 107),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u126 Z2803 126),Z6468,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z546,Z4584,(R Z7748 u28 28),Z546⟩,⟨(R u57 Z1251 57),Z5310,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2119 121),(R (R Z5778 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2964 121),Z6752,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4790 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1439,Z5427,Z1439,Z1439⟩,⟨Z2308,(R (R Z5871 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3375,Z6955,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4034,(R Z7250 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),Z4950,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1743,Z5582,Z1743,Z1743⟩,⟨(R u116 Z2644 116),Z6260,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4328,(R Z7590 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),Z5210,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1899,(R (R Z5701 u63 63) u127 127),Z1899,Z1899⟩,⟨Z2848,(R Z6538 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R (R Z594 u74 74) u80 80),Z4644,Z7775,(R (R Z594 u74 74) u80 80)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5358,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3071,Z6835,Z3071,Z3071⟩⟩,⟨⟨Z775,Z4833,Z775,Z775⟩,⟨Z1499,Z5461,Z1499,Z1499⟩,⟨Z2403,Z6004,Z2403,Z2403⟩,⟨Z3441,(R (R Z7038 u74 74) u80 80),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R (R Z7085 u28 28) u74 74),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4863,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1601 u127 127),Z5494,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2486,Z6100,Z2486,Z2486⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4092,(R (R (R Z7302 u40 40) u80 80) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1027,Z4999,Z1027,Z1027⟩,⟨Z1768,(R (R Z5631 u63 63) u127 127),Z1768,Z1768⟩,⟨(R u116 Z2706 116),(R Z6348 u80 80),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4454,Z7652,(R u65 Z428 65)⟩,⟨Z1197,Z5266,Z1197,Z1197⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨Z2908,Z6620,Z2908,Z2908⟩⟩,⟨⟨Z641,Z4716,Z641,Z641⟩,⟨Z1381,(R Z5382 u107 107),Z1381,Z1381⟩,⟨Z2253,Z5833,Z2253,Z2253⟩,⟨(R u126 Z3197 126),(R Z6885 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3820,(R (R (R Z7147 u40 40) u74 74) u104 104),(R u65 Z32 65)⟩,⟨Z897,(R (R Z4888 u63 63) u127 127),Z897,Z897⟩,⟨(R Z1654 u94 94),(R (R Z5520 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2547 121),(R Z6144 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z290,(R Z4220 u107 107),(R (R Z7445 u28 28) u80 80),Z290⟩,⟨Z1073,(R (R (R Z5028 u63 63) u107 107) u127 127),Z1073,Z1073⟩,⟨(R Z1817 u107 107),(R (R Z5662 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6412 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z509,Z4539,(R (R Z7723 u40 40) u104 104),Z509⟩,⟨Z1224,Z5288,Z1224,Z1224⟩,⟨(R u71 Z2018 71),Z5763,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6708,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z4749,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1427,Z5403,Z1427,Z1427⟩,⟨Z2285,Z5855,Z2285,Z2285⟩,⟨Z3321,(R Z6922 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3988,Z7204,(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z4928 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1704 65),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,Z6208,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z320 71),Z4290,Z7508,(R u71 Z320 71)⟩,⟨Z1114,Z5052,Z1114,Z1114⟩,⟨Z1871,Z5683,Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z6484,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z551,(R Z4594 u107 107),(R Z7753 u28 28),Z551⟩,⟨(R u121 Z1270 121),Z5320,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,Z5783,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6761,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4800,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1461,Z5437,Z1461,Z1461⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z5962,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3384,Z6988,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4046 u63 63) u127 127),(R Z7254 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),Z4960,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1750,(R (R Z5586 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u116 Z2648 116),(R (R Z6274 u40 40) u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4340,(R Z7594 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5219,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1905,(R (R Z5707 u63 63) u127 127),Z1905,Z1905⟩,⟨Z2854,(R (R (R Z6550 u28 28) u40 40) u104 104),Z2854,Z2854⟩⟩,⟨⟨(R (R Z598 u74 74) u80 80),Z4650,(R (R Z7788 u40 40) u104 104),(R (R Z598 u74 74) u80 80)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5362 u63 63) u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2207,(R Z5805 u107 107),Z2207,Z2207⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R Z6843 u28 28) u40 40) u104 104),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z779,Z4839,Z779,Z779⟩,⟨Z1556,Z5466,Z1556,Z1556⟩,⟨Z2412,Z6016,Z2412,Z2412⟩,⟨Z3470,(R Z7049 u74 74),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R Z7103 u74 74),(R u65 Z20 65)⟩,⟨Z859,(R Z4869 u107 107),Z859,Z859⟩,⟨(R Z1605 u127 127),(R (R Z5498 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z6114 u74 74),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z265,Z4106,(R Z7355 u28 28),Z265⟩,⟨Z1044,Z5008,Z1044,Z1044⟩,⟨Z1779,Z5641,Z1779,Z1779⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6364 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z443,Z4474,Z7659,Z443⟩,⟨(R Z1205 u20 20),Z5270,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5746 u63 63) u127 127),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u116 Z2922 116),(R (R Z6636 u40 40) u104 104),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z649,(R (R Z4730 u63 63) u127 127),Z649,Z649⟩,⟨Z1388,(R Z5387 u107 107),Z1388,Z1388⟩,⟨Z2257,Z5839,Z2257,Z2257⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z6892 u74 74),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R (R (R Z7163 u40 40) u74 74) u104 104),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R (R Z4893 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1659,(R (R Z5531 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2556,(R Z6158 u74 74),Z2556,Z2556⟩⟩,⟨⟨Z294,Z4248,(R (R Z7450 u28 28) u80 80),Z294⟩,⟨Z1077,(R (R Z5035 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1827,Z5667,Z1827,Z1827⟩,⟨Z2761,(R (R Z6430 u40 40) u104 104),Z2761,Z2761⟩⟩,⟨⟨Z519,(R Z4555 u107 107),(R Z7735 u28 28),Z519⟩,⟨Z1228,(R (R Z5297 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u71 Z2023 71),Z5768,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R (R Z6726 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z4772,(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R u84 Z1431 84),Z5410,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2289 u107 107),Z5860,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3326,Z6928,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4011,Z7227,(R Z87 u74 74)⟩,⟨(R u84 Z944 84),Z4935,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1720,(R (R Z5565 u63 63) u127 127),Z1720,Z1720⟩,⟨Z2629,Z6224,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z325 71),Z4306,(R Z7527 u28 28),(R u71 Z325 71)⟩,⟨(R Z1124 u94 94),(R (R Z5056 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1879,Z5691,Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z6508,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z559,(R Z4603 u107 107),(R (R (R Z7760 u28 28) u40 40) u104 104),Z559⟩,⟨(R u121 Z1277 121),Z5334,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z5787 u63 63) u127 127),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u57 Z3022 57),(R (R (R Z6788 u40 40) u80 80) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4815,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5446,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2336,Z5976,Z2336,Z2336⟩,⟨Z3412,(R Z6998 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4058,(R (R Z7273 u40 40) u104 104),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4973,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1755,Z5598,Z1755,Z1755⟩,⟨(R u116 Z2693 116),(R Z6296 u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4364,(R (R Z7613 u40 40) u104 104),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5227,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1914,Z5715,Z1914,Z1914⟩,⟨(R Z2872 u127 127),(R Z6560 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z615,(R (R Z4671 u63 63) u127 127),Z7795,Z615⟩,⟨Z1355,Z5367,Z1355,Z1355⟩,⟨(R Z2213 u171 171),(R Z5812 u107 107),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨(R u116 Z3105 116),Z6848,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z784,Z4844,Z784,Z784⟩,⟨Z1565,Z5470,Z1565,Z1565⟩,⟨(R (R Z2448 u107 107) u127 127),Z6036,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3489,(R (R Z7058 u28 28) u74 74),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R (R Z7128 u28 28) u74 74),(R u65 Z24 65)⟩,⟨Z883,(R Z4874 u107 107),Z883,Z883⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5505 u63 63) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),(R Z6124 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z270,(R (R Z4119 u63 63) u127 127),(R Z7359 u28 28),Z270⟩,⟨Z1053,Z5017,Z1053,Z1053⟩,⟨Z1789,Z5648,Z1789,Z1789⟩,⟨Z2719,Z6380,Z2719,Z2719⟩⟩,⟨⟨Z453,Z4490,(R (R (R Z7692 u28 28) u40 40) u104 104),Z453⟩,⟨(R u84 Z1213 84),Z5275,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1977,(R (R Z5752 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R (R Z6656 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z653,Z4738,Z653,Z653⟩,⟨Z1392,Z5391,Z1392,Z1392⟩,⟨Z2261,Z5845,Z2261,Z2261⟩,⟨(R u126 Z3304 126),Z6901,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3923,Z7174,(R u1 Z40 1)⟩,⟨Z907,Z4899,Z907,Z907⟩,⟨(R u65 Z1689 65),(R Z5542 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6176 u80 80),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z298,Z4262,(R (R (R Z7469 u40 40) u80 80) u104 104),Z298⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5040,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1846,(R (R Z5671 u63 63) u127 127),Z1846,Z1846⟩,⟨Z2769,Z6452,Z2769,Z2769⟩⟩,⟨⟨(R Z541 u107 107),Z4566,(R Z7740 u28 28),(R Z541 u107 107)⟩,⟨(R u57 Z1242 57),Z5305,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z5774,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),(R (R Z6738 u28 28) u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4782,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1435 84),Z5415,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2293 u107 107),(R (R Z5865 u63 63) u127 127),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3355,(R Z6939 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4022,Z7234,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),(R Z4943 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1729,Z5575,Z1729,Z1729⟩,⟨Z2633,Z6244,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4311 u63 63) u127 127),(R (R Z7541 u40 40) u104 104),(R u71 Z329 71)⟩,⟨Z1129,Z5204,Z1129,Z1129⟩,⟨Z1894,Z5695,Z1894,Z1894⟩,⟨Z2828,(R (R Z6516 u40 40) u104 104),Z2828,Z2828⟩⟩,⟨⟨Z580,(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7767 u28 28),Z580⟩,⟨Z1288,Z5350,Z1288,Z1288⟩,⟨Z2164,(R (R (R Z5795 u63 63) u107 107) u127 127),Z2164,Z2164⟩,⟨(R u121 Z3046 121),(R (R Z6813 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z770,Z4824,Z770,Z770⟩,⟨(R Z1495 u94 94),(R (R Z5453 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2345 u110 110),Z5988,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3424,Z7008,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z189,Z4064,(R (R Z7284 u40 40) u104 104),Z189⟩,⟨(R u84 Z1010 84),(R Z4982 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1759,Z5611,Z1759,Z1759⟩,⟨(R u116 Z2697 116),(R (R Z6310 u28 28) u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z387,Z4391,(R Z7633 u28 28),Z387⟩,⟨(R u71 Z1169 71),(R Z5249 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1922,Z5730,Z1922,Z1922⟩,⟨(R Z2876 u127 127),Z6578,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z625,(R (R Z4690 u63 63) u127 127),(R (R Z7823 u40 40) u104 104),Z625⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5373 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2245,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2245,Z2245⟩,⟨(R u116 Z3115 116),(R (R Z6858 u40 40) u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4848 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1580,(R Z5474 u107 107),Z1580,Z1580⟩,⟨(R (R Z2452 u107 107) u127 127),Z6052,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3500,(R (R (R Z7063 u40 40) u74 74) u104 104),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R (R Z7075 u74 74) u80 80),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z4859 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1590,Z5490,Z1590,Z1590⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6082 u40 40) u104 104),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4083,(R (R Z7297 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4992,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1764,(R Z5623 u107 107),Z1764,Z1764⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R (R Z6330 u40 40) u80 80) u104 104),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4437,(R Z7648 u28 28),(R u1 Z402 1)⟩,⟨Z1177,(R (R Z5257 u63 63) u127 127),Z1177,Z1177⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z5738,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6600,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z632,(R (R Z4706 u63 63) u127 127),Z632,Z632⟩,⟨Z1377,Z5379,Z1377,Z1377⟩,⟨Z2250,Z5828,Z2250,Z2250⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6875 u40 40) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R (R (R Z7140 u40 40) u74 74) u104 104),(R u65 Z29 65)⟩,⟨(R u84 Z892 84),(R (R Z4882 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1641,Z5513,Z1641,Z1641⟩,⟨(R u121 Z2541 121),(R Z6136 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z287,Z4208,(R (R (R Z7418 u40 40) u80 80) u104 104),Z287⟩,⟨Z1067,(R Z5023 u107 107),Z1067,Z1067⟩,⟨Z1814,Z5659,Z1814,Z1814⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6400,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z462,(R (R Z4510 u63 63) u127 127),(R (R Z7707 u40 40) u104 104),Z462⟩,⟨(R u84 Z1221 84),(R Z5283 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1996 7),(R Z5759 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),(R (R Z6680 u40 40) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4746,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1424,Z5399,Z1424,Z1424⟩,⟨Z2282,(R (R Z5852 u63 63) u127 127),Z2282,Z2282⟩,⟨Z3318,(R Z6917 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3976,(R (R (R Z7197 u40 40) u80 80) u104 104),(R u1 Z45 1)⟩,⟨Z917,Z4921,Z917,Z917⟩,⟨(R u65 Z1700 65),(R (R Z5550 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2598 116),(R Z6196 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4276,(R (R (R Z7480 u40 40) u80 80) u104 104),(R u7 Z317 7)⟩,⟨Z1105,(R (R Z5046 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u116 Z1860 116),(R Z5678 u107 107),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2806 126),Z6472,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z547,(R (R Z4586 u63 63) u127 127),(R (R (R Z7749 u28 28) u40 40) u104 104),Z547⟩,⟨Z1256,(R (R Z5312 u63 63) u127 127),Z1256,Z1256⟩,⟨(R u121 Z2126 121),Z5779,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4793,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1440 84),Z5429,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2310,(R (R Z5872 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3376,(R Z6972 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4036,(R Z7251 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z4951 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1744,(R (R Z5583 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u116 Z2645 116),Z6264,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z334,Z4332,(R Z7591 u28 28),Z334⟩,⟨(R u7 Z1141 7),(R Z5213 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1900,Z5703,Z1900,Z1900⟩,⟨(R Z2850 u63 63),(R Z6542 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R (R Z4646 u63 63) u127 127),(R (R Z7777 u40 40) u104 104),(R (R Z595 u74 74) u80 80)⟩,⟨(R Z1336 u94 94),Z5359,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2194,(R Z5802 u107 107),Z2194,Z2194⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z6839 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z776,Z4836,Z776,Z776⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨Z2405,Z6008,Z2405,Z2405⟩,⟨Z3443,(R Z7041 u74 74),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R (R (R Z7090 u40 40) u74 74) u104 104),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z4864,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1602 u127 127),Z5495,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6104 u74 74),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4094,(R Z7303 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1030,Z5000,Z1030,Z1030⟩,⟨Z1770,Z5633,Z1770,Z1770⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6352,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4467 u63 63) u127 127),(R (R Z7655 u40 40) u104 104),(R u65 Z430 65)⟩,⟨Z1198,(R (R Z5267 u63 63) u127 127),Z1198,Z1198⟩,⟨Z1960,(R (R Z5742 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u116 Z2909 116),Z6628,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z644,(R (R Z4718 u63 63) u127 127),Z644,Z644⟩,⟨Z1384,(R Z5384 u107 107),Z1384,Z1384⟩,⟨Z2254,(R (R Z5834 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u126 Z3200 126),(R (R Z6886 u74 74) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,(R (R (R Z7153 u40 40) u74 74) u104 104),(R u65 Z33 65)⟩,⟨Z899,Z4889,Z899,Z899⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5523 u107 107),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u121 Z2548 121),(R Z6148 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z291,Z4224,(R (R Z7446 u28 28) u80 80),Z291⟩,⟨Z1074,Z5030,Z1074,Z1074⟩,⟨Z1818,(R Z5663 u107 107),Z1818,Z1818⟩,⟨Z2746,Z6416,Z2746,Z2746⟩⟩,⟨⟨Z514,Z4548,Z7727,Z514⟩,⟨(R u84 Z1225 84),(R (R Z5291 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2019 71),Z5764,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),(R Z6713 u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R Z4750 u63 63) u127 127),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R u84 Z1428 84),Z5404,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2286,(R (R Z5856 u63 63) u127 127),Z2286,Z2286⟩,⟨Z3322,Z6923,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3996,(R (R Z7210 u40 40) u104 104),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),Z4931,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1706,Z5559,Z1706,Z1706⟩,⟨Z2613,Z6212,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),Z4291,(R (R Z7517 u40 40) u104 104),(R u71 Z321 71)⟩,⟨Z1118,(R (R Z5053 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1873,Z5684,Z1873,Z1873⟩,⟨(R u126 Z2813 126),Z6492,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z553,(R Z4595 u107 107),(R (R (R Z7754 u28 28) u40 40) u104 104),Z553⟩,⟨(R u121 Z1271 121),Z5325,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,Z5784,Z2138,Z2138⟩,⟨Z3018,(R Z6764 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z745 71),Z4810,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1464,Z5441,Z1464,Z1464⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z5964,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3385,(R Z6993 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4048 u63 63) u127 127),(R Z7256 u28 28),Z163⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4965 u63 63) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1751,(R Z5589 u107 107),Z1751,Z1751⟩,⟨(R u116 Z2649 116),(R (R Z6276 u40 40) u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4344,Z7597,(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5220,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1908,Z5712,Z1908,Z1908⟩,⟨Z2855,(R (R (R Z6552 u28 28) u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z599,Z4658,(R (R Z7790 u40 40) u104 104),Z599⟩,⟨Z1341,Z5363,Z1341,Z1341⟩,⟨Z2209,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2209,Z2209⟩,⟨(R u116 Z3102 116),(R Z6844 u28 28),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z780,(R Z4840 u107 107),Z780,Z780⟩,⟨Z1558,Z5467,Z1558,Z1558⟩,⟨(R Z2425 u63 63),Z6020,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3471,(R Z7054 u74 74),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R (R Z7118 u28 28) u74 74),(R u65 Z21 65)⟩,⟨Z864,(R Z4870 u107 107),Z864,Z864⟩,⟨Z1606,Z5499,Z1606,Z1606⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z6116 u74 74),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z267,Z4108,(R Z7356 u28 28),Z267⟩,⟨Z1046,Z5010,Z1046,Z1046⟩,⟨Z1782,(R (R Z5642 u63 63) u127 127),Z1782,Z1782⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6368,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z446,(R Z4478 u107 107),(R (R Z7668 u40 40) u104 104),Z446⟩,⟨(R Z1207 u20 20),Z5271,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5748,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2928 u104 104),Z6644,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z650,(R (R Z4731 u63 63) u127 127),Z650,Z650⟩,⟨Z1389,(R Z5388 u107 107),Z1389,Z1389⟩,⟨Z2258,Z5841,Z2258,Z2258⟩,⟨(R u126 Z3301 126),(R Z6894 u74 74),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R (R (R Z7164 u40 40) u74 74) u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),Z4894,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1663 1),Z5532,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6160 u74 74),Z2560,Z2560⟩⟩,⟨⟨Z295,(R (R Z4251 u63 63) u127 127),(R Z7453 u80 80),Z295⟩,⟨Z1079,Z5036,Z1079,Z1079⟩,⟨Z1833,Z5668,Z1833,Z1833⟩,⟨Z2764,(R (R Z6432 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z522,(R Z4556 u107 107),(R (R (R Z7736 u28 28) u40 40) u104 104),Z522⟩,⟨Z1232,Z5299,Z1232,Z1232⟩,⟨(R Z2024 u104 104),Z5770,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2957 121),(R Z6731 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z705,Z4774,Z705,Z705⟩,⟨Z1432,(R (R Z5411 u63 63) u127 127),Z1432,Z1432⟩,⟨(R Z2290 u107 107),(R (R Z5861 u63 63) u127 127),(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3351,(R Z6934 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z4012,Z7229,Z88⟩,⟨(R u84 Z945 84),(R (R Z4936 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1723,Z5568,Z1723,Z1723⟩,⟨Z2630,Z6232,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z326 71),Z4308,(R Z7528 u28 28),(R u71 Z326 71)⟩,⟨(R Z1126 u94 94),Z5197,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1885,(R (R Z5692 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2821,Z6510,Z2821,Z2821⟩⟩,⟨⟨Z561,(R Z4614 u107 107),(R (R (R Z7762 u28 28) u40 40) u104 104),Z561⟩,⟨(R u121 Z1279 121),Z5336,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z5788 u63 63) u127 127),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u57 Z3032 57),(R Z6789 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4816,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1485,Z5447,Z1485,Z1485⟩,⟨Z2339,Z5978,Z2339,Z2339⟩,⟨Z3413,(R Z7000 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4059,Z7274,(R u84 Z183 84)⟩,⟨(R u84 Z1007 84),Z4975,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1756,Z5606,Z1756,Z1756⟩,⟨(R u116 Z2694 116),(R Z6300 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4366 u63 63) u127 127),(R (R Z7618 u40 40) u104 104),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),Z5233,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1919,(R (R Z5716 u63 63) u127 127),Z1919,Z1919⟩,⟨(R Z2873 u127 127),(R Z6568 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z618,(R (R Z4672 u63 63) u127 127),(R (R Z7798 u40 40) u104 104),Z618⟩,⟨Z1358,Z5369,Z1358,Z1358⟩,⟨Z2242,(R (R (R Z5813 u63 63) u107 107) u127 127),Z2242,Z2242⟩,⟨(R u116 Z3106 116),(R (R Z6851 u40 40) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z811,Z4845,Z811,Z811⟩,⟨Z1574,Z5471,Z1574,Z1574⟩,⟨(R Z2449 u107 107),Z6040,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3491,(R Z7059 u74 74),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R (R Z7130 u28 28) u74 74),(R u65 Z25 65)⟩,⟨Z884,(R (R (R Z4875 u63 63) u107 107) u127 127),Z884,Z884⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5506,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2515 57),(R Z6128 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z271,(R (R Z4120 u63 63) u127 127),Z7367,Z271⟩,⟨Z1054,Z5018,Z1054,Z1054⟩,⟨Z1791,(R (R Z5649 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2731,(R (R Z6382 u40 40) u104 104),Z2731,Z2731⟩⟩,⟨⟨Z456,Z4494,(R Z7693 u28 28),Z456⟩,⟨(R u84 Z1215 84),(R (R Z5276 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1990 7),(R Z5754 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6664,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z654,Z4739,Z654,Z654⟩,⟨Z1393,Z5393,Z1393,Z1393⟩,⟨Z2262,(R (R Z5846 u63 63) u127 127),Z2262,Z2262⟩,⟨(R u126 Z3305 126),Z6903,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3939 u107 107),Z7176,(R u1 Z41 1)⟩,⟨Z908,(R (R Z4900 u63 63) u127 127),Z908,Z908⟩,⟨(R u65 Z1692 65),Z5544,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6180,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z304 7),Z4266,(R Z7470 u80 80),(R u7 Z304 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5041 u63 63) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1847 116),(R Z5673 u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2770,(R Z6456 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R Z543 u107 107),Z4570,(R (R (R Z7743 u28 28) u40 40) u104 104),(R Z543 u107 107)⟩,⟨(R u57 Z1244 57),(R (R Z5306 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),Z5775,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),(R (R (R Z6743 u40 40) u74 74) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4783 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1436,(R (R Z5416 u63 63) u127 127),Z1436,Z1436⟩,⟨Z2294,(R (R Z5868 u63 63) u127 127),Z2294,Z2294⟩,⟨Z3357,(R (R (R Z6941 u40 40) u80 80) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4026,Z7235,(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4946,Z958,Z958⟩,⟨Z1732,(R (R Z5576 u63 63) u127 127),Z1732,Z1732⟩,⟨(R (R Z2634 u52 52) u179 179),Z6248,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z330 71),Z4316,(R (R Z7547 u40 40) u104 104),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z5206,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1896,Z5696,Z1896,Z1896⟩,⟨Z2829,Z6524,Z2829,Z2829⟩⟩,⟨⟨Z581,(R (R (R Z4620 u63 63) u107 107) u127 127),Z7769,Z581⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5351 u63 63) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2183 u110 110),(R Z5796 u107 107),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3048 121),Z6814,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z771,(R (R Z4825 u63 63) u127 127),Z771,Z771⟩,⟨(R Z1496 u94 94),Z5454,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2346 u110 110),(R Z5992 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3425,(R (R Z7017 u40 40) u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z194,Z4068,(R (R Z7286 u40 40) u104 104),Z194⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4983,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1760,Z5613,Z1760,Z1760⟩,⟨(R u116 Z2698 116),(R (R Z6312 u28 28) u80 80),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4416,Z7636,(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z5251,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1923,(R (R Z5731 u63 63) u127 127),Z1923,Z1923⟩,⟨(R Z2877 u127 127),Z6580,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z626,(R (R Z4691 u63 63) u127 127),(R (R Z7824 u40 40) u104 104),Z626⟩,⟨(R (R Z1365 u28 28) u155 155),Z5375,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2246,Z5819,Z2246,Z2246⟩,⟨Z3116,(R (R Z6864 u40 40) u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z825 1),Z4849,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1581,(R Z5475 u107 107),Z1581,Z1581⟩,⟨(R (R Z2453 u107 107) u127 127),Z6056,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3501,(R Z7064 u74 74),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R (R (R (R Z7077 u40 40) u74 74) u80 80) u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4861,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1591,Z5492,Z1591,Z1591⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R Z6084 u40 40) u104 104),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4084,(R Z7298 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),Z4996,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1765,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1765,Z1765⟩,⟨(R u116 Z2704 116),(R (R (R Z6332 u40 40) u80 80) u104 104),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4446,(R Z7649 u28 28),(R u65 Z424 65)⟩,⟨Z1182,(R Z5259 u107 107),Z1182,Z1182⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5739,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z6610 u40 40) u104 104),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z635,(R (R Z4707 u63 63) u127 127),Z635,Z635⟩,⟨Z1378,Z5380,Z1378,Z1378⟩,⟨Z2251,(R (R Z5831 u63 63) u127 127),Z2251,Z2251⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6877 u40 40) u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R Z7141 u74 74),(R u65 Z30 65)⟩,⟨(R u84 Z894 84),Z4884,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1650,Z5517,Z1650,Z1650⟩,⟨(R u121 Z2542 121),(R Z6138 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z288,Z4211,(R (R (R Z7439 u40 40) u80 80) u104 104),Z288⟩,⟨Z1070,(R Z5025 u107 107),Z1070,Z1070⟩,⟨(R Z1815 u107 107),Z5660,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6404,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z493,(R (R Z4512 u63 63) u127 127),(R (R Z7713 u40 40) u104 104),Z493⟩,⟨Z1222,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1222,Z1222⟩,⟨(R u7 Z1997 7),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),(R (R Z6688 u40 40) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4747,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1425 84),Z5401,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2283,Z5853,Z2283,Z2283⟩,⟨Z3319,Z6918,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R Z7198 u80 80),(R u65 Z62 65)⟩,⟨Z928,Z4926,Z928,Z928⟩,⟨(R u65 Z1701 65),(R Z5552 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2599 116),Z6200,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4283,(R Z7483 u80 80),(R u71 Z318 71)⟩,⟨Z1108,Z5047,Z1108,Z1108⟩,⟨(R u116 Z1864 116),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 Z2807 126),(R (R Z6474 u40 40) u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z548,(R Z4591 u107 107),(R Z7750 u28 28),Z548⟩,⟨(R u121 Z1265 121),Z5315,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z5781,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6759 u40 40) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4797,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1443,(R (R Z5430 u63 63) u127 127),Z1443,Z1443⟩,⟨Z2313,Z5956,Z2313,Z2313⟩,⟨Z3378,Z6978,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z4042,(R (R (R Z7252 u28 28) u40 40) u104 104),Z141⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4957 u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1746,Z5584,Z1746,Z1746⟩,⟨(R u116 Z2646 116),Z6268,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4334 u107 107),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5214,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1902,(R (R Z5704 u63 63) u127 127),Z1902,Z1902⟩,⟨(R Z2851 u63 63),(R Z6544 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z596 u74 74),(R (R Z4647 u63 63) u127 127),Z7783,(R Z596 u74 74)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5360,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2196,(R Z5803 u107 107),Z2196,Z2196⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z6841 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z777,(R (R Z4837 u63 63) u127 127),Z777,Z777⟩,⟨Z1554,(R (R Z5463 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2406,(R (R Z6010 u40 40) u104 104),Z2406,Z2406⟩,⟨Z3447,(R (R Z7043 u28 28) u74 74),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R (R Z7097 u28 28) u74 74),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z4866,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1603 u127 127),Z5496,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z6108 u74 74),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z247,Z4098,(R Z7333 u28 28),Z247⟩,⟨Z1032,(R (R Z5001 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1771,Z5636,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6356,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4468 u63 63) u127 127),Z7656,(R u65 Z431 65)⟩,⟨Z1202,(R Z5268 u107 107),Z1202,Z1202⟩,⟨Z1969,Z5743,Z1969,Z1969⟩,⟨(R u116 Z2911 116),Z6632,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z646,(R (R Z4727 u63 63) u127 127),Z646,Z646⟩,⟨Z1385,(R Z5385 u107 107),Z1385,Z1385⟩,⟨Z2255,(R (R Z5836 u63 63) u127 127),Z2255,Z2255⟩,⟨(R u126 Z3201 126),(R Z6889 u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R Z7154 u74 74),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),Z4891,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5526,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u121 Z2550 121),(R (R (R Z6150 u40 40) u74 74) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z292,Z4239,(R (R (R (R Z7448 u28 28) u40 40) u80 80) u104 104),Z292⟩,⟨Z1075,Z5032,Z1075,Z1075⟩,⟨Z1820,Z5665,Z1820,Z1820⟩,⟨Z2748,Z6424,Z2748,Z2748⟩⟩,⟨⟨Z515,(R (R Z4551 u63 63) u127 127),(R Z7733 u28 28),Z515⟩,⟨(R u84 Z1226 84),Z5294,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2021 71),Z5765,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2954 121),Z6715,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4768,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u84 Z1429 84),Z5406,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2287,Z5858,Z2287,Z2287⟩,⟨Z3323,Z6925,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,Z7218,(R u65 Z68 65)⟩,⟨(R Z942 u20 20),Z4932,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1712,Z5560,Z1712,Z1712⟩,⟨Z2625,(R (R Z6214 u40 40) u104 104),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z322 71),Z4298,Z7518,(R u71 Z322 71)⟩,⟨Z1121,Z5054,Z1121,Z1121⟩,⟨Z1874,Z5685,Z1874,Z1874⟩,⟨(R u126 Z2815 126),(R Z6496 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z555,(R Z4599 u107 107),(R Z7758 u28 28),Z555⟩,⟨(R u121 Z1274 121),(R (R Z5326 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,(R (R Z5785 u63 63) u127 127),Z2145,Z2145⟩,⟨(R u57 Z3020 57),(R (R Z6774 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4811,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5442 u63 63) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z5968,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3386,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4055,(R (R Z7260 u40 40) u104 104),(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),Z4971,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1752,Z5591,Z1752,Z1752⟩,⟨Z2658,Z6284,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z340 7),Z4356,Z7604,(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R (R Z5221 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1909,Z5713,Z1909,Z1909⟩,⟨Z2863,(R Z6554 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z606,Z4666,Z7791,Z606⟩,⟨Z1352,(R Z5364 u107 107),Z1352,Z1352⟩,⟨(R Z2210 u171 171),(R Z5807 u107 107),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3103,(R Z6845 u28 28),Z3103,Z3103⟩⟩,⟨⟨Z781,Z4842,Z781,Z781⟩,⟨Z1559,Z5468,Z1559,Z1559⟩,⟨Z2429,Z6028,Z2429,Z2429⟩,⟨Z3472,(R Z7056 u74 74),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R (R (R Z7123 u40 40) u74 74) u104 104),(R u65 Z22 65)⟩,⟨Z873,(R Z4871 u107 107),Z873,Z873⟩,⟨Z1614,(R (R Z5502 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2507,(R Z6118 u74 74),Z2507,Z2507⟩⟩,⟨⟨Z268,Z4116,(R (R (R Z7357 u28 28) u40 40) u104 104),Z268⟩,⟨Z1049,(R (R Z5011 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1787,Z5643,Z1787,Z1787⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6372,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z450,Z4482,Z7672,Z450⟩,⟨(R u84 Z1209 84),Z5273,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1975 u110 110),(R (R Z5749 u63 63) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2939 57),Z6652,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z651,(R (R Z4732 u63 63) u127 127),Z651,Z651⟩,⟨Z1390,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1390,Z1390⟩,⟨Z2259,(R (R Z5842 u63 63) u127 127),Z2259,Z2259⟩,⟨(R u126 Z3302 126),(R (R (R Z6896 u40 40) u74 74) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R (R (R Z7166 u40 40) u74 74) u104 104),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),Z4896,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1666 1),Z5534,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2570,(R Z6168 u74 74),Z2570,Z2570⟩⟩,⟨⟨Z296,Z4256,(R (R (R Z7456 u40 40) u80 80) u104 104),Z296⟩,⟨Z1082,Z5037,Z1082,Z1082⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),Z5669,(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,⟨Z2766,Z6440,Z2766,Z2766⟩⟩,⟨⟨Z525,Z4559,(R Z7737 u28 28),Z525⟩,⟨Z1235,Z5301,Z1235,Z1235⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨(R u121 Z2958 121),(R Z6732 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4775 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1433,Z5413,Z1433,Z1433⟩,⟨(R Z2291 u107 107),(R (R Z5862 u63 63) u127 127),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3352,(R (R Z6936 u28 28) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4014 u107 107),Z7232,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),Z4940,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1724,Z5570,Z1724,Z1724⟩,⟨Z2631,(R Z6236 u80 80),Z2631,Z2631⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4309 u63 63) u127 127),Z7531,(R u71 Z327 71)⟩,⟨(R Z1127 u94 94),Z5198,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1888,Z5693,Z1888,Z1888⟩,⟨Z2825,Z6512,Z2825,Z2825⟩⟩,⟨⟨Z564,(R Z4616 u107 107),(R Z7763 u28 28),Z564⟩,⟨(R u121 Z1280 121),(R (R Z5339 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z5792 u107 107),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u57 Z3033 57),Z6798,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4817 u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1487,Z5448,Z1487,Z1487⟩,⟨(R Z2342 u110 110),Z5980,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3418,Z7001,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4060,(R (R Z7278 u40 40) u104 104),(R u84 Z184 84)⟩,⟨(R u84 Z1008 84),Z4977,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1757,(R (R Z5607 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u116 Z2695 116),(R Z6304 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4367 u63 63) u127 127),(R (R Z7623 u40 40) u104 104),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5245,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1920,(R Z5723 u107 107),Z1920,Z1920⟩,⟨Z2874,Z6572,Z2874,Z2874⟩⟩,⟨⟨Z620,Z4686,(R (R Z7808 u40 40) u104 104),Z620⟩,⟨Z1359,Z5371,Z1359,Z1359⟩,⟨Z2243,(R Z5814 u107 107),Z2243,Z2243⟩,⟨Z3107,Z6852,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z814 1),Z4846,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1578 u63 63),(R (R Z5472 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6044 u80 80),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3495,(R Z7061 u74 74),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R (R (R (R Z7132 u28 28) u40 40) u74 74) u104 104),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),Z4877,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5507 u63 63) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),(R (R Z6130 u28 28) u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z272,Z4192,(R (R Z7378 u40 40) u104 104),Z272⟩,⟨Z1056,Z5019,Z1056,Z1056⟩,⟨Z1792,(R (R Z5652 u63 63) u127 127),Z1792,Z1792⟩,⟨Z2732,(R (R Z6384 u40 40) u104 104),Z2732,Z2732⟩⟩,⟨⟨Z457,Z4498,(R Z7696 u28 28),Z457⟩,⟨Z1217,(R Z5277 u107 107),Z1217,Z1217⟩,⟨(R u7 Z1992 7),(R Z5755 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6672,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z657,Z4741,Z657,Z657⟩,⟨Z1421,Z5395,Z1421,Z1421⟩,⟨Z2279,Z5848,Z2279,Z2279⟩,⟨(R u126 Z3306 126),Z6905,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3966,(R Z7178 u28 28),(R u1 Z42 1)⟩,⟨Z909,Z4901,Z909,Z909⟩,⟨(R u65 Z1694 65),Z5545,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6184,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z309 7),Z4271,(R Z7471 u80 80),(R u7 Z309 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5042,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1852 116),(R Z5674 u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2771,Z6460,Z2771,Z2771⟩⟩,⟨⟨(R Z544 u107 107),Z4574,(R Z7745 u28 28),(R Z544 u107 107)⟩,⟨(R u57 Z1245 57),Z5308,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2115 121),Z5776,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),(R Z6744 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4787,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1437 84),(R (R Z5417 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2295,Z5869,Z2295,Z2295⟩,⟨Z3372,(R Z6942 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4028,(R (R Z7243 u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,Z4947,Z969,Z969⟩,⟨Z1739,Z5577,Z1739,Z1739⟩,⟨(R (R Z2635 u52 52) u179 179),Z6252,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z331 71),Z4319,(R (R Z7557 u40 40) u104 104),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z5207 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1897,(R (R Z5697 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2831,Z6532,Z2831,Z2831⟩⟩,⟨⟨Z582,Z4623,(R (R Z7771 u40 40) u104 104),Z582⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5354 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z5798 u107 107),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u121 Z3059 121),(R (R Z6824 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z772,Z4828,Z772,Z772⟩,⟨(R Z1497 u94 94),(R Z5455 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,Z5994,Z2401,Z2401⟩,⟨Z3427,(R (R Z7028 u40 40) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4074,(R Z7293 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4986,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1761,Z5615,Z1761,Z1761⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6316 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4420 u63 63) u127 127),Z7639,(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5252,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1924,Z5734,Z1924,Z1924⟩,⟨Z2878,(R (R Z6582 u40 40) u104 104),Z2878,Z2878⟩⟩,⟨⟨Z628,Z4693,Z7827,Z628⟩,⟨Z1372,Z5376,Z1372,Z1372⟩,⟨Z2247,(R (R Z5822 u63 63) u127 127),Z2247,Z2247⟩,⟨(R u116 Z3117 116),Z6866,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4850 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1582,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1582,Z1582⟩,⟨Z2454,Z6060,Z2454,Z2454⟩,⟨Z3503,(R (R Z7070 u74 74) u80 80),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37716 ok37716)
