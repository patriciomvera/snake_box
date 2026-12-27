import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s30964 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026932874287022156) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 100067638165556) (lf 125906229436579) (lf 125906229436579)) (node (lf 927853687049044106) (lf 1638506) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523800631) (lf 9127378952) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 900818891721572376) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 1026920777309962294) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916739) (lf 1117010363788755030) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 8191210140623480274976) (lf 3293463) (lf 3293463))) (node (node (lf 1728659) (lf 123155503644696) (lf 1728659) (lf 1728659)) (node (lf 11437512784544503578662) (lf 1008911876090232890) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364418639) (lf 1130514566540247052) (lf 69825364418639) (lf 69825364418639)) (lf 3211601)) (node (node (lf 1302559) (lf 125351439925276) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 8265060184905422045248) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 1130534359494672422) (lf 66527500755045) (lf 66527500755045)) (lf 981879286095626284))) (node (node (node (lf 1204359) (lf 1008923973604081750) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 105565196386356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301381) (lf 9150611993433217990732) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056411) (lf 122055186694156) (lf 2056411) (lf 2056411))) (node (node (lf 918828891447050372) (lf 100065759117336) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449468971) (lf 864791192469504054) (lf 7449468971) (lf 7449468971)) (node (lf 6376054855) (lf 1117012562812010586) (lf 6376054855) (lf 6376054855)) (node (lf 3211559) (lf 8560145025396877279270) (lf 3211559) (lf 3211559))) (node (node (lf 116560313385092) (lf 954862082686615580) (lf 116560313385092) (lf 116560313385092)) (node (lf 1414164371814563866) (lf 1008918473160097850) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332689952801) (lf 1130525562327777302) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 14966579355) (lf 819749698637578284) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 963875880487796800) (lf 117111747289283) (lf 117111747289283)) (node (lf 876621) (lf 1130525564072607792) (lf 876621) (lf 876621)) (lf 100064618299446))) (node (node (node (lf 1122437) (lf 123154363039840) (lf 1122437) (lf 1122437)) (node (lf 15637815461) (lf 7896161325630509187124) (lf 15637815461) (lf 15637815461)) (node (lf 6375989319) (lf 119860995244116) (lf 6375989319) (lf 6375989319)) (node (lf 17248821441) (lf 8191210135125922136086) (lf 17248821441) (lf 17248821441))) (node (node (lf 1433735) (lf 8043645190834743672856) (lf 1433735) (lf 1433735)) (node (lf 1369121227842879504) (lf 954863185017077814) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6510272537) (lf 15436071014) (lf 6510272537) (lf 6510272537)) (node (lf 3522869) (lf 122057602613296) (lf 3522869) (lf 3522869))) (node (node (lf 7896026205551489900678) (lf 125351036928028) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 96114251527134608588390430) (lf 1026940568519524410) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789635) (lf 1130493677161185312) (lf 15369789635) (lf 15369789635)) (lf 3416479)) (node (node (lf 106113677910169) (lf 8412634126500250615852) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670170696942895236) (lf 126456722931776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407076245678) (lf 1130534361105285182) (lf 131407076245678) (lf 131407076245678)) (lf 1116992772475125814))) (node (node (node (lf 1122313) (lf 109961363554328) (lf 1122313) (lf 1122313)) (node (lf 783720904639398026) (lf 1008905281033994292) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573325) (lf 8412697199984778100822) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293449) (lf 130852219371546) (lf 3293449) (lf 3293449))) (node (node (lf 5436219409) (lf 112160387203096) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 1026920777712959542) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956933029675162) (lf 1130514566271811592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522881) (lf 122059347443786) (lf 3522881) (lf 3522881))) (node (node (lf 50029725442067) (lf 1035940071326973980) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691421873) (lf 126452293746746) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099005867797004452) (lf 1130507971080994852) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 10201653272)) (node (node (lf 11208532131) (lf 119858310889516) (lf 11208532131) (lf 11208532131)) (node (lf 127556839309448) (lf 1008923977697722454) (lf 127556839309448) (lf 127556839309448)) (node (lf 2056371) (lf 1130534363252768862) (lf 2056371) (lf 2056371)) (lf 981890281211904064)))) (node (node (node (node (lf 286731) (lf 1117004867103031372) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 109963242848308) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 8265096220299510841420) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 130851011411976) (lf 16712130743) (lf 16712130743))) (node (node (lf 24740957888517) (lf 8043591147639215128600) (lf 24740957888517) (lf 24740957888517)) (node (lf 846773498580123812) (lf 1116992771199549494) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134419) (lf 123159932829786) (lf 14430134419) (lf 14430134419)) (node (lf 3375389) (lf 127554355527716) (lf 3375389) (lf 3375389))) (node (node (lf 12147957907) (lf 1026904286380720152) (lf 12147957907) (lf 12147957907)) (node (lf 105015642742935) (lf 12885426234) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195735) (lf 1130488178931875862) (lf 123710025195735) (lf 123710025195735)) (lf 3391829)) (node (node (lf 2080595991) (lf 126452293746716) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 9150503900445091135552) (lf 14161584323) (lf 14161584323)) (node (lf 15638257865) (lf 1130511270018580522) (lf 15638257865) (lf 15638257865)) (lf 94567329153068))) (node (node (node (lf 1335435) (lf 117656804900950) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 963880283500363828) (lf 15503581351) (lf 15503581351)) (node (lf 936861435992506508) (lf 1035940072937799756) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2105565) (lf 84672461881366) (lf 2105565) (lf 2105565))) (node (node (lf 647185) (lf 918817891968040984) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 13423263798) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631447) (lf 1035951066711900256) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162411) (lf 8781650069469870669862) (lf 3162411) (lf 3162411))) (node (node (lf 84023517438318590189256710) (lf 12080021532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058221) (lf 13690830906) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 1130494776270176282) (lf 141302345490641) (lf 141302345490641)) (lf 3309935)) (node (node (lf 8191210140627843104918) (lf 94565114003500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 8265123235300205346880) (lf 125907840344261) (lf 125907840344261)) (node (lf 630829) (lf 2056262) (lf 630829) (lf 630829)) (lf 918834388602028086))) (node (node (node (lf 11074117765) (lf 15301959780) (lf 11074117765) (lf 11074117765)) (node (lf 127555161342116) (lf 116560312827956) (lf 127555161342116) (lf 127555161342116)) (node (lf 14966989007) (lf 123159530176596) (lf 14966989007) (lf 14966989007)) (node (lf 3195139) (lf 7010483408616565243930) (lf 3195139) (lf 3195139))) (node (node (lf 1695919) (lf 918844285347528728) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 117659958689846) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120868889) (lf 16644030584) (lf 8120868889) (lf 8120868889)) (node (lf 3359035) (lf 12751257662) (lf 3359035) (lf 3359035))) (node (node (lf 2214797335) (lf 109964048203804) (lf 2214797335) (lf 2214797335)) (node (lf 864796144030826654) (lf 1117012562409111610) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1035953273856082082) (lf 16845635616) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3441023)) (node (node (lf 123708011454617) (lf 918828890439909420) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027664488512300269574) (lf 136352327729216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1666396739890462770) (lf 138002265882694) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 105562444922938))) (node (node (node (lf 1188963496369373188) (lf 83571339657240) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 95668988559498) (lf 126455917625396) (lf 95668988559498) (lf 95668988559498)) (node (lf 123709085556881) (lf 981902374967394390) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260685) (lf 8781559990880253329434) (lf 3260685) (lf 3260685))) (node (node (lf 14026940557) (lf 8265096191712208519192) (lf 14026940557) (lf 14026940557)) (node (lf 819754100241744018) (lf 126456051843126) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832853205) (lf 1130534357481406472) (lf 14832853205) (lf 14832853205)) (node (lf 3227973) (lf 130855843250256) (lf 3227973) (lf 3227973))) (node (node (lf 85231410240267290920763402) (lf 1026937269984591900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744801) (lf 1032250) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 1130525563267301412) (lf 1892455) (lf 1892455)) (lf 94567328481308)) (node (node (lf 11476983971) (lf 1026915280154820652) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 117661166977110) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224480056518695862450) (lf 6051225685288554807304) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12886040640)))) (node (node (node (node (lf 548899) (lf 1008922873824018516) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 1008905279020417076) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167996997) (lf 119860458373196) (lf 5167996997) (lf 5167996997)) (node (lf 1117028512710705334) (lf 6125012663782550487052) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 81000834017446539126980612) (lf 9150395792063801491480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580074636) (lf 7896071254737473241142) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 1026940570264436826) (lf 1744981) (lf 1744981)) (node (lf 3522845) (lf 104464745218086) (lf 3522845) (lf 3522845))) (node (node (lf 14295441541) (lf 136349643374616) (lf 14295441541) (lf 14295441541)) (node (lf 1107989974220161190) (lf 117661166649402) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008928926708973774) (lf 1130496975025029142) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3359067)) (node (node (lf 6375596055) (lf 136347898544156) (lf 6375596055) (lf 6375596055)) (node (lf 1017928978064244931) (lf 8412670166292385923136) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16712016073) (lf 1130525563669954602) (lf 16712016073) (lf 16712016073)) (lf 918833289090400308))) (node (node (node (lf 7158066364012550996100) (lf 14630871130) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 13423247412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 136353133035596) (lf 1695823) (lf 1695823)) (node (lf 1153058959936684220) (lf 104463671476246) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1187975) (lf 1026904284635545624) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 8265060179407863906358) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951382) (lf 15033417824) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178801) (lf 122057199960106) (lf 3178801) (lf 3178801))) (node (node (lf 118207768879251) (lf 1035927976698888220) (lf 118207768879251) (lf 118207768879251)) (node (lf 35738356244511) (lf 14227767354) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214564942032) (lf 1130507970409906202) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3252619)) (node (node (lf 53330676293661) (lf 105564659515436) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 981890280339488832) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438324271) (lf 16443572328) (lf 69826438324271) (lf 69826438324271)) (lf 963870384875814966))) (node (node (node (lf 13221798021) (lf 1138794) (lf 13221798021) (lf 13221798021)) (node (lf 127555161325704) (lf 8265123228703135580212) (lf 127555161325704) (lf 127555161325704)) (node (lf 16040845519) (lf 125358553464916) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 7010528444612839030810) (lf 3293443) (lf 3293443))) (node (node (lf 2214731789) (lf 1026930676404617240) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 119858981978166) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 1130491476527284232) (lf 1794139) (lf 1794139)) (node (lf 3522875) (lf 127556100358206) (lf 3522875) (lf 3522875))) (node (node (lf 10268893321) (lf 12885426204) (lf 10268893321) (lf 10268893321)) (node (lf 864796144030826654) (lf 1117015860944044090) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258181) (lf 1130514567882424352) (lf 7047258181) (lf 7047258181)) (lf 774702708119928856)) (node (node (lf 1008911880453079192) (lf 954857686116761644) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217821735768159698950) (lf 13691846732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007251) (lf 138004682096710) (lf 2007251) (lf 2007251)) (lf 119856096297018))) (node (node (node (lf 13490069641) (lf 7895981166252251250712) (lf 13490069641) (lf 13490069641)) (node (lf 3288703019) (lf 1116991672091082804) (lf 3288703019) (lf 3288703019)) (node (lf 1008921229322190992) (lf 125358687682646) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211535) (lf 104464342564896) (lf 3211535) (lf 3211535))) (node (node (lf 11879587985) (lf 8043744270026546003992) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856932) (lf 136351656640566) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832804045) (lf 1130493675819008012) (lf 14832804045) (lf 14832804045)) (node (lf 3260743) (lf 999903577189695550) (lf 3260743) (lf 3260743))) (node (node (lf 86871821664394) (lf 1026938369496236060) (lf 86871821664394) (lf 86871821664394)) (node (lf 1153027620231151792) (lf 963880284305670208) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029808136231) (lf 16845684774) (lf 61029808136231) (lf 61029808136231)) (lf 116557561364508)) (node (node (lf 1351717) (lf 11543593004) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 123158724952160) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007221) (lf 6125057697579801018376) (lf 2007221) (lf 2007221)) (lf 116561655423060)))) (node (node (node (node (lf 1204357) (lf 116557293273172) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 7527136372163099492404) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082885) (lf 123158993305676) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153058410315284712) (lf 91268860657676) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 774698310208405636) (lf 900819991233216536) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259887) (lf 8486367065097252634678) (lf 4228259887) (lf 4228259887)) (node (lf 14832804037) (lf 14630600794) (lf 14832804037) (lf 14832804037)) (node (lf 3277089) (lf 122056931524646) (lf 3277089) (lf 3277089))) (node (node (lf 116558434287748) (lf 11543085084) (lf 116558434287748) (lf 116558434287748)) (node (lf 9076653868811560468630) (lf 1638458) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1004422578034032798) (lf 1130511268676403222) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3539291)) (node (node (lf 12819112095) (lf 819749694074175532) (lf 12819112095) (lf 12819112095)) (node (lf 11953940565911115702276) (lf 954868682575216704) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7181459499) (lf 1130507971886301232) (lf 7181459499) (lf 7181459499)) (lf 12080021511))) (node (node (node (lf 4630585349) (lf 123154631311456) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 918833287144243252) (lf 11879637129) (lf 11879637129)) (node (lf 7449747535) (lf 8412679184486756958292) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563509310) (lf 122055857782806) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302667) (lf 83571339903000) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 112162400469046) (lf 16040452263) (lf 16040452263)) (node (lf 6510272597) (lf 136354743648356) (lf 6510272597) (lf 6510272597)) (node (lf 3375413) (lf 1071950177185087530) (lf 3375413) (lf 3375413))) (node (node (lf 118209782210711) (lf 13422247964) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823216705591) (lf 117654858416186) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564843680) (lf 1130517866014703642) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3449251)) (node (node (lf 87046200935750735069642768) (lf 963880282963492908) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 1008911878103760960) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040902862) (lf 1130514569895690302) (lf 16040902862) (lf 16040902862)) (lf 1026920779927552054))) (node (node (node (lf 581639) (lf 136348502573176) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 9150566944242804670516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1513254010252525584) (lf 116556689129556) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3178761) (lf 10335338522) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 109961364357144) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 1008906379203444790) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224209946) (lf 1130500272620437512) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375425) (lf 13959299142) (lf 3375425) (lf 3375425))) (node (node (lf 1269787) (lf 13422641180) (lf 1269787) (lf 1269787)) (node (lf 1441187619047604256) (lf 1117018059967332410) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108474425509) (lf 1130494776941264932) (lf 128108474425509) (lf 128108474425509)) (lf 109961364463640)) (node (node (lf 1335331) (lf 8265105209906579554348) (lf 1335331) (lf 1335331)) (node (lf 128107132035209) (lf 14228717652) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023635) (lf 1130525566220091472) (lf 2023635) (lf 2023635)) (lf 1138746))) (node (node (node (lf 221195) (lf 9150359763266782461976) (lf 221195) (lf 221195)) (node (lf 3020201997) (lf 954863182198292534) (lf 3020201997) (lf 3020201997)) (node (lf 6107603027) (lf 14362165334) (lf 6107603027) (lf 6107603027)) (node (lf 3326223) (lf 122056528871456) (lf 3326223) (lf 3326223))) (node (node (lf 1812127763) (lf 8265123213309972791320) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 918839882200645690) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 16845471756) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244363) (lf 8781695118660283990078) (lf 3244363) (lf 3244363))) (node (node (lf 18143888236557) (lf 14630469660) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620096835744) (lf 13423345728) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1108013067185963174) (lf 1130514568285077542) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 136348770959388)) (node (node (lf 11611185315) (lf 11543756844) (lf 11611185315) (lf 11611185315)) (node (lf 113813212455107) (lf 1035953272043389028) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147479) (lf 91268592222216) (lf 8121147479) (lf 8121147479)) (lf 1638539))))) (node (node (node (node (node (lf 286725) (lf 1035940073541779532) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 9150404814656219037748) (lf 12148121765) (lf 12148121765)) (node (lf 981897982156300426) (lf 13422805098) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7986798679) (lf 114358336749576) (lf 7986798679) (lf 7986798679))) (node (node (lf 1400971) (lf 7527082313574408159256) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 1035927976698921014) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 8412724223781565628506) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 93469494558756) (lf 3326231) (lf 3326231))) (node (node (lf 10403111059) (lf 9150593950447406153752) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 1026926274868150330) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105784551419033653416149022) (lf 1130517865075179532) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244369)) (node (node (lf 2214846491) (lf 15301640220) (lf 2214846491) (lf 2214846491)) (node (lf 5570650179) (lf 8412634137495366893632) (lf 5570650179) (lf 5570650179)) (node (lf 128108608659657) (lf 1130500274902138922) (lf 128108608659657) (lf 128108608659657)) (lf 1035922481624170540))) (node (node (node (lf 1335431) (lf 1026938371845161046) (lf 1335431) (lf 1335431)) (node (lf 12282290339) (lf 9150449850652492824628) (lf 12282290339) (lf 12282290339)) (node (lf 114912724033677) (lf 1026932873683042380) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105595) (lf 127552744914956) (lf 2105595) (lf 2105595))) (node (node (lf 139271) (lf 819738703521300504) (lf 139271) (lf 139271)) (node (lf 4228243495) (lf 918844287360794678) (lf 4228243495) (lf 4228243495)) (node (lf 6376054807) (lf 1026943867457142880) (lf 6376054807) (lf 6376054807)) (node (lf 3227943) (lf 8781505954281794551846) (lf 3227943) (lf 3227943))) (node (node (lf 1237015) (lf 981883680853491740) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 1026932871938015290) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510223393) (lf 1130534358420930582) (lf 6510223393) (lf 6510223393)) (lf 3539297)) (node (node (lf 12819095703) (lf 864785690750566444) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 117660629778496) (lf 125907840311491) (lf 125907840311491)) (node (lf 876589) (lf 1130534360165761072) (lf 876589) (lf 876589)) (lf 864791193341919286))) (node (node (node (lf 11074084997) (lf 123154631475296) (lf 11074084997) (lf 11074084997)) (node (lf 15637717129) (lf 8043735278220454035508) (lf 15637717129) (lf 15637717129)) (node (lf 7449731143) (lf 9150566961834990714964) (lf 7449731143) (lf 7449731143)) (node (lf 141303889002688) (lf 1044917583901933590) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1695879) (lf 105563317338136) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 8043744286519220420662) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120885273) (lf 1117019159881777254) (lf 8120885273) (lf 8120885273)) (node (lf 3359031) (lf 127555160834096) (lf 3359031) (lf 3359031))) (node (node (lf 7896026205551422750854) (lf 7114014748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 96114251522628260181950494) (lf 1035947767908483130) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 1130494776672829472) (lf 15369789603) (lf 15369789603)) (lf 3359103)) (node (node (lf 123705863954585) (lf 918828889097732140) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172895966150788) (lf 1035933475868033088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974931) (lf 138001863196740) (lf 974931) (lf 974931)) (lf 100064618856502))) (node (node (node (lf 9739988966106397196292) (lf 963853888912588824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 1026919678201331764) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573321) (lf 981902373625217110) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178765) (lf 7453340374375221149722) (lf 3178765) (lf 3178765))) (node (node (lf 9731940489) (lf 9150503878454858579992) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 125356540198966) (lf 12148170899) (lf 12148170899)) (node (lf 9224362949183415074970) (lf 1130517864806744072) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 127556905664586) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 112157300195356) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421857) (lf 868410) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003056068993060733092) (lf 137999715713060) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 1116976279800709144)) (node (node (lf 11476967587) (lf 8412724198492798189612) (lf 11476967587) (lf 11476967587)) (node (lf 127557309112456) (lf 117661166813270) (lf 127557309112456) (lf 127557309112456)) (node (lf 1859795) (lf 1130534363923857512) (lf 1859795) (lf 1859795)) (lf 1035933476740448320)))) (node (node (node (node (lf 548875) (lf 963886877550231636) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 918833285130829876) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921925) (lf 116561923440716) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781975) (lf 8781505937789120135176) (lf 16577781975) (lf 16577781975))) (node (node (lf 42334217805837) (lf 8264952076524132401176) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 100064014319670) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 9150593986731289870426) (lf 14698569923) (lf 14698569923)) (node (lf 3391773) (lf 130852890460196) (lf 3391773) (lf 3391773))) (node (node (lf 14295441555) (lf 126454038577176) (lf 14295441555) (lf 14295441555)) (node (lf 135802505322663) (lf 1116998268757737530) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195679) (lf 1130491477466808342) (lf 123710025195679) (lf 123710025195679)) (lf 3424597)) (node (node (lf 4228112411) (lf 868380) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 918839885556187200) (lf 15235326147) (lf 15235326147)) (node (lf 136904835899593) (lf 138000118366250) (lf 136904835899593) (lf 136904835899593)) (lf 819754097288069172))) (node (node (node (lf 1335443) (lf 1008926172627337306) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 981894682009878580) (lf 15503646887) (lf 15503646887)) (node (lf 990906280989769868) (lf 13691076684) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105533) (lf 87970996813846) (lf 2105533) (lf 2105533))) (node (node (lf 385055) (lf 954846689523875864) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 109963377623094) (lf 11879702695) (lf 11879702695)) (node (lf 135804653068439) (lf 126458870415456) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195179) (lf 96768432144426) (lf 3195179) (lf 3195179))) (node (node (lf 84023517546408279848181766) (lf 1116991671687872540) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564735) (lf 1117004865827602490) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 1130496975293464602) (lf 123710025113761) (lf 123710025113761)) (lf 3391859)) (node (node (lf 1318945) (lf 11543199788) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 8412697187890150195264) (lf 112713432342661) (lf 112713432342661)) (node (lf 1957999) (lf 16845979722) (lf 1957999) (lf 1957999)) (lf 918834388870463542))) (node (node (node (lf 13221601413) (lf 1117018060974129252) (lf 13221601413) (lf 13221601413)) (node (lf 1044931881714614408) (lf 954862085505450036) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16040730831) (lf 9150593983432754987092) (lf 16040730831) (lf 16040730831)) (node (lf 3219847) (lf 91269800181786) (lf 3219847) (lf 3219847))) (node (node (lf 7600842271574581133446) (lf 954873082366558232) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460911) (lf 963870384271835190) (lf 12953460911) (lf 12953460911)) (node (lf 8120967193) (lf 1130480481410842632) (lf 8120967193) (lf 8120967193)) (node (lf 3391803) (lf 111063425695806) (lf 3391803) (lf 3391803))) (node (node (lf 1677910025) (lf 954868679756480540) (lf 1677910025) (lf 1677910025)) (node (lf 105565935550638) (lf 119855223881786) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 1130507970812559392) (lf 1876069) (lf 1876069)) (lf 3506559)) (node (node (lf 123708011454609) (lf 7896161321232462676012) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736546106338197510) (lf 12885934144) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023669) (lf 138002668585030) (lf 2023669) (lf 2023669)) (lf 13422911546))) (node (node (node (lf 1188963496839159814) (lf 7084324427007554584600) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1417261) (lf 12080463924) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 8412724221582542372950) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293453) (lf 8781695098869074690074) (lf 3293453) (lf 3293453))) (node (node (lf 10805715081) (lf 116558433779736) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 1035927978309894198) (lf 1482805) (lf 1482805)) (node (lf 14832853197) (lf 1130485979237498892) (lf 14832853197) (lf 14832853197)) (node (lf 3162439) (lf 127558247841886) (lf 3162439) (lf 3162439))) (node (node (lf 85232590831888008332066826) (lf 116555346771996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557105825) (lf 136347898544186) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616135) (lf 1130534359360454692) (lf 61029942616135) (lf 61029942616135)) (lf 98965375057948)) (node (node (lf 12013887651) (lf 125355869110316) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 1008926176720978010) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 84671522357256) (lf 2040053) (lf 2040053)) (lf 1116998270033264704)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008922874092453972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 1026919677798334516) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 981896877409255500) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 6272586616372495335436) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017453136398098442) (lf 810731504266543128) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 8043645207327418089526) (lf 1433647) (lf 1433647)) (node (lf 186922681647172) (lf 1035947768177016922) (lf 186922681647172) (lf 186922681647172)) (node (lf 3178785) (lf 107763280150566) (lf 3178785) (lf 3178785))) (node (node (lf 14295670937) (lf 10201579544) (lf 14295670937) (lf 14295670937)) (node (lf 1107989974220161174) (lf 119860189937722) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008928926708973726) (lf 1130500273559961622) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3391835)) (node (node (lf 6375858207) (lf 7527082324569524437036) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 954868681233039424) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 1130531061228175402) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 963869285364187188))) (node (node (node (lf 1089541) (lf 1117012563684425818) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 1117002670831239220) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 13691240524) (lf 5436465227) (lf 5436465227)) (node (lf 69826438225983) (lf 10066903062) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302673) (lf 1035911484024504344) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 8412634131997808754742) (lf 12819226795) (lf 12819226795)) (node (lf 135254360342678) (lf 1117015861346893920) (lf 135254360342678) (lf 135254360342678)) (node (lf 3211569) (lf 127554758180906) (lf 3211569) (lf 3211569))) (node (node (lf 100615985504407) (lf 100062672109596) (lf 100615985504407) (lf 100615985504407)) (node (lf 69823350956091) (lf 1117009263874179130) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714698912) (lf 1130511268944838682) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375481)) (node (node (lf 35736342700049) (lf 864785694911365164) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377247941) (lf 1008911876761583680) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503516619794991923246) (lf 16846274670) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 981884783653765174))) (node (node (node (lf 73735) (lf 9329164394) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 8412697181293080428596) (lf 1400875) (lf 1400875)) (node (lf 1071978771065200842) (lf 1026937271729553492) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3318163) (lf 7453250302382673575962) (lf 3318163) (lf 3318163))) (node (node (lf 3288473613) (lf 109961364193304) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 9150566945342316298294) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 1130493675550572552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244351) (lf 130854635290686) (lf 3244351) (lf 3244351))) (node (node (lf 88520954929289) (lf 1116998268757737500) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015575691422) (lf 123153758814266) (lf 105015575691422) (lf 105015575691422)) (node (lf 7047258149) (lf 1130517866417356832) (lf 7047258149) (lf 7047258149)) (lf 819738704393715736)) (node (node (lf 1008911880453079184) (lf 116559775957036) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035269) (lf 963886881912307796) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007219) (lf 1130517869235929162) (lf 2007219) (lf 2007219)) (lf 123154631229498))) (node (node (node (lf 13490135177) (lf 8412490000317058220056) (lf 13490135177) (lf 13490135177)) (node (lf 24741897609229) (lf 864791188308705334) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322158224) (lf 1026938371241181270) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244303) (lf 107762877497376) (lf 3244303) (lf 3244303))) (node (node (lf 14027071633) (lf 8265105198911463276568) (lf 14027071633) (lf 14027071633)) (node (lf 20669964324) (lf 12214845494) (lf 20669964324) (lf 20669964324)) (node (lf 1826911) (lf 1130494775330652172) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 1044939574134489150) (lf 3293511) (lf 3293511))) (node (node (lf 119857371897994) (lf 117654858416156) (lf 119857371897994) (lf 119857371897994)) (node (lf 1153027620231151776) (lf 981894682815184960) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1108016365787996386) (lf 1130507971215212582) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 119856096296988)) (node (node (lf 55528894341157) (lf 1116987273641803820) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 15034024032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 738665110377365512) (lf 2023543) (lf 2023543)) (lf 117661167050838)))) (node (node (node (node (lf 1335429) (lf 116557561708628) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 7822284277342989189172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 9150593979034708475980) (lf 114912724082829) (lf 114912724082829)) (node (lf 140754200477940) (lf 93467883945996) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 918813498284261508) (lf 7527091320773662916632) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449485359) (lf 864791191127326774) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364932) (lf 119855224012890) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195173) (lf 127554489745446) (lf 3195173) (lf 3195173))) (node (node (lf 116560313385106) (lf 819754091852234780) (lf 116560313385106) (lf 116560313385106)) (node (lf 34638576050203) (lf 136352864600122) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 137998776188950) (lf 1843297) (lf 1843297)) (lf 3277151)) (node (node (lf 14966595743) (lf 7084369473998944649260) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342723) (lf 8043744292016778559552) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181262891) (lf 138000521019440) (lf 7181262891) (lf 7181262891)) (lf 1116991672695062580))) (node (node (node (lf 2483134469) (lf 15033491552) (lf 2483134469) (lf 2483134469)) (node (lf 15637815463) (lf 112162266251316) (lf 15637815463) (lf 15637815463)) (node (lf 5302214727) (lf 117661971955796) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884026638398) (lf 127553416003606) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1433739) (lf 900825488791437336) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 918834387998048310) (lf 16040583343) (lf 16040583343)) (node (lf 8120885333) (lf 15301853284) (lf 8120885333) (lf 8120885333)) (node (lf 3391797) (lf 104465416306736) (lf 3391797) (lf 3391797))) (node (node (lf 6715326495144419672198) (lf 112155286781980) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705567) (lf 14362001466) (lf 69823216705567) (lf 69823216705567)) (node (lf 1153045214430625952) (lf 1130525562596212762) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3539321)) (node (node (lf 87046201075363972919820304) (lf 109962706370604) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172896167502018) (lf 1026926275271098432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040902830) (lf 1130517868430622782) (lf 16040902830) (lf 16040902830)) (lf 100064887128118))) (node (node (node (lf 1122439) (lf 136348771008632) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 981883683269722164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 14228111444) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3211529) (lf 111061009776666) (lf 3211529) (lf 3211529))) (node (node (lf 5435957257) (lf 7822338305145354944536) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 123157516910646) (lf 3959857203) (lf 3959857203)) (node (lf 1558295504352788506) (lf 16845438984) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408193) (lf 14898937926) (lf 3408193) (lf 3408193))) (node (node (lf 32437673631771) (lf 1638428) (lf 32437673631771) (lf 32437673631771)) (node (lf 175926223028272) (lf 125352782102586) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909316706469) (lf 1130496975964553252) (lf 125909316706469) (lf 125909316706469)) (lf 963853892201398296)) (node (node (lf 2617548835) (lf 963864885371519020) (lf 2617548835) (lf 2617548835)) (node (lf 127557309112516) (lf 1117009269243183188) (lf 127557309112516) (lf 127557309112516)) (node (lf 2023603) (lf 1130531063778312272) (lf 2023603) (lf 2023603)) (lf 9060728890))) (node (node (node (lf 352267) (lf 774702707247513624) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 963870381587251254) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 117656200757334) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 127554087092256) (lf 3162391) (lf 3162391))) (node (node (lf 1237139) (lf 119856968712216) (lf 1237139) (lf 1237139)) (node (lf 30239992635415) (lf 954868679756480570) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701911) (lf 1130507969470382092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293515) (lf 1044957166320730182) (lf 3293515) (lf 3293515))) (node (node (lf 156132798865434) (lf 119855223881756) (lf 156132798865434) (lf 156132798865434)) (node (lf 1597507) (lf 1117002671636545600) (lf 1597507) (lf 1597507)) (node (lf 1108016365787996326) (lf 1130517866820010022) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 9060728860)) (node (node (lf 12148056227) (lf 7084369478396991160372) (lf 12148056227) (lf 12148056227)) (node (lf 120410282221763) (lf 15302459492) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147447) (lf 6494019600652427411464) (lf 8121147447) (lf 8121147447)) (lf 136352864723064))))) (node (node (node (node (node (lf 548869) (lf 13691347020) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 819754096684089396) (lf 11611185285) (lf 11611185285)) (node (lf 981896882577490058) (lf 16644636792) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16712130791) (lf 122054918258696) (lf 16712130791) (lf 16712130791))) (node (node (lf 1663115) (lf 7822230218754297856024) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 100062672142390) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 8486511200076538052698) (lf 14698602707) (lf 14698602707)) (node (lf 3195163) (lf 111061680865316) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 1008889887871205400) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 1035933474257109050) (lf 105015642841255) (lf 105015642841255)) (node (lf 105785658228184424664121374) (lf 1130525561656688652) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293521)) (node (node (lf 2214846487) (lf 125352782102556) (lf 2214846487) (lf 2214846487)) (node (lf 6644392003) (lf 918839884214009920) (lf 6644392003) (lf 6644392003)) (node (lf 15638257893) (lf 16845717546) (lf 15638257893) (lf 15638257893)) (lf 94567328989228))) (node (node (node (lf 1597575) (lf 1035945571099918422) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 864790092957876276) (lf 15503515811) (lf 15503515811)) (node (lf 121509793800333) (lf 1035940071595622476) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056413) (lf 130851279847436) (lf 2056413) (lf 2056413))) (node (node (lf 253969) (lf 864774695634288664) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 1026930678417883190) (lf 7449468967) (lf 7449468967)) (node (lf 5839052823) (lf 125359358771296) (lf 5839052823) (lf 5839052823)) (node (lf 3260711) (lf 999890383050162214) (lf 3260711) (lf 3260711))) (node (node (lf 47832447000599) (lf 1008905279020367900) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559221) (lf 1035940071326974010) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457250336) (lf 1130491477735243802) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162479)) (node (node (lf 14966579351) (lf 918828887084318764) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 9150548936441364922432) (lf 125908377182403) (lf 125908377182403)) (node (lf 827469) (lf 16845881406) (lf 827469) (lf 827469)) (lf 109963377696822))) (node (node (node (lf 13221568645) (lf 1035953267681312868) (lf 13221568645) (lf 13221568645)) (node (lf 15637815433) (lf 8265096207105371308084) (lf 15637815433) (lf 15637815433)) (node (lf 7449862223) (lf 981901275455766612) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 1071939182068809750) (lf 3162371) (lf 3162371))) (node (node (lf 1433759) (lf 9150449835259330035736) (lf 1433759) (lf 1433759)) (node (lf 1369129474381430800) (lf 8412679167994082541622) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8120967253) (lf 16643981418) (lf 8120967253) (lf 8120967253)) (node (lf 3408183) (lf 130853695766576) (lf 3408183) (lf 3408183))) (node (node (lf 1253401) (lf 475164) (lf 1253401) (lf 1253401)) (node (lf 106115691372719) (lf 119853881704506) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007363) (lf 1130496975696117792) (lf 15504007363) (lf 15504007363)) (lf 3383707)) (node (node (lf 123708011454623) (lf 112161729380396) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167501956) (lf 12885770304) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974899) (lf 1130525565414785092) (lf 974899) (lf 974899)) (lf 100064887291958))) (node (node (node (lf 9739988966106397196292) (lf 10200776728) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95669055742090) (lf 125356405981236) (lf 95669055742090) (lf 95669055742090)) (node (lf 123709085556937) (lf 119861129461846) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195149) (lf 8191210137324945391642) (lf 3195149) (lf 3195149))) (node (node (lf 10805715085) (lf 918817895323631640) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 1026920779055136822) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956382669815962) (lf 1130525561388253192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178821) (lf 122059750096976) (lf 3178821) (lf 3178821))) (node (node (lf 50031738740763) (lf 1117004865827602460) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691323553) (lf 8456585274) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099004218327990436) (lf 1130514568150859812) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 83571944439832)) (node (node (lf 12013838499) (lf 1008900881645305900) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476249731208) (lf 14362935382) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1859763) (lf 5682272789415183171592) (lf 1859763) (lf 1859763)) (lf 105562445267008)))) (node (node (node (node (lf 286739) (lf 963886877818667092) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 954862082686664756) (lf 15369281669) (lf 15369281669)) (node (lf 5436448843) (lf 8043744298613848326220) (lf 5436448843) (lf 5436448843)) (node (lf 16577781943) (lf 5682272791614206427148) (lf 16577781943) (lf 16577781943))) (node (node (lf 80999653353768227677749252) (lf 8412526029114077249560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580123788) (lf 900825490804703286) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569875) (lf 1008926171754922074) (lf 14698569875) (lf 14698569875)) (node (lf 3440925) (lf 8781505953182282924068) (lf 3440925) (lf 3440925))) (node (node (lf 14295670931) (lf 10201415704) (lf 14295670931) (lf 14295670931)) (node (lf 135802505322647) (lf 105561572507706) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025162959) (lf 1130493676490096662) (lf 123710025162959) (lf 123710025162959)) (lf 3227993)) (node (node (lf 6375596059) (lf 16643981340) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 7896161332227578953792) (lf 14161633475) (lf 14161633475)) (node (lf 16712016101) (lf 1130514568553513002) (lf 16712016101) (lf 16712016101)) (lf 819754097556504628))) (node (node (node (lf 1597587) (lf 1035947770391609434) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 1008916279774150708) (lf 127005875298467) (lf 127005875298467)) (node (lf 990904631520952460) (lf 1117004865827848268) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007229) (lf 91269531746326) (lf 2007229) (lf 2007229))) (node (node (lf 81605370723245044590002182) (lf 963853888912834584) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 7896125297933001785398) (lf 12819243183) (lf 12819243183)) (node (lf 135254830145746) (lf 15033253984) (lf 135254830145746) (lf 135254830145746)) (node (lf 3244331) (lf 104465013653546) (lf 3244331) (lf 3244331))) (node (node (lf 84023517546408279781031942) (lf 98964502642716) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 112158642372666) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709890896033) (lf 1130500273828397082) (lf 123709890896033) (lf 123709890896033)) (lf 3424627)) (node (node (lf 35736342732825) (lf 94566456180780) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377215173) (lf 119859653066816) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438324327) (lf 16846028880) (lf 69826438324327) (lf 69826438324327)) (lf 954863185621057590))) (node (node (node (lf 1351813) (lf 125353654730852) (lf 1351813) (lf 1351813)) (node (lf 127554490237064) (lf 8265105214304626065460) (lf 127554490237064) (lf 127554490237064)) (node (lf 14966972619) (lf 1008922873220038740) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 747682205236772890) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 963880281621315608) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 8265123229802647207990) (lf 12953460909) (lf 12953460909)) (node (lf 1549291054145634328) (lf 1130485978969063432) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3440955) (lf 114361960628286) (lf 3440955) (lf 3440955))) (node (node (lf 2214797321) (lf 963875879145439260) (lf 2214797321) (lf 2214797321)) (node (lf 105565935550622) (lf 123152416636986) (lf 105565935550622) (lf 105565935550622)) (node (lf 57731139264549) (lf 1130511269347491872) (lf 57731139264549) (lf 57731139264549)) (lf 3539327)) (node (node (lf 864779649745617040) (lf 8412670155297269645356) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12027736550504384708614) (lf 1116998269160849472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2056437) (lf 138003608223814) (lf 2056437) (lf 2056437)) (lf 112159514787898))) (node (node (node (lf 9731907717) (lf 900814493674995736) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 136351522422836) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322191048) (lf 123159664394326) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3326221) (lf 91270202834976) (lf 3326221) (lf 3326221))) (node (node (lf 11879456905) (lf 9150539907251877609496) (lf 11879456905) (lf 11879456905)) (node (lf 169328347856932) (lf 12214681654) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101305045) (lf 1130488178260787212) (lf 15101305045) (lf 15101305045)) (node (lf 3211591) (lf 130856782774366) (lf 3211591) (lf 3211591))) (node (node (lf 85232590957989897477251082) (lf 14227767324) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197630113) (lf 918844288031883328) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616103) (lf 1130496976098770982) (lf 61029942616103) (lf 61029942616103)) (lf 100064886702108)) (node (node (lf 15235113123) (lf 9150611975841031946284) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 14631370842) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 693629114103578632) (lf 2007269) (lf 2007269)) (lf 105561572507659)))) (node (node (node (node (lf 1106053) (lf 14228185172) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 12080070708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996941) (lf 8412724216084984234060) (lf 5167996941) (lf 5167996941)) (node (lf 206716307161192) (lf 84671790792716) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 112711552868493) (lf 819738698957897752) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 8265006136212335362102) (lf 3288719403) (lf 3288719403)) (node (lf 14832804051) (lf 126458467762266) (lf 14832804051) (lf 14832804051)) (node (lf 3211553) (lf 11140644902) (lf 3211553) (lf 3211553))) (node (node (lf 14295670917) (lf 109962705862684) (lf 14295670917) (lf 14295670917)) (node (lf 1107986125593821334) (lf 125357748158522) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008928926708908190) (lf 16845553686) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3440987)) (node (node (lf 10805829787) (lf 810742498040643628) (lf 10805829787) (lf 10805829787)) (node (lf 11953868503918561476612) (lf 116561118134336) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449960523) (lf 1130534359763107882) (lf 7449960523) (lf 7449960523)) (lf 981883684142137396))) (node (node (node (lf 872488965) (lf 119855828156506) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 8265060178308352278580) (lf 11208532105) (lf 11208532105)) (node (lf 5436465223) (lf 1117004866230616140) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563640414) (lf 111060741341206) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1433745) (lf 83569997725720) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 8486421108292781178934) (lf 16040452267) (lf 16040452267)) (node (lf 135254830145686) (lf 15301689444) (lf 135254830145686) (lf 135254830145686)) (node (lf 3244337) (lf 8560145027595900534826) (lf 3244337) (lf 3244337))) (node (node (lf 118209782161559) (lf 1116992771199516700) (lf 118209782161559) (lf 118209782161559)) (node (lf 69823350956087) (lf 116556688949306) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564941984) (lf 137999044624410) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408249)) (node (node (lf 53330676293657) (lf 918844286689706028) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289221) (lf 123158187999296) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503584176538449985582) (lf 1130511271360757822) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1008906381418037302))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 8486484157588052852788) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 126458065109076) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 96767358402586) (lf 3350935) (lf 3350935))) (node (node (lf 5435957261) (lf 13423018008) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 981884782781349942) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224275530) (lf 1130494775062216712) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277119) (lf 122058944790596) (lf 3277119) (lf 3277119))) (node (node (lf 10805780617) (lf 105561572507676) (lf 10805780617) (lf 10805780617)) (node (lf 1581121) (lf 125351439925306) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1130525562998865952) (lf 6778560549) (lf 6778560549)) (lf 83572212318232)) (node (node (lf 8265006124671624741008) (lf 9150539918246993887276) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 114912455598217) (lf 1008922878186094676) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056439) (lf 1130525565817438282) (lf 2056439) (lf 2056439)) (lf 125353654517818))) (node (node (node (lf 7379382255801213173892) (lf 8486276976612030644248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251149) (lf 109963377066038) (lf 3020251149) (lf 3020251149)) (node (lf 1008921229187940496) (lf 126458199326806) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3260687) (lf 10737991712) (lf 3260687) (lf 3260687))) (node (node (lf 14027202705) (lf 117657945423896) (lf 14027202705) (lf 14027202705)) (node (lf 12148170917) (lf 1116992771602710582) (lf 12148170917) (lf 12148170917)) (node (lf 53332690034775) (lf 1130496974353940492) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342663) (lf 1071961172301365310) (lf 3342663) (lf 3342663))) (node (node (lf 119857170497674) (lf 14362001436) (lf 119857170497674) (lf 119857170497674)) (node (lf 9445602264933595480224) (lf 1008916280579457088) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394278) (lf 1130511269750145062) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 126453166161948)) (node (node (lf 10773132750418740527108) (lf 94566456573996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385855918090) (lf 1117015866312949856) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523817079) (lf 7453223270889304653832) (lf 8523817079) (lf 8523817079)) (lf 126457260073062)))) (node (node (node (node (lf 1597573) (lf 981902375571374166) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 8043645206227906461748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793849541) (lf 1026932872340865100) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905708437736) (lf 104463000387596) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 7527046280383705464964) (lf 8412535036313332006936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 105565330604086) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 136354072559706) (lf 1761367) (lf 1761367)) (node (lf 3227941) (lf 130853024677926) (lf 3227941) (lf 3227941))) (node (node (lf 954862087250788484) (lf 109963242799132) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1414164371814629418) (lf 13422805050) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338129) (lf 1130514567211335702) (lf 6510338129) (lf 6510338129)) (lf 3318163)) (node (node (lf 10671579287) (lf 819749697295401004) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853827) (lf 8265105220901695832128) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076604459) (lf 1130514568956166192) (lf 61030076604459) (lf 61030076604459)) (lf 98965107228724))) (node (node (node (lf 4630814725) (lf 15033524320) (lf 4630814725) (lf 4630814725)) (node (lf 15637733513) (lf 9150503893848021368884) (lf 15637733513) (lf 15637733513)) (node (lf 6375989323) (lf 9150548947436481200212) (lf 6375989323) (lf 6375989323)) (node (lf 17249018081) (lf 130851950936086) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695883) (lf 7822284261949826400280) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 954863183674900534) (lf 1450033) (lf 1450033)) (node (lf 5839167513) (lf 15435907174) (lf 5839167513) (lf 5839167513)) (node (lf 3424565) (lf 107763951239216) (lf 3424565) (lf 3424565))) (node (node (lf 7895918115861830975622) (lf 116553870163996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 96111964126363120197550110) (lf 117656200593466) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 1130531060154433562) (lf 6913040483) (lf 6913040483)) (lf 3187075)) (node (node (lf 87046201075363972919787536) (lf 13423181868) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7822338331541218279556) (lf 125357211287616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040706222) (lf 1130525565012131902) (lf 16040706222) (lf 16040706222)) (lf 12214951990))) (node (node (node (lf 1237127) (lf 810731499300290584) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 8412724202890844700724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1513262256791076880) (lf 1117009264277127252) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3227913) (lf 122056126218266) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 8265060162915189489688) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 9150593966940080570422) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 1130507969201946632) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440961) (lf 15570108486) (lf 3440961) (lf 3440961))) (node (node (lf 50029859676187) (lf 13422805020) (lf 50029859676187) (lf 50029859676187)) (node (lf 175926223028256) (lf 126450951569466) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474179749) (lf 1130500274499485732) (lf 128108474179749) (lf 128108474179749)) (lf 981868290979348504)) (node (node (lf 2885984291) (lf 117659287601196) (lf 2885984291) (lf 2885984291)) (node (lf 114362699776136) (lf 116561655349332) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056419) (lf 1130534362313244752) (lf 2056419) (lf 2056419)) (lf 9329164346))) (node (node (node (lf 614411) (lf 810731499703140376) (lf 614411) (lf 614411)) (node (lf 103915728511147) (lf 981884780365168694) (lf 103915728511147) (lf 103915728511147)) (node (lf 14430150867) (lf 136353804124246) (lf 14430150867) (lf 14430150867)) (node (lf 3227927) (lf 7453340377673756033056) (lf 3227927) (lf 3227927))) (node (node (lf 1269907) (lf 9150566928849641881624) (lf 1269907) (lf 1269907)) (node (lf 34638307581975) (lf 963875879145439290) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 1130511268005314572) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342667) (lf 1071978764487606342) (lf 3342667) (lf 3342667))) (node (node (lf 156132597514252) (lf 1026943867054456860) (lf 156132597514252) (lf 156132597514252)) (node (lf 4765294659) (lf 109964048711744) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 1130525563401519142) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9329164316)) (node (node (lf 15369281699) (lf 7527091336166825705524) (lf 15369281699) (lf 15369281699)) (node (lf 981897982156300482) (lf 1117018065336205412) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8523800679) (lf 93467615510536) (lf 8523800679) (lf 8523800679)) (lf 13422878846))))) (node (node (node (node (node (lf 155659) (lf 1117004866834595916) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 864790088797077556) (lf 15369347237) (lf 15369347237)) (node (lf 981897982089117834) (lf 1638526) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130775) (lf 127552476479496) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155085) (lf 7896017195049270280216) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 12214288438) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134467) (lf 1008926170412744794) (lf 14430134467) (lf 14430134467)) (node (lf 3244315) (lf 122056797306916) (lf 3244315) (lf 3244315))) (node (node (lf 14161240211) (lf 125354526933016) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 105560230330426) (lf 105015642841239) (lf 105015642841239)) (node (lf 105785658223678075989245982) (lf 1130534357749841932) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342673)) (node (node (lf 4228128799) (lf 15435874332) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 112163071557696) (lf 13624713411) (lf 13624713411)) (node (lf 16712016103) (lf 1130507971483648042) (lf 16712016103) (lf 16712016103)) (lf 11543863340))) (node (node (node (lf 1204363) (lf 1117010364392734806) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 918844287226576948) (lf 12282355879) (lf 12282355879)) (node (lf 990906280989769924) (lf 126457528238156) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056381) (lf 8560145011103226118156) (lf 2056381) (lf 2056381))) (node (node (lf 385041) (lf 109961363800088) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 109963377459254) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 1026943868799320160) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 8560289140584953397286) (lf 3309863) (lf 3309863))) (node (node (lf 84022336846697872777953286) (lf 1026919677798285340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 112157300195386) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212113) (lf 1130493676758532122) (lf 123710025212113) (lf 123710025212113)) (lf 3285391)) (node (node (lf 14966841503) (lf 981879282807029804) (lf 14966841503) (lf 14966841503)) (node (lf 117111747322053) (lf 963875881829974080) (lf 117111747322053) (lf 117111747322053)) (node (lf 827437) (lf 16845930564) (lf 827437) (lf 827437)) (lf 109963377729590))) (node (node (node (lf 1155205) (lf 15301927012) (lf 1155205) (lf 1155205)) (node (lf 96768164659336) (lf 8412670159695316156468) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027448523) (lf 8412724220483030745172) (lf 14027448523) (lf 14027448523)) (node (lf 3187075) (lf 87971265249306) (lf 3187075) (lf 3187075))) (node (node (lf 1695903) (lf 864774699795087384) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 963870382929657910) (lf 11879702701) (lf 11879702701)) (node (lf 6510256153) (lf 1032298) (lf 6510256153) (lf 6510256153)) (node (lf 3424567) (lf 8560145030894435418160) (lf 3424567) (lf 3424567))) (node (node (lf 18143619768329) (lf 8456192028) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691372703) (lf 14630469690) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 1130500274231050272) (lf 15504007331) (lf 15504007331)) (lf 3408255)) (node (node (lf 123705863905425) (lf 9150503889449974857772) (lf 123705863905425) (lf 123705863905425)) (node (lf 56630687883331) (lf 105561572851776) (lf 56630687883331) (lf 56630687883331)) (node (lf 679987) (lf 1130534361507938372) (lf 679987) (lf 679987)) (lf 105557411708935))) (node (node (node (lf 1188959098322862084) (lf 1116976278524887064) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 94569476931722) (lf 1026919679543509044) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724066449) (lf 9150566962934502342742) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244301) (lf 8781505947684724785178) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 7896161310237346398232) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 1035927976967716918) (lf 12282388627) (lf 12282388627)) (node (lf 15101305051) (lf 1130531058946473992) (lf 15101305051) (lf 15101305051)) (node (lf 3195205) (lf 127557308317776) (lf 3195205) (lf 3195205))) (node (node (lf 50031738707987) (lf 981901273039798300) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197744817) (lf 16643981370) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099005867796758692) (lf 1130517866685792292) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 83572212875288)) (node (node (lf 15235063971) (lf 123156845821996) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1117010368754810966) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 82472499068936) (lf 1728691) (lf 1728691)) (lf 12886007872)))) (node (node (node (node (lf 548883) (lf 981901276328181844) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 981883680853540916) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921869) (lf 117661435084876) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577650871) (lf 82472767504396) (lf 16577650871) (lf 16577650871))) (node (node (lf 81000833945388945089052676) (lf 98966247473176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846771849111306380) (lf 7822284278442500816950) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8043744303020015894674) (lf 125358956118106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3490077) (lf 96768163708966) (lf 3490077) (lf 3490077))) (node (node (lf 12147957893) (lf 1116976278525526040) (lf 12147957893) (lf 12147957893)) (node (lf 855784546461073558) (lf 116561655005242) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025162911) (lf 1130494776001740822) (lf 123710025162911) (lf 123710025162911)) (lf 3277145)) (node (node (lf 4228112407) (lf 1032220) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 8043735284817523802176) (lf 15235375299) (lf 15235375299)) (node (lf 15638241481) (lf 1130517867088445482) (lf 15638241481) (lf 15638241481)) (lf 109963243479092))) (node (node (node (lf 1597603) (lf 119856096428122) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 1026930678283665460) (lf 127005875364007) (lf 127005875364007)) (node (lf 990906280989720716) (lf 112158642618444) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1810621) (lf 747680006213517334) (lf 1810621) (lf 1810621))) (node (node (lf 1187979) (lf 981868287690752024) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 8043699250522946633782) (lf 16040468655) (lf 16040468655)) (node (lf 122060220809366) (lf 136354475212896) (lf 122060220809366) (lf 122060220809366)) (node (lf 3309867) (lf 11409080362) (lf 3309867) (lf 3309867))) (node (node (lf 100615582834835) (lf 109963377033244) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356244527) (lf 963886874261880890) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345375905) (lf 16845586458) (lf 141302345375905) (lf 141302345375905)) (lf 3539315)) (node (node (lf 53328528777241) (lf 7822284272944942678060) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111478853765) (lf 9150566950839874437184) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826438324303) (lf 16846143582) (lf 69826438324303) (lf 69826438324303)) (lf 954863185889493046))) (node (node (node (lf 1613957) (lf 126452897923174) (lf 1613957) (lf 1613957)) (node (lf 127555161342088) (lf 117659824472116) (lf 127555161342088) (lf 127555161342088)) (node (lf 16040714443) (lf 1026937270387376212) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 93468823470106) (lf 3252619) (lf 3252619))) (node (node (lf 1140957193) (lf 1008916277895102488) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 8486484158687564480566) (lf 11879686289) (lf 11879686289)) (node (lf 1549304248956256280) (lf 1130488177992351752) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 3506491) (lf 122058542137406) (lf 3506491) (lf 3506491))) (node (node (lf 10805780631) (lf 1026926274868150300) (lf 10805780631) (lf 10805780631)) (node (lf 105565935485086) (lf 15033172026) (lf 105565935485086) (lf 105565935485086)) (node (lf 6778806309) (lf 137999447277600) (lf 6778806309) (lf 6778806309)) (lf 83572212072472)) (node (node (lf 1008894837821472912) (lf 8486457131592242069548) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027736550504854511622) (lf 112163608674380) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2007267) (lf 138004279394374) (lf 2007267) (lf 2007267)) (lf 119855827861562))) (node (node (node (lf 13490004101) (lf 7822194189957278826520) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 12080627764) (lf 26941055131661) (lf 26941055131661)) (node (lf 941365585509941392) (lf 9150593984532266614870) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162383) (lf 93469226123296) (lf 3162383) (lf 3162383))) (node (node (lf 14026940553) (lf 954846692342661144) (lf 14026940553) (lf 14026940553)) (node (lf 20669964338) (lf 100064014712886) (lf 20669964338) (lf 20669964338)) (node (lf 15101305037) (lf 1130491476795719692) (lf 15101305037) (lf 15101305037)) (node (lf 3227975) (lf 130857453863016) (lf 3227975) (lf 3227975))) (node (node (lf 85232590957989897410068490) (lf 116556688949276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 869299194305052832) (lf 954873085050912832) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 57731273252903) (lf 1130500274633703462) (lf 57731273252903) (lf 57731273252903)) (lf 105562444922908)) (node (node (lf 8338730055520019054755) (lf 126455380754476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 119860190232666) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007253) (lf 87970057289736) (lf 2007253) (lf 2007253)) (lf 105562445430848)))) (node (node (node (node (lf 1138821) (lf 1117009264881107028) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 900825490670485556) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436448781) (lf 1008918473831350348) (lf 5436448781) (lf 5436448781)) (node (lf 1153058410315284712) (lf 7010456379322219577356) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 112711552835717) (lf 7084369463003828371480) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 8412580088802280210486) (lf 3288719399) (lf 3288719399)) (node (lf 14295916741) (lf 1035947769519194202) (lf 14295916741) (lf 14295916741)) (node (lf 3244321) (lf 111061815083046) (lf 3244321) (lf 3244321))) (node (node (lf 98966248243332) (lf 94565113888796) (lf 98966248243332) (lf 98966248243332)) (node (lf 1107989974220062870) (lf 126457259802682) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1008928926440472734) (lf 1130507970141470742) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490139)) (node (node (lf 10805829783) (lf 98967589650476) (lf 10805829783) (lf 10805829783)) (node (lf 11953940561512599404548) (lf 9150539929242110165056) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960491) (lf 16845766704) (lf 7449960491) (lf 7449960491)) (lf 1026919680147488820))) (node (node (node (lf 2483101701) (lf 119856096591962) (lf 2483101701) (lf 2483101701)) (node (lf 15637733541) (lf 8412634130898297126964) (lf 15637733541) (lf 15637733541)) (node (lf 6376005711) (lf 8265105231896812109908) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563640382) (lf 114359276273686) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695889) (lf 10201022488) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 918834386655871030) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568553951382) (lf 125352782151780) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3309873) (lf 8781505956480817807402) (lf 3309873) (lf 3309873))) (node (node (lf 118209782145171) (lf 100064014286876) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576148511) (lf 981902372551442490) (lf 34638576148511) (lf 34638576148511)) (node (lf 9445746397716005126304) (lf 1130514567479771162) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424633)) (node (node (lf 87045020344130017658339344) (lf 954873083708735532) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311429) (lf 9150593972437638709312) (lf 125907840311429) (lf 125907840311429)) (node (lf 13503584176538181550126) (lf 138001460543550) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1026920779659116598))) (node (node (node (lf 319495) (lf 16644137080) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 119858847760436) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396644407632502292496) (lf 14227947604) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3449251) (lf 104463939911706) (lf 3449251) (lf 3449251))) (node (node (lf 2214731785) (lf 1117002668952191000) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 8412724203990356328502) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 1130496974085505032) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 127556503011396) (lf 3350935) (lf 3350935))) (node (node (lf 87971199107208) (lf 119860189937692) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738356162593) (lf 15301640250) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108474425541) (lf 1130534359092019232) (lf 128108474425541) (lf 128108474425541)) (lf 109961364430872)) (node (node (lf 1008911880453030032) (lf 954857687458938924) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128106595131529) (lf 116561655185492) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023651) (lf 1130534361910591562) (lf 2023651) (lf 2023651)) (lf 9329000506))) (node (node (node (lf 106507) (lf 94568200896536) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 918834384642457654) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1035945570495938646) (lf 1728595) (lf 1728595)) (node (lf 3293455) (lf 114359947362336) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 963853891597418520) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574692) (lf 109964048203834) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332690034767) (lf 1130500272888872972) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195211) (lf 8191291221909447508030) (lf 3195211) (lf 3195211))) (node (node (lf 981871590588432522) (lf 1035947767908483100) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1153027620231053472) (lf 109964048547904) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1071984270166999206) (lf 137999849930790) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 1138716)) (node (node (lf 10773348923200854310916) (lf 136350985551916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 123158725116000) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 8781388844198808289288) (lf 8121147495) (lf 8121147495)) (lf 1638535)))) (node (node (node (node (lf 1138823) (lf 1008923973335646294) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109417990) (lf 8265006135112823734324) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 125358016593996) (lf 112713566560397) (lf 112713566560397)) (node (lf 140754200461544) (lf 9395814412) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 918828891648401546) (lf 819738702179123224) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228243499) (lf 9150449851752004452406) (lf 4228243499) (lf 4228243499)) (node (lf 6376054867) (lf 14630764634) (lf 6376054867) (lf 6376054867)) (node (lf 3162407) (lf 855775193363628070) (lf 3162407) (lf 3162407))) (node (node (lf 116560313335940) (lf 918833285130780700) (lf 116560313335940) (lf 116560313335940)) (node (lf 1414164371814629402) (lf 981896874993221690) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338081) (lf 1130517865746268182) (lf 6510338081) (lf 6510338081)) (lf 3490145)) (node (node (lf 12819095707) (lf 100067101294636) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 8412679173491640680512) (lf 125907571876035) (lf 125907571876035)) (node (lf 876645) (lf 1130517867491098672) (lf 876645) (lf 876645)) (lf 98965375664180))) (node (node (node (lf 9463472261) (lf 1117015862219309152) (lf 9463472261) (lf 9463472261)) (node (lf 11879620745) (lf 918833288486420532) (lf 11879620745) (lf 11879620745)) (node (lf 7449731147) (lf 963886876946251860) (lf 7449731147) (lf 7449731147)) (node (lf 17249018049) (lf 855766397270605846) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302663) (lf 7896071238244798824472) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 116560447045686) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120967255) (lf 136354877866086) (lf 8120967255) (lf 8120967255)) (node (lf 3506485) (lf 11811733552) (lf 3506485) (lf 3506485))) (node (node (lf 7896026202252887867526) (lf 119852807700508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 96114251527134608856825886) (lf 1008926169741606970) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 1130534358689366042) (lf 15504023779) (lf 15504023779)) (lf 3219847)) (node (node (lf 87046201075363972785569808) (lf 8265060173910305767468) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8412634141899923931268) (lf 1026926276613275712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407076245678) (lf 1130531062570352702) (lf 131407076245678) (lf 131407076245678)) (lf 1116992772206690358))) (node (node (node (lf 1368199) (lf 864774695634042904) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 123157382692916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912858317001) (lf 8265123247394833252438) (lf 114912858317001) (lf 114912858317001)) (node (lf 3260681) (lf 127553684439066) (lf 3260681) (lf 3260681))) (node (node (lf 5436088337) (lf 918817893981454360) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 1008906380545622070) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956933029675210) (lf 137997836664840) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506497) (lf 15972810822) (lf 3506497) (lf 3506497))) (node (node (lf 32437539397651) (lf 1026932871938015260) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926222913568) (lf 15435874362) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099005867797004484) (lf 16845668388) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 1008889888743620632)) (node (node (lf 2886000675) (lf 9150548925446248644652) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249731208) (lf 981902379933450326) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056403) (lf 1130531064717836382) (lf 2056403) (lf 2056403)) (lf 963875882433953856))) (node (node (node (lf 1155211) (lf 7084360455804573614104) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 1008906378532044854) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 14362329174) (lf 14698586323) (lf 14698586323)) (node (lf 3277079) (lf 7674701306558673305632) (lf 3277079) (lf 3277079))) (node (node (lf 1466515) (lf 981868290106933272) (lf 1466515) (lf 1466515)) (node (lf 65424633159703) (lf 981890277923356730) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825364451407) (lf 137998105100300) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178833) (lf 8781695136252470034526) (lf 3178833) (lf 3178833))) (node (node (lf 156132798865420) (lf 15033171996) (lf 156132798865420) (lf 156132798865420)) (node (lf 5033730115) (lf 7822338327135587500096) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 1130531060959739942) (lf 1908841) (lf 1908841)) (lf 819749699509993516)) (node (node (lf 125905692565667) (lf 8043600170231632674868) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 15436677222) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800663) (lf 104462731952136) (lf 8523800663) (lf 8523800663)) (lf 963882479503720524))))))
set_option maxRecDepth 524288 in
private def p30964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110c80340a381c601fc05285d50bba15f40d18db31b2e0a6c31080a3015203740708ff9200240146bd8dcb1fee401e35386530de60f2c1e78381093a374c2268518a00b18842248f0f1f363544801c59d197940060d1805d0c4240042248f0f01960acc6a25001834601746c78d7b1b960acc1a980cb05f2113410f8dd30d4e0e047ffc6530de60f2a7fec21b1ff707641344ff980e6068c02e85df0baa12b407d813c9feb36bc051829b1fea35c47fbc1df04353fd605480a30d4e194c3798da909420f3a7f9c38107953e6e03f86211f353fc612a8b5e9fdf189c31185e10baa0c541bc834a9fdb0e0425383d09fd715c41e54fe980ae08647c681d91b060acc1344fdf8886366a3c1c59d0702134c1fb4177810205da052cdb3056e02947d78fdf0f0606041a9822b1b2e33e4137878993de3fac4f847839b663f7c0528faf056e017c7f48199069e0d4c184822b1b2e33e41aa862104de3f8c2188439088a1e0c06580f3039614546ec47838f121e142d687829fd716b44fc4fe9856e189c311837906960d3c18481a71b2e0a8403d8cf904de034c6d78d15088a01547f3c0ad1fcb19bc32386b105813f8e03d826f01a63f527f0c4431b993f7e0528faf1f2a36127eec621087211146c78f0f1b213f6e07b80f91f4634aa7e7c0f90d6d3f360318001024d3f2e33286b38e7e1aca4cfc085088e032a392ca87133e095457640a59f9e0adc03f8fbf1b66189c31180a50302069c0d1819f03320de41a582f9046a34546cb8fd30e491ade35b80ac9f831cc433e4f29894e345269ec67d19cf1cc4339472599b6015414d80d91a9234bc7e0814701f21ade33a8f29024d029615b8f791f9e01fc7df805f1b66189c311834f06a6032c1aa837906123e447e3826b014916ce32986b6814b10c43108ce7014a02ac7e58fcd057e1ac432387251fb611342d981891a3a16745b18165193116ce69b8d350b3a16cc11b856b1a793f6e7ec8d3b032234227ecc189031a3482673cce71b2d3f5e00283ca99cf3f4c2188fd501b2188411a82370456333c66f8fd119ce111c78e856b19293f5614d8f8900aa016468d4fd380f201ec6954fd181c203646714fcf856e01fc7df862705123de47e34fcd9a5a06246894fcb9a5606246884fc98e7a19ea7e3c07f1f013f160318f87815a3e1c32c4fc3894e04b27e0cd151b5e015422280ac9ef3189c31180b301ca3de27dfc1e904d13ef62b483d09f770ab4166834e9f730a5c02b80ad1f1219cc1aa864f06961a8c17c82189f6f3e347c9c35505f20d2a7c2c6211f0a3e246ee8f7f1f253ed60c481269f670adc18a4f33857e3ccc10c4fb18e7a1a7a7d7c627051a0a4404182b31f5b078c1344f138812188420f841b1ba2371c6ee8059086a0df47d48de1089a145428c851b093a3c4a7d5c73d0dd53ea621a8059031a02b433786730c8e193c37f86ef08ae13d41e44fa783320ab41b2834e9f4b03e402a8fa49f073e0c0bc807f1a0d3df62f085d500ba017c18a8f7c9f4b19bc33886730c8e192c32786930d0a19f40dc816b09ea04a27d1c19f06993e8602480989f3f03ec09d4f9d824e018c33d873d0cb13e560418f949f37106c2014f27810a3c9a7ccc6530d4d3e5e35380ad0ca619da0bbc62102ed3e5615982649f273c3c6f04f918c423e3e04081729f1b077c10c4f8b8c4205ca0bbc10302ed3e2615f80ad0d623e1e39e866e9f0b038415f86b10c8e19bc05684351ba13e0e0bc8d071f03011c04c4f7f888237427bec0bf01820d4a7bdc0b506a53de61bc834e9eef082c79d434d8c4202040bb434b869a03141a54f7585761704063834e9ee717bc1d384f10935186e2f7861a9ee30c7c2e384d6882f105c2924f6f826a0c527b6c16302f53dae2fa86389ed30bbc7b3c7350d771d0435d4f658c123d3a7b1c5c705dd3d860f280309ebf11e426b4f5d8c0218e27adc1b506b93d661ae83030db21b0e3a286c28d7b06c41ae46578d7a0d7432b86dc9eaf1d0c3a286b89eab0b641774f5380e60f8a7a8c6071e9f18fc7a6c5eb0c351cb639685c88e171ce438547118e8a1c427a5c6570d8e0c0a7a4cf430bd13d1e3468f458e721af27a1c02b005a1522130c2b304c111d6158826288db11b405b84748abf17b42af4f41803200b41de428183c60a041304f3f8c5218bc27681d1039e06641b84f3d85ea03fc08b4f3b8be20c9417b4f39829e3cde07d81169e6b30c42c08c268c3f18f430f4f338d3e3cc639e86b09e5f0c9c3184f2d816e031c0e74f2b80b603ac0aa80749e531c9c33f41e583ca079c2f44f27889a101a792c4510195123e080848e9e4713bc2154f218c7e187a78fc6050c393c762688f0f1e213c6e07d81189e3313bc21741d7816202fc0e941d183ae02cc0e84f178bd6187a78ac0c503a53c4e1e484570dd61cf437f452f855e16fa25ac4b50bb212ba296c6230c4a14ea294c52f0a5a18c2293c5290a4e18c2788cce109a63392289c5f10416159a109c085070e084a288c513018e1442787c19b0a56112428a45d180b603bc1ea80748427106422383fe8403121c24485e70ba20bdc109820100613c36277863088c7118c23580ca9e1717d42bc857d0afe16ac30a86370e663c263a287429e0f3c1c62484bb18d93c1e25f84c518753c16240848300613c0e16e832d06393c060f482b10461) (ReplayFast.packedGroup 6 0xcac392506386ea05ce0ca81728e4b05dc13585e10baa0c4c39250618bc217541898aeea06740cc82f8d3082ef06740bb505f8102188407e8174a06740cc697505d8576416e15680a29fb7067c0bb85e10baa0af405182bb06a63f6c18a505985ba0ce418f505781ca3f1a82ac2bb0e8b112c2de47438e8a1d0c7b550539a56167469b4f119e22333a828c4510b79412607c864e9fa30af4313862301460aec7e8834b06a606641bc4fd19f2a3dd415e80a305763df42f085d505f20c540d1834f06aa05dc7e9904d2002412406680a901a6038482885bd017a113c22584511fa235ec6818d391bb2374c6e58f8d007e02741c084d30d4e102438e86fb07e1414667a8d8f00fe413e22580caa09b0a5414b8d6ca09305dc15f86b50e621a8c8008fd32092087c825c5690b7541268008d290b7a10c42288f89031a35f27bac2bd01460aec31386231eea0de40cc83531fb708ac2dd4fc380aa36446c58fdb03223f0a7bac34b04563dd2823c4411aed411607189869f0302cc05c8f80a087031c2de5031a06234240c18d0aa07f06046a28183030a34ac0bb8d109f73020c159826504d209ac0ec8fb8a05f1884201903b081200d4047500780ae3e34803821ea04302b480bcce71f193ffe39886a29fdf1a5c7f1c7310cb93e8e2ce8d788c9f01540568d3d0259028e0528db31b2e028c80b864f1af235dc2218d0f00aa408414d85e10baa0c547f7834b033240a41aa82b3205e35b403d8647815a19bc32386b10589193e0518db31b2e0a6c05286210bc2175402b83151fde0d2c81480bb01920acc81f8407005a0dec7d1864f1a36344422185711fee3ffc353464f9fa60d5402b829b1b0a36a469781df088615c40c4821b1fc61a8c67c864f1e3a19cc6d6904181c202b281fd0171b551b263a286c89b9f15b42b88dcea07b031c1a9503b8c4202142018cff0836372a81cc4431aed40de06e80d919a13ede138825a8c97077c02b825b0d521aac323864b0d621a847db82bea06b3d9c30a5033833e3e42818c18503123492359c6ab0d660b0280bc0a31a2a02940518fef20520acc2ea81991b6618842ef8d850b3a3e4469790171e1e36bc269901f8962128c63150179b6602940518fef20520acc6c2859d203e10fc03e8d97053636b407090169e570104795502f83123e44694502d9ed21852815c0dd1fcd40a62f085d503320c541a940a3814a36cc0518da9204f15c46b850259af215c46e44fcb9f960242811c73f0cc9408607080d31af63c74679501f814a35c280bc1df00ae188464c8b63202e059432380ad0d6219cc162864f06aa1a8c1a582f91f194076694901b8ae234d280bc66f0d5202b40b2825ea00f15c46c54fe580f6015c0ef8ff704b61a8439f86aa99cf339c3514f9b9ab20124329478980ae3fda34fc07f0ca703a404c40a39b2e028c1388653014601ec05290010baa17742be81a302ee36cc6cb829b0f1234a40ef8ff70d3e1a84323864b0d621aac12d859d1a6e3c7469c80e1200d1e2605285d50bba15f41ec46539f5e028c05285d50bba15f40d181771b2e36cc3c4826f07b233b2051c0a5200236cc6cb829b01463e6c6b68d8b19ae110c06c8fe50ca633d2808c18302f202b40478ff58cde1cf43314fe58146405a7cdc083056609948088fae8147028c0d1805d0c4e188c7cd808305660994134834f1f5e006c071807502a60de27cdc0a50baa17742be81a302ee0f64695498780fe00fc04c43d98c42261a051c0a50baa17742be81a302ee18840518faf1f2a0f646958987992a2d7c0b189868ca700d47eb80670436196400886470dd60f2a1ecc1a302ee028c7d780a50baa17742be8db31b2e0a6c3298f9b07b23f9413789ee9fcb40046798cff19963fdc2218fd687b301cc1ec4f9b8c4203740698cef1e1e3fd2329cfe501c2034c68140a3814a17542ee857d034605dc6cb8db3014640447e990170ca63f447f246538ca63c762238f9a8ca70a6c31090190ca6037406c8cd1199e338478e859d1925406621f84431b91194e80086210ca635dc69a8dc91fee16743518b5d1926193c0b290128ca740647fb86a71fae194c67086f31fe540663108d291af216741c08b5d19260f2c0b286558dea02b432a86789faf1a7c35386470ca619643798fd6a02f0294808807f200217542ee857d034605dc6d98d97053635b46c58cd70886036480680e9202e03247cd8d8d07020f2c37586f30c8e194c32c86a700ce000c10d5017834605dc6958fd300ba0d4c06582f90892087c6c886a3031a405632790138ce602b2808c07f056609941418246a01b3f4414d86211fa634ac6c58cd7088632545af8165201302b433786730c8e193c32c86ef1faf3f5c03340a3814a17542ee857d034605dc6d98d9700e6028c1ec90092019403e39886eea01b01fc1248d850566402e1418264a01301cc48586250bbe17341eb8591093640221ecc5d50bba15f431286230bbe17347f283d907aa126c30b890b201331542648cbe9ff31a9c38e86f29fcb40042ea85dd0afa0a6c7fc8fe51fee1a7c32386b1200f32f45af825505813f9603d829b1af634a46be8439031a32f45af80ad04aa3f92802c5b30581400602b80591aed3fe603d829b0c423fe421c8cbd192a2d7c12a82c10d62191c337869f015a3fdc0b28d289ff318846bd8dcb1fee)) (q (ReplayFast.packedGroup 6 0x51c06b8181018a014c6948d7320e61a1c33e8cf30e621b4c7c086b51ada0a7c19ec31b067919164a386451ae11ad6135805304fe0a0c6b78d59053200dc15f80631fc61ad2343d05f1a5201e44a3814701ae060406280b900a605e40db865d0d320c6c3938d6d0cd2099413580350119197607c80790d0e05a2322d05f05fa34c403c8f7901ae048c0c080b30172014c3228dbb0cba00cc01a8037007233ec6b08db50132026c7d0826b083e42346dc829708663e224a3c14701ae048c82f8181016602e4029835520720be41a5894705fa34c403c8f790c8a36ec32e8033006a00dc01c8cfb1ac236d404d8fa1083e42346dc829708663e1c035465da0be34c407c81ab024606a40a380d70302014c31286210c46019432c873d0cf604a424e853b0a21191682f8d3101f201e40d581230352051c06b8181018e02e402986212166019432c873d0c8a19ec009812906f6127420385111b72146c32e50b3816602e40198035007233ec8598db48cbb417c698807901ae060402980650cb2197439e87310c8a1a5c00981b906fe42dc6da4f79818a02e40ec81df1ef142de05980b902f233ec02390b38846026a343c6210d0e1a14398873f0cfa1a5409490af837242ae24e851b0a21251e1aa903905f20d2c6b9832d066a417c69481ab016602e43128623128e05e40d88cf316a6011c04d853b08ca2c7281cc14701ae417c0c080531f9a34a403c90730cf619fc39e87270cb219d481c80ad21563564856c03700c542ae06b80b30172014c0318033006a33cc7d080991ade0a0c8265047806a42ca81cd0471afa069c6b98357207235ba7e6c14701ae417c0c090b9215634b47e68d2704f642b46954fcd828e035c82f8181018e031402981db1f3a3f34152871d1a7e1a9c85b50ab830242e4855814701ae014c839867b0e7a19648578cf7006a018a85cc14701ae0a5c7ce50af80a6051c0c090730cfe1c9c352867b0e7a196406b80c7018a42bc7ce8063054a000c01b90b1216f087485ac5690b8142ce0bc808ca163365413d8d6aa15f051c0c080d7215b0a747ce50ab80a6051c0c090ab20e619ec39e86590cfe1c9c352814701ae060406380c500a63e740318297053a0a9400180371aba087413f85690b823652855c14701ae417c0c080c51f3a0a5c14e8d2d04fe34aa854c29f052a3662853c59d1ba942961538d94a147031c05c80530c4235942038d6321430dec25383c89f7b031c06280bf017218846dc84071b6e00bc1bd84a71f7a08c284fc4a716794276290845ca137031405c8f8d04323fec6a24f9d80a63f3438e86a7043200340018f9c9f9b014c33086811f9942662228f7e99cf339c10f50978b7a355a84ac62115aa0ccc53e5093815a0d0433a87270da942466a2827b1a81423e21e80aca11b366417e8d128e4b0ab4392508b83460c426aecd5d1b063eb60418faca10f421c69f427b83c609ea844c6ef0791421e18d8d948dd31cc43745085855235b2841c6d70de909fe03f827f04c940e621890391b02420615785bc9feb3fd4056507f9b060c6c6cc507d81060ac283dc1791f4233e213dc08304f6099a83ccfef036d41de5748339198141d67f18666a0e703e4093507189ea329a837c2ad069d41b6199835a9fb70aa413446cb8e821b2a7dfc05301ae06140db81271f821a5a336c6d70cd919ae38e866a9f4301fc07382851f413e2e38486dc856307a41588268978f1abc009871d0ca1267669086331a451e163c28d0b029a33323c2c14b0292334239bc5f50c291c4e3a087128e131ce439b464b8e821c2219dc2db05dd05ce310833b133a192c3c28d2f02ee2f1c6cc8d1700aa05cc6a580dd030a3e2c06280c7034236f47ed8d8704d23efc0178d73080e0a5c6dc807d087a3f9a7edcfdb20c716f46e04fdb888a3f6a7c5c7851f1540ae2038db89fb70a5403d902a82e71e1431081729ef309a46c34bc782ee1e1431386210c463de47ed9063178d3f6e2f085d506253de62f085d51eeb0c4c54dc355153641b45b24f318d523cc415f4bc795362c1a3c2c627010601fc146878493eb015c7c682191ff634aa325c99d20ba028c3259043069d192e4ce833b1fb634b47ba8d29052e015c7e88faf00fe028c82e86270c460d547be8f7906f206641a980cb05f2113c2258d371a7201f4070864b057e34ac35a82690e6207643518218933b0cec4ce905d1a5e067c4fa834e933b2d8c4ce8d3120de0ccc6634a9b95360cb419c8bc695372bbc1998a9aa0df2f144fac2cd13e126760bb8b630bc21754189906f059a27d4838899ca0df17842ea831316c641bc54d8bc720e30ce46d2506f8bc217541898b631b4a0ccc1968aeea0db0cd4542433b86762d8a835cff720d315a42dc506783460c527edcfdb1b2d40ce2ff84fb0c710cee19d903285db0b6c1765065a07636e2830cdb9087e3702392c19f06a50cee8328725065609ac31385e10baa188c8308333067602040bb831315360dc416582651b090cee1358d2b0676020c37d50618e4a0cac135885320c205dc695833b0df70764133433b84d61884695808304ce099400d802f03c607a405a80c905260aa415a84071a4e34a46968d3f1a6e09dc02b821900fa10fc67686a7013a1c7420486770df60fcc1bf8d33084634e407080ad0676331a392cd2f0e4a419619c8cc68e4b) (ReplayFast.packedGroup 6 0x1cc4351866f0e7a1ac431186270346065c1ba821905f23e143198d2d087a354426986b49f0b031405c8d871b32099413582c09a5b18cc21e83571a5a1ad221ec079088a18845d8843d1a5b134c6ce47ed8c46189c17d81a3032e0dd4222905f030234a46988d251a5a18cc1ab87ed08790e0e17d81a3032e35d4222905f030201ec1c18d291a6234946968357087935d6222864520be060406380b900a618846ba81731a523e147e99053015a101c339901d1a6a0dec3988f878dde0f2a7c2d05f0302031405c805304d209fc0ec8ced00ee406c1fa4d75888a191417d81970346060406280bf0172014c03c80ad0cde19cc33a873d0e621c9c32c86ef0d461c6c1c186a51aea350c6a58d511a8a424431984d304d21a1c283802b2136051424e82f9027d35d622286450302014c03c80ad0ce61cc437783830d4a19d4393871b0cde1cf433182fb0346031405c8f850c6635d42698d8d04ca09fc13590471a013e1603c80c50172361c132827f04d6411c67d4d758302147c28249478c42361c6c6863309a6325a352c0c7018a02e40298621080e00bc1bd82691ada3fac6c54383888a19140c0805300f202b433987310d461bbc338873f0dee1aac337873d0cc60bec0cb81a3018e02e431085dd0baa0e0c20184070afa10241bd86a5070e115478e89471aea3e1467f8179205d35d603c8d7519e600e40bc808e9f0b014c566c5711fed251e02989468d4b02e4063862105f6068c0cb84450302014c03c80ad0ce21cfc35586f70706101c1bd86730e621bbc35289479a863fac6a746a586820bec0cb86230c4a14dc05c8621018e068c222818100a601e405686710e7e1aac37b86750e4e1b541c18403081219bc39e86ff0cc61a94319831b067e2d845a981b10a4240bc2b88d7a8d4b36ec2908456870701e4222866b1ae63de46dc84d30b3a0e0a335c6330636165c5b245018c4214046a546518b3a2d12322c2fb032e068c1a0905f018a188406b80d9019e036c6928d4b1aaa355c6a38cef1aa609fc78e8d450a03354418d859d09a62d121facf9704350bee17d8d148707096c2d483f486830bec0d28d1485f717842ea81230c8a35c417d838306560bf418c89470d4a14040678f850656048c82f81a91b5e03e417e82a3018a02e4029865106360d0410c81d903b609a46ae8d5b1f4233d21a0c1810c421a9c351871d0e621a04369812d068213ec27e8669038a2b32280c2fd128e03e403c82a30302014c7c38daf0cd6076c10c86a70d461c7439886770d021b4c056812d0a020d027c3c18105fa0a8c4a38079018e0314029819b21361a9c38e8677015a425c545c4431a9d1a963228d7105f60e0c17e81230bc217541958319128e014c06c83850d4a3e145458de09f0b0bf48468946951701e41518f851b220c6c54590b715093e160c080c7018a02e4310826904ca00bc13584071f1210fc6ea46a580a60a8c17e80d9070a251c03c905f0302031405c86a50ca23e14319844521253e167c2908704d609924a3c2a320be060406380c501723e944fa86a30e621b4c1a086330b7a34fa335c0c50ca20c6c6ae8d8504f6357a328c6211f0e29f21c1c3831b49191e2ce8d86887b0a9402980d90c8d0e1606380c50b790e0e06281230c8a40a46a443598b56028a17dc6450246417c062866b05fe0bec69890291a490bfe0cd81a71a950bee06281230c8a19ac4a383551ae2031c7e690631ef201e40c080c7018a014c17d8dbb01b610dc05686730e621a8c1c1821a85f7425417f82fb1ef203e4029838504361a9c38e86f30ca236e421e83588ca3031c05c8621080e36dc1bd84a708820f421c2c0c7018a0e0e2b485c11b8215c46db435980f2060402986770ca202b406c90b306b2004c36d8383070a1cae3a0872b0b9142567bc818100a6425410c86a70e3a42b284ac0c7018a418e15290629f9b35c43228123018e0314814834b05f21a9415290968d4b014c091818100c21a924a3cdbd20523552335cd710c8a048c82f80530bc2175419582a305fa0c6484a8a9b128e3e9403c908d0cd6368406c90b71f9a2a2a85bc181018e031485b821f0d4e1c7433b80ad0b5e16f46f050b7818e031485c466b85fa0a8c0c080c7018a014c3358a8b216e1c74353821f217315a42d685c11bc142de02990ad8d02052c839466b80f20a8c06280b900a60c6c0b18d9104d2099413f81d904d6341410c80cf006a023433586a6a11b0bf415181230302014c030819b0d4b1e143529072a0f7077c18d903984d60962352c67f0e4e1a9484d4fa59a76066c692494785fa425409185d50bbe13cc7d28333128d3e9625184f3024617542ef8fa49f9b058c49b4fa589622b2a7c3c4f3024617542ef8a8b128f13f42588a7a8d6b188484a832d066a2d2a334c62115262ec419c8afe8c8b251c3228d710c463f3417c834b0c4e06ac33483788cf709ac7c04669834e051c06b905f0302014c6978daf01f219a46af86870cb21cf433d84a3025119a682f8d2f00f2051c06b8181018e02e4029827b20f636140db8fa5053a1a640568727086e10f42208669205e36aa343c053215919164a3814701ae417c0c080530c8a1a1c85c86b51a62366407c90731f7e19ec0bc873d19f619640328fa1006e358235ac1810c8a1a1c0a380d705463e72343c6450356048c82f81a9128e))) (q (q (ReplayFast.packedGroup 6 0x425c24d83a1080e00c421581d91f02004c135838104b2363284bc0fb0c4e17342f082f7023d425606380b301721884201809b1a02134c6824d4d82da41f41c290191fc2417c7e98181009e011c8048cfc8a0305b483e838520320cac7f0905f1fa6060406380b90c42355c6a28d55201214046a69091870e101a4bdc23302d90e5682f816d20fa3f4c7f0818100a60e1480c80ad0cea1c9c38d86730e6219f4337873d0d260e5482990911b2a363480d897b0cde1cf432c833f02da41f40298fa11ab6424e01b8066a1230e141ca905320be05b483e8fd31fc206040299019015a19c439f86ab06364244846c25904d64232848c38520be05b483e8fd31fc206040299019015a19bc39e86590d49423682f816d20fa3f4c7f0818100a60e1480c80ad0cde1cf432c833f016608cc0338035006e3f1c678500980a64022019c0530066019a832c5df09e6175425b862116962cf42699063894e3472829c16d20fa417c823c17320a634fa815c59d07ed197682f816d20fa34ac0c080530cb925ee0b6907d1a8a417c695818100a633d40bc897b1b2219760d28d11028e41cc32e832d036d25ee310863309a625ea80dc181032e066c6888d91094e18cc2698506a0330a7c85243959fc20e1482f816d20fa3f4c0c080c70172014c3108403080e106478e8409072a36546c482a720133714056439586f600740168fe1070a417c0b6907d1fa60604029829f015a0e546e28dc71a6633f4319831b006a402480881971a99402627985d50bbe12dc84f8d189b8b19bc39e865900a61b921cad05f02da41f47e98fe10302014c14f80ad0cde1cf432c839503363714372c03900cd0e5682f816d20fa3f4c7f0818100a60a7c056866f0e7a1b9432c90091a9a00e41ca80650922051408c5009853e3f8482f816d20fa3f4c0299009034a34ec6e290191a09402614f832b1fc2417c0b6907d1fa6014c0d490091a3233ac684901980724042804d05f02da41f47e98fe10302014c14f80ad0cde1cf432c8147201234cc01c8064a0130c6c32e817919f13f861c284431b653f760a3865c9fab101c6c64fb785fe36f40cc8d549eff09742d483f287df0a7c18d800f002205bc1f7825e867f0cfc6cb4a8b894e18cc59e433f818e03142de833e9233014c804433f9232417c0b6907d1fa6060402980a50c8a3edc7bf816d20fa0294322891920be3f4c0c080530c4e188c6d98a8b015a0cfc3398d251a8a0dd4398831b161a2c1c377859d20350cfe0cd8db3067e18cc6d7433fa0be05b483e8fd3014a19140c08053015a19d439386d51efe0cfc0cb8db31b0a417c0b6907d1fa6060418d817304aa3f527bfc16d20fa0294322891920be3f4c0c080c70172014c3108fe11fba34fc6ab9087032e066c6918de101f23dfc05686710ce61cfc39886850dde05bc2698dd7080e42846e84fdd80a6417c0b68919014a41f43228fe12032165c7ee501b9516031c05c80530c4218cc2d6902b03363544203901b1a9d40ae06380b900a618846ea84071b9a406e1bd83ca95172a2c222901a9fbb3f4c0c085d50bbe35146958fdd032e066c0568d111b2219cc07c86330e6219f46c584a7096e04b41968b3ca0333f4c0c0817315360be480c8d451fba065c0cd8d111b2203e4327901d894e362a80cc18106362d9431990190d561cfc33880ad1516406e221819b1b994066138825c9fc341f47e981811f6f0bfc6a58d311b82361c6de819705f6345c05680f90ce21cfc35586f71f7a167426983f700223eda7dec18105f602b433987310dde3ef417c8db71f9b129c3274f8582da41f46c3905f1fa6031c05c80530c4200dc0ee801304b60dec2ce902a9233188c31381ab02da031c06285bd014a0dd483e905f0c4224647c28bcb175a2c245e282551b2a34ac6c3863302ce058c19c8d91034a34447cbc1471f7d3e161ab8da4923305b483e80c7018a16f405286450c46189c0d5837520be06040298f9706ae3e14698808702f20a3448c4f979fa63e245e58b09178a16bc8438dc09f0b031c1ab8dc11f0a10e421f844320c93e1682f816d20fa3f4c0c080531fcd3e0e0a390729ef340646e8843b1bad35d66de81a51a2d34b633780ac8fdb3c746dc46a58006019a322d0a90532361a0b6c0c7018a16f40b6443d83be0fd21c1c31b167d0bee2208db682db0bec0d1816d06830d0415282a71ae50d066c082a31b8105b632282fb032e068c1a0905f0302031405c80530706360469f8d571b8237847bf8079015a19bc39e865902da365413481e31ad60534343416da0be34fc03c818100a63dfc05686710e7e1aac34280c7016602e4310831b03be09641358f8302d205b4007800109a6375c2018dd1081240446838f1d1f5237721c1c64505f6068c1a0905f070635f46de8d3b087a364418d8fe1087a36440ef905f1a7601e40c080c70172014c31080ad0ce219cc39f87310d561bbc12f859d1baa101c6e6837b1fd510f682f8d3b00f2060406380c50172014c3108269005e07642038dd5087e0fd42b88dcc8707191417d81970346060402986270c42188c2228d7506ea0e0c3f68079015a19cc39886ef0d4a10f46a18d731af235bc3198d2c887b10f431186270346065c1ba80c5017218840ec81db1ef209a46ae86331a8a3634696c35709a62ec221ec4450302014c03c80ad0ce6) (ReplayFast.packedGroup 6 0xe140538d751b6a0c6c5a28b3716963dfc2ce86330f062a2c6904f7f9bc2129c6914db58bbe175425b86211b7a345c6e08dbb19f6129c78e81a918c535d62ef85d5096e18846c38d111b223654253863318d1029e1c285df12f6066c2ea8197096e06640af80db019e03640b6907d178e34343f6831b15161e0c26980a71b412a2e68c8a8b1a9b341478e8dd89a33341c78e8ddc8f07375c6ea863320c9029e0b6907d02be033c06d897b03362f1c0cc87ed0636065c68680f9070a029c82f8fd30702134c6f0859d0f0608cc6b447ed9b7a36ec67d84d30fd934361ca8ceb1e3a347a5e3cd9119ea363c2698f1d1b1925ee0af80d71a911e0e029803703ba2f1c12f46f19a46370407c867f863605ba32ecdd11a9e3de421c81792075193683e8d8482bf057c6d445018b3a0fbc7bf43959a42134c68e433f867e0a7c6db433fa0fa362a17fc7310c9906de80c86f082bf417c0b6907d1fa6060402983851fc2057c69f8d2b0cba0a8405641a98b3a36e20afc621036e057c5a381b702be1e0c1ca818100a60cfc0d481a705fe3f7468b41a9836e1e0c7f0838520be05b483e8fd30302014c6d981a9015a0a8433f80f91a2106a619f81b703510cfe0db87831fc20e140b0833f034e19fc28041b78f060e541c2816d20fa18842ea85df035606640cd8fb71b0e37046868d17096e129c6dc859d09a6318a0afc15f0f060e547f0838520be05b483e8fd30302014c0db8d4d015a346431085d50bbe12dc4bd8db29a9b1e0c82f816d20fa3f4c0c086710e7e1a140b580f91a2906de0af8783072a3f841c2905f02da41f47e9818100a6059c0db80ad0cfe34660d386f19b0e0a846e0467f82da41f40c080c70172014c3108db3054235146888d91094e134c84d8d8d0cfe101c393837b0de20f220dbc3950302188433786730e7a1cc4349867d035213cc0d382ff1aea051c857909a835319cc398867d0cde1cf4349878320be060402981a91a9234640a381b71f2641ca68cc783018e02e43108d2109a634742038dc5070e34623c1c3951fc20e1482f816d20fa3f4c0c080530246068c6ba8d871b820a8405686710e7e1bdc68687831b71343682f816d20fa3f4c7f0818100a60e541c28dc11b0e0a8405680c70172188467ec4071b8a0e1c6da415f872a0e1482f816d20fa3f4c02986210baa177c0b1815f19fa06ac0cb819903363edc68b84b71b0e370425382a118c616747de4cfd867e069c1c2833f1b66068c0b6907d0c4217542ef84b70a0225ee1508d111b22129c63185b118d1140619f81a302da3f8482f907d1fa6060402980ad0ce61cc433e8d491a2a426c2538dae867f0e547f08385067e417c0b6907d1fa606040298d871b82352c1508179015a33ec3388fa11f021cfc6b0826b0c921aac7c243959fc20e1419f905f02da41f47e9818100a6406405686710ce619d439f87310e4e1a1435586ef0e3619742808197033626741ca8cfd02d225ec00680f904b209ac11990571a1a09cc6754cfd8336065c0b6907d20be031c05c80530c42421c18d901b1a2236446c684a7080e0dec1e4499d9fa6188467e8b4b02de03e44ce4cfda10e0c6c6888d910c66129c2834395a0be05b483e8fd31fc206040298385203202b432e8163030205b482f907d1fa60cfc7f083852032014c056865d0a02065c0cd897b20120e5433987310dde19c439f86ab018e02e43128621046640e46a6909f212a42341358f8119fa4244215508da0be05b483e8fd304b209740ee8d6b1ad216748515039806a417c0b6907d1fa63f840c08053070a40646adc0ad1a8319bc39e865900cd25ee2ef85d5096e36546888a8b1b2119761c2905f018e02e43109053080e37141c38d328a030e5482f816d20fa3f4c7f0818100a60e1480c80ad0cea1c9c38d86730e6219f4337873d0d2614044bd8d951b1e35146a0865d1b2218cc290850492f7140482f816d20fa3f4c7f0818100a60e1480c80ad0ce21cfc3558685063625ec0b44d418a020e5482f816d20fa3f4c7f0818100a60e1480c80ad0ce61cc433e866f0e7a1bfc34980c7017218846c78d450cba364426985211b1a115c33dc40908051406280905f02da41f47e98fe10302014c1c29019015a19c439f86ab0d0a19ec18d816f12f70034846467b872a417c0b6907d1fa63f840c08053070a4064056866f0e7a1bfc32c833f016602e46c78d4502f233d47d080470136356c204803708ae06bc0324501a0be05b483e8fd31fc206040298385203202b4338873f0d560cfc0b1897b212e140400180371ab633c433d82588a030e5431186250a0214dc0d2851b02da41f482f8fd3070a40647f0818100a602b4338873f0d56058c19f897b212e19bc39e86ff016602e46a6909f1a82354c677809b0812115a6a0d05f02da41f47e98fe10302014c1c29019015a19bc39e8659028e0192280c16d20fa417c7e9838520323f840c08053015a19c439f86ab02c60cfc339873112f6425c0b0867d0c4214040d28511093a417c0b6907d1fa6060484f909b19de351481c8d40a13f34446758d0d20733e040ee9038a137014c0a38128a12f05e46a28d4103ba09cc12c4501867e0e147f0905f02da41f47e9818100a64064056839502c625ec0b086710e7e1aac324832b018e02fc05c86250b9a18842ef81a90a0205e407d8d4d212a)) (q (ReplayFast.packedGroup 6 0x3e5c3278163167216c459e43d9803e19ac6d99099031a01e46c283d905260acc1548db71ae636642b880d912310f666c2801f1b6616d480e83d9054a35c21ecc621010a09a401784050812101c22385d50bba15f484c818d00f2014c056866f0e7a1bfc80a84f907b2116c6bd85711b9519ae2da8085003e42640c6807900a6188433580c90526101c1c3878320fa0aac6c48d83007203646ad47838b6a19ac06482930f060aa45e38fbd81b2036c6e2cfb71e3a367a5e3c01f0c4216d40428407070e42640c6807900a602b4337873d0cb2406c372c0530dca371a3c1c5b5010a188433580c9080e0dec20184090526007c6c58d950f063ef40678bc68cd716d400f9099031a01e40298621203a19ac83e9019015a40841098dc51b11408683e8d8f213201e40c68053203202b4337873d0dfe36543198cc7203f168422c501d810a029c06680d9019e036c5e382690046032c2238d9f04fe340a335c01f06560d042da9099031a01e402980ad0cde1cf4331866b203718cc80ac98f02c62da2808c03501213f862b889189f7b18cc00f909900f20634195834100a602b433b871d0e52362c6b68f138ae216da335c08500f2029c3108d9504ca09a4135802f03c610146b584091e2600dc0488d068b6b134c335901109a616d46c6801f1f5116d600f909900f20634335829300a6134c1548d9d01b216d2335c01f09a6375c7de8d8d054242640c6807900a63f8405680d701b235446ce8fa70cd636e27f0c01f09a6375c7de8d8d0542063405380530ce61cc433e86a31f5236e41a982f91f7235e47f080a49fe7375c2ee85d51fe53ef600f84d31bae42640c680791f7a03640678d9d04fe3402808d05d1b713fce2be902516c116d605686770e3a1ca46eb82b3055236e46ce86330b6a168c7f34fe186123e9c1ca8f831aa13f763198b689fab14845a946a58d4a09627dec05301060ac41348d7903b20a9481283f49f73014c7c64fa98cd6375a7c3c0531ae93e1621980531fe53dd602983ca803f007c6d7443d9f1a412c7eb41a980a60ac41348d7d03c60a8c0af8d68803f06a422a8f75056a0ae41578293019202ec269818d003e01e43108f851e3a101c1bd8fa91f6e014c2dc85691f0e10f46bb4f8780a6110480a8f869f6f03640678cf69f0f014c7c34fa9831a01e40298bc71b16033c01a84411ab53e1615a82b9055e0a4c06480531b1a36746bc80d9087913fe06c84410ade246221ec1df0b7215a41fa84ff16d106a67ba82bb0526032405d84d30c4206a46db8db91b76100c203840906f61e0a0d4cf7505720abc14980c90176134c0c680790c4206a47c28403080e10241bd906908793e4e37f8458887b063403c843d1b3e372c06c8441123110f60c6807900a6036c21b8783087a35da7c2c0531ba635e406d843703be35d683483f48d4b168c12f42fb810609a401186a48353134c0c680790c420bec0d48085089e009420346a58c4e020c13282690196078c6ba4651893a051409e41c180a61a920d4c4d3031a01e417d8d411b1607040d442fb9ba610dc0b6401f9b5e058c0b2807900a6007c32884551eea0a4c15782bb056a1fb46c382fb1b32033c01a826f1fea0232686c0250195194600f80790c4a18846868085089e100c203840906f60e1c21780871eea0a4c15d87ed0ca236da686c4d31b55007e269862106363434011801f004a030406182691fa93e066ec807908663e046c8829d20413e066ec843300f2020c1328fb9059a36827bac4d31b56370622785bc9b6b0aec2de4d0d89a60c6c6868d8b1a8237226bac0e90521350604182b504d200bc310844f080d343618d84d302c6059403c80a700a6188422081a903821154079844b12f636345e380850806033c01a80cb0812023c1498ff4838311042698079014e1894310816d010a113c2018407081200bc1bd8387085e0704072878301960ad46c7416d80a636346e9808305620ad406d816c83531104269807900a618840d48455089625ec6c68d45178e021420180d7006a10248088a8b852616f24bdc44b116b0ad42de41a98882134c03c80a70c4a18840d48085089e100c2038409005e0dec1c3842f010e07043c18bc7056a09a23c1c0790ca3036c7d441c185260a64065826901ce360a0d4c0531aa2363406b808305620ad40b6c2691af2078c1518d6502bf02b401b8d40814f0314063905f02be033c06d80a719da34e478e85bd20a5029e0af80db019e031c062862112f606640cd80a7207607042de816d035236f46ea8de1063619420d4c16d0382057c06780db018e029c81d897b0332188445a8b4516961e0c31981a88f07070431088b5018a031c2de897b032e348c3c184a3166d22d60b680c5018e057c06d80a70b7a0704067903b12f6066c0cc81970c4217542ef831b1a2e37046dc859d203d05b606280c702da16f40e0897b033606640cb907d0c42361c6888d911b2a18cc3c1901d18d11e0e4bd819b032e17542ef84b08383057c06780db018e029c81d897b033606640cb816d20fa03142ea85df1b6e362c686831b0b7a37440e08dd50c6612c42518b3c8383029c4bd819b018a031c0b6815f019e036c2de8dd120fa362c0cc8db70636065c68685e10baa16740a588b503823dd458340a792f6066c0cc819702be036c067816d20fa18842ea85df096e) (ReplayFast.packedGroup 6 0x11242288ddc8fdb014c31083c92156115a160c18b003e01e431087ed010a11342018407081200bc1c38d6b203235041348267055209ac8298dd11b36370c21c803920763f2c1605053888610d46e38d190dca00e483a8090a0330214310844d014e1454201832b0c4e188c6c58443086a36546c78f1d1b823c3c2328cf5055e35141ba81791b060d5c4a44d6b8c42029c2268519093a0214203838706f60094017832b00a635ac1588d4104d20d0415480ad0cde19cc39e87310cb21bbc3728fd520a635da7eac053079135ae310844d010a101c1bd80531b16407437787310ce602b41498dc120311fb600f8fd51ef235ac153818b003e01e402980ad0cde19cc39e87310dfe1bbc3f6907d1b1a362c82dd07d00a618841c0901d0892363c81cc45d21560f2280ec0a700a618846b247ed9ad60a9c0c5801f203a0d0c3f6818b00f235dc1538053015a40e40609053810619cc39886a30cde1cf43588659054e029c0298d9b058209ac133802b03b2078c10c8d6305f20bf43438d1b028a04ea160c2a7058140e6041826504d619bc39e86b1054e0b046cd47ed81060a9c03c818b00a602b433987310d461bbc337873d0cb2029c1ec8d79204a086c10f81d90022000c17c82fd04d20f440318d1d018212743f643d980f2014c05686730e621bbc053862107020f6467880c91acb146424e83c899e3020c337873d0cb2014c13481e3212635621ecc3810106014c05686730e621bbc05386210ae20f4424e8519019209a40ec83f48687020c03c8053015a0aa413d827f04ca09a413581d906863724338873f0c9219bc39e866300f2014c6b18cff006e0f621a1c07900a602b4338873f0c9219bc39e866319e200dc6ad8d7919e60e041a14d5b80a6356a678c6710e7e1924337873d0cc601e40298d6519e20e0401a83438686023280ec2a700f2062c02980ad0ce61cc43778d8d1ada362c805c0a700a618841c0857107a23e1424e8d8f089214626b5c01f1faa375c7bc8d9501060ac41958341031601e402980ad0cde19cc39e87310cb21bbc6e883810106029c02986210792019c24e8035006e14646838d6b0192402a80dc6730e621a8c337873d0cb2365404182b11b020cac1a080a700a642c415481db0d0e09a410c8145004600ac17c82fd0276348a7eac4511faa405615c85bc9fab376c7ee8ffd1fa93e7617e8f9c9ffb3fac6e48d8b086625ec6e54feb887610d46c6897b1ba53f7614c82a31add3f56228818b00f2014c05686730e621bbc3518fd51b163f7415a90b49fbb014c6bb8d8b01060ad47fe4fd58c42029c2288519093a014c7de838107913ef66c6897b02d9376e22890809ab715c41fa4d4d9a9a01e40c5831b1ab5353606780db1a99356e6f082a11b9a110c48c8d0d96d216b45b14bc7881211623f6c14502811e0e2b58b5c8b6b35f46f085dd0baa373422dc57d07d315c45ae427f855209fa00fc01f1b5d0f66808808d07d20d0e0b08012803f007c05385b507b21e0c1a1845b01ae033c06d87ed056e3c4c052445b87b2007c2da8783068636cc15080852132063403c80530c4202b433786730e7a1cc433186ff0dde34340528d991b6e116c6dd8bc70fd91b5613786d49a1b007c84c8079031a0f642da8783068636cc1508053015a19cc39886ef0cde1cf437f80a7055619ac6868dad014e19ac3128623202a3f5422dc08500a6116a686c0a7055619ac03c818d0542058c6d682ab00a602b4337873d0d26029c6868053015a19bc39e86ff0ce61cc4377808508b7188422e845909ea10241e4837b08090d0e0c6807906360d0c1558fbd06860aac22d434380be02140538343019a036406780db0196346422386331b3e356c06d80a7010a017c06680cb088e372c06c8d9f1b8b15ac11d8dda9ab717742ea8b61047615ca1a1c29f0686116e7ee9099053e014c05686730e621bbc337873d0dfe198c6e88da31ab6116c5b44d5b810a188468c8ddd178f09bc22386d58cf640421a1cfdd014e19ac84c8053015a19d439386d50ce61cc4377866f0e7a1bfc32c805f1ba2377422d834305f224642b4823103c2424c6b5478387b216d400f8bc70f06356c06c80cf01b61fb41568dc49ab7007c2da83d9178e1e0c04286210192101c1bd82932132063403c8053015a19cc39886ef20b6007c6d980531b6e3fac6b94bc78b6a029c5e38d5b01ae036406780db0fda3714789c66b1f4e354a6adc3d9003e2f1c6ad8f13213201e40c68db30542014c05686730e621a8c56680a31ae53c4e0518db69ab7007c84c8079031a0f645e38db30542014c05686730e621a8c377866f0e7a1bfc2ea85b50bba15f405386250c4619ac6ad90151e262d8480d8fd59b6e3e9c6a785371fa9406e2b8909d1ae63e9c6a14f1380f206341508053015a058c7898d70a02b116c6d44d5b9ab6372a789c66f0e7a1a4c0538f131a1b36dc6868fa70a42353a789c6770e3a1ca41508f129b130be41a9466b810a18843354d5b8542029c0298d7b1b76077c2b8835305f20882686cdb7069e3e9c1aa81bb1a9d2f1e00f83d90f070c6c7ee8db28cd7111c07a8d0d080d116e02980850c4213f427c83c908ae0dec204840487b316d400f9099031a01e405385d50bbe19ac6d983d920fa362c6c382b706a60d3c052901d05f20c241aa8fa71a2212dc6a280f9094e)))) (q (q (q (ReplayFast.packedGroup 6 0xaac0538621003e059c28a901f20fa146424e803300f210d42de8db307b236e46c68fa706a60a846a882f90612060c8248d1c87b3014c0b3801f0c42029c28c849d0a2a146c21a83d8928715a4805415d82ce00cc00f8079014e014c8408db308863e5c8138fdb0dde1cc433980ad030605741608d511a960ab478942c18c423c3c7d38dba82bb059c8408db3088601e40538f97204e014c00f8fdb0dde1cc433980ad02ba05940c186eb0e7a198c1f382c10d4a00d404783eb12853f6e2218621014e146424e80531fb60dec1c09039204a0f3a81cc621205f0214203502785260a8415283411ada35ec04180f5203b3df40654fdb888640727cbc03302ce42046d984430c42007c05385150a36146424e807900a63e5c1fe90270ae23f6c6b982a11f4e02b40c18d42a04f014c0b3801f0c42029c28c849d0a2a146c840900d1b653f6e31090250ae202142038d6d005e3f6a806c44320170d0c1e743fd8886188433786730e7a1cc437f86ef08ae0f241e7840906f60ff48124f9782ce42046d984430c42007c05385150a36146424e805307b30e041e483438dd61cf437f845c82cf36a400f84491b5a00cc00f84511b661134218807900a60d0c150816707b202946dc859d16c60594056866f0e7a1bfc20684588ccb19cc39886ef0cde1cf437f80530cc9059e00f844d1b56059c00f84511b660d0c6c4c59d16c5059e1ec801f089a032401980a702c6059c6c48db906a60d3c7d382f906120d546a88f971a3936262188079003e11446d983430542014c0b280ad0ce61cc4377866f0e7a1bfc332c621070240e21ecc01f068611341ec8dab003e11442ea85dd0afa36cc2ce902716b90f66019801f08a236cc1a182a1089a10c40648079014e014c0b280ad0ce61cc437786a31ae2077c2b88f85044236246dc4343803e1144019834307b241f40528d8687b3007c2288449068636cc2268431019202f40ac85dd0baa15f4332826504d60f640b28b259a1a2d7a1ecc70100f2014c1ec8fe71b391c0614d82a51add199602980611b0635b42b8900c86871934019801f08a236cc2268449086201e402985dd0baa15f43328b25010e0d0c13f8d871ada3e9c152900b207e19521a1c03319f60d0c7d3818319dd021e3128087081e10ac3804b25a04a2d7a380cb27165a16b45924665803e10c403c816502c61994054834304fe36121a1c01f08a236cc226843119ea0d0c6794665803e11446d9844d086236346bc8343854a0d0a054c0350702103c04786670cca1cc439f86ef0e021fb2019c01f0c4200cc06b80db0152372c7878d4e9fab0bf468cc59d15092c5e2248dca8153007c01980d7019e036c6e2807f01b21aa4352831b019a029c03086210bba17540548f8721020b0468c857d1e3a100c6bd841f0ae20f7458b4f8780be0aac06540a9803e11340544dc58c42340c7878cee858318842ee85d5210215f41608f0f1aa2355c6a1859d07d10b066e98ddd0b3a0b02354c6211a8e3c3c6cf46a58c42116c7878d4504fe33ba22dcd0304fe363a12ecd9504fe341a054c03301b6033c06c80a9003e014c22484511ad6374c6cf8d03070209fc6c7831b0b3a0b0412e873f0dda37141e5425d8d0a1aac37b825c858317742ea845b1af500ce00f80a70c4e18841608253053e0c6c019844d0a2a3f5481786a5203e366c354903b202a3e1c043826f1ba216bc14689ac8d5310e480a8dd08d4b0214310801f089a101c1c38dc300f235dc0ef803900a6019c32c873d0d521a92829c5a304b140be7ea801f00660b0421a8fef810a188422680a70a2a100c18d8dad08ca2c627eac621003e029c019844d0a2a146c28c849d010a101c1c3837b08061024160829f031601e402980ad0cde19cc39e87310cc61bfc3778fd51b8600e47f78d77203e366c22b903b04de024280fc0850c42101c1c3802508060aac33580cb01ce3c627f7c033010a188400f844d080e0e1c0538515080610241bd8519093a0b0414f80790316014c056866f0e7a1bfc33987310dde3f546e180390ce21cfc32486630a36077c009816108ae40ba019c01f006607046e482c100660c6c1f68b629f0f0cac31386210c46372c6cd8f0f1a9e0dd41ab8b068383188405384310a2a146c0c58053087610d47bc8dd31e1e1d146a882af029a36741ab806b1fde06f2019c2c1053e062c03c8053015a19c439f86850d561bdc01981c104ba37220e0c033003e07046e890151f0d3f2e15585bc9f0f007c0e082c1053e01e40c58d7703be3e1c6e841c188a23742019c2c1053e01e40c58053015a19cc39886ef0ce21cfc18d801f014e188401981c10a3212741e486ab00f200442cb825e83830b0414f80790316014c05686710e7e1a1435586f700660974337873d0dfe196418d801f0892374c0e0901f04bd35960298501800a019a12ec31b053e062c03c85008067007c12e80331bae1f5e228901484bb3f2c6d5403385820a7c03c818b00a602b433987310dde19c439f86ab0d0a19bc39e86ff0cb20c6c00f80a70c420fbc6b287ed079210241f5840f093a00cc3eb825d0a3209ac05b8451013a341a7e5c2c1053e01e40c58053015a19cc39886ef0ce21cfc35586850cde1cf437f831b003e0fbc6b280a700a618843f683c907d6127412f851903be11446c04d65814e014c3108d651ad7) (ReplayFast.packedGroup 6 0x18637a816b1ae601840538621122a146428a9081093a146c6db834306b1245600f807908a211346db8db31b7215c41c08f850a0e1bb43f6c73f0ded05ae0b586f5886210d421c90811ba105ae030816b21020d0437a478581060aa406546f58c42029c28c849d210201e40c58053015a19cc39886ef06b219c439f86f70cde1cf437f86590a2a146c6e8845708121bd46e48701810a100a37ac01f00f23594207902b19fe09fc6c5435980a606a20b5c18b00c2007c03c805308a211341a080ad0cde19c4339873d0e7e1cc437f86f70dde05ac6bb8d791b020e0437a87ec82d701e40c58053015a19c439f86f70d5619bc39e86590baa11442ee857d089a030c00f83591b9205ac6b283f086b301e40c58053015a19cc39886ef0ce21cfc342866f0e7a196400f80a70c420d6418d816f168603dc007800101f215c41e480650ca2348a1acc0790316014c0568fe12035018603083591b6d10de21b8dcc86b30d64030801f21020fba296c053015a19bc39e865900ce000c1fa435980c20d646db4507a0560fc46c3840f04fe33ea1acc061003e014c1ac8406881718cc2834407803e0fbe3108dcd1ba20f1e3198c9e86b3062c21880c9017a01e42278dc91aee0a8c056866f0ce21cf439f86630d0a1aac37b816b07e200141f78d8b04fe099467f826b012105ae15180b7017a01e4204840b081e370c67f827f0096362c83d809c80c3007c03c80530c4217742ea843500c242041a0857d02d636f46b98db3031a15c40568c970cde19cc39e87310dfe1bbc22e84fb035105ae0309081068210d400f807902b2029c02986210bc217540c580ad0ce219cc33a873f0e621c9c34286ef0e3606a424e816b01e20f1c0428407004a00b406582a906b226721e3c6730e621bbc338873f0dee17542ee857d086a007c03c83c71eea14b4812857107e21bd6815840f0cdb35b413f8cf28a5b12846f043c78c420e041e38dd51bae18cc64b416b80a610d484086730e621bbc0d486710e7e1a14337873d0dfe19640c585d50bba15f4310838302d602145e3840282d7115431186250a6e10d40b58f750ae235f484e8d428707115431186250a6e007c3108de11aae406c290838282d7007c03c80530c4200140078381078e01940b58d51035e32120d4c3c9079e0dec1c09039204a375a030c435003e01e402986210bba17540308dbd1ae606340d48db3068215f42b880ad192e19bc339873d0e621bfc377845d09f60f3a0d4c0c9086a007c03c8053089e36e41c081a907fb412c7c241a98dda1bbc39f87310dee19cc1f880ad081e0a740aeccfb04fe361a030c43508aa01e4029818b00c20d0422980ad02ba12740d480c3014e17842ea80fb06b30c440a141a980f2062c02980ad0cea1c9c38d86710e7e1a1406480bd003e05644ce8f7f035209a425381d91ab6343a0aec6730e621bbc338873f0d0a19bc39e86ff0cb2062c05b80bd086a007c03c80a700a618841e483cf06f60014007840500ca05bc0b58409028a0c6c22b901b0a3606bc2b881cf1a8501860c5843500f2014c0ae8061015a0a8c2508d7c82cf17842ea831102810576227818b019202f421a807900a60574056829f05463ef46b6838104fe09941e48cf304d61bd4207866d2021057602986710ce61cfc39886850dde00cc1e44061889e032421a86710ce61cfc39886850dde00cc8258f748067062c00f8079001e0e040b7831b1f79007e053801f0066018406680d701b2033c06d86650d5237141568fa700fe354c224901c80c3007c0ae80610e020adc82880a480c305741fe8621003e029c0b385150066018415582c10e020d4c184852d01ea1e140ab8f870eaa058c3a7415d922a1c041ac870107fa0574310801f014e059c28c80330bc217541608707055a03d41a98f7d062a032c09a807f1a9e33fc0a681790e9d24560b38db31b6a1c021fec455003e029c0b383fd0e02028c383c6210a2a18943118fa70a751c060ae80331b6d14060568d3d02510ff6019816702ba36d46db415d803e188405381670a321274019807900a605741fe8501202a36cc05284431b32199414d8183029a02b433786730e7a1cc432c86ef00ca00141e4450187fa05740b38033003e01e402985011b66110c7ed87010dde1cc433980ad0306028c332c6210cc914060b3815d07fa2a2c280843b003e188405385150066189c2de80bb05760ad46dd8d991b72361c78e8f0f080633ec1468d4b08ca05e413789148a030ff400f8621014e059c28c849d00f2014c38380ad0cde19cc39e87310cb21bbc28083c88e0f00cc00f8621030616f415d86659b763c3c6a543fd82ba188400f80a702ce145428d8519093a00cc03c8053086a0ff483e90151b6602946c382a108ba1c0c38387310dae1bbc33c83cf015a059468643fd886a0574310801f014e059c28a851b0a321274019807900a60f646d987011e260594056866507f93c4e686900c87b310d402985bd05260aec15a8d871ae6077c1ec83c906f60e0481c8db887b31bcc38e86a720d2086a0aec621003e029c0b385150a3200cc03c80530baa177c0ae901f05560f641608fcb1b663de47cb82a1206202b48058f131b7140c60ac81832062352c813c30906a5402e1c0849d00a619cc39890889f2f41f431085190baa177c6c38f1386a60c2425943d982ba)) (q (ReplayFast.packedGroup 6 0x19c439f86ab0d0a007c310833f06362d140b7800d20a50cfe0548061055641f400f80a70c42406c6c786330cd6326c2ca8d8c82b71884227844b1ba636ec1a18d8e81530184155805f003e01e405386210a0e0cfc0c590311f4e03c441680cb00fe02143e88db719f636e40ad80a8867f0cfc03080a705560d4c18482f91f4e141c83e87070de90cfe28380610a0a0cfc80a83831b6d0d661ac8db8870741f400f80a70c42373428a8dd1203e362c18d8b450b3a372219fc07900a60184282833f015a33e41c18db68a0b141c030907d003e01e405380530c42141464381b7015a19c439f86f70cfe361c6d98dbd133a145480f8db88cff19cc39886ef0ce21cfc37b868500c241f400f8079014e014c3108cfd0a32145424e901f07922c4c007867e99fb007c03c8de11b2235344ce8dd48a0b141c030907d003e01e4029862119f206dc05686710e7e1bdc1c18d871b6626746dc808519f90e0e2838061055641f402f801f02b2029c310838301e2032c3e888370c66421a1c1c6750e4e1c6c279806120fa007c31083830c662d2c282831b0a42351267cc507190f3f2c0304c5f87360f7a283c5071b51245668d8f831a9d1c1e03c80531b0a0a8405686730e6219f468a9073028e3522283c50700c2029c155835306120be41a7835506563e9c818907d003e01e4029862118be36cc48a8daf089a1c1c15080ad0cde19c4339873d0e7e1cc434986f70dde19f4096849d0a22146c4ce8d511a3a051c0de499d870240aa096c3c9001e0e040968d1c922b007c03c80530baa177c2798915096e0a8405686730e621bbc79486211339317e2288daf0bbe141c03080a705560d4c18485d508a212dc22a8fa70c46189429b832b206241f400f807900a6188448a8c5f015a339c12b8c9b190e13ec6314ce78c422d2c59f84fb166d317e227850700c2029c155835306120cac7d3903100a619cc398867d18be354468e814701f2129c0944c5f8ce61cc4377806105560ff248ac5df0baa12dc22a86230c4a14dc3108d451a2214842538c5e8a0f141c6db806120fa141c00f86211b16191e18d8b468a0f141c0c58da48a0f018483e8647036e007c03c8053015a2454338873f0dee339c6de8db3089a36e41c0850699cf018483e8647036e01e402980ad0ce21cfc342866f0e7a196448a801f178e0c6c642c16f0002019a5e3d07d1b221134589c6730e621bbc337873d0dfe41f482d8d8c922b191c48a8da4933b318c1e785ad18d1245603c8053015a19c439f86850cde1cf432c845509e6114c05e801f0c42245418d8b4b20122c4c0b786331b8e03dc000838700ca10140a2804f074e046248ac45520420182323c06120fa007c3108451089e20b43238db71b160d0c6e4482d831606346de464780f2014c32380ad0e0e0a7c6d247078c9a0182323c44f00c20aac0b5d04b006719cc39886ef0ce21cfc3428f851eea00cc6dc4061814e01840b584310c8e42041568db30886372c3358f788c8f10c422a84350e0e10da0b5c061055a029c7be801f0c4205ac323882d1af603d43359081019635e46d98083105e16746b6482d9b52191c0b58061055a029c7be801f0c4217742ea90811b6615f42b88dad105a03d4065464782d601840538fa7003e1894310862308aa1c1c29b86471a8635f42908c888c8f3e9c11082ad0c8e1bd62de8db282d705ac6d446478d0e115405382ad06a60be47d386250c4614dc3238dae8d0f3e9c6a4464780f2014c152801f0c4214846468c870b5a0fba0b5c0611f4e05ac0c18d4882d705ac6d98d71014e0184156835305f201e402982a50ae20fba0b5c44b02d636b21f7cce7015905ae0308fa708a208840b58da8844306340c18d5482d705ac6b841b9853a3e320b5c061089e0ab403c816b053a412c6d583811f0a007c03c86ed0e7e1bdc1f8840f1b0a09fc67c416b814e0ab41a982f900a602b433987310dde1a8c0b58f75002208820b5c2ad209501860b5801f00c242040dc8db686b318840418647105d06e66d98d730c4217742ea835880c301840b58dbb1ae6007c31085dd0baa112c6db857d080e36ca0b5c061003e05ac21881b921020fbc32ec6210862029c28a801f1ef2372c04284031e1e119432e895687df188421880a70a2a007c0ac84431ef2377404284030cd611941549087162506e60dc90991bc2110c1f741b9886242020b5c16b00c21bd40c5807900a6029c8408341015a19cc39886ef03523f6c337873d0d26196431085150a36372c7878d4f029a06e434381791ac63e8467f41a98c42029c28c849d00a606a46e846f5803e18842ee85d5089211446b58b171af60d662be840682d7018400f80a70c4205ac84083591afa35ec6c0863301ea2d2c41a883701960c6c8424359831601e4029816b21020d040568341003e18842ee85d50afa0fbc1ac84078ae232521acc6710e7e1aac00f80790c42406c18d81df20a62d120b5c06102d60d04203818b00f2014c05686750e4e1c6c00f85dd0baa15f41ac8d7d1b02102e250840a86b3062c03c8053015a19cc39886a3019202f400f862106b215c45a18c9706360ce43198d911ff608821acc18b00f2014c056801f0c4237846ee901b088e3ea41a1c31b0b362d120b5c0c90316018403c8053089e112c6e98d7b1b960e0415180ad0ce61cc4377904b0795) (ReplayFast.packedGroup 6 0x1ac002806120aa367a035c0611b3601846cc818b00f2014c1ec8da3054e02b433987310dde001400f806b20fa04b2035cda31b3e01ac2248fda87b301846cd80611b32062c0028d9f12f604b60968d82800b00142188435087237446da83d887ef0c6c17e8a7c87b310d421c8dd1086216f415a8d8b003e0f1e31086471b6d0b167f383f504d61bea12bc333058906de03c8053015a19cc39886a3003e3e2410c82f90d6902a61e38da0800b36a4030801f0bba175400280a9014a0ff20b6c57d02b502a600280a9003e029c029862102da20b46d985190a2a056c24e851b128505b6002816d20fa06dc00f80a900f2014c31080ad0cde19c439e873f0dfe1bdc12b8db31b0e267441884590cf636e212bc00502da41f40db807900a602b4338873f0d0a19bc39e86ff0cb2007c05480a707b20c6c12b43d98c42365464f845d0c66146c28a8d9082db001400f85dd0baa0ff2035c5d50bba15f43108d991ade368c6d080338c6615c464b4005815236d40549015014e1884002818b105a146424e83d8800b02a40308079014e014c01990a9015a19bc33886730e7a1cfc39886590d0a1bbc3518257063635cc2968f8d00ce01ac2b482f9000a05142e083c90182127409281411a2d04b603c805300c242a405686730e621bbc338873f0d0a19bc39e865904a6007c053862120fe1f3c0b780f7001e000407c83c900ca1944689403380c204b40198fdd052e35ca019c0a900f2014c056816b1a820ad485a803282d701e46b690690a5904b60308d991b0635040b640a980c2007c31080a920fa04b4052816b031620b46d98d87089a0d666dc859d193105ae00f8061015241f409680a5036e01e40298621015a19cc39886ef02d636cc2cb8c9884af007c03c8053190905ae3108d871b2a327c64c86330b5a36447c2844d1b1904b605480c9014e1144096882d204e3f62096c44f08a202a483e80c900c2007c05380530c4217542ef816b06a60be418484b706b204b414a843718c6095c59b412d80f2014c05686730e621bbc33e812d1b5e0fdc83144379b42129c68943599b22363468883811f86129c3419083079105ae22780c900c201e40298359089e02a483e80c900c201e40298d871b060a640b540a9803e17742ea80a907fb15f40afcdb302b7188464f8c990b5a3252055cd990b62368a054c0c900c2029c0298451015202ac0c6882d1afa36841a7835306aa0be40ad843d1b21056e06480bd04d209940ec826b1e6502a622880c900c201e4053805302b60d4c17c80a91afa368414b80ad202e057a054c0610152094c1fe904d053a35ba1fec0a9014e03240ad835305f2113c03c8053015a19cc39886a307ee3ee46bc43f780f2014c05686730e621bbc1fe40a98192056c22780bd00c201e402980a904d2078c0af83f7052e35e46ac803700ce196439e86eb07f90fde064806100a636746ae8381006e019c32c873d0dd612841e4415f819202f4053834f06aa02a4132826b00a602b433987310d463e2405380c906a60be405e8fe91add02a66c18d6d052e02a20adc44f019202f4030807900a610dc0ad826903c605b46b98d991ac20a5c0af416d88aa018400f807900a63f740b680ad070219c439f86f707ee16841f84437889e0324030807900a60d66854816b82d602b20adc0c900c201e46c18d871ada0a64054d04b0a5901860538061055602a4218815b06b216f484c83838cba37321acc15b08620aac21d8441058219ac8408f78858318846ec8dd3203e14520adc4310c4210d421984370a2a407c6e440a980c20aac05380a902b6062c8188fa7058220b20adc0a900c20aac83e805f003e01e405380530c42056c1ac8fa7069e0d4c1aa82f9061214142de8db30a0e0a8405686730e6219f41c180f50cd6032c03f882f0b3a1dcc6a881791a01141e0538d8f1a8a344407a814701f2032c7df807f02f233d2282c07900a6362c28282a1015a19cc398867d12290e0e0298d531f06347a1acc15b01520184155907d00be007c053867f0b7a0d641c185070e0d0d666dd8db301ea19ac1ac80ca8a0f188428347078c4236546c38d8f0c6603d441b80ca8cff2c5c6c585051b6e37342d8c621063618cc5a545059ba20cfe2258dca82b70184155801f00f2029c310815b06560d4c17c8309067e42046d9867f01f214146d785191f2e1274150864e867f056c03080a705560d4c18482f91f4e02a483e801f00f2014c19f8db30cfe14146d78449089a363c6e982a10b6114162ea85df09e612dc282467f82b6018405382ab06a60c24054907d003e01e40298d1f1a2219ac1508d1d0b6302b44ce87ed0ce1141603c862101f2129c6318c690b62193a19fc0790c4a18842ea86230bbe114422583430a6e12dc6c78d1f19ce03e42538c6304ae193a0adc0a900c20aac83e801f00f2029c029815b0b7a06dc05686710e7e1bdc282867f00f2014c030907d055602a40ad85bd036e02b402f801f014e188419f850786362d2c3e88633019603d46ee415b8152018483e807900a6056c1a181b7015a141c6dd84491b79141e338873f0dee02a41a1806120fa007c03c8bc719fa11242268d6b133a374a1a1c451089637620adc0a900c20aac83e801f00f2029c029815b036e02b4338873f0dee0d0c282cd871b7636cc335899d1b710d0e03c8053015a))) (q (q (ReplayFast.packedGroup 6 0x34ac6c58d8f1b22351426985210942140a0b5c3150e49029e0b58d228003029c0008d2e82db34ac2cd817282d7167468840a7814e3e42066cd950ae235b2055c63305fa2baa054c2a31ad901ae17e8fcc80c33eac32c401f88964202002c18f032634840bb8d3a8003029c00080cd01b2036c002801f1f6e367c03f80a30576112c80e401f800a000406b8686800b000406d80d901ae007c002806b00c21aa40558da080c301ac053801f0002036406780db000a018431085dd0baa02a4155866b02d636cc6dc8db70b3a08ec6df85730ad6324a0b5c0a7003e000406c80cf01b6001403080a9055619ac03580cd0c420c6c5a287d11f0e11240b585b1214d05ae00f8005015218842e685dd0baa188c119823b0ac2378c2b9861916822d0c2c08b48815301ac053801f0002036406780db000a018431080a919f636cc78e8358825b35cc6d986210bba17542be8db70ae2324a054c01f00d60c6c002862116962d142ee85d50afa2d0c2d68db280d7007c00080d901b6001406b862100d61aa46cc80a91b4501ae053801f0002036406780db000a018406b85dd0baa0974352806b00be41f41558d910cd61c1c33f823b1b2615cc2b5894680d70004067800504ba007c00285dd0baa05b2030c6210bba17546cf8dbb1bba116c18d85b1168a2d2c6ec859d0b5a374c5a1844d058215f2002c00101b2007c3138623000a112c8408d99058a029c002844b2102000406d80d900d6366418d801f0c4203347db807f0f9e032c15c82b0800b000406d8dac8003018400280a3000a00042188db4800b0004030801f0c4e1884311812d038242640b581b7000a0c6c5a28b4b0b5e378478783751aae0d5c57f40058002070484c80051b6606a46de41c18002070415c84310b7907060e08db7003e018417dc6270c460ac4162c371054d0ac62f085d50621095e0e6853483830ac412b812d000210c4002801f014e188421d8441038236f46dc85150cca021478e840308ca33ec0bc895683830004220843b000a018400f831b058a3fbc0e042c584a6189c3108dd51e3a0a34682826f134d0ac609680051b76372c0008005087611046e98fef1bb1095e0308d99025a095c6cd42a78d6a19a212bc001000a018421d84411b3a3fbc6d0412d8002001409690991b66110c1c141b7800242640028ddd1bb206a6221865c82d73f7c6d1412d800203dc6c38d8b08823fac80c8d9081ef10c445a406b9b3e360c15a82fa8003018400080a300020aec00280a706a601ac07b8295025a1d1417c80791af60c2480a8d1f067e0d0c07c81891f9904b603580f7052a029c00082bb06a60be4002807900a63e34353871d0cee02b40c683430b7903de035800500020aec82a80a706a60be41a7835500a6363c04182b11f2a09a46bd826b03b20a5c7994001803e04b41e3812d01ee00140db807900a601ac030800120fa191405686710e7e1bdc337873d0cc6007c310816b1b7636cc4ce8db9010a3c7422386d519f505ae096801f063618845a3412d8c9a000207bc005036e01e4029806b00c2000483e8645015a19c439f86ab0d0a0ae407b812d1b76112c2e08569123236da096c2b9000a007c03c862106361f440b7800d04b209ac137826d0e8a340c6b39015009a02dc04c40f7857241f46c7844b0b8215a448c8d8a800300140db806b00f2014c0b58341015a19bc33886730e7a1cfc39886590d621a1435586a3025a06a46db801f000a094c33f8341036e01e4310831b168a05bc006825904de40ec0008fa31b01000600281b700f2007c18d816f000203dc31087cf1696029c0298f8d1fee018c17c8257028a04ec37841a9825a36dc0968d77025a00140db807900a605ac1a080ad0cde1cf4358806b003e188415381a91ba2327c12bc6210b5a095c5a242a7825a362a0d4c083015a19bc39e86b107de0fd417c81d90d6a099c13582be825b00140db807900a605ac1a080ad0ce61cc435186710e7e1aac342866f0e7a1964035801f07b204b40d4831b1ae62b346d941a98baa17742be801f00f218845a28b4b0fa205bc5a1800d0b5a0964372826b04de013c3298d06825b05ac1a08005036e01ac03c8053025a35cc6c38db3010615c4162412d803e00140b581b700f2014c1a080ad0cea1c9c38d86730e621bbc0968d811ada06a47ed840b1af906a60648cf0825b007c030800502d60f642ea85dd0afa06dc03c8053068202b433987310d46029c09683fd05f602d42ea85dd0afa007c0ad801f000a0f6403c8053015a19cc39886ef0ce21cfc37b866f0e7a1964035862103521b946f0821309fe375c6f1838107a60a9a1fec6211b2a401c2b88b430672325a096c01f000a05ac1ec85d50bba15f40db807900a60d0405686710e7e1bdc03580bd0192112422383fd04d204b413243fd9b2a33f42b8894687b317542ee857d0c4235ec2038ddc82d700140b581b78316060c332882c82d705ac0db8061215201ac00f807900a6188405686710e7e1a1435583d91ae60c6c3e8816f001a0964135826f04da3e6c67943d98ce61cc4351844b00a641aa0dbc061000a007c31386210bc217543118dbb06360c441b886b515fd05ae0db844b12f62a2c6c3818b02d50a9e1f8840908dd06de03580051af6363c6dd82a301060ad41348265031604b60ec826b036d01ae030806b0146) (ReplayFast.packedGroup 6 0x31405c816d006601ac12280a904c905762ea80050c4e17843118197034a0c441b981c1054d033618c8d1d05fa2ba2053c2fd014e0c6c68840ab819a0c6c68c40878002335c18d816e80d706a46c840059a5e01ac129808702ba09ec6b0803b1ae6015c00290611b6636e403c834101060aa413481d91b6e0e042b880ab1a2e03e40c480130c921cfc33886ed015a3fb406a80d10cca36f2055c5d5000233740358083055209a401580230bc20bfa043c18b00f200140358083055209a4011827f0c4a17842ee85d50afa05a418c80ab058210ac0438d791a3a375c81282fd15ce168455a40878c4a09fc21580830552099413582690baa17742be900103b2094c0b281671ae2189421582fd1a3e33ac68d840f010e15c419c8c2882cf09fc129816704ba19b40c98d7a82cf18840b38ace84bb15c46e58cff0327103c55b85ad1575059e57383eb1569059603c8d231bba09748588dd101f20ae2055c5e10baa01e40c58169063200142ee857d02ca35e468e8dd7204a02ac6ea416580d6020c1548269004609ec13f826504d6001403c818b02ca175412281690bc20c64054c0a902ce0b12054c5d50bba15f431080a91b0235dc6be8d7f09a615ac56740a98bbe175425b862101522b3c5618dcf1efe3742054c4d31bc2373c05441659ef240040008ce102ca0b0401941698baa00147bc900100d6020c15482690056008c132826b04fe09ec2f081690582064c17fc31102a204ea160c0f505571124065416980d6020c154816904d100ce2ea85dd0afa00043108cd519d2337c788803319c900160358083055209a413f86250bc217542ef801f08560aac22880051a7634d46988d371a5234e46768169081e0c6468484b705fa129c556400580d60aac228862504fe007c2158083055209a412986210baa177c0028db91b7605746de8db702d2103c2698d17096e129c60642ab855216f2002c079000a007c0358083055209a413f82531bb63ff40b482ab1af234746e48dd31a02375415182fd01f2129c06a864e8557376c2ea85e10632400403c827f003e020c154826903b20994135827b055603e416084d3058b0b3415342c19bb237346b48d0505730e0401d840f01aa024400982b185fe199a155c625085618841ca8d1f19d6103c58f8c1306722aba0c9c00102ca33820b4c02b004617842ea85df062212b40a14165800233546718cd319960a8c01d840f01aa04b67fa809080d717742ea806b000a411c0c58db91ae6361c6d9859d0afa36dc096857102ca2d72002c1691a62376c00241699bb620b20b3c4d3072a0bf46be406b9b4a175403585dd0afa05a482385e102ce0c6418d81931af234746eb902505fa2a0a0c9c16900d6411c2f085d502ce0c6418d816f032617542ee857d1ae2029e17e8d1b1a46029c1f441938baa17742be8a85150616746c08dd10ade09146f1416f800233546668fd519d105b60c982aa82d301ac2f085d502ce0c646c38d8d1ada344417e80cd9b2a17742ea8d8b0afa0334054c59515cd01ae035816d1a6d01ae0b3816f0bc2175418c80a91fa636942ef85d51bb612dc840801f063601ac158839502d235e46e48dd505fa129c53d42b18c420a9c53e8b370572072445781251a2905a62ef85d5096e0e542698d7d1b9a0bf42528a7a80d7177c2ea84b70862400431286230a6e0ae41ca816901f235e46e48dd5056201aa15cc62114fa339c6be82fd1a4105a621884d3072a35f46aa834301f20bf406f8a7f015a19c4339873f0e621a1433e8169035e049a155c5e10baa0c64000862119aa333466e8f1107ed05be2f085d50632361c6c68d6d1a220bf468886210baa177c6ed8d8b096e364425384d31585059e0b3816f208d06de16580ca83270c6c0c9859d16ca18cc2da41938baa17742be8dd11bc2134c122819282df059c6c2816f048a36ac2ea85dd0afa06dc6b98db31b9e400a0dbc31b1b1236ca0c9c621063616c45a18d810ade378a0b7c0010bba175466a8cdd19c233a418d859d0afa0fa466f4167a1020abc00085dd0baa059c667824504bd059e2288193000217542ef81b702de059c67241b7800217542ef816719c105be22881931b0a02a47e985d50bbe05bc39f86ed036e059e256816684bf15e42dd416782a601740b341b789a640042288431003e000431286210c46337466f831b07022d2c0db8531167d06de27d83c882df134c2288431017a03c400f86250c461bdc0db815302de36ec6db838107e210242078cfb007e0274166853103a905be22886ab0d0a134c310831b02de168c5a241b78d56000466a8cdd03be0c6c2cd825e8327007c05481b71a72349406f8193210106de840801f1b0a02a42288193036e0ac41558d5501be0d0a158cdd301be3542155c31b0c46189429b85d50bbe134c2568ce6836f36ec06f8d4a835336542ee85d51b1615f40668946815302a414f829d1ae502a60548d86832740042288431003e3f4c0568193035206dc6978431200202b433987310d46114400082ab19ba35cc6db82451fee15bc6df42ab85f20a9c6d581c189a636ba0dbc431200202b433987310d4602f415781b713ea34a20dbc431200202b433987310d4611442f085d506223e346b98d791afa134c153416f84b200340ef816f1af2134c6be41a98c46189c1b941938cea1c9c38d84311b1a)) (q (ReplayFast.packedGroup 6 0x5e42b8877512ee0b041f5842b12c1007e31280051f4e0ab42ea85e1062a068c1a786230152349469d8d2b208e33b400f842b1a7214dc290840f1642095416689be815300147d382ad0baa178418a81a3069e02a405e80ab1a8a167437a40ab8c4202ac26987730fa205e467a8255059a1e02055c0bd0b7a02aa054c0051f4e088406a80ed0baa178418a81a31efa0ab403e80cb086205b46a18d551a8a33bc02b829d09a616746d9801f0152354c6a780ad081e0e0433c83f10dae1bf20b6c00501aa0ab42ea85e1062a068c17c85dd02da0914053815f8aea057a0b6c2ad1f4e08841a784d31afa02ac6828057003e03447c0416980ee034c13b803b011902ae0558d9082cf00b41e14165810206841604005a0be34bc6d2800520fa189c0b281670636035411e8235051236ac0b487d70baa17742b98b251b6505a618d86211b2e36bc26989a704da357a0b3c64d0009059600280df847203560008cda815302a46a980d519dd02a606f80d11a0500160028d2e806701142e840059b4a36ac01980050bc217540548db3062205942ca8a9a82cb2c245e583391539057683b8b5e825b09dc07bc0d31f110336269815a815716746f0408786362c22035c057043500ce019806b1b5500ce01982b5208501ae31380050066020c15a826504d2078c148808701ca008c065845100d5029e2ee85d504bd021e01982b50106099413580051fba062c03c80871af236746a8805706ae037407b8f88810f001401982b52086189c04182b504ca09a40f1829103b2008c1358fdd031601e400080f7010e114406580e3019a3362043c6230c4e0dd47ee818b00f218943108087019a038c065844b0a6e40040558d7b1a86029c6be40ab80f2062c7ee80ab0ce61cc4351904b043503360008cd519a240dc02b83571f11021e00086250c42188c66c8d471b42038c26980cb089614dc6cf852117522cfc1998c8c80670e146d580050066021c17d86211e1e0702054c6270c460dc2043c033089600147ee818b00f2000431386210c460dd40438cd51ada35bc6a1805b01de0c6c1ab80dd0f8e2c1c57f83eb07da134c57c80ad1afa19bc28a873d0a36119434981bb037a05e40a28cf3008e01d2043c6230c4e00141ba80331fba062c03c8057010e02a418d81df019a0bec6a4805708960d5c06e8b0707da35d2066c0051b2d02a6310844b0a2a146c311862706ea3f746c18d4506ae037417d80a9160e0fac57c846515ed02a60c5807902c606ec34c87270cea3ff40564087800a01ae0e082fa806735c4002806b1fba062c03c80570066021c05480cd0636077c096826b1b2e0964357871d0cee36b42199040825b03ac4c340cd88a2188428c849d1fba062c03c8d831b1e038406640a988a2188428c849d0a2a146c02b8fdd0c4e1894146842b025a0c6c0548d9f1a0609bc4d489a707d62692054c057031601e4219815d19ee038405686730e6202a467f415d8866015c0c5807901aa103c056866f0e7a1bfc22b412d88a2188428c849d1fba062c03c8d8319ea363c06980cd886602b43398d8b0e6202a61c09088810f015c7ee818b010e02a418d81df025a376421980cc825b18942ea86230bbe134c256853119cd033607580791b42038406680ac815304b46c840878c4e1894310828d0856021c18d815d0152367c6ec826f09a6269a0aecd05025b134c17d40a98c42103c4d28b1f04de134c6d040878c4217842ea8cf51b22363c269840f163e304c19c8311155d00ce002806b1fba189c31286210c460dd4043803301c6015c0c5807901520c6c0ef80ab019b19c439f86ab04b209ac4c340ab8156367c6a98dd901ba423a055c433015a038406f8d468153188c31285370c42360c6a28d911b1e029e1ab84d30a422ea2043c6230c4e00141ba86250c4210ac0198627051a189431086230a6e029c18d808709a624fc58f8b3f15fe269c04581b119dd029e31186250a6e360c67a8d451b22363c20783570a422e02035cfdd031601e40008cd519c6335c66c805701c210cc18d81df015a19c439f86ab04b209ac137826d1996334c03f804900d6039404c406b86361894310862300d600ce228853b0a2900162f085d50bbe001405c80c50166031c0c080331a6234dc694807d00ae0a8c05390471a7e09ec13f8265087e349c676826b007602a409680d11f4a34942798633032e0c6468484b105fa128c56540a98002333c2048413081e34cc69c83d508dd029e0639080810f34146aa8dd902f2103c49d406b8c46189429b80010c423c446728ce319a2148459f40339b4a175400280c7210217742be85e1006635e46eb9025019a031c8408dd7204a17542ee857d0c4206946ea86331fe6325c0b18988806700140639081068217542ee857d1ef2400403c8181018a02e42f0815d063200cc0cd80a9010e094c13d827f04ca09a413581d900d6029c6bb8d0f1a8619b46ac838101f205e401d80d100260ac404640a785fa346c6858ceb0ae203441fa406b800201ac0538d7719aa15ac1228d7e814f01ac05382451b9d01ae310806a814f000466f8ccb19a215c40bc8930810f17542ee857d010e02ac12280a71aee35b46bf831b0b3a1e0a054c5d50bba15f4000862119d236046918dd1048a0bf46f1856f00d72a0c5678163126100ce2f085d502ba0c6400280c72102) (q (ReplayFast.packedGroup 6 0x206a066c0cd02c613143b840cd8a36021400280bd01720204724851f019a041a19bc51b010a001401380b90fb2050c05e80170102047c23e8319066e1e343ca876b02c61e7c066833909f2041a19bc0b9004e050c00b811f08fa0b0c09d815102de1f640a28123066d1bfe19c8836866f01fc04186ff09ca0cb419b87070636386c6fe80631cdd1c1e042807f010602047238e5b1c2a393c6f5841501a209d426fc03500ca41d426f46ff8f4e0e9c1d687ab0b4a1ee2272c5fb05ba0bbc27283028dfb203c262882a8df71ebc26287b48def17ec16e832d1eb11bd63038f4c8d4b0c9c35246f18c5e0de2377c7cd0b4a1f52375c4f90fa11b9e03f86eb0dce1bb670e81791ce11bae0408e570dcf0cb419a87dc8dcb04d4371c47d096507b635d827905e507ae0f581ed0bd11b8628b80b308e11b5e07a8470887f10fc1c0857107a1076e0ed81f48dab17f431b46d3808601d2368c5a719751b1e2c08bfa8d8332e42d389f68d6b1d0c39946b380ba12d2358ce431c8a15b471746afa0ea0232356c0830566032a280c0550a011aae05b80b50b791aa63048f4c813b039c04e46a79e8a1b72352c2cd06f11a8e10182b88d3b13b4161469b890a0cf2090c0fd02e1046e090801902351a661d4855e8d230b0c347c5e30abd1a2e23f8f728d0f11fc161468581d211c21e2c58d05610eee1dd801d07891a0e2f282c486430ccc190467f8c1e0c4a33ec6410a6119ee16c8335060519e619286308cef0ecc16246759e8a0cea339c60f026a0c4a338c60f026a12c2337c3ad0abd19b62a180308cd701cc1f2466985660d3a333c5430a8200c2332c47f05fd198e2f686308cbb3e2c1ae465384160ae2328c2db0645193e166837089b711e426d400980ae1bcc8078f9920260024035464d80fa10fc21b464980fe0394065464789d60c62322c04b013514ae380902f070e3c621e5c0f30a55041e0838e6480c30f2c03080668c6700fc04d4539833a040c0b845338a7218a4299461f86de0e0c0e9461d890a139c28482fe8a0703f40ca8170820f05c47c7810705fd09b613685028c370a1c318436d855a0b52053c0a71d950dae1b6836b0c61186623e82c28c2f175c15843cf879e08722e8c2df0571173602e81a3019517260d2813a8acb00d4032443d89e218c212dc1a70ac907de0ee825b087a07da2dac119024203fc15c45b188fa3dca1e4c37d079116be07d814280c700d40bc80628acf01ac00883ca8acb0aec79243cf9ff20f3a2b1c0b501660d3a2b0c4371f2514de17c864e8a5b0aec2df452b8a56074a290c1011ee5141e7f1806482e701ec13681dd02e5141607981ce8a070a540ee86b304b513fe1c583890bd1139636186b8887b10f43564317827a183c188430f861e176c18b44e3843e3fe41e54173852a05ca096c07702590fd602b83f489c301647eb44df80ee404224dc29d1fc900060008f1080cf014c033406980a601a2032c05300c9086602b8218812301dc048425b80f6096a1e6c05907990f2e02c83ca811b01dc04643f380fa0fca1e4c05907910f4602c83d0879f01641e7421d80ae087210fc057043d04a602a812882570154095412780aa049a1f8c07d07e1023e03b808e812701dc049415f8bd6057a23ac7390e59116e39c86c688b31d0434544578e621c3221ec7310d3910de39e8d2c88271b8c370440f8dc61b42205c6e30d81101e3718690880b1c8438f44038e421c5a200c7210d1d0ffe38e872887fb1c9c38743f78e4e1a62009c73f00250fbe39f86e687db1cfc34d43e98e5e1722009c6490025018e06b805300c506e602b81b887b303e402a8fb4878f181c30d4395810611d2130c08304c10e0e2f5861e86ef17ac78f4375809a3cf2140c08305010dbe2f58f2086b302141ff40a180fe028204ec07f01390d0e2f6856086830214200433f810a1012118c05f046109a6041826884c7020c131426581060992133c08304cd0cf631084e08633188427142ff8c42137a09dc05d0275050602e8140828701740a1407580b601d204dc07f0135026603f8098813f01fc04f413f80ba04fa09ec05d02790bee2f6856685ef17b42b142c58bda1592161c5ef09350ae62f882f6856317ac30c42a78bd618720b8c08102e105d6040817484ff1884272401f87ce007a13bc05f1e01097e0008ce484bb000467042598002337a12ac00119b108860008cd68437000466a41c1800233420ddc001199906a60008cca832700046674177800233720b9cf3104b5018e83c806282df065c02e814f1f3d05b6321863082a701740cb8153027505ae194828882bf181c30b415b853203741ab82c2819b145428b848509c502ae151805703160cf40558f8c815b18a4317837081571a8c39886d281530ddc315836e814f3a5c17e8e34803f00142f085d5003e05dc0b5401f9a5e001400f82ad06a6035406385dd0baa029c12285bd02bd029e00282ad06a6069c0e0401f800a0ab42f085d5062a068c1a7801f059a3e5200fc0d5000a17542ee80a9003e05cc0538ddb0afa36cc0ad8b6302c6262a053c173055a17742ea823f048a029c2ba8db3019a35f46c88d051ad2377c14e82730ada3f92054c0ed0baa178418a8987000a068c7dd401f800a17542f0831503463df47d382ad0c4a18842ee801f1bb615f46d990470b3a35b46a28cf51b16) (ReplayFast.packedGroup 6 0x20fe25f88e6907b167c5de47bb859e0a423bbc59f19491d0e2cf8c508dc329a42d68a6e8a6f29941e5c59f14d501662208058869b1124370425f8bde1d0a0edc03703b509762c08bfe829f065c0a7425983461dda10dc3351eb906ee074809a804b066c1e54001804603041348021017e0d347e9805d00b606ec0c980f904b2009431080c3205e097421d87bb00be086c14b800104be146424e8189000a40a481b853706a50a0615982808e5b0ca439648398c7a1bd241bc0490429000e2b88002906701e403d8650905f114415a80ca905b00bc118482b8b220dba40fc73d02dd206e2f3831490230df41e644e181d2027a001c00309c1203e026811e90173b8c777859d1d6520264048cb50b4a30aa404c5a10b3e307a301c6030bf217fc66146c797fa1b1c5fc4655806a1952319c0e30c651fae02080fb02a204623bcc47f06791abe0d08120872b151c01841e983d20e5232ac0cf0d5e01922ddc3290ef107860f082308b7316e406485ba831b12f426084c31895016603c80590942063432a83c88fd31fa440884bf10151fa626284bb103d1f5e23883dc8a03061406e85008fab02fc05881cc8fa33bb4770859d1d611ece0c884a70251141e0c787b287eb0a9414e8eb88023141c34b400b817e00840b840098ade0a5c06e800907a2002c00883f4800313cc06180bf00ba016c01280210bbe175431081bb20720d3425b84a7000220723e7c021002a0ca408b4789853a1e22372c60f0dc90d2606080bf06911ad635a87368f77016c3dd82548f9b05240c281bc8f8f17ec3e2d0351ea91f060108015023d1ef61398dfa8f77030c02f805b004a40e400fc01f04b91ee635d8f548f6b178c2eb84b28f670a8c7ce47af8c161e8a2bdc6bb05e515de2bd85d70aed186e212861a8c6b17d431a47ab86663daa030c5910fed000e008800300c11cbe304872e8f4f181c3d1c05d0dc51e563ca805d096a017c76d8e391d3212943f9879f0c0a20942b785911dd51e7e2c882a68f2b030c05f805d0a2e1454303848509651e360a48de68f0f051c73c47838f063a9c752856b1d511e0e3c18efb0ada3bf23c1c56f0ae23bfa3c0c0c1017e017c02e830f0c121cbc1a7477f866a3d741ad877d88261d323bcc20f0d071a0c15c43f5852e0fd2270c4e100d5062e0c4818b1eb11be62f185e703dd00fe01f80e300e91ba637486f88eef0adc8134775816e02d42e0414f829e04f23b9c3b9009a0b123b8c5a115711db661585a913e11dae2d08c268ed303cc29a474b8b42302a3a2c7450d9d1d262d08c0e8e8b100c26b474388fa1d0630785e88e7f190479746ad83321ab2390c53f0e411cf630784ac8e730e7c1d8803082cf00640b34731866a0d72397c63f05611ca6394871c8e5b01fc041820f051d1ca603f8083059a1c9e101828a8e4b3acc711826f1d851c862c1855e80c7060c0314337817a02bc042807f066d1c7e0e483788e2f119429d470f80e6055a37dc60b09651bb67068e1105fa385a373c7350d760bb222dc085010213a422d45958bde18c222dc47f063109fe03f8083051d033613f80bb0172033422d8353004e02e40a18f510ef201fc0408e5702de1bb213fc45b019a1f6401380b9028602ec1a485950dce1fac3bc82dd017202bc04280810e1e103c18f81631066121430e86470df609fc0e9883f10121d2c27981b1080a14942068e7c8e1f02043a686fb10661c1e0b18e568d8b0ca436246fb810a0204242827f10b613cc7ae46e7817a02ec05c80af0dea18a431e870f0a2a074c2de86e70eee058c41846e7810a020c0408e511cc639947248e670a3e167441c4595804e02e40a180af0f821bd4314863d0e1e074c38b87b288b71f6408380cd0fb2165431f845a8b2b02e40138143019a1bd442b445b8f820ce442d41078e0e1f1419987a2819b020c3ec845b017a02ec04280810b7a033408386e70b2a165c72946e781023982083c7bb0672214a066c0b9004e050c3ec80cd08b61ddc0b18107106e0ce43d94107810a187427486fb0672041c421445b88b6033405c80bb06a61b9a38ec8510b461e1a38dc2cd05191b9e317862902de0dca33cc8490b3e214222dc0cd0fb2116c33c87a28d8b080c14746798c5e01fc041871b0efe0a3414782bd03e20d6c36d86bb05da080c3c6445b819a18bc3ec812300fe020c16e85fb0cf21dbc18186c508b61b2c36e8f0306b60af4138828d0ed119e605c80bb06921f640138143015e021403f86790dce18740e986ed0102395a33cc5fb05ba048c33c471781021db43d187b502c606c47244707865a1c5a37fcf4b0e911b3611f83788cf3058c18f8f4b0d9909d62f88678819b02e405d8353004e02e40a1870f0fb2048c06682750f661b9c19287950dfe139213ac7d904ea1c1c3b6471b8b461eea13ac0cd0fb2048c13a870782c61c1a38bc3390fdd1c1e05c8027027605bc0a881450e0d0cde239842a84eb09d43b783250ed6139419c877c84eb01fc041832d09ca3ab470e876b065209d43b440cd819a021400283370c611b9e0b787b30dce1dca19bc027002e17c42f7811e819b033419b46e78dce1f8219bc16f0f7a1ddc37387e90c8220f2066c027017204ec0b781430fb20cdc08980cd098a1eba37ec4f909ad033628d870f019a1bf2387c08501021c362428318819b033419c8107898a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157a6aac53f1825354e2a083a50abd35462f285d70625353e18a8313044e0d3a4dcc5a3137135362798534912b0ccc44a4d4b834e0d3a69ac54303fe0d0a642c04f02392f6e6428bdb191533a669a8bcc93bf183c67446038c06277a604c4cb18112dc65b784bb16e10956284869a8443095411081a89a93142429a4d478b8a18e24ccc335066626626a2c333063d350e22485168af317642bc42a9855209920cec19d027908867ca8fd104de08826a0c1e304cd34fe0ab813503460d4a69ec19d020604ea69dc2b304d134e681c800486b30e341ac4d37862a0c440d1813c88d302cc2344a8b95160c6233dc6010cf534d65b5832d15e934ce25a88489a530ccc1ae474185be1d0218bc317061d140607c850098cf34a46334cd3866629d2668ccd319a1041618a81050bd12a163078a849a630d0c2f282b89a5f0b84171803099bb0b9466e4b8d80be03045c64cdd85ce00c2467c8cf1196132c5ea48cf899213144674c6796160ce454f45239d9a148c7384bdb89f6319a45eccdd17b52106420883509ea20a2295c8bd0a55349e307848905ce17a25bdc73d0c1e179c1884a7b86660cd453d4b7596f62dbc2628b7499ef2bfc693863691f30ccc18e48b9865a22e2478c8f111f213f44794843908633da696c8ff09ea23da695cafb06722a3a694c3351a4f0ccc5444bb7975e13e45db40ff81fe04042f44d2585ce0c4263bc19b0a2d2e960cc834e8dcf1b9c39b4b8d80ba02fc1a7830e93bf17dc63b44bd897a2f72295c52b172d22f645e84bb117a132445f44bd97d212f446c470f826a1c3a4dbc4c311d522f65c684c31179234e4698bd6918b2f6c46b84bd17cd0fe61fc8f228a572e9425e88c487f314ac1fc8f2690e326dc264886c90df21bc25d84c910e121be4e584c310dd26e64db84bb1371234e46984bd17c527564ea89df097a21e2691c4b30b9212b2690c5f51a3f17e463f4d1d8bea17ec5794a698b0229a268dc63d0d5134667418e8b0b3a3a1268bc24f0da6092268ac64104e9344e68782b888d302dc28c446188d211840654c39897e30e22a2c60b0bd20e562a2839499c7151c6714d11943216c450b4d0f83f608240184d0d8c1a08ac685c5450af134262c485789a0f183c7b74d0580e60f82681c7111ebd340626484bb11e50fae1f58ee095372a6c65849f193e2168c2cf89ea99ff13e427d8c6499fb086c7ab8b1e91e313e427d88f099f716b44f746a78d4e0bba58bc45f162d33e62c8815e99ef2f4c26088ca99eb2f8425e88ce99e702dc28b4cf181e60754677c0c708e133b62c78ceb84160bda674c4870bd11c06223870099cf18fc25c86f517c933962268340972314fc5c84ce3844a15e24cac60d0af1264e4c98994991b006c01783bc895312a42f446fd88f21bf24dfc9bf1919338610682fa99bb337446b4cdf98ae168c4e94cdd898e2fd2626cc4d099623ba180c2d90bf60c0266cc16f095d2a2e2268516909333644248a8b17b5336e02d815699b32f545fa84bb17c1335e2fa85fb0bee2baa66ac54303fa0b122dec5790ae608a42de4a4d99aa222c2618a4c99ab132c25f888699a7132c25f88cc99a3233c2618be08a3b147477b85231d01147628f851d1cfd333e2a181ee968b2d142164ccd8552098a665c3870681271666385a313f11db63b685a10b462712661c0551f9d32667b184d6947332642d189e093ef33142d189f693e728e44f9463589fa18d24dfc5a30b4226fa65ac57f0d211c861d687209937168c4f345878b0e0dda64bc4c51989324e82283de8d0f13a4343433f870e0cfa4f8ccb50b4e27c2646cc170b52279259fc4f9167d321e0d68bfe990b13f427c8c6e98d701d41284c6989fa31aa631c4e908fe0b0c1c38c61809e0efa625c54303fa0d0a559c5a1156530b62cf8c22985706c45ff4c298af61cd24d7c5a3135d19b617d8343076e19b2613cc271852169c6274c298b46309e4e6859f13a130763068314982718346054bc78bee2f1a51cc5a10b46271a4f4c4bb098a31aa4c9c5a30b42264a4e1c59f12d127064e089e90b4e16944e149e993d216a460e49f393e616a461649c18b42167c2d189c0932b26542d48a38981b0af41444bbb8b4a2eea605c22b0af12ffe19a865697fb167c5c14bf984a218cc1484bc78b021852531ca370b42298a5d4cf6309252e4630585729703167c2d0895e8dab16b436a4b65840e0a225aec4f10832111c161848108fe40ba40fc81f09692d2e19d82ef05b22a024c5c32713152d168178447085d2d0e2e18638967f13ec6304b378a0614d24bbc9771989067e0cf834e964b167c65d4b1f85b20bc258bc46701952c4e2438030960f04d425a4aff8c020cd431b4ae7871e40ba567c60b09592b3619d8f670e6d2b0e2f185d709592ad67aa8f570c6d2abe1d487208caf195c7aa4919859a2462556c5ad17fd2a6e2d68caa9087131c4214a8b897e2f4a542c4890bd129f67aa86a706bd29762cf8b9093eb167c52e49a7866618da4d2c5af02ad008e01180c104d126761998b3a93170b34148498988ca14c24c3c3a9058925ee2c2834292ef167c65c4961876e255e10882c4928f3d147aa4943840e0b1249fc20705f524c610383429233081c1484915836205ea473c5890aed22be2c782fa90b720f45e248578b3e31c2424c4c509722f9a421c4b91199) (ReplayFast.packedGroup 6 0x1742248519026a033416582c0801b1904276853b003e14d40d280fb00ba125c02785ef037a0c941938361022e022c047871d03e60d1415d82b70b5e003424e803103ca159404682131be9023601d81690f7a0232109cdf11bee10fc6f941f38c8214d40d2805d0a7611240658d3f08d106f632084ed0b29007e31086270426001412c801f06f1064e320814501aa03ec0278275022d05861378295057d023e0f582608117069c18684ab1349004600881bc811305842768641035614d4224804f02f2034400383550a361244357819304ea022c044846b011e07cc3e686971fc6115c2b284cd094a37b2047c6af011605e4068821d034a0d5424883f707fa06f42668187093a16bc72b81a5068a023c2e641f382f238a2045c179028a045c07d81f28113022432084ed01a2001c0bc81ab0a6a17bc357819304ea1cfc0b083550a36124412d85650cbe0fdc1fe81bd0302061c0c284cd093a395c27686410a6a1abc22484970bde022c0ab805d0b5e0c1c18683450a32023c2f48461071d022e3ac808b0eae229c440846109ca0d1444c425b8c8213b4068800702f206ac29a86af1bd5022632084ed01a2001c0bc81ab0a6a17bc357819304ea1cfc28d849101121abc0bc814501a2133c1fe821d8cbe15946f54089809e05e40688117005603ec04481f3829a05246f240898922022c4368881099e0ecc04483fd1af6234432f81f300ca37a2045c8c9011621b210cc447199505860d581278c8235c2009c0190025029e16e831e812706840b84091834a0502047c0bd08b61462003c1ab0c8213b400380ef0a75011603d80791c2500be2ad8d7a802700b41df400d805e00b417484fe800f06ac32084ed0a6a1abc2768641035625340a280070a7605440068e0f09da19040d5894d028a0d5428d8013030606f434a90230a7614d41ea8179011e10241d980930b4e260a009c1ab0c8213b44a68151028a001c714400d884618ca003c4ed0c8206ac29d81850a6a11241ea805b06aa146c0de86970d2a1a4c7e08fff00260f640958127093a001c0068091015208e416682cb08de059420c80a7043a01142b4852e808b029c02a8265008a12941fa40a7894a3932022c219086e01147264091892e069c09081a70892023c20c83190a31023e224846e802713b4320894d0a76042c24b853508920f5402d801306f202a419381a70e3a1abc155825b0526023c20c846e811f015418c8519093a04a407c8e5b0c9a3982022c43b088639a2009c7ed0246015422483d5008a016c11c82cd059608fc0b2846f208a10241d084190e3a0aac0658031014e076403e86ed0fd20e0421d83f107e60aa41c290231a3200ec0098091011e05841398e4e8fd33a5417e8ec88ddb048c37680f90fd2129470f494d806614ea45fc6090f3d067631e853a8207040c0ce486380823cda08ec041023906be0d781b50362218a0d7c8bf035e25326c0c38f06320cf417b838719c925ee29f897a8b3300fc12341f78b3207da6bfc0fb027d35f609a81569af7014410a49d58c0e0a9a30bc20b13aa0ae43158617068527562f2834290df0424018438f8bc60cf418c838f19c9212e2f385db0961211e43789d4908313c421742bd857a093a413c3470151209619285d0903b082c2e84807891212ca342cf270959106e20d868489a73a5c2698e4a900715c42b68edc8dff180437f8f5c879311041e442ab81de016c0d382aa8fd30624094436986d20d8c31847798fd21b6a2a7c4e90ef107de2a781f68ecb07c42bf824c8017002c41487971076017402d84bf098221643b28f4f03ae055a005c021002a047c06180bf0a2e1e5c02f800b100e1e544018793104e20943d88841103a3a62420cf6b0f731ee43a3482580be017476d8e99061e35e419586b51e1615bc41248038016201c06180bf0a2e0174401400b818602fc28b847f09d2002c19e48239ee621023cbc79703ae017402d8021002a055c08b48019eae0cea3ffc77d1a511f7e19987a08faf1f7c19a87b08f0f38e43c38e048f2f1e5c3eb88008fd31b2c42247d7907612fc3f985d9018602c402d87e91ee61ffc3eb87f3075a208a422c2db063d21061d687ff10471694411481d80ba0bf471c48079076210427d84f910391d6e3b284fb0eb520063cb883b10021e5441587f309f61ff2400c797104e20ec06180bf00ba145c40088039db6129471c480190b213ec41347f58f6213ec3e147978f821e5c30380c3017e1fec2d886b3100e145434383ad0b4a212a3cbc7c10c16030c05f87970fea16c435988030a2a1a1c1d685a510891ede27882c28f2f1f043cb87f70c1e030c05f85b10d66145434383ad0f520b643db88011ed22f1a3dbc5a5108d1ea63d485a50f6d1e5e06180bf0d661454343878f0b620eb43c8c7910b4a1e5a6bcc05f00ba17942eb83149aef37e42b88e009aeb026c1484d7383d609a248cc3271231262627789889a1b1624686425589ce09520a7c0fb029d1ade02a86b68317060c0c5421f9ff2087a6b8c4ed0a7535be20a817c9adb010403a46a386521a8a6b5c55f18961ce21dec04f077935a67b68d679e8e0cea32ec65d0c291a9e3538d289acb33142d08c3085930a4414782c904d1358e27c8f5c9ac301fc042842c9abf04dc3da4d5d826e12ca6adc13706292a1666e8a849ab304bc18a4d578766)) (q (ReplayFast.packedGroup 6 0x3312032c37d1bfd003e067803500ca19647e48fab00ee014c0c884410f66129c7e2800f0256085c1e848cb987e132447b48439086130c2648bd29087232c25d88cc903f210c67a8bd48c3b11fc284861d003e207c29948c999b214d2463c4b301f6348a45ec58d0e5d22e67368e2d028e37e2459c24711470adc1184899864a225e15c85db1e992256325849290db1aec19d48518ae615d241fc333206520861698378902700b42a48f430036045a389c3a905f506867b581718e8e1b2c3898f7081cb05c40ba81a105fd027e072809e90230cb419c8b7c901b088c683480582022c4a14cc299061d1c362d285a1196d06fe0df870c8ff3199c10782c48377011c0dd47ed81ca011c04d47cd8c1608ac7b781350f7b179c259478d94f62a423c4cbdb19651e162c4825085ef199c17b477d9ad6312c333873919c11de6314842e8ed30b7c33947598456239a12dc62b0c5e096a38dc2df1a0d0c6e7688eb30636397a382c5f5193d131e19482030ba1071e0e38532805b00b400e8116831b063426384c9099630da263c18d098e31ba381c4651e31131e0c684c718791bce60885a5191d1bb627a8c7e8dd3322467f8c9e836706540d946c792221b1c68088e88d8f131441f46c591b6237426288e28a2f3cb428b46b78bb2179c1894569811a15a2357c47d03011a9e82e834e8d2f175c33746959eae3d72349c5a313b119e618184a31eb9197e0d385168ae717942eb83108acf081c4bd433f883e0cfa267c4cf0ae60cd419c88a484bb1b1c12e8c04889b0a5c21a856f089a1c0c8078fff0acd11be23784ef08e510de07a8436868340bc1a084eb067910de157904e853308e40544187830e0a6421b465d834a04f2226c0e108b9077e22681de87ff0ffc382464f919e22f2323c04d023116562ca86470b4e19320dec1bd16c20cb4575464d95ca2efc1968b5a8c8f169c2e5c5cb152e0ce458145cb866a0ccc54045c9837a0cd41998a828b2b16544cd89a3067226ca2cac99913420cb44d64573899e22e446341e183c20942267c4cf114515a66f7814b1c5515966338ce88ab72a5419c8b008a5716944e344ff99ba19fa136c0dd04d90e1603d838489bf033c26f44e3809e047a26ec1c30a65134e0e18534899f225444b44cd86660cd453f44ab81de35b222bc33519a510fe5608b35065a2e6221dcb3d15960cb45d343fd83623db21fac67907ea1c721fbc22b049d0fd62bf87f9040e0bec1d483f087e7082c4bd43f1900a168442843d987b212ec262882087b3203425f8812879f01fc04186c4879b0eb4347869c879313c41d98d60877f0eb430c40d181a2086a1cbc45b004e005c08c438d80fe020c315828e870b0a7c35b4381874e10b21bfc5db0bca15ca1bece71028e38c21bdc2db0d4d0d6630482a686af02ec05c834e862f02ec05782d4861b18242bf82a6860f01fc041871d064e1c6a174c3270c9d008e147829100461e12049c02d0916191c04982fe857f0ee44ab42bb851e039e073809a856b150c0ff867685570ccc3bc8d288547173c2e58c0a84e729a45324265833219fa131c5fb206a2c7a071c3e107c6038c130c4230c89096e0e1850f0a69094e2fd865c843f154c67e421d898a132448042198992242a109c02b0461038e07480e307c507ce4788d2d1209078e1968f0306b6094c60641df871a137481741d981fe00c20dfc6af05fd028602380a0836703ac0e7418189e20ecc161415b950a00c20a9c609056104ee30780ab826a12ca043c37f07e61ba41cb406b88fa19c202cc4ed0087013c16140339d9215bc74840098086054407d8235001206942e4831705ea045a004c0ef0086054403a8235047e00cc121815300d6040c0048eeb00b239ea004c06b0152021c07d813d0302031c062813f117e0be4081815b02760d5c29580091cb23a5405581bf1d5d00260ad82f902760d5c0048e5d1d3202ac7d68eb080131a1c220851f09422e740048b9b08ca1a741ac84d282773a3c7608ebd1d7e11041be813a82b73b247488ebb1d9e12840ad413b8ade06ca043c0fb00d604f405c813f05f201740438e6f03c600c41bd813a83670a8c271413b9cda39c473c8e750ade0a8c250821f0799021e07d813f05f239b473c8e7503be15bc2508441079d01ae07d805d093a2dec69e813b017203140c0806b037e021c73d8e6f1cda39cc73a856f07923fe43c440878366021c02ccec31dba3b5c74d8e5f01ba0a5c02c4087837e2dec0438e4b1d223a547478e9301ba0a6402c4087893a021c764815b1d7506fe0f181170406098a0d9c60b19c6342c0184087815206cc0de856f1cb2021c75741b385460d5c72a8ebd1d7e3aac2b78059063606cc45941bd97862c1419c8a9882b71104004406b81f604ec0628e791d323bac76d8ecf1daa15bc40886f30b663e64760856f0f123ac414b815b00d609ac0ec826282a703ec0a98b7b029d000e22180028327033c0334169856a09a2068c77d0e61023e3b4853081132e8c4ce8c7e801b0c941bc400781a2001c0068089011b05343c6408b81f204a2044c08910ca06ac068800d000e055a006c4ed0c8206ac29d808901a2001c1aa851b032606fc34b8695201e3f8c811800d003f106410c400d89da190429a81a5092e00340908318801b1904276853b0a6a03ec027800d06e60c9408b80a9034a) (ReplayFast.packedGroup 6 0x217c1c5862b0c4e18b43178327065202ac02c847d005217042a4881303d6079412d83fb0dc63ce429d80e905160b1c16045c18bae1e8c33380fb0f6900a61c58081005202ec05e83f50ede1f243f087ef0fc61f942a485c102c616b42ab8e6a8cd30c9c29f885a83ef0ca41938a20807700ec317862b0a6a0c9c3628327065202ac01d8bad0c5e18ac29a81ab03ee252457b8d69142d07de01d862b131212d409a8131096a0334359877d101100ee0558329064e18ac279803b03ee23045c784c90ccb2ebc67c8b7283ef18ac0fb8afb1436252c0b182db10020bbc5b781ab0d721afc38b871108022dfc6b784d883ef18ac0fb866919f225220fbc62b03ee22942648b0b08eb33e457b41f788f207da01dc32701562eb401d81350c1e11d423b84b288eb263c194832709e625440fbca2102c607da01dc0ab09e60ca41938947107200ea178c16308f207da14fc16308f2266201dc329064e09ac4c78951053e2a4c01d8a8e853f0ce414f8b9703422e3a14fc601067200ec50e87b90c7107de26b86750e2900ee23c816309ae1c5438c8f45080e103c82c86650ca2211454f82db02fa0a7c2fa82f108ea00ec0fb4947954225545868a2517622e6423c816309ae251c38a49998e8a029a4c7c327161106860b181a092cb058c4004945812e0eac381486381763374431493383f2081401848f79e82138a431c60f1f6613fa362c6c5011d217e23e869c900305ec34686891e8a1c4464c42578c1e1b8a047c08f04ad1b160cb84b48d2b06ac6a646699296254c264885e8ccb281c82c89fa8c9b3d1432646579a8e3512326c33b14451016334828a863b0cb4053415f836234a2055c31d0cae22fc34a86650a120c74307815f080a1214194832701561b1432684c918111a5632b86650a12057c31588e70d29195e18e860f090a02ac32b469590c6167c62b8c971959195e332850902be18ac37a864e895f167c61743c58b1a24c218fcb35098a2daa18ec329064e0c7418f8b090c5e26745a78b69128a30ac50a431f863a0c9c317840506520c7c5e583c50672286425784f30d2a0cea1e2c96511ce057c193862f063e0c745e58339133a0b742428b750c0e12b425984f302461bfa18fc62f063a0c7c25784f30cae14241e28cb08caf200410d43c58c5e0c74196831f095e13cc1e2863b8f72086a1e2c98f0362195a18fc329063a0c7c317899914de23dc494431f8c5e267452f431d865228040af8965134218ac18e8a79098a0f14544431d82be25944d0862b063a2b0426283c515e90c761938a9d13421214317833305b60bbc1bd86b903623c24364831f063a056419e84f31266165c31d49a18c5e2b6c4cec509095d259619483270c5e25944cdcb25198d259642d8965133313cc257496592ca1d1c35d85371eaa257a340d0050d01259610d895f95c6167c576469b8b3e243230bc90d0797167c48341bf812e045a0afc15f0d3616c42ba415f890a18bc4cc81bf0c56185c30c839d12ca057c34d840506520c9c32683cb1646167c59343cb880a0f2c193899b1706257c611837b036230524cdc33b08161cec20284850b3e2f1c6728acf18490f2e19483cb146d266634d862f18c612140df4965880a0ca4193862f0c5615fc30b899b078e19344b289989337121430786e5096603ec1b34999971628645668af892cb259451f891f13fa282c51a83330362094a4b2c965165a2c8453b8c2b1275259616d8acd205a17ec55d464d947a25945958b891836193461a469b890a18bc34383a507661a6a3cbc7970f451a6e4cc81be880b121431781bf080a1a6c20482c3074a266667284ae930b176c259469b880a1a6c31583c58c0e0f1234dc5a10d3626145b1469b865229b452484c514be0954284869a930b1684193862f0c5626144c68bc919920dec0d581b11a9232ba4c2c32718ae131433284f30a122ed465888c590021eaa326c1b106f5172e2e5864c90c7314465284c50dea32e234dc53909691016315862f0c2e199427984048ccb18bc257c4850d3614e4257461784aa142459b460386662112202c5a506520c9c2028ca513060ca41938bbd14ca06c420bc37b16ad10162d28bbf16b626146538a6703620cec35f8401080a105c0bf45d38bb6174c2f085e71ae515d6600859f17f505a62f285db0bc2179c0f5907d02d215d22bcc33915690396072831888d72f6c65044418216044401843fb89da1102151c4e90cc905862c482a281270fec04940d381a60582110c5e30af1071e23581c683cf3ebc110419382a2218a017c1e7005d00d601a8192888f182c685441b888e106a03bc6130c05011603b804480b311f402c42618b1a185a074c0e904c10416173810485930c9c16447418be21d02301c5f50c05210e42188c48e2f13bc38b495797be2fbc27d8bea83c30784127494d809a3d821b3c1170236013c343408b8312022a1b0c36106ce18c240dc5d9103524fe27784650752109a44cc63f1131187e30f89a48a2f066c28b48f783620342478c58d054d1df62c7877c91d30e7416148e78752238e2c7893e91bb163c38948db840e234633b85e30301233e0d68d28919308ac18747b3955e159c4c946658d0e007c332453189da14c2220c06b08fa23221e8c163066606821bec327059a2d9210bcc9f02c6263a0c8cca102c62642095ccbf0b5a))) (q (q (ReplayFast.packedGroup 6 0x124c27b859b0822155401e80868253180c48a8cb280fb0aac62e4033806601f4055849d0c5e09ac0c8818b025207dc0af821b077e048a10dc33b0d761b6c497821b1eb61b94430421b866625720afc33b0d761b6c35f840102be0ff45f7862f077e16c437941f7806601f40c5833b0d7e10040c880ab04360ff40fb421b832213144b641f7898a0cec35d86db12ce057c622418b83220c9c0c584c516f22e54019807d015616c419d86bf08021ae438883270516253c5d58b8302c63db40be851f082a13620c5c0ab064e0644019807d0c5e062c1df8b788317131419d86b90d921c4416d8b8f1296058c0c5419180520c9c5da803300fa0cec35c86c9005202ac4bf819102c632220c8c603196101f60148b4f00fa1314598407d864e2c24317807d127216c41df893b0b4a2502091c5b1101101f6091862f0652132c0c8810b00521e5c23e82c3009e00cc316862700fa1af436d86dd0d761c247aa82ef05e6171430a855303ee29d415b8b1483ef0efc3728b4a8323229c2d883bf1152169445841238c5e1f2c2d883bf0ddd01f6372807d0117115c58e407d8c5e16c41df826480d71694594403380520ca43178033142213145068a090b620efc50585a5142500ce194802914be022c0c880ab06520c9c3098033143a06c403e806b09e60bc452d406b88fa01ac4ff832d0dee094c1ae81230afe1b742588a2b0e12182c34b8a55178e294a03ec0ab065200cc01481f68067022c0c8802901560ca41938033036201f42628a1a80fb0c9c19480290322022c055803300fa06c410d86e513f60ce4512421b864e0ca40c881a1144901f60d8821a8067058c7b68689080e100438887230dbe13140198a1b00fa086e27c8a2480fb1364292840d1a2100ce0b1815f06ba0d7c1968331065e00cc279807c806700cc0358a0480fb1364292807d081a10cc07087990ac1022e0c8802901560ca4193808b10fa2224445887f02c6245420086df02be224a045c08b032200a40558329064e132c50f8a51035a3db420086df1a5229820c8c029065218bc49284c5123a24842d883bf032107de52884c5148500ce5258333006606820f5c5a1146d064649385a5123d062e1918191031613620c8c59b1725062e27c8b98814f1d2c62b408b86522852019ca4509f2290a014c3210052100c19682dd0c5618bc0f5883901561274194803301160bbc35c86bb1e121b0c36486db1e06029c41981910c020dec67b821b0cf641b422282a102921402045ca7114b224ac0b190590d9e103c200874d03ee1a5410d4033864200a4201832d015618ac317883900661274194826b02520a5c0c58a6f06021b2c053808b03560bc437b84f3024612d2045c3f5065a0b7424e85350a7613cc287846305e21dfc37f829301ba0524340808a860318bc31586db0e8e0d7434a87aa852f17ec19682530c2a06ac39a87330a6a1b2c78484f3014e1eac496816314b5062e135849d00520c842018129065228c2094c5fb065a0b7427282ef0d721aec36186c90db60c04053835d06b60a5c0c580f9029203743408128880718ac31781eb080613cc29a816f0969100e014832106522da431d8a14864300a419481eb015620e4543862b0c5e135c199832109e618dc462893515a6058c20186028c6f27fc48d81a114050c86315862f0a6a06ac199837b13fe246c50181631eda17d43448f090d9218dc190859714d5135e56a8937140a058c19d86b90d7e1c4436484010ca205ec0d5853509e613642cd8aee88071b3c20784030e9a2d0c26b40338652005401080330f4e047a14fc7db0f8620643bd8835065a0a7a019c6690d6613cc19381eb0696017c010801500520ca408f86750f461f6c3e1884f10b21e742f982dd065a00cc816467580ba016c19487cf0cea055c0d580d08ceb1e843c588c50f7d19a6010801506521ebc08f46578f4a03443fe425b86ba3e2c39b41eb864e07ac12d803b826a183c01d4405864e41bc20245c38b4228ea178c33306f60d7436d86d908b23c247b581f794b23db449541eb83d600a40558329064e18bc31583fb0b82170c0fb84f305e221a44b784c913210bc632b88ff11de0bc44494657835a195c2648ca11ad229c232bca4b12ca31122e1c1eb00520ca419380ab07f61704317862b0b8613cc0fbc535011e04e40fb45c3866619d42e186690992195c49045c394b224ac44881ad0b8519d6462867511da219c47e816308f21d143014675918a0dec0d6898c8cd321740d088888caf0ccc0d685c314b21ffc7b545c38666058c7b686891e121b2432b45c180b2045c07d825687f718ac37a438b96c60b5e2d08b2883d71f640f542b78cce0e2a132cb290b4a2d5a0f5c62f0c5607ac28781390a6a07de425826483d707ac3078329064e2e340fb8059005a045c66e80fb1a9d07de0f58329023507ae307832704b604d401dc7bd0ce6341c15b834e8053189c193803b03ee00a416b862b0c5a18bc19480ab078e01640f582ef0d72102c364873b0b82170c1fd89528b870bbc205873b0d7e100435c87110e6e25545d88f6d02c606ac29a84f309ae170c81645c1961a1cdc58542d785ae0b6416d825f14e50fee5d78bcd02c62114633838b9a4e1b9408b41eb80760c9c0f58b790b622ef4145c5a5170d07ae2bf802912610796382902c805319a401d85d70f46) (ReplayFast.packedGroup 6 0xaf440742ad855a0abc428450985ce3562283c6210bde11fc08584448a0315fc60944ff898e27c227cc2df09ca13de07d8314820b041469b44e5857a209226cc4d7194a132c48386e50939135e65284b1898a314224ec4bf18e1124e0e5882082e30ce46b184f902c605c20bec1991ef6073a0bdc17b000e05f2247c1c9015107de28481f6891b255c27c84fd17c1122e30588c6890b0b342cc898a88af190438f408b81162a34045881115ed022e045832d08ae2aaa167c2c7059e030a23cc0b51e2911d60cb814088e728cc44084c31451118e46a84cb17e5118617e831488bb093412480ed00e906de16981b6819f072c29d40018002033a0adc00102b50c7e000831e86430004190444580022532220c001126510f600084408873000443142f780020bda21bc0010ff110ce0008804872b00041ca441580021512208c001133d10360008436880f000427f44038002199a0dbc001036d0d76000886e869300043be432f800234ba180c00108c10bf60008cdc8583000458b42bd8002343a152c0010cd908060008738831700043564165800219220afc00102c9034600082c08197000410040c38002032a05fc00108c500c6000803081630004782405f97f601762d389bc80b7000468940218316057a00ac3a10f6d003e3f681170a42046a005c0fb027900063fb80011056003a000c00b0ec2017402d85690016008400a805f001e046400080bf0162073c2768d1480bf0054010800b022d000e15280028017034402f80c3102a044c00540c381a20af202fc00f00ba016c061805f102a0af641d84c510a90a7e1078d3084eb0c9432081c906e5096e107829083af13bc68a41d589da09d206dc5e713090346007805d00b6030e0e4815681833be4751856f1de901861978e4080bf044c3cb400f88061d840eb81d500be0174060800f00c2206c37288230d39018603080c1001e030c02d805d03aa055c0d587e701a21ec45ff882881a313b402e805b077e16c437184b50be6009414f83e28187075408984ed0f260efc2d88790801f03040308b8d001d030606880c3103203045c687ac8187030c089879d01822e343c540c380c217e402d805d03aa055c0d5805f05d61f0412d830f0186036c02e8e33094238e2061c5f9093a030c05f805b004a14641ee83e30d160eb414fc57f205a0b643d440db853e017c201805b094a128c7008e951db6009476c80db0a0d0a7e02e83011c61096e3f3805f00b60cac1ae406181a2018440b805b00ba055c03081130f3606ac3f38b8d10b22ffc3df40d180c2034442a41d783ae0af2068c4030ec2131441d8491171a12ec007c05b00ba055c00780d1096a096a068c7e701a2096e3eb882881a313cc0d58509053e03443ef400f8356100c0ea87e700be017402d83491c623b247488dff04b615fc07183e31c3a00940078ece84b7096c12987c281831f9c06080bf05f20cd41a882fc8807017402d8569028a1f5215ec05d19b507563f380610ff6017c02e81d5061e0cac15e840708061b943f985f90356017c02d81130f1e0d761ae86db0dba1aec38482f30eca1852201c06103aa100c3fd44078faa0af2201c7f108061f0215ec05d00b60af2201cd7900ba017c40d80010e8212ec3f941d580ba016c0ea82bd82ae15a43ab41d5817e02c40e687a503560af403087fb0fce075435984f30cad0af603087fb0bf61f9c02f805b02261e3c16c902d14fa15fc15e42fd80ba0bf42528e3083ab1fcc25d87f080c30754030878085fb017c02e840283ab1fdc2c887e7018202fc058805f00ba016c1a8838313aa20ec3ca87f5080e1d6c0ea81b51172019417e8e2a880f275405f80b100b6187a201c7e91c7d0ffe15985d287fb162c1d682b10c521a421fdc60711e10f1e1738672870b41f4144435f80520a42198c07919850bc6426859f10a505e673c8e2102f2397214dc2f107fe10e414d85b682b7183c25987b50bbe179c4ef815a831b0634363432f894612947784323a0fa0a3218fc48d063d0c8640286fa863f122c0184301894a3b22178c43908b9063e0c78384856f125c24742ab901e138c16241538b1a054a150c4250c890a5e25d89b6819f020c4174003819e000a149c0b3018e11ca145cc69194d099627c84f517d1086e2f7843c83b3016c02081d883ef1214258419186963b320c5c49d19a22fd426088d6825704ac664415f99a22f9a094c4a1094638fa055c0ab184216a44f640ab8b4e14aa043c69d0cd601f62418116807b120c0df402987f600cc4c68029006602ac1fd818b032200f45a88c8b02c60cec35c86bf0d921004094403d81560fec0198c9d07f600cc01e816316cd00f60c8807d0922062c0d8803301560fec0bd868d0d123d1438587110d92021c37e831f05da00f4328408786762d2203ec18b036200cc05583fb010e310c599816300660fec0c58b3300fa0642043c1f7031600cc05583fb032206c4043815e83ef0fec019862f16360efc2d88b590b4a2caa0c5c029064e2ed40558327006618ac3328033064e2f24315832703160f1c5ca418b864e0644315818b0c0e0ac423a81f70b2225220fbc1631ad20cec28f8d030d71062e019802901560ca41938b0b12a6058c0c58f5f0c9a1c520c8c62b0dea0ca40198a6c83172edc5e6415f86f63282043cd6707f900f623c8f5f09b6)) (q (ReplayFast.packedGroup 6 0x83605882c283fb1514017815b03fa08342bf8145079a0f422a2c20d03fa130c5f2420d82b600bc10683ad0b62142e471876c841b0834600445d8aa63002106c15b005e1abc2a941fd85d6056c01783f50afe11740fe83ad041a23d425f890109cf1a7417d848108f7120c285420d875a34120fec2eb08ba23542a285b902b600bc1fa847b1802301c2d681fd074a3b7c2b78e9d044610f20fecbe502b600bc1fa84ff041a07f405884bf0d3a2fca23dc54502b600bc65e847b07661daa23dc545005e13fc10384e688bb056c017860f08fa16dc1d6845d08f612ca2dbc15b0dca23522b0ca6b11c615822cdca6b0ac3168c4cb45518b5230ca0adc5610aa2056c2618c3a8ac313242a8c15b005e15fc2a8859b17b21584053459b805e15fc25d8be518f21d242b0c8e7075211941ef80730a55154e2d08bd08aa3056c7834545805e15fc6aa415b805e056c103854482b700bc0ad857f0a9a13245ec8713014d153648688d50b421c4c470454582b6337c264852b921a168c43b448f891e28ea290c8e10b4224321a1c8b709922cc210ec21d1892132c475415b826a00bc2f683f5068608340fe815a8a2730042d189bc868704d4017857f0f6a0d0a285c20d03fa00c2284c4891ab914060808c8489ff15fc17d44f98a82150c15644e7997a168c4f744e5816a032423843bd8afe312c1fa820b0a260d0c2a082ad077913663078d5c891f1684535447b81f6045c026847a88bb15fc6a983f508b911ee1fa857f05f60d0c1dc840288c70ecc3478180854b0fd42bf82fb07460a9222ec55f0a8610f2223c0b7018e074a206c9cd098a278a145c28b19050c660a7830e81cb11fc27480e501fa0c62200c0b319e50f962bf8576871f010c0184367875e01041f242af9872311a156c11509cd08be278822105860e8421e4221890210f210cc4c91101071e0e38885098629020e3c4bb0992221a0d0c8cb0976130c477405d8b9a055a017c613045e00bc02e825d0342160430981c70b02142c10c41a180ba08bc017861304ba160430981a1038f31542d8840c834316040bdc4c5195501760bd802f00ba1f3430783f50afe08ac157844711aa13e4264854517b105ee017805d0f9a0fd42bf822b088e0abc5bc88d509922f6402c885f12b606b430e8bed02f61174518417b9ad22c6202ec02f055e1f34231402f845e1604309802f00ba097463a817b0a4216040d0417b845e01742c08c7502f60686261890a82f708bc02e85811782184c12e817b18aa044c5348b5f0b0231d469086130342325423d84d90e8e140466041a18d1610320bdc05d045e160425d8c74819f02fc06780c280bb08bc0bd82ad098601740bd822f111e131c2d3887680bb05ec117838f1462131c02e417b89ca1834117802f05d6071c0d08be516760e3c19d86bf0802105c2f784ed06ce31940b1817b0b4e15446d3873f13b906860d08561098608820bac0fd02e908860d082eb0c1a08bc0178d21116e0a5c1b388fb08f613642a989128343071c017864109ca08ac306822f0afe1424247838f180e2c64295822117da13f40d0805d06560ba20e3c4e505d6183401784ff17ca2e8c0e388f5035a132461d836718ca35a459d44ff805e13fc2a68561898623522a6c02f09fe0bac306829709860d9c46188fb0a9a22da2a9c7470c6a16ac3ac454d88f608bc69084d90e8e244c280c4fd0f5513fe115860d07ea15fc28481c709762f640888395182513964ba84e5071e256a272c4c310c9136635d82db05da1534395402f845e16040178445995612fc63a440d8b4a3cd215ec39d07c100be0178bf3097e2f92017c02f07a10ab652784c70b4e277207ac4bb149100be30683f50afe08ac68680730a120fdc12682ad088200bc16a80b3016e03d415e8f070bde19ac24b8444857b1a9c69c402f9a1a0fd4306822b0a1215fc039824d08820af41fb85010ae600bc1a38759081a0f7a20bcc3b099223d21e8c3d118da130c48043d1899612fc47a422f8c260fd426c822f0c1e0f4412e89831976142c2b084ed08fa186402c839d05fa105c5de84e5022e04dc39e81f706262d5c2798552882f260c48381ad09fe043420b8a6489ff13fc08b45538aa6323a2b0cc510992241a285c57f026a01cc6be81c90386142c113830f20de093a285c3f50afe142a1e8c3d117f5139608684e48aa70cac0d0454580b20bf46ad811688bb043415e845c8a4b04dc0ad43d1845e0abe30783f50afe08ac6868c130eb2338c6af8ac30062414403782af07c20144125422f98e214944c184d9045e184c12e8521177a31c465d83d1045e184c12e8c710976314434588088a4b130c483422f845e141e48384c318e1139e0868030845f149426c81c916ae15fc1178c7113060fd465d850717f50886273822101c914ae6e085768a0f072432087170a0e307c64784fd034216a419589eb064e0dca1e8cc8f09fa0f445ab452597f6071c26c452187ea15fc0e4807302ae04cc247850b817e3d4a247c3450596123a283c4e70a7614d428580be845f0d1411782ad01510e3e306822b0a120fd42bf8d0d0a0201cc2f185dd0b9e111412641c78a0e3434115860d07ea15fc039850907ee093422082ad05aa11a40e342ad8c1a0ab21b3c4e70c4217bc345836701fa0e3c07f45079a1a08ac30683f50afe01cc12685070a12) (q (ReplayFast.packedGroup 6 0x2ff210cc4c30a4d07ae1d684ea837f00cc0f581bf0f8e22142d0859f0432220c473888c837f0e142d08883037e22021c2c5fb00661f120f5c03303d60e1426485fb0c2a1cec20987c7124206b43988a4a870b13242fd87c5143507ae2cc85fb0066184c27686150e6a1aec0f58385077e1abc7aa8600870b0e147aa847283d717ec01986150e6a1aec2cf8f55145e06fc0f54599899613242fd80330b321f145224599899617ec01986150e6a1aec2cc85bd09e216847aa8a34860717ec30a87330d860b7419683030292094a2e9c1ff058916f626585bd1eaa28b22dec3bf1eaa29322ccc4cb0bf6185439a86bb1eaa27d22c5ca8715d22bcc19986d48a17237c2858c2e84e709cc57f8a6e8b07168c4d845818bb60a6a2bcc59f154915de13b82468a9b163c10587128a4f167c5cf452185120a4413b85988a1b16845b644f98cee0f2427c45018b3e2272275c10d022a0fca190c58f064108062c78200892f162460944378b062e421ffc4970a010e262c58696856f0e2415b409389d6024a0c3c5ff0cf1037606e818687e71cb421b43df809e16d21e8cb6f099222ea1e7c3cf0976132445643cf9156130c597416b8d46080c166816b20fa0ffc123815501510e6e1e883f3021e0ca41ef83cf06ba159c2ba858900e60e6c1f04095812a1eea00ec01d012e013c5a2450b92c62adc26bc1ad0e61105e1668115082d0fce1e883df07e6127610183290d460b842da8483812e118e1488445851e106e1638268882f080c0b5907d0d46080c123803f00ea1c9c05a85d28787013c1e143f387a20f7c1e786a3022a179c00a832e87bf180c1e8c3f313e10f360b4869c85530aa412443ab97d212ec5ee4391889616f21aec32f06b90d0e19285e709060a96240805a82d30e741564087840e0b341284033868605a41528087006605a408982a50686149a1aec35d0056016a125c32513e2080c166824a854b0fd41528169050a00ca1a1c34300650d9e2d08b8686870a940b4857f068620242328f52864311941904343854a05a41fa828582120d22139c6e114d508062f282e105c60804675409d850a02720b4c1690afe0a94019820b0e260d0c13984c9014d0d0e1d683cc84e700cc0b4857f041615320b4c0e9054a15fc0b4880908ca0e9c1ed416981d20a9409183d081d3185c26480e882b70eac55f40e98e86315a061c1c904ea26940d18156810f00cc152808700e60fd42bf880913e21a8c170810f18be0d72043c2a5006617c41fa857f101227c419482030d46179c2f282e105c605a40878031051e0e6c20d83908067105c0198087054a03a4139815b149213244474087854a021c01987b2810f14dc019c0e9054a030c2bf803306ce056c04383a71011030e06182a5068631542c08c5119be239c0534343882e0a941a184c9088a239c29543ab899222821a1c41709921482061c2a501862abc09840c3805e03a468e8033054a0fd42bf880907be0e6c1d58417052e0f8c305807119c600c42448acf0a1a143c06182290aee16ac1a18445157e15e462d44458992185a20bc033054a15fc7a943eb8c82072438b43df80660a942bf83da852f0a5c20b4321875219aa098c5670ed903a6152803301d204c419083ad0afe13c421783df11ce4112190c0e9054a04c41d6850b054904c607482a50262239c1904131814e13141f540e980660a9432888090b620e9c152857f0cd60f42019c0e9026215fc23182a50262119401983218c9a337c2628c9a826300cc3b640e993e200ce152813101d200ca098c2a50c3a04c2151cac509862272112cac9098622820bdc327059a115a098c033054a04c4074c8e301d22462098c2a50262048c09882a507a20c84112834d05461c040bd83eb98321684656417b897e31e46078c7f18ca33fc1f5413190123c1c15284d7043a16040bd860b02610c862228581093a3292098c3f50afe3414671839b075600c409883208ca3135c2cf864d98ae1314656464998a212ec638464594be173e2628a488067173c01982a508ca19141d3857f07c201cc0df4645854a239c293c17b0b02135a019c033054a20241c2c3ad11c500ce31b80330b9e00bc2bf88090bda081c49885dd15860e1422485270dad18ee598843f066634aa31bc0a7097618d660785a118f118b607d81568b9f173c1528603044a06fe1d384f11ee61a2c2408483037e2d12112c45f07ea3dcc0858481088208921f2c2d9150d08961fa843d044a1be445a83e48c3f38c40a58dfe8b9f159c15285cf0c3b119440445cf854a184c2bf86430c06117c78380330c1616f42ee85cf0c621084682821c8c07159c40445c9874e10ba289c8e908790a2e59f828a870b092413b828884970e1412541f9803607e46ba41bd8b9206f2157c9e9055d13fe62984c912110ebe1d7839d065d0a6e2f382e31a450386070829a853f0ca414f42a58afe0a942ba8513040e13fc17d42a58afe144c2ba8bd9040e24c42ba84bb0992235422e82a517ca04c43da417b82f63152300c5a1144d17362d08aa28b8b17144da85a1137517162d185a9179d085e10b8b688b6f0e942b7c2e10559158623e80150879151607f811889ff0ecc22e43bd8ed632f20fec48909b1056e1d684ed196900be017815b077a0eb41e681fd075a15821dec1fd02b600bc518820b11a20ef21e6c20b09fd) (ReplayFast.packedGroup 6 0x30c44c81d5041e1db479d85db0bc2179c19282cd04b507561df8cc481db0d5417580c304160efc0ea40c38186184c0768842816b02d406281ce81db030c19281d707960f4479d85d105c205541cd80c90152228c12440c9864a0f442e8815501da184c16588490c8209d4064835287a3184c192823f08ae21221e5c1d701860c941df83cb0ba2043c0aa80ed0e520d74107809b12321db21e5c24303af0c941e58f3b0ba20b840eb839b04a209341658230841f0e8c34141d781860efc19283cb1e7617841e8864108ae075c107876c87a3184c42443cb8416030c12583bf8c260e6c2c940c98192069c26e846f09a503b605a80b301da0d4c054425b821e17c40d6825b0512026c05a8d728763168c43c4265891a255c1328bf686e322cc1b843678486226203ac11500e90d6e320849280b70c941a187b7074204342b7805a85a30ecc23642c986b60d9a15acff113dd030e061881f0c82210c35488991afe0e0c7a68605097a16e41218aad1c7a3b7c70484a502962332150caad180d0496481812515b9030e15a80c31809083e19285bb041e06b416886630542323416440c3864a115c3208d1b112e08fc06142b58762167c15a8cb887632fcc6738bd886cf31b465884fd0dd10d6e67f86ed0dd10326064903c8483069c32f80c906a507565358bc50482075218ec0f308e10c5e15c804d1e350a6e305829b09660ae42448646848320ac66241d5978a07546628113064a18fc7a88f651132090406182d797c62f5c25c8bf0856b27dc0d68d648483055436641d5978a3314192863f06de3d9444c86f51e9a234c2ea81d5048205f61bc817d06e10abe2dd820f07bd075631f81d4854716441c141f78c1e04d40fb42738b1e0eb4273427188060bf412f41e388d214ca0dfc07308ca0f720acc15915da05640ad803315521dc45578cd70c2a1ccc54e8f090b1506b619482a282b7257c0acc2af03c606b42fd815b006609cc0df86150e6a1cec365841302b22d8c6638f0304e241b20acc1130bf600cc30a87350d96245c4e889a9063a05640b18a39097609544ed42af83c606b413985fb02b600cc0df86150e6a1cec365841302260ad45a682af13c90ad62628cde855f0cb4781827106b5078e2fd81ad04e60ca40df80330c2a1cec20987350d962d8c10181e284e706b401987c714d5094e22484b4837f2f140d6c1ad037e0abc12985fb006618543998f090b46271457f8cfb155e26f20dfc253037e056c01482af054600cc0d682af0bf618543998f090f8e159c13942af8bf606b401986150e663c2439a86cb0b3e266c5ab8f030b2e2bfa0d6c58302b606fc12981ad005220f4151c72d021e04241f983a306b9094e3b681bf0bf600cc01483670c2a1cd439d86cb0826202415a820f03c60b5a0dfc5fb02b600cc0df86150e6a1cec365841304a60c5c15783b102260efc15189b8877f044c194820f03c62cc425d8b3a8763056c1298113073f167c32442af8c260abc089884907b20a12157c1130b3e0aba18bc76d02b6094c404872d050a154a181c5a11645094e0ad8253070a0ad40f58a490976293a15ac3850b850a8e1d484650e0641141ee4253870a14da0dfc83d035a06fc129815a853f083c39683290b760ae41cf83b1065d094e5b8820b00e6163c1428251053e0c5a112c3c9056a08840c041eb87920ecc0c08cd5044106fe089815a835b00cc3e38a2082b7056c0d6889f098613242658ac7154e2af456c85b109da2adc1df85a515c106b60ad890d02b600cc26481bf172625ac0d68253066a31620dfc1bf0996056c2fd8033044a185439d841303d60a8c4ac84d718050a8e27685fb0066185439d84130b620efc28585a51302135c65b41eb8bf600cc30a87350d762fc47aa85b114d6305c4df85a503d6328a112c15b16ee2ecc2d884ed170a0efc5dd41bf8986056c2fd80331742185439d841312e606b43988c7a82b706fc0ad81bf05460c0c11286af0b42226a112c1bf04490c0e0df8501054706fc0ad84cb037e0a8c11286af060613b41df85cc86071abc2d08ab0854706fc15185790b62167c55942a38b3e0a8a0dfc43f060606fc2fd803307a218543998f0908e60f2c2d1887110f62bfc2d585ad086e21d21e5c1bf087e0f2a239c303037e184c2d1884687a30f4421fc303037e17ec01984c9087e18543998f0909d611cc2d1850c89d71324275450d90e2275c57f85ad0b5610dc4e744eb8986168c4e54473837e0c0c2648c26887f132418181bf135d0c0e0df83030a550f460df85a310d50f2e2d1859f10e50c0e0df84c309960c0c1e584ed07a21abc1df85c487a306fc26185a313b90f2e34986af137d0c0e0df83030986215a181c05f043316c44e041bf8bf600cc0df832904320c0c10783cb0c2a1cd439d86cb0826078c45b43cb8432230a181c3cb043306fc2398219099200cc1e883030bf6185439d8413127a06b41298731087d0f4610783d10b4223745bf4473806611cc2fd86150e76104c10c84c9138606b4398859f18a511ce10c84c914b908660df803304320c0c23981eb163111ce2ba85fb0066086430a873b082611cc0d685a10e6213ac2d88c2c89d711cc10c85fb0066185439d8413035a1cc4261859f18e511ce26184730b622e02239c59f12e108660df8219041e13e40f5850c843315d42d082190b62))))) (q (q (q (ReplayFast.packedGroup 6 0x1b415180090102080c14f83df0b6a011c3818229008201b400482a30102080c1ef85b5008e1c0c03786a3053e00341a585811afe083c30f405f80be21da040c081011600241058847052e0322045c0090102082c006834b062e0a6c2ca81590b720452040c00900820ae42f283df19da16d4023806d0e062702036c0c3001201041ef85b500de0f8400485b5008201bc006859102120ae40e882f50ad10026020808b03f60824004808108b602f405c820b04060034049806d00e2073410c851903ce14ca040c0b1079901b61a5806d010601fc05780b901760fd406681cd0196133c3a882d50101024e004804101160824105820303f600342c88243043235fc0498569020e0f3422d80e4820f02c40ac876281cb13b416183cd07a602e405e85190a65024e2f8809302d202bc05c81cc81271a742ef80b1017203b41ee40819d6a3b1c1378e2680db0af41564009801a01042f880090bb2177c24a879f02d90026006834b0082022c101806d048607ec7b9800901020fd476881070fb10206086813f06960744156839d0d0e0b0c28886291e2e05641508565016a020474084c1035d0026006834b0082022c036824303f6275400482ad07ea05dc768400980e20e740e0800904a611c2036c08b0412082c10181fb001a01b415680b1002a2702047c15913ed022e020800d057204342f385db05c2022c04984ed079a02e405e845b071a09a4047409380820ae42f3808b001a16046bf80931ee618cc07282e1088a2fe2072c2450521024e0e8834b00da15a41d784cf0d0e0872045c04105721794045858f0cdd022e2f38f73138102062888c6f016a0494720406d8696116c0724041808202046b6803f1e5601b40778533011616d4101820b028e0eec1e0809307f1051e78c89c0811701040408f2b1ada03bc29980b700da02cc057808b03f6082c15680b1002a051a045c2b9021a179c2ed8231065e005404582699a461462073c2751da50206073800d017202bc0e6834b072e03340408569099e1d543a787070eb9039e073857504c2082c15c85e70bb6231c421422991c21694483420f8b96169455c8c3306722ca20bbc1590ac905c60ac8565022b04ac76940ff8b4a2ae2073c04109da043407382c30aea16dc32940e78bce0a92020c00d008202bc1ab8d6d072e039606680bd0172074428a80e500ca1e1c08387d30dd61f72072c7530ebe1d9c3aa874f02e21d72020c04101ca1274157880881cb010435182030bce0b8408a82ad002a03942c38521058e039c134828e81cb1604010408b98c60392020c285001a03fc6b68041016616d408c812104860404059815913ee3c5c15386290c0e05bc200808a81ff00341a5815903a217c418b8569099e083c0bb82610b0e08a410481191e8603fc303881e84530ae42f385db05c608a218bc31705eb16046bf42a182b2083a045c34b01160b24767428586ce0ae44f882318bca16dc16242299a46207a10ec51103e63b3a107c3b1121d080666681e9049d05ae0958eec801b00340b58007001a1ca414289f0813717942ed858901360e441f1409b8b120dfa03ad0711921003606180750c82001c2f88f3b0bce17842ed85e505c20c1c1e6854500de003419285d1000e1e1404d41e788ca27020ecc5e50bb634220ebc319015107061ed824307b906a62c8872e82fb1324482416f95160cf20a8cc310b4a32e203ac0c300e9051e10189c08213087448840cb9c0e39ec0a38e3a8193169c65c40b597b61e2423584f5190101d60038f3b001a0c94412872900ea01bc2f3817d0b6a18a41d782c280eb001c79d882505c2003412882470b1201d202fc5a7120d00361668f3b000e1ca410089f0800f001c2f0862300be3cec11f8f2b0019001e2ba805f000e0c942f887291eee082c06585db0bca0b840ec80b5008215141d282c4816b0544259405f81aa001c7a8805f098e017c192881d13e1026e19280c880bf1ca404d805f016a3ddc35189f0816b001c17185db0bce348c087832506ba02d4061c20306cd02d619280c3041e0b2c2c9816e8137001c04d81fb0412182c2f882f50866105408488c68137001c3058f3b0bce0b8c04d8d23021e12b40d482cb016a41441bf41a9848e02a411481a706a502d6165823b20a2016a02fc0b5064a2074263805e816b02d4166876c82df3cec12682e1046102d605a80c3041615d2061c0071e76091c2f385db05c2228c04d80a8816b1ca400385f1016a013417a81fb08661054084848a816b09442c28574813705bc2594075914602d4118405b8c160e542be400183de00042be4007864a030c089800700ea0b4c075835b03ae0082003c0c306de13b400383711e75001e150871d01860dbc1a1805109da0c940fd835b00b60ab404d83871a2a06a4002800703ce0d940e043718bc234521a1c0c306de0a8434e871d06850dbe1b788990186044c010436f85420d9e10589f08543030c0898416816b02d4054427585423002125c4f10859000e125814b1c66383c0018e3c8497052c71641d7864a18fc1bc40ed8a521412064cf3b05c20dc2061c0c311a603b4192824b03ae115c0bd80c913ed092e1b3836e83ab09844f840ed83aa03b40eb82750496209479d824d05c20e6c451424b81da082c12541d781860b5a076c0ed03ab030c46940ed864a03b4394810f06ba) (ReplayFast.packedGroup 6 0x3b747758e3b0636202c2538b38815b0c9c19140ab815208dc007c00f131501ee0088055064e089c054807b0bde03b41f1407b846e262c796816480ab004c35b8227044602b405481a906aa07d482b8055018e06540cd816d0b7e00b40f4834102e602d41c0819e80ab02a4056822303ea09441138f2d02ca073c07985c9035208dc01bc19f02a1004e0a780a8802309bc32080110d4a27c2008cf2b01a20d94008822b048e053c1ba8c1c802303441378f65002600dc00882d31ad9004601b80110c821a9402a837880af067c0554055807e164c12e8d171d3609243ba82811dde3acc3928803056a126a01bc011068e0be401b81b70b2609742188e9b049a381c73d805704f6035c759807b03720a747ff9013030a060c71d81031cbd00de2c9824e80231904352834506aa09640f48011007e08e411e823504ba388c73d8eb304ee3b0c71d8e89052a01540c2812c8023190435281e904b2088c28d80f906aa08ec119825d1cf6381c71d80cb1d12035c01b8185002103e62c9825d04a2032c41b872510ed004e068826f1eca072c1b280130b26345a009cf2b04460344137836306ca19047b28593108609442768285040a086c00940d184de19047b282f905d204f40548373059618bc29d853501a2057c0d288c9061e0a642b4859304ba07a473d8e071cbe09dc7688e3b1d66035c07c818e827b09bc0e282890c1a08ac4648d2502790a26795826f038a3d94144859304ba210c6d884ed06d50a2632082e905120c3c123813d0056006410a428984460a162c981f504a109de21885bf1dba110c777426f9eca0082134c5110b7209d41328eec82e7381476080d90fa23b0475881731d0d09862c6835884a70954129869c84b7100c2ac848284ab150c2e942538bc60afc05841f98c820c9c166837d05d20d6c0fc8d3a8497081c1be907d090908c6276843d01620e94161412585fa0492025c4ed009508a62c781a913e611941d48c931e31054e320815313ed0886115853f0b0a26520c0c01511a211ec0c0421d87460edc17e41ed8c1a07b210cc5e705ce010c08b420f995e24442608c7c82db145c0b641398272101a03ec09b00f904162f185e70209082e2c889d48413006402185e71a6d07ee27481fa819313c4064824a840716241fb41fb88fe05ba0fac04d042907b660e80fb1a6d079e172880c83bf119c1ee41dd838a209a009c0b1002504ce099830f174a055a0dfc02b05ca088c69b407d80fa3dca01ec009074e3dcc38181bf007903960728c4c83b73bcc2b88ea083ab13c41108512823300cc004811882fb119427783a70a621a7429d81df20ae10a208cc17d1a3a04620beca6f0b3e002453587370e6a1aec0be41cd85b60f920c3cf090d86061a0e0c86d0e6906ee1798555175106be0f6817e835b049c532419f826220220becf5515d9004e02182c30026045a00ac4810029037e1c483fc814b1a9c063834b045614b406f80a4801f011c007417783120cc20b6c1950a9d04fe2d28c32824f169451d409d813a244a04fc4e1013e049a098c13100d9043658784bb1621026608689c880db01b404c845c814f1b942e0406d814e01b403b80330c2a1cd435d800914920cec59840a780da00cc00484bb00ee185439a86bb149e0cec59d406d801200cc0b6806d0eda002409f80a7077a238c01985f70c2a1cd432586bb0012123c1c98ba8827f04fc47b82c482db029c24784c907162b34489416987720e94138414788fa010c26c8116827f04d43da41258c1e12a433f40a3859a028a08cd02d0f8a0b6c543406d82b21db44c5837d0ace0b3403641158896114433e410f8c5e0a42086c5a913f1042660885a913c10396262817c81672f7426488d8813b130c63f4093816633ba047c6c10126023c258404980920272025c0bf0a75003602584628013003400484c703a902de1808f22801b0024263800d13ed02661d688ae809f1fb40dd853a801b00342638008801b27c41058613001a002440e82df0c5e1db42a684f9009e0b146b085e30bae150404c80e5044e0424189853901f6100c087810d04aa193a027c9f104161db427c854d0012013c1d180b701ce04d438d84390446045205bc9f1041600243b684f9009e046407d854d001a02dc2ab8d510ac60db463540b78c2627c410580090eda13e402781190202153440e86270e82210a04ccb45008e1a7c04c8427016e2b9a08ac60f001a043c3b4813506ae352c21984b681cb0b7c18a908b01c904362f181091aa214e432e833c8213067c6a5833c820f0f5c16140e585be0c44006906f01c9039e5ec84bb17c9039618a87eb048d032634f8426811f023c2d380c3898a274a034c069099a156a05dc3a7108102be2d288e48137013c023870281273294047c5a713cd0026047826100120ca44f8408f801a0024194808e811715b42b58e9e80d32d4c5dc832d15bd010621d878d067229ec57e400980120104034810f040606b404586a305c2176c2f085e70836096a034c0410d46176c006834b00d21e7c04985b901ce172c2cf895f198e0ce45b140938b0e01a6020820304d600341a58009028a0bac2ba807302b21594034807301361a8a045c2bb05110206212846280d304ac2dc8e8d1c1600dc034865b07da07d40ed81dd1d4609dc75b406d8c6615da020c1d513ee00340ac40098082)) (q (ReplayFast.packedGroup 6 0x17b42298849024a015a036c0050bda02dc1438f0c804b081c0048677004a0b3c01382aa804b159c4738207058a0e8c0258067048a0b3433b89610b1a0014204826b0bda009442480290c62109402b80b90271015e11d8159197e015c0a2864e804b018c1038245059a19dc2c688e7000a17b42778f0d00520a1c215806d004a06940ab884280db00142f68f0d005213bc10386770b1a239c26988428097081c33b858d11ce01b40d18199034e012c699406d80da081c167807f080a09fa036c2cd018e41ba033c5670b71018e11d82450b1a159c031844f0a5d018e2f68005040e0b1420e863104fa00a44738567083e021416382cd074619dc4b080630bb6333c0188611108604bc18781330809018e2f68005040e0b1420e863104fa0b342b382c5083e02141d1896100c610141a581a308c1018e162808512c2018c10e817080c700a404282c50bda17a4667831f056d00162ee86210c4e159c10389310b720b140318005067e0a4412280d480c717842ea80a30d4e0d2c052906680c3081c231405780ae382426f8e2480af35dc26f8e1f0ae23862029c02f0231013e578811915c501262688510807300e40248c050066301c39b81c11631012e2778534809315d4130803900920fec5f240499632301c554833905ba061c35c8f54808b1ffc41f4039801228c201ac64b0d7606ea016c40b06750036028800c804302d408c8021051631ca010c28b00e900460948060801f147c47940038042000c08d86091e9a18a4104802d022e0bf427b4003801e00841ac8011000608ec11e81d1005a318446a8035005a3184343811a806b11b428882651c0a39e476a8ee51db61e1c760817500a6035c01c8067086a0c2472e86591d9e01e406e401180420d640108609044e000c11e823b046e046c01684f100220a4c6a1800b006a011c17e834f062500d600581d104d60a4420281210d6e05bc01a82650f0d00d60f98e051c4205e432a4011844608ac008811b09e210bc023820c8023046c01086090bd60ed41ff8011022d003e0108359103e003c23f822b04d1004e22585be801f003c4e0401185ce3d22007c4f1044608ac2c986090bde00b42a485e900860bf2001c0030bda0114071800f002609cc01a8011045100fe46e806c806b239c0fc401380ae163c2a582f909220eb439088e3002601ec01780ad1d363b5c75981b90d423ec41f78659006a08fc0388063058500d61278e07007200d41cc8e2308120122009cd410551003e025802f001e004c001851b009601142f680e3044200fc050806f0da608fc077877504ea013a037c045009600bc00185ed01c6004c276824b044200fc0508e9b05f2093c703827b1d6606e47d8865900de027c01a8e2280df17b40378d56807f13b4036808709560ecc01f8f188143157434e40878bda091c036867700df0d842b940138026000a022c003044608ac0228239047a08d4043806f00e2237403680a100ae07e411440a191ba01b445e8273075a02c403182f7015603f46c04087847a08d411588bd007e210c48c88bd015a27da022c003008a046c2c780870456088c2a5835509220eb4100807b005e02b47038eb31dae08cc01c8ec301b2019c32d866107de16cc1cc80d308120284711407b917a27da022c11b000622f4115804b005e008412581e9044e01ec056823304ee0112056c06d01530ecc17d40459c0e014c759835505f20774761800b0242036414a8e3b1cbe06240bb804520ae032a03dc22b046e06040364057917a0632025c0030026092c0a94013917a0082001c00302350046017800f879e068456681c68007003c320851b002206a42f784ed0432004c07181ed1ee6010c08b80fb061e0c541958345068e17cc02580bf019e0d94298811509e6000c083804f025600bc35a8e9b1d863b9c40180e0809f3b1474e8eef1dbe113477440038c8213b40278247049e07c42bf8003035a015681a82f28007244409580031c11004e0078011044e13b42f7864100260d1c1b4804a8027190417489f0801f00440d4818d0022004c037800f1a1a08ac17e81ec801f17bc008801300e206a402b800f0472064c1b0830e808b3b0c022872501ee388a007c00f0022004c0d4807100ae17bc071810703ae0d1c09081fb0a22083c01782c91dd5003e00880130bde01bc11180b1001e0c14185807a801f02a40a7806f044602c411a823d035201c402b802d0a2e3cb40d9833d001e089c0d481e90b7e015202bc4f100c60b3411f805680c73cfc05640138022004c306822b040616240df82cd049a085400c81d91a6d004e00982cd13e10156107802f205e0342009c0110352063400881a900aa093c2bf8013068e04840fd806281c71764082406386563e3c10785110592397435a821680ab00440d4818d00aa004c008825906160c141118347068a06a41aa812103f603b412881f5064e038c14180f9005e39ec7038e5f0196018c71140f98a2202d43c3891081c7038c14640ed824207ec11b85ef102602ac2f4819f056e0b041ee40ad8c521bc202ac01306160c141a38055002102ae2dc851101d9015628181fb0bde073c079805500f7204c2f44055856e0f72009c0a9063200440d4818d0022004c35b8227015206a402a807b018e06540cd816d0b7e00b40558251015a0a0c1a080d1005e03b6164816a81a3) (ReplayFast.packedGroup 6 0x2d142ec85e30bce088c7e383dd0622110422f803703dd006600483a709e2010c00c806c8087002427883a7022e011c05d8b5d085900be1d3807103bd001e08c800700ce2b8a003c0070c260e1402740078232001c532402d9dba128477540258116009464e802f0012295c0168587192900b604c8d1b193e17f46478ad1168e073429e832d005a20e41f4874d18ca127c31c402f80a20262012c06f11f601dc02b800100fa009439a8c8f006a3102012c057005e01dc04c804303e200e40cf8025127e178c2eb85410d0a015202bc099010601dc02b8321007101f65a3807700fa046400087350d760bb416d859f00fe327c5d6873b08261cd43658d2920da09b447c407d8012295c03e808711b6021c04c806f033e08440ff8831046223ea043c10900de07ac47d407d810e020a037c0990012051401c809d013e028403e819f03e201bc0418a5318520002050c09d0992310204fc08b013a327c004811900021cec209809f1246233c507409f813a046400087350d7600e400481450132132417981f1033e01f4620409d993a25e4045809900ee346c64f8c8715a10266644800914ae2d1c03f8bad12f206c41bd8c9e81172eb403fc07b193a327c03f802f01162b345a3408b80f6016c64e4087805e2d0416d81e481070464647407f80f601fc64e4057833e07c402b8ad080ff01dc568803305b2079203bc00914ad01ae38684af1845019e17c815880c303c40e9405d82323292002c0051355016e004804a80b318b408f4053835a0bb4035402b802231d401580c080a316341c1402b8116076a002c5a316c5000601787370002347c050400180020014017873713f200ac01787370da100ae00086af000200140178737013200bc39b8550800302842fb802f0e6e3304017873700021f3405940019a1a00bc02d80590e6e014c028802b000201844a2805c80c30144015802904fe02842f98509072a125a000c02904fe02842f98135160e036c403850f00c200c4116800080c325140cf405d899202bc27f402b80b600bc39b805102c200ac178844080b7159c0284059805e1cdc62d4053805e1cdc3e680e480a300bc39b89c4809b081c01f404385e61c1481a40378566020c0c5805c804b261c098401d83e2067a00dc0a914bd003600685b111c62022006c5b1075a2022002c00d000a006c372801d00a2016a00ec6190c4a013412f801d08fa009437d401b8dca006a00ec0091025006e12b801b000a010c3438025006e13c400e4025826e019a002c005008600a4103805300b20094331804700ed0096021862909e200946b240538052081c13f800d000a097c2a081fd04e1010e372805308fa010c02dc00903fa045a029c49900b500362f2800d12860b7c17282e7001a20242788d61010e158408b400d801a0b94173805300fe00c41d085e102d22022029c2df014e0b94173805310120b94014806080a711f42d884f1066e014a006c2e500520032043c029012e0134231405b8c3218a437a401b8012046c24c81468003182c00d80010d56016a03dc63f1e2e164401c405580aa01ec01c803d10120fc4043876c80f7027425d8c570b3e027425d807b073e313a04ec07b073e31e203dc0e700aa01ec190863680ab3c1c004803300aa29ac63c84bf0bf240b416d8b4e80ab167c02a8c71097e1dda02ac07b001200cc04f81f100aa168c04e4055897e17e402a8a5e813b18d411289dc80f7027414b80ab013e07c401986130e6e1cd435d82f300f502ae283859f0d36130c63c407b8012020201ec03d00f502a619d8b4e814b16344e040a3953632a2001c609117e0d642c680030c463d32050c02f0c29027e4688130808b06d402240798c7a01e2015c0190055021e1d68252807f25ec01f408587920602040c04b14d900062a38000804b081c012813080f70e9c2d884650d3a05f43bc847f1f8e415c0f140798c7e01a203bc98b0c8501d603685e30ee501be1d684ed009a01b2029c015071d012e2cd804b00a6081c03c813080970f9c53785f5142a01bc52b804b149224a40b184db0e2a1c64384840f0c2a416403a406f80a601dc037813080f3014c0258645127e00e203bc04b1492191426484bb0072223c52783eb03ee0562029c053149e012c07a405394ca01dc52f80530072012c52485a514760464264888f07d6288458384f314de1ad41998a1480a7014c53240778096173a037c2071325012e037899300ee2994037804a80ef049c037c06f00ee0e9c518406f80de297c04d8a3080ef01bc52f8a3109e211941ee807300d901d60178a0080df12fc51885b1149d00ae013802b0a4901b608d811702020b0a033c009022d018e004811a80af00cc131404b840e04c2012c025009624c42eb82b10052081c05488e701ce3012025c5ed000a081c01282fb1a6a020431840258b1a00944738c04804b00942a18207009600a413f825b00ae07f40ac40578a860df469d82e88097081c46888e701cd009647382070ace00142f68677058a00940258029064e015c13a857f00ee18543998f0907562dc44d3810c80af239c2c68c04809718c42128290804b081c1638063004a02f4063806d0cee1634473804b00522122025c5ed000a081c162861b058e018c01280bd018e01b40258067074619dc4b088e7081218c421080bd048a0b342c6856704d6))) (q (q (ReplayFast.packedGroup 5 0x12013c591000900862c68004802f01ec002400d99822f0463a804516bd001e00286291e2e001400686291e9a176424c8006801b001427880a4800f1a7416187b7000e00143148f17004218cc1218245021d001e00286291e2e16442364005800e001400b88e70071000601c800d002a000401c83fb0245006e2bf801b06ee004200dc005076600442b3800080230044014803100360972008c039005200c401782f90afe0f5400a809309ca01ec1a8801113aa00cc0a08cf1004d004603d857f05f2024c272835113aa00cc6a1814119e2004401a8bb5174613044614035866a04fa008c01100ca23d2017c029061a00c40178ae2806701ec4ea89a500c20782018c3ad05a100be1868039002a03fa014c039075a00a400dc015003500a62bf8382804f241c65d8bbd15c60cd4032401d8942128c3584001800227ca00dc00102a1005e00089f6800f00046b2400592ee0006003815900021cd435d80170012184c0178004800f0c1c01c801b00aa001c2c78697069203ec371401b802e001c01489c0802f001c01880290012067c0f88026800f001c01880e9000e00c401980170036001c0bd84c500b9006e004800702f6000439a86bb098a006a00bc067003a2b8c01a8017007100d600e8648806700e4003801d009a3142003c9c500661cdc39a86bb00b6001c0f882f2800f001c01f8038800f309c4e08613011e00d401c800700e6002404d8058800f00d425d801d000e31c201ac4c900bd00c60268038805f0cec0404029802a00e2013c033003a298c03586e706062d5200ec1190012000439a86bb004e152c00e8052804f00e400a811900021cd402d857b0d760cec17785c70aaa2254598402585fe009200bc70f000f001c00b81c9038600ea00bc01708f2001c004802f174a0f1c4078017000e11e45d281350d6e00d4014819f012a074c0cd8670802f001c0f38035002e0814166819f012e0d7a00bc00703fa001c00b8031090e04ea00bc009005e005c013811e806b00240d58007005e000439a86bb08b200d42068037098a297c4be82f304f205fa01bc45912d206bc523403580021cd42d380c314be00d4624402f8dca001e00381c902b5001e0178123000d00be08c80090962046456b838514bd00861ee803880330d2c015804100d206f427a8782802b00547b985d90f3d00560048019002a0e9c2788075058500560218015007a00dc08c83a7022200bc06483e709e20b0c23b868b004a16c4042802109aa1c547a28b4a808700dc089804a806f0214360802f89e20e9c6b081d504aa00662d8805512ed00561d384f11ac20064039868702160b0c00a802f045e) (ReplayFast.packedGroup 4 0x5c41683c2801b0114014803f00a600340aa803900060f8402480f30012117c21185b9003203140cb80170426138a00cc029007a16e43158023003208cc191401980a600fc02480450052093c00c80cd059d00364f88005800a013401c4005804200d42eb80551896001401485b904ce003400e803f006e00d42eb80531da63ab4765859d05ae1a643b6400d805216e40028037004200d42eb855f00a600fc00f801d1d923b4476980390ad6028c001800d12150076029803d00ae010425c8046802f00dc015815d008200743c1400d802e0032002c2610009006600b801880af01e40024055878a0012029c9d50009014610580048083005c020404f802e111a026c0df0009012e00b84ce808f005c31d404586b20012021c017011100fe1c18004807b3c5c002403b802e2e5201bc017069500d615380048067005c5da4007802e0742001c003000900060028039117e005c0038001099e0642005c8bf0009001e0028039000716447a94001807200140008e03028a082c2c882a31dce0fd40038003029638da001c0050012000c23a40078002380c0a68e768003001400480331cee05140a48e3701f604740008007001635fc0ce80b9000500ce00280eb028a00cc1518d6c8067005c0a281d080630a8c002402f800a22fc01c40298b0e)) (q (ReplayFast.packedGroup 3 0x3142009c4fb18b5003601c8027006a176401e8629006201440018001002a0b0c1a6801b0059000e00180510071000e01c8031001a00cc017803908aa000c018800d19622b6c0048a5f1202321c4bf400d805e11540068013000e00dc28e4013805e115401c8003012200c4120800d000e39c42918e3102922402006c039004e00f401784550006015c02184c10095001e00380270071001e01f8007006a176401e862900a600fc0aa8039000603cc009800d002e117c63b802508320f8200bc4e501260d34208802480270054027831c801b014c01f8049008a00a400281550072000c1f0800d09ca024c0b380130286) (q (ReplayFast.packedGroup 2 0x124403140038002124401c8007001201cc31684e30072009c68240018072009c01a85d9007a18a4005803100a2000c00080070052001461d801505860044049834d0b5e0f5473d8eeb011a269400740058072009c005803100a20014004800d1892004c00b8eeb0482011c76840178076316c55f8a49043e) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30964 : (runProg 6 (evenMask 217) (s30964,get4 s30964 0) p30964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h56 h64 h74 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s30964 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4530,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R (R Z5324 u56 56) u120 120),Z899,Z899⟩,⟨(R Z1920 u117 117),(R (R (R (R Z5702 u36 36) u56 56) u117 117) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3031 57),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4787 u36 36),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R Z5425 u93 93),Z1107,Z1107⟩,⟨(R u121 Z2117 121),(R Z5816 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,Z7458,Z3428,Z3428⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4886 u56 56) u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1363 u28 28),(R Z5514 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2418,Z6080,Z2418,Z2418⟩,Z3690⟩,⟨⟨Z705,(R (R Z5043 u78 78) u117 117),Z705,Z705⟩,⟨(R u1 Z1672 1),Z5601,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,Z6448,Z2668,Z2668⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R Z5349 u56 56) u120 120),Z943,Z943⟩,⟨Z1961,Z5741,Z1961,Z1961⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6998 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4810 u56 56) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1145 7),(R Z5442 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2194 44),(R Z5837 u127 127),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3500,Z7603,Z3500,Z3500⟩⟩,⟨⟨(R (R u74 Z492 74) u78 78),(R Z4942 u78 78),(R (R u74 Z492 74) u78 78),(R (R u74 Z492 74) u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5535 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2463,Z6224,Z2463,Z2463⟩,Z3763⟩,⟨⟨(R u71 Z746 71),(R Z5221 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R Z5621 u117 117),Z1743,Z1743⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6524,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4670 u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z1009 84),Z5373,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1995 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3306 126),Z7262,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4830,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5472 u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u44 Z2249 44),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3570,(R (R Z7694 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨Z544,(R (R Z4973 u78 78) u93 93),Z544,Z544⟩,⟨Z1578,(R Z5560 u93 93),Z1578,Z1578⟩,⟨(R u121 Z2541 121),Z6296,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3875⟩,⟨⟨Z790,Z5262,Z790,Z790⟩,⟨Z1762,(R (R Z5644 u56 56) u120 120),Z1762,Z1762⟩,⟨(R (R Z2877 u117 117) u127 127),Z6600,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4364⟩⟩,⟨⟨⟨Z141,(R (R Z4739 u36 36) u78 78),Z141,Z141⟩,⟨(R Z1070 u93 93),(R Z5402 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2058,Z5790,Z2058,Z2058⟩,⟨Z3357,(R (R Z7361 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4856 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),(R Z5495 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2344,Z6008,Z2344,Z2344⟩,⟨Z3619,(R (R Z7756 u28 28) u92 92),Z3619,Z3619⟩⟩,⟨⟨Z606,(R Z5007 u78 78),Z606,Z606⟩,⟨Z1634,(R (R Z5580 u93 93) u127 127),Z1634,Z1634⟩,⟨(R Z2608 u118 118),Z6368,(R Z2608 u118 118),(R Z2608 u118 118)⟩,(R (R Z4038 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),(R (R Z5289 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5673 u36 36),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u121 Z2960 121),Z6708,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4548,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),(R (R Z5328 u36 36) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,Z5710,Z1924,Z1924⟩,⟨(R u121 Z3048 121),(R (R Z6847 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z264,Z4791,Z264,Z264⟩,⟨(R Z1124 u118 118),(R Z5429 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2125 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3451,(R (R Z7529 u28 28) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u74 Z469 74),(R Z4893 u127 127),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1384,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1384,Z1384⟩,⟨Z2428,Z6172,Z2428,Z2428⟩,Z3708⟩,⟨⟨(R u7 Z716 7),(R (R Z5050 u78 78) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5606,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2702 84),Z6464,(R u84 Z2702 84),(R u84 Z2702 84)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4618 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),(R Z5354 u36 36),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1973 u118 118),(R Z5746 u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3202 126),(R (R Z7178 u28 28) u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4815 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5451 u36 36) u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2228,(R Z5843 u117 117),Z2228,Z2228⟩,⟨Z3517,Z7631,Z3517,Z3517⟩⟩,⟨⟨Z515,(R (R (R Z4949 u56 56) u78 78) u120 120),Z515,Z515⟩,⟨(R u126 Z1544 126),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2488,Z6244,Z2488,Z2488⟩,Z3824⟩,⟨⟨Z754,(R (R Z5231 u93 93) u117 117),Z754,Z754⟩,⟨Z1750,Z5625,Z1750,Z1750⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4684 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5379 u56 56) u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u71 Z2012 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3319,Z7298,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z332 71),(R Z4838 u36 36),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,(R (R Z5478 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u44 Z2258 44),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3589,(R (R (R Z7734 u28 28) u92 92) u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4979 u36 36) u78 78),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1600 u93 93),(R Z5564 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2556 u117 117),(R (R Z6312 u28 28) u92 92),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3883⟩,⟨⟨Z803,(R Z5267 u127 127),Z803,Z803⟩,⟨(R Z1787 u36 36),(R (R Z5650 u56 56) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6632 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4750 u78 78) u127 127),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5409 u56 56) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2071,(R Z5795 u127 127),Z2071,Z2071⟩,⟨Z3376,Z7387,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z364 71),Z4861,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1282 u93 93),(R (R Z5500 u56 56) u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2380 126),Z6028,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3635,(R (R Z7762 u28 28) u92 92),Z3635,Z3635⟩⟩,⟨⟨Z620,(R Z5015 u78 78),Z620,Z620⟩,⟨Z1642,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1642,Z1642⟩,⟨Z2613,Z6392,Z2613,Z2613⟩,(R Z4056 u78 78)⟩,⟨⟨(R u65 Z849 65),(R Z5299 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,(R (R Z5679 u36 36) u127 127),Z1876,Z1876⟩,⟨(R u121 Z2964 121),Z6765,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4460 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4562,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z5333 u93 93),Z909,Z909⟩,⟨(R u54 Z1930 54),(R (R Z5729 u56 56) u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z3069 u127 127),Z6919,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z270,Z4797,Z270,Z270⟩,⟨(R Z1128 u118 118),Z5434,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2136,(R Z5827 u127 127),Z2136,Z2136⟩,⟨Z3458,(R (R Z7588 u28 28) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u74 Z481 74),(R (R Z4901 u56 56) u120 120),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R Z1389 u92 92),(R (R Z5523 u36 36) u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2448 u127 127),Z6188,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3733⟩,⟨⟨(R u7 Z723 7),(R (R Z5056 u78 78) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1706 u99 99),Z5611,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u84 Z2712 84),Z6484,(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z4270⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4640 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R (R Z5360 u36 36) u56 56) u120 120),Z969,Z969⟩,⟨Z1977,(R (R Z5750 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7248 u28 28) u92 92),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4820 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5457,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2238 u108 108),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3545,(R (R Z7649 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨Z523,(R Z4961 u78 78),Z523,Z523⟩,⟨Z1556,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1556,Z1556⟩,⟨(R Z2501 u108 108),Z6260,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3854⟩,⟨⟨Z774,(R (R Z5244 u56 56) u120 120),Z774,Z774⟩,⟨Z1754,(R Z5631 u127 127),Z1754,Z1754⟩,⟨Z2840,(R (R Z6562 u28 28) u92 92),Z2840,Z2840⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5390,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u71 Z2023 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,Z7334,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z336 7),(R Z4843 u36 36),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R (R Z5485 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2295,Z5972,Z2295,Z2295⟩,⟨Z3596,(R (R Z7739 u28 28) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u74 Z574 74),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1604 u127 127),(R Z5570 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u54 Z2572 54),Z6328,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3984⟩,⟨⟨(R Z807 u78 78),(R Z5273 u117 117),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1791,(R (R (R Z5660 u36 36) u56 56) u120 120),Z1791,Z1791⟩,⟨(R u121 Z2952 121),(R Z6652 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4775,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u54 Z1080 54),(R Z5417 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2080 u120 120),(R (R Z5804 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3384,(R (R Z7444 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z368 71),Z4868,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z5506 u56 56) u120 120),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u126 Z2391 126),Z6048,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3647,(R Z7779 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5023 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1654 u92 92),(R Z5589 u36 36),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2632,(R (R Z6412 u28 28) u92 92),Z2632,Z2632⟩,(R Z4084 u78 78)⟩,⟨⟨Z864,(R (R (R Z5307 u56 56) u117 117) u120 120),Z864,Z864⟩,⟨Z1893,(R (R Z5689 u36 36) u117 117),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6793,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4474 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4586 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),Z5341,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1951,(R (R Z5735 u56 56) u120 120),Z1951,Z1951⟩,⟨(R Z3119 u92 92),(R (R Z6961 u28 28) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4801 u36 36),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1137 7),Z5438,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u74 Z2180 74),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3472,(R (R Z7594 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R (R u74 Z488 74) u78 78),(R (R (R Z4934 u56 56) u78 78) u120 120),(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,⟨Z1393,(R (R (R (R Z5529 u36 36) u56 56) u93 93) u120 120),Z1393,Z1393⟩,⟨(R Z2453 u127 127),Z6204,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3741⟩,⟨⟨(R u71 Z739 71),(R Z5208 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1738 u36 36),(R Z5616 u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u54 Z2726 54),Z6500,(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R (R Z4301 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4660 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),(R Z5369 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1987 7),Z5755,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7254 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4825 u93 93) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5461 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2243 44),(R (R Z5860 u56 56) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3563,(R Z7672 u99 99),Z3563,Z3563⟩⟩,⟨⟨Z538,(R (R (R Z4967 u36 36) u78 78) u93 93),Z538,Z538⟩,⟨Z1566,(R (R Z5555 u93 93) u117 117),Z1566,Z1566⟩,⟨(R Z2505 u108 108),Z6276,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3861⟩,⟨⟨Z780,(R Z5249 u36 36),Z780,Z780⟩,⟨Z1758,(R Z5637 u127 127),Z1758,Z1758⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6580,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4348⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4730 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z5395,Z1044,Z1044⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R Z5785 u117 117) u127 127),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3351,(R (R (R Z7355 u28 28) u92 92) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4848 u36 36) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R Z5490 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5988,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3614,(R (R (R Z7749 u28 28) u92 92) u99 99),Z3614,Z3614⟩⟩,⟨⟨Z599,(R (R (R Z4998 u36 36) u78 78) u117 117),Z599,Z599⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5575 u93 93),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2590,Z6352,Z2590,Z2590⟩,(R Z4004 u36 36)⟩,⟨⟨Z811,Z5278,Z811,Z811⟩,⟨Z1863,(R (R (R Z5669 u36 36) u56 56) u120 120),Z1863,Z1863⟩,⟨(R u121 Z2956 121),Z6680,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4782,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1095 54),(R Z5421 u93 93),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u57 Z2089 57),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3390,(R (R Z7450 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z398 1),Z4876,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5510 u93 93),Z1341,Z1341⟩,⟨Z2404,(R (R Z6064 u28 28) u92 92),Z2404,Z2404⟩,⟨Z3665,Z7796,Z3665,Z3665⟩⟩,⟨⟨Z654,(R (R (R Z5033 u56 56) u78 78) u120 120),Z654,Z654⟩,⟨(R Z1658 u92 92),(R (R (R Z5595 u36 36) u56 56) u120 120),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R Z2663 u99 99),Z6428,(R Z2663 u99 99),(R Z2663 u99 99)⟩,(R Z4116 u78 78)⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1898,(R Z5693 u36 36),Z1898,Z1898⟩,⟨(R u57 Z3021 57),(R (R Z6808 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4504 u36 36) u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4534,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),Z5325,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1921 u117 117),(R (R (R Z5704 u36 36) u117 117) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3032 57),(R (R Z6843 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4788,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z5426 u93 93),Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z5817,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,(R (R Z7502 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z424 65),Z4887,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R Z5515 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2423,Z6084,Z2423,Z2423⟩,Z3691⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1677 1),Z5602,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2695,Z6452,Z2695,Z2695⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4598,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z945 84),Z5350,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1963,(R Z5742 u127 127),Z1963,Z1963⟩,⟨(R u126 Z3195 126),(R (R Z6999 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4812 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1146 7),(R Z5443 u36 36),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2196 44),(R Z5839 u117 117),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3501,Z7604,Z3501,Z3501⟩⟩,⟨⟨Z493,(R Z4944 u78 78),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5536 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2472 44),Z6232,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3764⟩,⟨⟨(R u71 Z748 71),(R Z5222 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,(R (R Z5622 u56 56) u120 120),Z1744,Z1744⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6532,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4672 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1012 84),Z5374,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1996 7),Z5766,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7276 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4835 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1206 u56 56),Z5473,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u44 Z2252 44),(R Z5868 u127 127),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3572,(R (R Z7695 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z545,(R (R (R Z4975 u78 78) u93 93) u117 117),Z545,Z545⟩,⟨Z1579,(R Z5561 u93 93),Z1579,Z1579⟩,⟨(R u121 Z2542 121),Z6300,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3880⟩,⟨⟨Z791,(R Z5264 u117 117),Z791,Z791⟩,⟨Z1763,(R Z5646 u127 127),Z1763,Z1763⟩,⟨(R u57 Z2940 57),(R Z6604 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4742 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1072 u117 117),(R Z5404 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2061,(R Z5792 u117 117),Z2061,Z2061⟩,⟨Z3372,Z7364,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z361 71),Z4857,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),(R (R Z5496 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2346,Z6012,Z2346,Z2346⟩,⟨Z3620,(R (R Z7757 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z609,(R (R Z5008 u78 78) u117 117),Z609,Z609⟩,⟨Z1635,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1635,Z1635⟩,⟨Z2610,(R Z6376 u99 99),Z2610,Z2610⟩,Z4044⟩,⟨⟨(R u65 Z843 65),Z5292,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5676 u36 36) u117 117),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u121 Z2961 121),Z6712,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4554,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),(R Z5329 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1925,(R (R Z5714 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u121 Z3058 121),Z6855,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z267,Z4792,Z267,Z267⟩,⟨(R Z1125 u118 118),(R (R Z5430 u93 93) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2126 121),Z5821,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3452,(R (R Z7530 u28 28) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u74 Z470 74),(R (R Z4895 u56 56) u120 120),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1385,(R Z5519 u93 93),Z1385,Z1385⟩,⟨Z2431,Z6176,Z2431,Z2431⟩,Z3710⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5607 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2706,(R Z6468 u99 99),Z2706,Z2706⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4624,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),(R Z5355 u36 36),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1974 u118 118),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3203 126),(R (R Z7192 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4816 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R Z5453 u36 36) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2234,(R (R Z5844 u56 56) u120 120),Z2234,Z2234⟩,⟨Z3519,(R (R Z7633 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z518,(R Z4950 u78 78),Z518,Z518⟩,⟨Z1553,(R Z5540 u93 93),Z1553,Z1553⟩,⟨Z2489,Z6248,Z2489,Z2489⟩,Z3835⟩,⟨⟨Z758,(R (R (R Z5232 u56 56) u93 93) u120 120),Z758,Z758⟩,⟨Z1751,Z5626,Z1751,Z1751⟩,⟨Z2825,(R (R Z6548 u28 28) u92 92),Z2825,Z2825⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1019 84),(R Z5381 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2013 71),Z5772,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3320,(R (R Z7322 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z333 71),(R Z4839 u36 36),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1213 84),(R Z5480 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u44 Z2261 44),Z5956,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3591,(R (R Z7735 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u44 Z555 44),(R Z4981 u78 78),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5565 u93 93) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2560,Z6316,Z2560,Z2560⟩,Z3885⟩,⟨⟨Z804,Z5268,Z804,Z804⟩,⟨(R Z1788 u36 36),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2949 121),(R Z6636 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4376 u36 36) u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4771,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1076,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1076,Z1076⟩,⟨Z2074,Z5796,Z2074,Z2074⟩,⟨Z3378,Z7397,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4865 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,(R Z5502 u127 127),Z1288,Z1288⟩,⟨(R u126 Z2382 126),Z6036,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3642,(R (R Z7766 u28 28) u92 92),Z3642,Z3642⟩⟩,⟨⟨Z621,(R (R Z5017 u78 78) u117 117),Z621,Z621⟩,⟨Z1646,(R (R Z5586 u93 93) u127 127),Z1646,Z1646⟩,⟨Z2619,Z6400,Z2619,Z2619⟩,(R Z4060 u78 78)⟩,⟨⟨(R u65 Z854 65),(R (R Z5300 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R Z5680 u36 36),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6769 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,(R Z5334 u93 93),Z910,Z910⟩,⟨Z1931,(R Z5731 u127 127),Z1931,Z1931⟩,⟨Z3071,Z6920,Z3071,Z3071⟩⟩,⟨⟨Z271,(R Z4798 u127 127),Z271,Z271⟩,⟨Z1129,Z5435,Z1129,Z1129⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z5828 u117 117),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3469,(R (R Z7589 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u74 Z482 74),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R Z1390 u92 92),(R (R Z5524 u36 36) u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2450 u127 127),Z6192,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3735⟩,⟨⟨(R u7 Z725 7),Z5197,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z5613 u117 117),Z1712,Z1712⟩,⟨(R Z2713 u120 120),Z6488,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4278⟩⟩,⟨⟨⟨Z35,Z4644,Z35,Z35⟩,⟨(R u84 Z997 84),(R Z5361 u36 36),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3231,(R (R (R Z7250 u28 28) u92 92) u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z320 71),(R Z4821 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5458,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5852 u127 127),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3546,(R (R Z7650 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z525,(R (R Z4962 u78 78) u117 117),Z525,Z525⟩,⟨Z1557,(R Z5549 u93 93),Z1557,Z1557⟩,⟨(R Z2502 u108 108),Z6264,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3858⟩,⟨⟨Z775,(R Z5246 u127 127),Z775,Z775⟩,⟨Z1755,(R Z5634 u117 117),Z1755,Z1755⟩,⟨(R Z2848 u56 56),(R (R Z6568 u28 28) u92 92),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4340⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4720 u117 117) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5391,Z1023,Z1023⟩,⟨(R Z2024 u99 99),(R Z5778 u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3326,Z7337,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4845 u36 36) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),Z5486,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2310,Z5976,Z2310,Z2310⟩,⟨Z3609,(R (R Z7740 u28 28) u92 92),Z3609,Z3609⟩⟩,⟨⟨Z577,(R Z4989 u78 78),Z577,Z577⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5571 u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u54 Z2573 54),Z6332,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3992⟩,⟨⟨(R Z808 u78 78),(R (R Z5274 u56 56) u120 120),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1856,(R Z5663 u36 36),Z1856,Z1856⟩,⟨(R u121 Z2953 121),Z6656,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4778,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1082,(R Z5418 u93 93),Z1082,Z1082⟩,⟨(R Z2081 u120 120),(R Z5806 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3385,(R (R Z7445 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z369 71),Z4869,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R Z5507 u56 56) u120 120) u127 127),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2401,Z6052,Z2401,Z2401⟩,⟨Z3649,(R Z7780 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5025 u78 78) u117 117),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1655 u92 92),(R Z5590 u36 36),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2660 u99 99),Z6416,(R Z2660 u99 99),(R Z2660 u99 99)⟩,(R Z4092 u78 78)⟩,⟨⟨Z882,(R Z5308 u117 117),Z882,Z882⟩,⟨Z1894,(R (R (R Z5690 u36 36) u56 56) u120 120),Z1894,Z1894⟩,⟨Z3018,(R Z6799 u99 99),Z3018,Z3018⟩,(R Z4478 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4588 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z5342,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1954,Z5736,Z1954,Z1954⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6972 u28 28) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R Z295 u78 78),Z4802,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1139 7),(R Z5439 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u108 108),(R (R Z5834 u117 117) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3489,(R (R Z7595 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R (R u74 Z489 74) u78 78),(R Z4937 u78 78),(R (R u74 Z489 74) u78 78),(R (R u74 Z489 74) u78 78)⟩,⟨Z1461,(R (R Z5530 u36 36) u93 93),Z1461,Z1461⟩,⟨Z2454,(R Z6208 u99 99),Z2454,Z2454⟩,Z3754⟩,⟨⟨(R u71 Z740 71),Z5209,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1739,Z5617,Z1739,Z1739⟩,⟨(R u54 Z2729 54),(R Z6508 u99 99),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4662 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1003 84),(R (R Z5370 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1990 7),(R (R Z5758 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7255 u28 28) u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4826 u36 36),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5463 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2245 44),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3564,(R (R Z7688 u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨Z540,(R (R Z4968 u78 78) u93 93),Z540,Z540⟩,⟨Z1569,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1569,Z1569⟩,⟨(R Z2506 u108 108),Z6284,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3864⟩,⟨⟨Z782,(R (R Z5254 u36 36) u117 117),Z782,Z782⟩,⟨Z1759,(R Z5639 u117 117),Z1759,Z1759⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6584,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4732 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5396 u127 127),Z1046,Z1046⟩,⟨(R Z2054 u56 56),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3352,(R (R Z7356 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z341 7),Z4849,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R (R Z5491 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5992 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3615,(R (R (R Z7751 u28 28) u92 92) u99 99),Z3615,Z3615⟩⟩,⟨⟨Z602,(R (R (R (R Z4999 u36 36) u56 56) u78 78) u120 120),Z602,Z602⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5576 u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z6356,Z2596,Z2596⟩,Z4014⟩,⟨⟨(R u1 Z814 1),(R Z5281 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5670 u36 36),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u121 Z2957 121),Z6684,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4783 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5422 u93 93),Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R (R Z5813 u117 117) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,(R (R Z7451 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4880 u56 56) u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1355,(R Z5511 u93 93),Z1355,Z1355⟩,⟨Z2407,Z6068,Z2407,Z2407⟩,⟨Z3668,(R Z7830 u99 99),Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R Z5035 u78 78) u127 127),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1659,(R Z5596 u36 36),Z1659,Z1659⟩,⟨(R Z2664 u99 99),Z6432,(R Z2664 u99 99),(R Z2664 u99 99)⟩,(R (R Z4118 u78 78) u127 127)⟩,⟨⟨(R u84 Z892 84),Z5314,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1902,(R (R (R Z5695 u36 36) u56 56) u120 120),Z1902,Z1902⟩,⟨(R u57 Z3022 57),Z6818,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4506 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4544 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),(R Z5326 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1922 u117 117),(R (R (R Z5705 u36 36) u56 56) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3046 121),(R (R Z6845 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4789,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5427 u93 93) u117 117),Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z5818,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3443,(R (R Z7525 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),(R Z4888 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,(R Z5516 u93 93),Z1378,Z1378⟩,⟨Z2425,Z6092,Z2425,Z2425⟩,Z3694⟩,⟨⟨(R u7 Z710 7),(R (R Z5046 u78 78) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),(R Z5604 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u84 Z2696 84),(R (R Z6456 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z947 84),(R Z5351 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1968,(R Z5743 u117 117),Z1968,Z1968⟩,⟨(R u126 Z3198 126),(R (R Z7000 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4813 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5448 u36 36),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2198 44),(R (R Z5840 u56 56) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3503,(R Z7615 u99 99),Z3503,Z3503⟩⟩,⟨⟨Z503,(R Z4945 u78 78),Z503,Z503⟩,⟨(R u126 Z1539 126),(R Z5537 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6236,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3818⟩,⟨⟨(R u71 Z749 71),(R Z5224 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,Z5623,Z1746,Z1746⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6536 u28 28) u92 92),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4322 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4674,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1015 84),Z5375,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1997 7),(R Z5767 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,(R Z7277 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z330 71),Z4836,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5475,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u44 Z2254 44),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3574,(R (R Z7696 u28 28) u92 92),Z3574,Z3574⟩⟩,⟨⟨Z546,(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),Z546,Z546⟩,⟨Z1584,(R (R Z5562 u93 93) u117 117),Z1584,Z1584⟩,⟨(R u121 Z2547 121),Z6304,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3881⟩,⟨⟨Z794,(R (R Z5265 u56 56) u120 120),Z794,Z794⟩,⟨Z1764,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1764,Z1764⟩,⟨(R u57 Z2941 57),Z6620,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4748 u56 56) u78 78) u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5405 u56 56) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2067,(R (R Z5793 u56 56) u120 120),Z2067,Z2067⟩,⟨Z3373,Z7367,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z362 71),(R Z4858 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z5498 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2347,Z6020,Z2347,Z2347⟩,⟨Z3632,(R (R Z7760 u28 28) u92 92),Z3632,Z3632⟩⟩,⟨⟨Z615,(R Z5010 u78 78),Z615,Z615⟩,⟨Z1640,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1640,Z1640⟩,⟨(R Z2611 u118 118),Z6380,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4046 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5294 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1870 u108 108),(R (R (R Z5677 u36 36) u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2962 121),Z6748,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4556,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z5330 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u54 Z1927 54),Z5717,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z3059 121),Z6901,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z268,Z4793,Z268,Z268⟩,⟨(R Z1126 u118 118),(R Z5431 u36 36),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2128 121),(R Z5822 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3454,Z7538,Z3454,Z3454⟩⟩,⟨⟨(R u74 Z476 74),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1386,(R (R Z5520 u93 93) u127 127),Z1386,Z1386⟩,⟨Z2432,Z6180,Z2432,Z2432⟩,Z3727⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5608,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2707 84),Z6472,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R Z5356 u36 36),Z958,Z958⟩,⟨(R Z1975 u118 118),(R Z5748 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3206 126),(R (R Z7217 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4817 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5455,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3521,(R (R Z7643 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨Z519,(R (R Z4951 u78 78) u127 127),Z519,Z519⟩,⟨Z1554,(R (R Z5541 u93 93) u127 127),Z1554,Z1554⟩,⟨Z2495,Z6252,Z2495,Z2495⟩,Z3837⟩,⟨⟨Z770,(R (R Z5234 u93 93) u127 127),Z770,Z770⟩,⟨Z1752,(R (R Z5629 u56 56) u120 120),Z1752,Z1752⟩,⟨Z2836,(R (R Z6552 u28 28) u92 92),Z2836,Z2836⟩,Z4330⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4692 u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5383,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u71 Z2018 71),(R Z5773 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,(R Z7325 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z334,(R Z4840 u36 36),Z334,Z334⟩,⟨(R u84 Z1219 84),Z5481,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5964,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3593,(R (R Z7736 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u44 Z564 44),(R Z4982 u78 78),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5568 u93 93) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2564,Z6320,Z2564,Z2564⟩,Z3886⟩,⟨⟨(R Z805 u78 78),Z5271,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1789 u36 36),(R Z5652 u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2950 121),(R Z6644 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4772 u36 36),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1077,(R (R Z5415 u56 56) u120 120),Z1077,Z1077⟩,⟨(R Z2077 u120 120),(R (R Z5799 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3380,(R (R Z7413 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z366 71),Z4866,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5503 u56 56) u117 117) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),Z6040,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3644,(R (R Z7767 u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨Z623,(R (R (R Z5018 u56 56) u78 78) u120 120),Z623,Z623⟩,⟨Z1652,(R Z5587 u36 36),Z1652,Z1652⟩,⟨Z2620,Z6404,Z2620,Z2620⟩,(R Z4064 u78 78)⟩,⟨⟨(R u65 Z856 65),Z5301,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,(R (R (R Z5684 u36 36) u56 56) u120 120),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6772 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4578 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R (R (R Z5337 u56 56) u93 93) u120 120),Z915,Z915⟩,⟨(R u54 Z1934 54),Z5732,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6922 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z289,(R Z4799 u93 93),Z289,Z289⟩,⟨(R u7 Z1132 7),Z5436,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u74 Z2169 74),(R (R Z5829 u56 56) u120 120),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3470,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4925 u36 36) u78 78),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1391 u92 92),(R (R Z5526 u36 36) u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2451 u127 127),(R (R Z6196 u28 28) u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3737⟩,⟨⟨(R u71 Z733 71),(R Z5204 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1734 u36 36),(R (R Z5614 u56 56) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u54 Z2722 54),Z6492,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4284⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4646 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),Z5366,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1984 7),(R Z5752 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7251 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4822 u93 93) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5459,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3547,Z7658,Z3547,Z3547⟩⟩,⟨⟨Z529,(R Z4964 u78 78),Z529,Z529⟩,⟨Z1560,(R (R Z5550 u93 93) u127 127),Z1560,Z1560⟩,⟨(R Z2503 u108 108),(R Z6268 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3859⟩,⟨⟨Z777,(R Z5247 u36 36),Z777,Z777⟩,⟨Z1756,(R (R Z5635 u56 56) u120 120),Z1756,Z1756⟩,⟨(R Z2849 u56 56),Z6572,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4722 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z5392,Z1032,Z1032⟩,⟨Z2030,(R (R Z5780 u56 56) u120 120),Z2030,Z2030⟩,⟨Z3328,(R (R Z7343 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4846 u36 36) u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1232 u120 120),(R Z5487 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5980,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3610,(R (R Z7745 u28 28) u92 92),Z3610,Z3610⟩⟩,⟨⟨(R u74 Z583 74),(R (R Z4990 u78 78) u127 127),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1606,(R (R Z5573 u93 93) u117 117),Z1606,Z1606⟩,⟨(R u54 Z2579 54),Z6340,(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z3996 u93 93)⟩,⟨⟨Z809,Z5275,Z809,Z809⟩,⟨Z1857,(R Z5665 u36 36),Z1857,Z1857⟩,⟨(R u121 Z2954 121),Z6664,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨Z189,Z4779,Z189,Z189⟩,⟨(R u54 Z1086 54),(R (R Z5419 u36 36) u93 93),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z2082 u120 120),(R (R Z5808 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3386,(R (R (R Z7446 u28 28) u92 92) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4873 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u74 Z1322 74),(R Z5508 u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2402,Z6056,Z2402,Z2402⟩,⟨Z3651,(R Z7781 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5026 u56 56) u78 78) u120 120),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1656,(R Z5591 u36 36),Z1656,Z1656⟩,⟨Z2661,Z6420,Z2661,Z2661⟩,(R Z4104 u78 78)⟩,⟨⟨(R Z885 u20 20),(R (R Z5309 u117 117) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1895,(R Z5691 u36 36),Z1895,Z1895⟩,⟨(R u57 Z3019 57),Z6800,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4494 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4590,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),Z5344,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1955,(R Z5739 u117 117),Z1955,Z1955⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z6992 u28 28) u92 92),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z296,Z4807,Z296,Z296⟩,⟨(R u7 Z1141 7),(R (R Z5440 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,(R (R Z5835 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3491,(R (R Z7596 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u74 Z490 74),(R (R Z4940 u36 36) u78 78),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5531 u36 36) u93 93) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2459 44),Z6212,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3756⟩,⟨⟨(R u71 Z742 71),(R Z5218 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1740,Z5618,Z1740,Z1740⟩,⟨Z2735,Z6512,Z2735,Z2735⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4664 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1006 84),Z5371,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1992 7),Z5759,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3302 126),(R (R Z7256 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4828,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R Z5469 u117 117),Z1182,Z1182⟩,⟨(R u44 Z2246 44),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3566,(R (R Z7689 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨Z541,(R (R Z4969 u78 78) u93 93),Z541,Z541⟩,⟨Z1574,(R (R Z5558 u93 93) u127 127),Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z6288,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3866⟩,⟨⟨Z783,(R (R (R Z5255 u36 36) u56 56) u120 120),Z783,Z783⟩,⟨Z1760,(R (R Z5640 u56 56) u120 120),Z1760,Z1760⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6592,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4360 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4735 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,Z5397,Z1047,Z1047⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5788 u127 127),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3353,(R (R Z7359 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),Z4852,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),Z5492,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,Z5996,Z2332,Z2332⟩,⟨Z3616,(R (R (R Z7752 u28 28) u92 92) u99 99),Z3616,Z3616⟩⟩,⟨⟨Z603,(R (R (R Z5001 u36 36) u78 78) u127 127),Z603,Z603⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5577 u93 93) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2602,Z6360,Z2602,Z2602⟩,Z4020⟩,⟨⟨(R u1 Z817 1),(R (R Z5282 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5671 u36 36) u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u121 Z2958 121),Z6688,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4785 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1104,(R Z5423 u93 93),Z1104,Z1104⟩,⟨(R u121 Z2112 121),(R (R Z5814 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3425,Z7455,Z3425,Z3425⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4881,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1358,(R Z5512 u93 93),Z1358,Z1358⟩,⟨Z2413,Z6072,Z2413,Z2413⟩,⟨Z3670,(R Z7831 u99 99),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z5036 u78 78),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5597 u36 36) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u99 99),Z6440,(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R Z4120 u78 78) u127 127)⟩,⟨⟨(R u84 Z894 84),Z5316,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1918 u117 117),(R Z5696 u36 36),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u57 Z3029 57),(R (R Z6819 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4510 u36 36) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4546,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),(R Z5327 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1923 u117 117),(R (R (R (R Z5706 u36 36) u56 56) u120 120) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3047 121),(R (R Z6846 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z247,Z4790,Z247,Z247⟩,⟨Z1116,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1116,Z1116⟩,⟨(R u121 Z2123 121),(R Z5819 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3445,(R (R Z7528 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4891 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R (R Z5517 u93 93) u117 117),Z1379,Z1379⟩,⟨Z2427,Z6100,Z2427,Z2427⟩,Z3696⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R (R Z5605 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u84 Z2701 84),Z6460,(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R Z5352 u36 36),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1971 u118 118),(R (R Z5744 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3199 126),Z7007,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4814 u36 36) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R (R Z5450 u36 36) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,(R Z5842 u127 127),Z2207,Z2207⟩,⟨Z3505,Z7630,Z3505,Z3505⟩⟩,⟨⟨Z514,(R Z4946 u78 78),Z514,Z514⟩,⟨(R u126 Z1541 126),(R (R Z5538 u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2482,Z6240,Z2482,Z2482⟩,Z3823⟩,⟨⟨(R u71 Z751 71),(R Z5227 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1749,(R Z5624 u127 127),Z1749,Z1749⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6540 u28 28) u92 92),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4324 u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4682 u56 56) u120 120),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5376,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2007 71),Z5768,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3318,(R (R Z7297 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z331 71),(R Z4837 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),(R Z5477 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u44 Z2255 44),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3575,Z7703,Z3575,Z3575⟩⟩,⟨⟨Z551,(R (R (R Z4978 u78 78) u93 93) u127 127),Z551,Z551⟩,⟨Z1585,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1585,Z1585⟩,⟨(R u121 Z2548 121),Z6308,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3882⟩,⟨⟨Z802,Z5266,Z802,Z802⟩,⟨Z1779,(R (R Z5649 u117 117) u127 127),Z1779,Z1779⟩,⟨(R u57 Z2947 57),Z6628,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4369 u93 93)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4749 u78 78),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5407 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2069,Z5794,Z2069,Z2069⟩,⟨Z3375,Z7369,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z363 71),Z4859,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R Z5499 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2377 126),Z6024,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3633,(R (R Z7761 u28 28) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z618,(R Z5013 u78 78),Z618,Z618⟩,⟨Z1641,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1641,Z1641⟩,⟨(R Z2612 u118 118),Z6384,(R Z2612 u118 118),(R Z2612 u118 118)⟩,(R Z4048 u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R Z5295 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z5678 u36 36),Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R (R Z6754 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4458 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4560,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,(R Z5332 u93 93),Z908,Z908⟩,⟨Z1928,(R (R Z5722 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u121 Z3060 121),(R (R Z6907 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z269,(R (R Z4796 u56 56) u120 120),Z269,Z269⟩,⟨(R Z1127 u118 118),Z5433,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2131,(R (R Z5825 u56 56) u120 120),Z2131,Z2131⟩,⟨Z3456,(R (R Z7578 u28 28) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u74 Z480 74),(R Z4899 u117 117),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R Z1388 u92 92),(R (R Z5522 u36 36) u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2434,Z6184,Z2434,Z2434⟩,Z3729⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5609,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2708 84),Z6476,(R u84 Z2708 84),(R u84 Z2708 84)⟩,(R Z4266 u36 36)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4636 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,(R Z5357 u36 36),Z961,Z961⟩,⟨(R Z1976 u118 118),(R (R Z5749 u117 117) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3209 126),(R Z7220 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4818 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5456,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5850 u56 56) u120 120),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3524,(R (R (R Z7645 u28 28) u92 92) u99 99),Z3524,Z3524⟩⟩,⟨⟨Z522,(R (R Z4954 u36 36) u78 78),Z522,Z522⟩,⟨Z1555,(R Z5542 u93 93),Z1555,Z1555⟩,⟨Z2500,(R (R Z6256 u28 28) u92 92),Z2500,Z2500⟩,Z3841⟩,⟨⟨Z771,Z5237,Z771,Z771⟩,⟨Z1753,Z5630,Z1753,Z1753⟩,⟨Z2839,(R (R Z6560 u28 28) u92 92),Z2839,Z2839⟩,Z4332⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4706 u127 127),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z5387 u56 56) u120 120),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u71 Z2019 71),(R Z5775 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,(R (R Z7333 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z335 7),(R Z4842 u36 36),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),Z5483,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z5968,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3595,(R (R Z7738 u28 28) u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u74 Z573 74),(R Z4985 u78 78),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5569 u56 56) u93 93) u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u54 Z2567 54),(R Z6324 u99 99),(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R Z3976 u78 78)⟩,⟨⟨(R Z806 u78 78),Z5272,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1790 u36 36),(R (R Z5659 u36 36) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2951 121),(R Z6648 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4774,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1079,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1079,Z1079⟩,⟨(R Z2079 u120 120),Z5800,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3382,(R (R Z7424 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z367 71),(R Z4867 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R Z5505 u117 117) u127 127),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2388 126),Z6044,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3645,(R (R Z7768 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨Z625,(R (R Z5020 u78 78) u127 127),Z625,Z625⟩,⟨(R Z1653 u92 92),(R Z5588 u36 36),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2623,Z6408,Z2623,Z2623⟩,(R Z4072 u78 78)⟩,⟨⟨Z859,(R (R Z5304 u56 56) u120 120),Z859,Z859⟩,⟨Z1888,(R (R Z5686 u36 36) u127 127),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6783 u28 28) u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4468 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4582,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5340 u36 36),Z935,Z935⟩,⟨(R u54 Z1940 54),(R Z5734 u117 117),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R Z3118 u108 108),Z6923,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z292,Z4800,Z292,Z292⟩,⟨(R u7 Z1135 7),Z5437,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u74 Z2171 74),(R Z5831 u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3471,(R (R Z7591 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R (R u74 Z487 74) u78 78),(R (R Z4933 u78 78) u117 117),(R (R u74 Z487 74) u78 78),(R (R u74 Z487 74) u78 78)⟩,⟨(R Z1392 u92 92),(R (R Z5527 u36 36) u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2452 u127 127),Z6200,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3739⟩,⟨⟨(R u71 Z736 71),(R (R Z5205 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1735 u36 36),Z5615,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u54 Z2723 54),(R (R Z6496 u28 28) u92 92),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4290⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4648 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1000 84),Z5367,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1986 7),Z5754,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7252 u28 28) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4823 u56 56) u93 93) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5460 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2241 u99 99),(R (R Z5859 u117 117) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3550,Z7659,Z3550,Z3550⟩⟩,⟨⟨Z535,(R (R Z4965 u78 78) u127 127),Z535,Z535⟩,⟨Z1565,(R Z5551 u93 93),Z1565,Z1565⟩,⟨Z2504,Z6272,Z2504,Z2504⟩,Z3860⟩,⟨⟨Z779,(R Z5248 u36 36),Z779,Z779⟩,⟨Z1757,Z5636,Z1757,Z1757⟩,⟨(R Z2850 u56 56),(R Z6576 u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4346⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4724 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R (R Z5394 u56 56) u120 120),Z1038,Z1038⟩,⟨(R Z2052 u36 36),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3333,(R (R Z7353 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z339 7),(R Z4847 u36 36),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5488,Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),Z5984,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3613,(R (R Z7746 u28 28) u92 92),Z3613,Z3613⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z4994 u36 36) u78 78),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1614,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1614,Z1614⟩,⟨Z2589,Z6348,Z2589,Z2589⟩,(R Z4002 u36 36)⟩,⟨⟨(R Z810 u78 78),(R Z5276 u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1860,(R (R Z5668 u36 36) u117 117),Z1860,Z1860⟩,⟨(R u121 Z2955 121),Z6672,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4781 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5420 u93 93),Z1088,Z1088⟩,⟨Z2083,(R Z5810 u127 127),Z2083,Z2083⟩,⟨Z3388,(R (R Z7448 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z387,(R Z4875 u127 127),Z387,Z387⟩,⟨(R Z1336 u92 92),(R (R Z5509 u36 36) u93 93),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2403,Z6060,Z2403,Z2403⟩,⟨Z3663,Z7788,Z3663,Z3663⟩⟩,⟨⟨(R Z651 u93 93),(R Z5031 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1657 u92 92),(R (R Z5594 u36 36) u117 117),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R Z2662 u99 99),(R Z6424 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,(R (R (R Z4112 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z887 u20 20),(R (R Z5310 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,(R (R Z5692 u36 36) u127 127),Z1897,Z1897⟩,⟨(R u57 Z3020 57),Z6805,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4502 u36 36) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4594,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z942 u20 20),Z5345,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1957,(R (R Z5740 u56 56) u120 120),Z1957,Z1957⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R (R Z6994 u28 28) u92 92) u99 99),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4809 u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1143 7),Z5441,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2190 44),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨Z3498,(R Z7598 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R (R u74 Z491 74) u78 78),(R Z4941 u78 78),(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5534 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2461 44),Z6216,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3762⟩,⟨⟨(R u71 Z745 71),(R (R Z5219 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,Z5619,Z1741,Z1741⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6516,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4668,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),(R Z5372 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1993 7),(R Z5760 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3303 126),(R Z7258 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4829,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),(R (R Z5470 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2248 44),(R (R Z5866 u56 56) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3569,(R (R (R Z7690 u28 28) u92 92) u99 99),Z3569,Z3569⟩⟩,⟨⟨Z543,(R (R Z4971 u78 78) u93 93),Z543,Z543⟩,⟨Z1577,(R Z5559 u93 93),Z1577,Z1577⟩,⟨(R u121 Z2535 121),Z6292,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3868⟩,⟨⟨Z784,Z5261,Z784,Z784⟩,⟨Z1761,(R Z5642 u127 127),Z1761,Z1761⟩,⟨(R (R Z2876 u120 120) u127 127),Z6596,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4738 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R (R Z5400 u56 56) u120 120),Z1049,Z1049⟩,⟨Z2057,Z5789,Z2057,Z2057⟩,⟨Z3355,(R (R Z7360 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z343 7),(R Z4855 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),(R Z5493 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2342,(R Z6004 u99 99),Z2342,Z2342⟩,⟨Z3618,(R (R (R Z7753 u28 28) u92 92) u99 99),Z3618,Z3618⟩⟩,⟨⟨Z605,(R Z5006 u78 78),Z605,Z605⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5578 u56 56) u93 93) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u118 118),(R (R Z6364 u28 28) u92 92),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z4024⟩,⟨⟨(R u1 Z823 1),Z5283,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1867 u99 99),(R Z5672 u36 36),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u121 Z2959 121),Z6704,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4434⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4786,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5424 u93 93),Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3427,Z7456,Z3427,Z3427⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4882 u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1361,(R Z5513 u93 93),Z1361,Z1361⟩,⟨Z2415,(R Z6076 u99 99),Z2415,Z2415⟩,⟨Z3689,Z7852,Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z5039 u56 56) u78 78) u120 120),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5598,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,Z6444,Z2666,Z2666⟩,Z4196⟩,⟨⟨Z897,Z5319,Z897,Z897⟩,⟨Z1919,(R (R (R Z5699 u36 36) u56 56) u120 120),Z1919,Z1919⟩,⟨(R u57 Z3030 57),(R (R Z6839 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4518⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30964 ok30964)
