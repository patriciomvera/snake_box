import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s20753 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1130494776270176282) (lf 90117) (lf 90117)) (lf 167130062790700) (lf 16040911075) (lf 954848888547016732)) (node (node (lf 918820095354028164) (lf 1130525565012131902) (lf 918820095354028164) (lf 918820095354028164)) (lf 35738356244535) (lf 1728691) (lf 1117012562409111596)) (node (lf 101715094462613) (lf 1679437) (lf 3211553) (lf 1080983764853276730)) (node (lf 12148056227) (lf 66526963769429) (lf 3187075) (lf 1008926171754922074))) (node (node (node (lf 1597575) (lf 138001460477984) (lf 1597575) (lf 1597575)) (lf 12148170899) (lf 9224444023324234498250) (lf 864776898818342940)) (node (node (lf 1695919) (lf 1071957875511640072) (lf 1695919) (lf 1695919)) (lf 106115624272048) (lf 2039929) (lf 1026920777309962294)) (node (lf 981871590655615114) (lf 778319) (lf 3260721) (lf 8634112159970596012096)) (node (lf 12416589991) (lf 14832853197) (lf 98965375107124) (lf 1130496974085505032))) (node (node (node (lf 11074183301) (lf 138001058676774) (lf 11074183301) (lf 11074183301)) (lf 105015642742935) (lf 69826572574799) (lf 1026920777309929516)) (node (node (lf 46731190542357) (lf 972878685588357156) (lf 46731190542357) (lf 46731190542357)) (lf 125908377182403) (lf 3187075) (lf 8634112154473037873206)) (node (lf 6375612447) (lf 184724396556364) (lf 3211601) (lf 16107044950)) (node (lf 828759099600830600) (lf 123160269373646) (lf 85772107743256) (lf 138001058463756))) (node (node (node (lf 106507) (lf 1130534359763107882) (lf 106507) (lf 106507)) (lf 12416622745) (lf 202317723713584) (lf 13690830892)) (node (node (lf 47832446984211) (lf 1071978769453793374) (lf 47832446984211) (lf 47832446984211)) (lf 126457663250566) (lf 3195149) (lf 15435874362)) (node (lf 10625612834976808796184) (lf 119311307415701) (lf 3441003) (lf 15704506474)) (node (lf 24741897609229) (lf 7181459523) (lf 10201251864) (lf 1130525562193559572)))) (node (node (node (node (lf 286727) (lf 1130507970409906202) (lf 286727) (lf 286727)) (lf 167133284139057) (lf 131407143297191) (lf 1080949679992438812)) (node (node (lf 1187975) (lf 1130534361507938372) (lf 1187975) (lf 1187975)) (lf 11732417495893935570974) (lf 2007253) (lf 128651317035052)) (node (lf 972878684850667668) (lf 112713566560397) (lf 3309861) (lf 1080990361923141690)) (node (lf 125906229436549) (lf 136904298930389) (lf 3383707) (lf 8855491117547673960538))) (node (node (node (lf 7158066364012550996100) (lf 138004682096672) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1098979476296319140) (lf 16175177963) (lf 125354795368476)) (node (node (lf 1543675923) (lf 909828289194442764) (lf 1543675923) (lf 1543675923)) (lf 12953518256) (lf 1121531563521802424) (lf 864791189785149494)) (node (lf 18143888236565) (lf 7449731147) (lf 3522871) (lf 1080969472141819968)) (node (lf 1515687) (lf 15101304989) (lf 128649974464523) (lf 1130512367248523272))) (node (node (node (lf 319495) (lf 1130514568285077542) (lf 319495) (lf 319495)) (lf 9076653868811560468630) (lf 69826438291535) (lf 475180)) (node (node (lf 99516339658901) (lf 972878685722574886) (lf 99516339658901) (lf 99516339658901)) (lf 954875284410613892) (lf 3285391) (lf 954868679756480570)) (node (lf 4228112407) (lf 1728595) (lf 3490133) (lf 128657491050586)) (node (lf 10994736873683535806474) (lf 122610177917086) (lf 83568655433752) (lf 1130525561656688652))) (node (node (node (lf 1155211) (lf 1130514568956166192) (lf 1155211) (lf 1155211)) (lf 3959775259) (lf 811091) (lf 15033172012)) (node (lf 6715326495144419672198) (lf 58829979639883) (lf 3244303) (lf 1032250)) (node (lf 1335331) (lf 9003002017000365523092) (lf 3408241) (lf 9150593983432754987092)) (node (lf 11879702695) (lf 15772475619) (lf 131951596797976) (lf 1130493676490096662)))) (node (node (node (node (lf 548899) (lf 1130522264061280282) (lf 548899) (lf 548899)) (lf 12953460881) (lf 1974503) (lf 864776894657544220)) (node (node (lf 1302667) (lf 1130525565817438282) (lf 1302667) (lf 1302667)) (lf 105565935550622) (lf 8121147447) (lf 1053941275965210676)) (node (lf 50031738724379) (lf 990904631520952460) (lf 3260711) (lf 1117024657037197370)) (node (lf 1324114368157466630) (lf 136354006204568) (lf 3892674567) (lf 8855491124144743727206))) (node (node (node (lf 2483101701) (lf 138001058660388) (lf 2483101701) (lf 2483101701)) (lf 1499191) (lf 15906676941) (lf 10470015004)) (node (node (lf 10134659219) (lf 828744804740546580) (lf 10134659219) (lf 10134659219)) (lf 13624713411) (lf 2056413) (lf 12214517814)) (node (lf 120956816408724) (lf 13893198023) (lf 3350935) (lf 14227783764)) (node (lf 1450149) (lf 1826911) (lf 1008926172627337306) (lf 1130484879725854732))) (node (node (node (lf 1368199) (lf 1130500274902138922) (lf 1368199) (lf 1368199)) (lf 12953526455) (lf 1080995317913796814) (lf 128649974464556)) (node (node (lf 99516339626117) (lf 1071957877793341482) (lf 99516339626117) (lf 99516339626117)) (lf 56630687883331) (lf 3482023) (lf 1080969471201902650)) (node (lf 12819095707) (lf 5839151171) (lf 3408225) (lf 128657893703776)) (node (lf 1053937981793255562) (lf 1585320401457315872) (lf 100065759117336) (lf 137998641659924))) (node (node (node (lf 1155085) (lf 138001998348358) (lf 1155085) (lf 1155085)) (lf 483381) (lf 2056439) (lf 16643981356)) (node (lf 819742003734659206) (lf 99740291233317385788735498) (lf 3162391) (lf 116556688949306)) (node (lf 11208532131) (lf 103367511432038939215151126) (lf 3252619) (lf 1053965465221333078)) (node (lf 12819226795) (lf 195719848542244) (lf 981868290106933272) (lf 138001058545686)))) (node (node (node (node (lf 1597573) (lf 137999849668640) (lf 1597573) (lf 1597573)) (lf 3959857203) (lf 61030076604459) (lf 1026906483658801180)) (node (node (lf 1433735) (lf 101164196823048) (lf 1433735) (lf 1433735)) (lf 4362592305) (lf 7986667575) (lf 864791188308705334)) (node (lf 85232590831888008332066826) (lf 1062970472097415308) (lf 3244331) (lf 12885934144)) (node (lf 8486322024707295297670) (lf 9224371956933029675162) (lf 119856096297004) (lf 1130485978969063432))) (node (node (node (lf 11074084997) (lf 1130525563267301412) (lf 11074084997) (lf 11074084997)) (lf 11437512780695877238806) (lf 69826572574827) (lf 98964502642732)) (node (node (lf 10403111059) (lf 1071957876719599642) (lf 10403111059) (lf 10403111059)) (lf 1613893) (lf 1720444884563640414) (lf 131953610063926)) (node (lf 1302559) (lf 16040714439) (lf 3293511) (lf 14228111444)) (node (lf 12416589961) (lf 69825364451415) (lf 126452293746699) (lf 1130493675819008012))) (node (node (node (lf 1188963496369373188) (lf 1130512369530224682) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 136901614297241) (lf 1080995317645164718) (lf 954868679756480556)) (node (node (lf 7822122132367603810436) (lf 1071965575314260038) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12027736550504854511622) (lf 3178761) (lf 704570)) (node (lf 14966841503) (lf 14295916691) (lf 3424613) (lf 15301853284)) (node (lf 26941055131685) (lf 1859683) (lf 83571339903000) (lf 1130500273425743892))) (node (node (node (lf 702640716170477700) (lf 138004682702958) (lf 702640716170477700) (lf 702640716170477700)) (lf 532509) (lf 2056403) (lf 119852807929900)) (node (lf 48930482233367) (lf 8043708269824413548682) (lf 3326231) (lf 8456421434)) (node (lf 15235113123) (lf 48934106603545) (lf 3449251) (lf 131949851967574)) (node (lf 16040583343) (lf 9003074083391570215076) (lf 819740897712635932) (lf 1130525562327777302))))) (node (node (node (node (node (lf 155653) (lf 1130496975293464602) (lf 155653) (lf 155653)) (lf 1369155863667154988) (lf 16577847527) (lf 85767678689308)) (node (node (lf 253959) (lf 1130534361105285182) (lf 253959) (lf 253959)) (lf 69823350956091) (lf 9224480056518695862450) (lf 119855223881772)) (node (lf 119309428007063) (lf 5167996997) (lf 3244321) (lf 119855223881786)) (node (lf 125906229436579) (lf 53332287332377) (lf 3219847) (lf 8634112174264247173210))) (node (node (node (lf 1335443) (lf 138001997414432) (lf 1335443) (lf 1335443)) (lf 1482805) (lf 9224444023324234498218) (lf 116558702215196)) (node (node (lf 7600842271574581133446) (lf 7969849198544423469064) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 106115624272048) (lf 206716307161176) (lf 1053942375476838454)) (node (lf 981870491076804746) (lf 909391) (lf 3309873) (lf 8855473088855513284672)) (node (lf 11879637129) (lf 14832853149) (lf 1105978) (lf 1130500272620437512))) (node (node (node (lf 13221666949) (lf 1130507971215212582) (lf 13221666949) (lf 13221666949)) (lf 9076653869361651925158) (lf 69826438324327) (lf 1053942375476805676)) (node (node (lf 99516071190675) (lf 999900283352629284) (lf 99516071190675) (lf 99516071190675)) (lf 125908377247941) (lf 3195139) (lf 1035927978309894198)) (node (lf 2080595991) (lf 184725470298188) (lf 3342673) (lf 16643981398)) (node (lf 1400875) (lf 123160269373598) (lf 83566776385560) (lf 1130507969470382092))) (node (node (node (lf 221195) (lf 138001058758704) (lf 221195) (lf 221195)) (lf 12953526425) (lf 16175194289) (lf 14227767340)) (node (node (lf 84022336846697872777953286) (lf 8781560015069509140550) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1035941177349128326) (lf 3244301) (lf 15704342586)) (node (lf 10625756950164884652056) (lf 121510330671253) (lf 3244399) (lf 16107159664)) (node (lf 3020251149) (lf 15772459235) (lf 123155503644696) (lf 1130534358286712852)))) (node (node (node (node (lf 286731) (lf 1130511268944838682) (lf 286731) (lf 286731)) (lf 12953460911) (lf 9076870067985174806694) (lf 85770363043868)) (node (node (lf 1302673) (lf 1130514570432561222) (lf 1302673) (lf 1302673)) (lf 11732696719620923932702) (lf 2007221) (lf 136347898544172)) (node (lf 972878684850667656) (lf 130305886871693) (lf 3162407) (lf 126452293746746)) (node (lf 1026919682161262724) (lf 136904298930329) (lf 3441023) (lf 1053962168028708954))) (node (node (node (lf 1089541) (lf 1130494776941264932) (lf 1089541) (lf 1089541)) (lf 1098979476296319124) (lf 15906726117) (lf 128653330300956)) (node (node (lf 1812127763) (lf 972878683977744396) (lf 1812127763) (lf 1812127763)) (lf 1597507) (lf 2056427) (lf 8043645207327418089526)) (node (lf 18143888236557) (lf 6375989319) (lf 3391803) (lf 13690912844)) (node (lf 1368201) (lf 14832804045) (lf 128652189450298) (lf 1130514566271811592))) (node (node (node (lf 581639) (lf 1130522264866586662) (lf 581639) (lf 581639)) (lf 106115288719541) (lf 13503521126143666995278) (lf 116553870164012)) (node (node (lf 117108525703317) (lf 7969849215037097885734) (lf 117108525703317) (lf 117108525703317)) (lf 1026932878448541828) (lf 3318163) (lf 105558888153146)) (node (lf 6375596055) (lf 5839167571) (lf 3359063) (lf 131956025983066)) (node (lf 10994736881380184383498) (lf 1843297) (lf 981868287690637336) (lf 1130534357749841932))) (node (node (node (lf 1269899) (lf 1130525564072607792) (lf 1269899) (lf 1269899)) (lf 34638576050203) (lf 811059) (lf 15301640236)) (node (lf 711652314142883974) (lf 58829979607107) (lf 3260687) (lf 1035940071326974010)) (node (lf 2617548835) (lf 9003002018649834291348) (lf 3457393) (lf 9150666041026793046100)) (node (lf 12819243183) (lf 15772442819) (lf 136349643374616) (lf 1130494776001740822)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130525562596212762) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16174817457) (lf 2040039) (lf 10469457948)) (node (node (lf 1433739) (lf 1130534361910591562) (lf 1433739) (lf 1433739)) (lf 105565935485086) (lf 8523800679) (lf 12080300084)) (node (lf 50031738740763) (lf 1062962225558880396) (lf 3309863) (lf 131949851967546)) (node (lf 1324114369164140550) (lf 136354476007576) (lf 9328607276) (lf 1080992561886003306))) (node (node (node (lf 4630585349) (lf 1130507971080994852) (lf 4630585349) (lf 4630585349)) (lf 34638307581975) (lf 1080994218402152652) (lf 85770363387932)) (node (node (lf 10403094675) (lf 101165136347158) (lf 10403094675) (lf 10403094675)) (lf 13624729795) (lf 1941725) (lf 119858981978166)) (node (lf 120956816408716) (lf 14966972619) (lf 3162439) (lf 123159530176596)) (node (lf 12416491657) (lf 53332690034775) (lf 1080983766665396314) (lf 1130485979237498892))) (node (node (node (lf 1630343) (lf 138001058709546) (lf 1630343) (lf 1630343)) (lf 136902151184567) (lf 1080995317913796782) (lf 131948912001068)) (node (node (lf 117110136348821) (lf 1071957878195994672) (lf 117110136348821) (lf 117110136348821)) (lf 12027664488512300269574) (lf 3514795) (lf 105561572507706)) (node (lf 14966579355) (lf 5839151123) (lf 3514795) (lf 131956428636256)) (node (lf 128654538793098) (lf 123709958095064) (lf 10201022488) (lf 1130493676355878932))) (node (node (node (lf 42334217805837) (lf 138002266783818) (lf 42334217805837) (lf 42334217805837)) (lf 483373) (lf 2023635) (lf 1032236)) (node (lf 1253401) (lf 120410416439491) (lf 3227927) (lf 119852807929914)) (node (lf 11476967587) (lf 1777753) (lf 3375481) (lf 1053968763756265558)) (node (lf 16040452267) (lf 1603336999258325028) (lf 8634112137980363456536) (lf 1130507970141470742)))) (node (node (node (node (lf 1138823) (lf 138000118136864) (lf 1138823) (lf 1138823)) (lf 3959873587) (lf 58830516477995) (lf 1053928081825677340)) (node (node (lf 1695879) (lf 828755799051681800) (lf 1695879) (lf 1695879)) (lf 4362592289) (lf 16712130791) (lf 12214288438)) (node (lf 85232590957989897477251082) (lf 1695823) (lf 3178801) (lf 954868679890862144)) (node (lf 11879637157) (lf 9224362949183415074970) (lf 128652189450284) (lf 1130488177992351752))) (node (node (node (lf 10000375941) (lf 1130534359360454692) (lf 10000375941) (lf 10000375941)) (lf 105015777091751) (lf 62129856929871) (lf 100059450884140)) (node (node (lf 12013723795) (lf 118759604551712) (lf 12013723795) (lf 12013723795)) (lf 55531042086981) (lf 1720444884563640382) (lf 136351656640566)) (node (lf 2214846491) (lf 16040845519) (lf 3342663) (lf 14630469718)) (node (lf 1515697) (lf 105785658228184424664121374) (lf 1080992560946429959) (lf 1130494775330652172))) (node (node (node (lf 145136138895364) (lf 1130514568553513002) (lf 145136138895364) (lf 145136138895364)) (lf 12953526453) (lf 1076488969238724782) (lf 105558888153132)) (node (node (lf 7822230220957885309060) (lf 999910180299456586) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 98531217821735768159698950) (lf 3227913) (lf 14630469690)) (node (lf 999903581552459926) (lf 1531272257522516036) (lf 3506533) (lf 128658296356966)) (node (lf 3288703019) (lf 6913040483) (lf 7822284261949826400280) (lf 1130507970007253012))) (node (node (node (lf 7526974222789667537028) (lf 1130511271360757822) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 434221) (lf 2056371) (lf 123151745466412)) (node (lf 48929945346057) (lf 8634058124478226456714) (lf 3195163) (lf 1008926169741606970)) (node (lf 1351717) (lf 66526963769431) (lf 3473785) (lf 8486511200076538052698)) (node (lf 8781505959783715651750) (lf 1892455) (lf 85765799641116) (lf 1130534358420930582))))) (node (node (node (node (node (lf 286725) (lf 1130500273828397082) (lf 286725) (lf 286725)) (lf 167133284016172) (lf 16040911047) (lf 1026906483658686492)) (node (node (lf 647175) (lf 1130512371275055172) (lf 647175) (lf 647175)) (lf 69823350956087) (lf 2040053) (lf 1053968763756265516)) (node (lf 119309428007061) (lf 5167996941) (lf 3277089) (lf 123153758814266)) (node (lf 12148056197) (lf 66526426865689) (lf 3416479) (lf 8855473103149164445786))) (node (node (node (lf 1597587) (lf 138002265882656) (lf 1597587) (lf 1597587)) (lf 99517816152213) (lf 9224435015574619766954) (lf 10469687324)) (node (node (lf 11879456909) (lf 6272586616372495335436) (lf 11879456909) (lf 11879456909)) (lf 12953567416) (lf 25233924214) (lf 100064014319670)) (node (lf 981871590588432522) (lf 5302214727) (lf 3359031) (lf 8855491103254022799424)) (node (lf 1450151) (lf 15101305045) (lf 126452897726522) (lf 138001058430984))) (node (node (node (lf 73735) (lf 1130511269750145062) (lf 73735) (lf 73735)) (lf 9076653869361651925142) (lf 61030076833871) (lf 100064014286892)) (node (node (lf 99516339626131) (lf 1071957877390688292) (lf 99516339626131) (lf 99516339626131)) (lf 117111747289221) (lf 3219847) (lf 1053942376819408950)) (node (lf 4228112411) (lf 1513271053890732108) (lf 3375445) (lf 1032278)) (node (lf 58827831877675) (lf 1008928926708908190) (lf 10200907800) (lf 1130512367516958732))) (node (node (node (lf 352267) (lf 1130507971886301232) (lf 352267) (lf 352267)) (lf 136902151184537) (lf 16175177905) (lf 704556)) (node (lf 84023517438318590189256710) (lf 1663051) (lf 3162383) (lf 16107044922)) (node (lf 10625756967207516225564) (lf 9003002018649834406084) (lf 3285391) (lf 16644030584)) (node (lf 3288703013) (lf 15369789635) (lf 125354526933016) (lf 1130488178931875862)))) (node (node (node (node (lf 286739) (lf 1130512368456482842) (lf 286739) (lf 286739)) (lf 16174686383) (lf 1892581) (lf 819740897981153308)) (node (node (lf 1433745) (lf 1130525565549002822) (lf 1433745) (lf 1433745)) (lf 106115691372703) (lf 8523817079) (lf 100067638165556)) (node (lf 972878684850651272) (lf 130305886822541) (lf 3211559) (lf 1080992560946430010)) (node (lf 1368103) (lf 136354476007636) (lf 85771235459100) (lf 1080983765792981082))) (node (node (node (lf 872488965) (lf 1130496975964553252) (lf 872488965) (lf 872488965)) (lf 1098977826827436180) (lf 15906726093) (lf 131951865233436)) (node (node (lf 3422773267) (lf 999900281742016524) (lf 3422773267) (lf 3422773267)) (lf 5033746499) (lf 2056411) (lf 8633941017687197483062)) (node (lf 2214830107) (lf 7449731143) (lf 3244351) (lf 119860458373196)) (node (lf 12416589989) (lf 14832803997) (lf 123151745466379) (lf 1130522262853320712))) (node (node (node (lf 1122439) (lf 1130525563401519142) (lf 1122439) (lf 1122439)) (lf 12416639157) (lf 13503584177088541573198) (lf 5771837484)) (node (node (lf 99516071190661) (lf 972878685991010346) (lf 99516071190661) (lf 99516071190661)) (lf 1026937276964839556) (lf 3350935) (lf 981890277923356730)) (node (lf 6375858207) (lf 6107603027) (lf 3277151) (lf 136354072559706)) (node (lf 10994736881380117200906) (lf 53332690018337) (lf 1026904284635430936) (lf 1130485979774369812))) (node (node (node (lf 1400971) (lf 1130534360165761072) (lf 1400971) (lf 1400971)) (lf 11584834533905444192282) (lf 1666396739890462770) (lf 15704342572)) (node (lf 819738705199775878) (lf 99739700883462732043010058) (lf 3293455) (lf 1053954470104891450)) (node (lf 2885984291) (lf 52232775721031) (lf 3359091) (lf 1035947767908483158)) (node (lf 16040468655) (lf 1876069) (lf 10201579544) (lf 1130496975025029142)))) (node (node (node (node (lf 1204357) (lf 1130534358689366042) (lf 1204357) (lf 1204357)) (lf 132504104607889) (lf 2040037) (lf 954848888547131420)) (node (node (lf 1695883) (lf 1130534363252768862) (lf 1695883) (lf 1695883)) (lf 105015575691422) (lf 8523800663) (lf 123157382692916)) (node (lf 50031738707987) (lf 1062970472097464460) (lf 3162411) (lf 125357211287616)) (node (lf 10847144912192639614982) (lf 52232909840411) (lf 1105964) (lf 1117024657439916144))) (node (node (node (lf 4630814725) (lf 1130512369127571492) (lf 4630814725) (lf 4630814725)) (lf 11437512784544503578662) (lf 1957999) (lf 9150666010240467468316)) (node (node (lf 12013707411) (lf 972878684648833046) (lf 12013707411) (lf 12013707411)) (lf 15235342531) (lf 137455329968348) (lf 123157516910646)) (node (lf 990878240020267148) (lf 16040714443) (lf 3211591) (lf 131955623329876)) (node (lf 1515685) (lf 69825498701915) (lf 1053968763756265479) (lf 1130488178260787212))) (node (node (node (lf 1122313) (lf 1130507971483648042) (lf 1122313) (lf 1122313)) (lf 12416639129) (lf 8855513644349823500462) (lf 8456192044)) (node (node (lf 117110136283269) (lf 972881985465417790) (lf 117110136283269) (lf 117110136283269)) (lf 12027736546106338197510) (lf 3547567) (lf 13690830906)) (node (lf 12819095703) (lf 14698586323) (lf 3375461) (lf 136354475212896)) (node (lf 128654337392778) (lf 15101313244) (lf 1026904284635545624) (lf 1130494775867523092))) (node (node (node (lf 9887652997285959254020) (lf 138003206307928) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 483357) (lf 2023603) (lf 116554004594732)) (node (lf 13745439023113) (lf 129206509461699) (lf 3277079) (lf 123151745466426)) (node (lf 11476983971) (lf 53332287348821) (lf 3408249) (lf 1080992560946430038)) (node (lf 12819226791) (lf 195719848296484) (lf 9150666008041444212760) (lf 1130512368188047382)))) (node (node (node (node (lf 1204359) (lf 138000520839200) (lf 1204359) (lf 1204359)) (lf 12282405043) (lf 1630363545429098538) (lf 1080949679992553500)) (node (node (lf 1433759) (lf 909828288926007304) (lf 1433759) (lf 1433759)) (lf 35738356162593) (lf 16712130743) (lf 100061329965110)) (node (lf 85232590957989897410068490) (lf 647243) (lf 3211569) (lf 8855419045659984740416)) (node (lf 12416508069) (lf 15101305051) (lf 8456077319) (lf 1130493675550572552))) (node (node (node (lf 11074117765) (lf 1130496976098770982) (lf 11074117765) (lf 11074117765)) (lf 105015777091735) (lf 69826572574823) (lf 864791188308672556)) (node (node (lf 12013756563) (lf 828755800930730020) (lf 12013756563) (lf 12013756563)) (lf 117111747289283) (lf 1720444884563509310) (lf 12214845494)) (node (lf 2214846487) (lf 1071978770998051014) (lf 3195211) (lf 15033172054)) (node (lf 1450121) (lf 105785658223678075989245982) (lf 702645107706527768) (lf 1130496974353940492))) (node (node (node (lf 145137145552902) (lf 1130522265135022122) (lf 145137145552902) (lf 145137145552902)) (lf 106115288703129) (lf 1974385) (lf 1053947873035026476)) (node (node (lf 1237015) (lf 999917876880851032) (lf 1237015) (lf 1237015)) (lf 113263053914246) (lf 3293449) (lf 15033172026)) (node (lf 53328528777241) (lf 1531272257522515988) (lf 3408231) (lf 131956831289446)) (node (lf 26941055131661) (lf 7181475939) (lf 864774697110732824) (lf 1130512368053829652))) (node (node (node (lf 918813498284261508) (lf 1130512370872401982) (lf 918813498284261508) (lf 918813498284261508)) (lf 368669) (lf 1859795) (lf 125351037157420)) (node (lf 18143619751945) (lf 8634058123378647646346) (lf 3244315) (lf 1035947767908483130)) (node (lf 10773132750418740527108) (lf 53332287348761) (lf 3506553) (lf 8634085152666482901082)) (node (lf 1450033) (lf 61029808136231) (lf 864776894657429532) (lf 137999044313114))))) (node (node (node (node (node (lf 548869) (lf 138001058578458) (lf 548869) (lf 548869)) (lf 1369155863667154988) (lf 16040911015) (lf 1053928081825562652)) (node (node (lf 1216014782356865030) (lf 1130525565414785092) (lf 1216014782356865030) (lf 1216014782356865030)) (lf 69823216705591) (lf 2007269) (lf 1080992560946429996)) (node (lf 828746454143238280) (lf 5167947789) (lf 3227941) (lf 1053968763756265530)) (node (lf 15369412773) (lf 66526963769369) (lf 3359103) (lf 1035947769519194202))) (node (node (node (lf 1597603) (lf 138003608223776) (lf 1597603) (lf 1597603)) (lf 101716973625493) (lf 9224444022773874507946) (lf 123155772080156)) (node (node (lf 1204243) (lf 882806691430170636) (lf 1204243) (lf 1204243)) (lf 12953567408) (lf 206716307161176) (lf 105565330604086)) (node (lf 1286173) (lf 6375989323) (lf 3424567) (lf 1053947874377547840)) (node (lf 12416508041) (lf 15101305037) (lf 128649974464519) (lf 1130507969201946632))) (node (node (node (lf 188423) (lf 1130512369261789222) (lf 188423) (lf 188423)) (lf 9076626847213796245654) (lf 69826438324303) (lf 105557411708972)) (node (node (lf 117110136283283) (lf 7969849213937586257956) (lf 117110136283283) (lf 117110136283283)) (lf 1026937276964839618) (lf 3252619) (lf 12885426234)) (node (lf 6375596059) (lf 184725470445646) (lf 3391829) (lf 123159932829786)) (node (lf 10994520700901422022666) (lf 123160269275294) (lf 954846689523761176) (lf 1130514566540247052))) (node (node (node (lf 614411) (lf 1130512369932877872) (lf 614411) (lf 614411)) (lf 4228341787) (lf 132507124990128) (lf 14630469676)) (node (lf 84023517546408279781031942) (lf 58829979623499) (lf 3211535) (lf 16643981370)) (node (lf 10625756967207516225560) (lf 9003002018649834406036) (lf 3309935) (lf 1117009263874195540)) (node (lf 11879702699) (lf 15369789603) (lf 126454038577176) (lf 137998775877654)))) (node (node (node (node (lf 548883) (lf 1130514567479771162) (lf 548883) (lf 548883)) (lf 132504104607919) (lf 16712081639) (lf 100066027552796)) (node (node (lf 1695889) (lf 1130534361642156102) (lf 1695889) (lf 1695889)) (lf 105565935550638) (lf 8121147479) (lf 12080070708)) (node (lf 1269787) (lf 1062970472097464516) (lf 3227943) (lf 128651317035066)) (node (lf 1324087979878400006) (lf 123159866671256) (lf 98965375057964) (lf 9150666047623862812768))) (node (node (node (lf 1409359877) (lf 1130500274499485732) (lf 1409359877) (lf 1409359877)) (lf 1098979476296204436) (lf 16175177933) (lf 136349911810076)) (node (node (lf 5570256915) (lf 1071957875780075532) (lf 5570256915) (lf 5570256915)) (lf 13356277955) (lf 2056429) (lf 116560447045686)) (node (lf 86322065875085) (lf 7449862223) (lf 3277119) (lf 13691240524)) (node (lf 11879620745) (lf 14832738461) (lf 126450683002891) (lf 1130534357481406472))) (node (node (node (lf 1237127) (lf 1130534359494672422) (lf 1237127) (lf 1237127)) (lf 101717107974297) (lf 13503584177088541540430) (lf 125351036928044)) (node (node (lf 117110136316053) (lf 999900283755282474) (lf 117110136316053) (lf 117110136316053)) (lf 1630279) (lf 3449251) (lf 1053947873035026490)) (node (lf 10671579287) (lf 6107619411) (lf 3318163) (lf 14630764634)) (node (lf 95668988559498) (lf 6510338081) (lf 83571339788312) (lf 1130488178797658132))) (node (node (node (lf 1663115) (lf 138001461477438) (lf 1663115) (lf 1663115)) (lf 532539) (lf 2007219) (lf 16107044908)) (node (lf 819742003801809030) (lf 99740291233317385855918090) (lf 3326223) (lf 112158642372666)) (node (lf 2886000675) (lf 52232641372183) (lf 3391859) (lf 119855223881814)) (node (lf 11745452199) (lf 195719848542276) (lf 9150539907251877609496) (lf 1130500273559961622)))) (node (node (node (node (lf 1335429) (lf 137999715434528) (lf 1335429) (lf 1335429)) (lf 1466419) (lf 136355549855972) (lf 85767678803996)) (node (node (lf 1302663) (lf 828744803935240200) (lf 1302663) (lf 1302663)) (lf 1581121) (lf 8523800631) (lf 136351522422836)) (node (lf 85231410240267290920763402) (lf 8707854107422429315212) (lf 3195179) (lf 136352327729216)) (node (lf 15503646887) (lf 9224371956933029675210) (lf 119852807585799) (lf 1130480481410842632))) (node (node (node (lf 10000343173) (lf 1130514568150859812) (lf 10000343173) (lf 10000343173)) (lf 11437512784544503578646) (lf 62129856929895) (lf 12080021548)) (node (node (lf 14161191059) (lf 1071957876451164182) (lf 14161191059) (lf 14161191059)) (lf 8338874188302428700867) (lf 69826438225983) (lf 125356540198966)) (node (lf 120956816359564) (lf 14966972615) (lf 3227975) (lf 136353669906516)) (node (lf 1351817) (lf 69825498701911) (lf 1053968763756265483) (lf 137998104789004))) (node (node (node (lf 1188963496369373188) (lf 1130511270018580522) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 16711622839) (lf 1080995317913600174) (lf 12885426220)) (node (node (lf 6641530511650192507012) (lf 909834889216999492) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12027736550504384708614) (lf 3383707) (lf 14227767354)) (node (lf 14966579351) (lf 14295916739) (lf 3391845) (lf 15033417824)) (node (lf 1053937981793255562) (lf 15101296856) (lf 1053925882802421784) (lf 1130496974890811412))) (node (node (node (lf 9887797112474035109892) (lf 138003608961118) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 532525) (lf 2056419) (lf 1008922871206674476)) (node (lf 18143619768329) (lf 129207314768067) (lf 3293463) (lf 125351037157434)) (node (lf 12013887651) (lf 66526426882133) (lf 3424633) (lf 1117024657037197398)) (node (lf 16040452263) (lf 15369543845) (lf 1080947481909264408) (lf 1130514567211335702)))) (node (node (node (node (lf 1335431) (lf 16845832224) (lf 1335431) (lf 1335431)) (lf 12148170915) (lf 1630361895557480490) (lf 85770363158556)) (node (node (lf 1695903) (lf 972878683709308936) (lf 1695903) (lf 1695903)) (lf 106115691389105) (lf 16577781943) (lf 981884780365168694)) (node (lf 711654513434574986) (lf 647239) (lf 3244337) (lf 981890280339488832)) (node (lf 1368229) (lf 14832853205) (lf 9329164332) (lf 1130494775062216712))) (node (node (node (lf 13221601413) (lf 1130500274633703462) (lf 13221601413) (lf 13221601413)) (lf 105015642841239) (lf 62129856897103) (lf 12214255660)) (node (node (lf 1220629) (lf 909828290805055524) (lf 1220629) (lf 1220629)) (lf 125907840311491) (lf 3162371) (lf 981884782781349942)) (node (lf 4228128799) (lf 7584096333) (lf 3178833) (lf 15301640278)) (node (lf 1515657) (lf 123710025195679) (lf 702645108646051864) (lf 1130500272888872972))) (node (node (node (lf 684626317392527492) (lf 1130525563669954602) (lf 684626317392527492) (lf 684626317392527492)) (lf 136902151184565) (lf 7584210993) (lf 105561572507692)) (node (node (lf 47832447000599) (lf 1071975470918910040) (lf 47832447000599) (lf 47832447000599)) (lf 1035941177349128326) (lf 3178765) (lf 15301640250)) (node (lf 53330676293661) (lf 121510599237781) (lf 3391851) (lf 15436071014)) (node (lf 3020251173) (lf 7181492323) (lf 116558433779736) (lf 1130514567077117972))) (node (node (node (lf 918820095555379338) (lf 1130514569895690302) (lf 918820095555379338) (lf 918820095555379338)) (lf 1564735) (lf 1859763) (lf 8456421420)) (node (lf 48930482233353) (lf 8634058124478159274122) (lf 3178785) (lf 1053962166686400570)) (node (lf 10773348923200854310916) (lf 66526426882073) (lf 3539321) (lf 8855446081551400173658)) (node (lf 62126769446957) (lf 13208400242012121219142) (lf 10469343260) (lf 1130493676758532122))))))
set_option maxRecDepth 524288 in
private def p20753 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7640181430fd919560fa8069123e006c045813902b205540a8893100ca24cc3f487ff102e20e4197803b0caa03dc41881a70f3900ee0348127025201e401d87d29267006c0fa8069123e24c4032815502b204e4499881d0fde21ac197894f12a61e8a32ac0470ca9254e0d38862929f011c01880f71297015c4a4c087126f24dc26c4933803607d4034891f126205540ac813903b206a4499494786de039a499c0651266146c26084e5128b1fc443b8047065e021a499c45f040924c60d488529253022c493492580ca21a441b889103b20cbc49e491f895605d40eb48f1853e08ec14748ed8092021c49e84e9052e131c147850f0462063a474c941052e08c414747af852a0a4c11d82a884330864285468b852a252c149468382e6075a340c333079119e62c085328c0b0c7c0258147010e139427484c1098e14fc29b834107660b4a00dc01b10f1173e05580470c09166614980a3052e0c6c0b08087126e13fa090c4ad00d604820b2c931025601a43e5408988f611c40278051048e24a200dc67b10c2059400d801d009a022404b809912461ebc40a88291262173a0b2c67b10c220a40b2886d053e0a3c118823d04761fec427804702de06b40dc818f10761ebc285803101ee130426c805682cb19ec430816503b220ec0ee87cb007a01a42cc84ad105225140d987af0b9e049c03c808b0ad60484118823d047620543fd884f015605bc2cb45cf808a251403285cf02b205540a888950ff6205449680f70cab02ac043860589ca139c27484c1098a131c27f84fb09e6058c08c83b301c9173e14a8293047a08ec14b87fb109e03dc2cf45cb82a2248a2ccc1650cf621840468093013a07d40f5884f10da07640ee883b0f9600f403c81270b320a3c14b88290b9606cc3d745cb8b3e03cc07e80f70fc61fec05880e88b3f251402481610a06131c26d805c8b3319ec430816503d621b40ec883b03ea213c0b78231047a1fec0d987af105201240c7850b098213644a2859701ee000c02b4597809203dc071818f09ea1594288425781c6015c27882198b0213620b2c1650432167c1478605095a059434182190b3e0a4c0fa828f128e19ec430847b08e209fc3fd8247124a095c12a84950d02172c25d88ed11d1086625685990b2e251c255808b02b205540a888950ff62054055893311260cc410c459f852e19ec43084ad02ca16642cb894700ca173c4ab459d834a0aa210cc88f06de19e20b2c9470cf6218403281650b3a167c4a48219052e253c2e7c08d0142255210cc28f0c0a19ec430816512920a4c0fa828f09561a2432a8947123e19ac23d84710ff6091c4928257049a09541a7868b0c72173c24788e9043223c42b985890ad9252625684ab02b205540a888950ff620541ca889306622524447494f8cf621840b2894f053e21e24a7c2970cf621842ce894700ca21b44a78159112a24b449e494f852a252e12882a892930dbc33f467b89561636036894882cb252c14b867b129e251c032858d011a024c05081f503d6213c436804902c91636032804f052a08c411e8241109e01240b7818f0a1e131c27482a9128e08442c680a30636021a2c6c829096201a403587cb02662054095858c9297252c33dc94f095a19ec44a8959052602841e4492592a6029c055892492b31fec023894f128e0a5c4ac808d012602840f581f110da2184032816492b3253c4abc29504a221e24aac1eb10da05960b2882892a7011c1478293046207d4073884f12a313dc0b7818f0996144a33dc3b507720ec4258867a929f12c40ac889507720ed433dc3d50cf5157e2c2855e929b144c04384cb09d9252e302828e817312b405c494983e2074a4a3c829128b04e4256813b027a20543fd894380d602e2041c083128305bc0c7493f8792225205cc0b9024924f6100893b810e24e628d89378b021392264c4ad0956080428d84c109ca021c18e831f1255059625682010a36148426084c909ca1414043892d112a0f141e58165024e24c40908814926b06c41544933902a20a4498892d00c60e5408c84fb098a139c0434931824e04a409587e30f9624be01d8078925b12b4255832b064e24ae4478331112524a604b8099052915ae045808d05291346268856a924f0aa414944d7891a135c25d491f882a247c3384925902a248e256806b0249247e13f891e92430cdc1e4491f8ce623be24688ee8c0b08f443c4291891a1292147c291013a0a3a294c4ab03f2116c04f829289ab1354294457d84ea1812269c35d0a92129c269857c923b245426bc4d70b0d0f460ae83d09237123425e49198916246226bc4d70ae6129a48cc21d0455094e24e848504a612a248bc48d094d245624b84bc8a4b162429245518a8e16142a8452781be08da267c4cf0a4e08da489c5450a9716242a5420f842a083c051491181be0dc2487c1f1039d07be0f781d0921b0d2c1ad42c9802a0094164490b80da05cc484c1f103a10cc6037833105660bfa483c48b04b608a2482c50b0b02146a481c56509e92406029833105b923fe05880d891fb0e9c18c48fb89561c3a47cc53311ef160429f43c380a60abc16f43c18786027c1e041838312060c01448f5875e12d2479c5750aaf16142ab48f187ba11b2477c4a5097623b62b988eb8b12161a474c48f06fe129a473c43b010d2396358837b0d69) (ReplayFast.packedGroup 6 0x12ac20c816f036a1fa40ec85b503921a2421e851710572574102479f8012012c3d145bb801216ec4204775805e015a2ddc0091032006c004804b0fd60ca4033844b827a06fc0da879f129e20aa025c67b0095080e42483fd1115012e22581550356006c0428009095e12b425587af0b761dd43c9820310920cc40258847065a262421b844308ce12b43c68713038a044c49dc93b04092626042801b08be006c00484ab095a0cc4423832d009602142578989040a146c260898b131926260ec882b036a2102101c01b001205540d5844b0eea1e4c2dd87af040511160ec8837036a21ca101c01b02de01240428989088a072428a85170982131428d850d128208c4147829708be080a222c01b088a10dc2218085095e12b4233878d0e26044c47649898036021425784670646117c4c48443038a1c4a4c4c16f009212b425587890e1a262408984c1010e146c2748209098e0a5c287828f130f08c44a04793895a12ac400880f07fa0cc440647758b7605540d587af08960214004801b095e12b42558419131e20041fe880d130a204c4c381d90ffe06d44c884670f121e4c1dc8774932312ac21e81ff05521c9a4c3c16f0092261a4c7c01b0b76021420c84ab03b609a4328498d88ce1e224c5c4e50a2a072c08980869313139428a8087022607322aac8eb0aa9261e25581c90a2a145c26084c50a3614344a08231051e0a5c101843d0d1125f613486fe8b7705540d587af0896006c0428009095a12ac41e880300920ff442c8331130a216c42f8329028e0e5404384e509ce13a426084c5098e146c29e850f0b76063c118828f052e08244a2c43d086e1e2a2ddc4ab095a0ff442c833110b60ca4257801105e210dc22184670f1915ae01e8078889705540d5801b010a002425684ab12fa0cc44c2844b0cf620f442f880310b60cbc033804902aa261442f81470ad6021c49e84e9052e131c147850f0462064a2b5c155130a217c1ca814700ce012404380670092139c27484c5098e13ec29e850f03260644118800d002215ac14a811905da024c093830100e601fc3de45b580ca01240b787bf039214342c185168897006c004808512fa055422f844a8ac72514287444b930a06ac4c383290832112c2b184c70a1e16d442680490f7d16d625684ab0b7610442da89890f0516ee25684ab0b761e244c4c7bf072a20024c3c065130a12ac25683310356203c424889100921efc19781471299261619b81a6930710e43c34981807e01f24bfc4ab0e1610e4383497d80360024238847708160214257897b88ce117c3ae4979805a132c02d819109b20044260853305a9254e194832d111513be29d84cd810e133427744cb8a16144c26084cb09b214e44a94977898e13a40434975895a1ebc40188590f420cb422f87850e12044c4b9c08709ca13a426084c709b214dc4a9c95300b525c60f888528f2312ac3c88709038a0812025c0490096211a4b7c065095a12ac191845f0f221e1438481c5040a146c26084e50a16021c3df8113100125ae0c8896782d2075a3dfc16f03211e8e23d8471048e1e5e154828e81730ab41b782da810b006c3cb8085027205540a8880500c61e8a042c08500d2002441f801b12d625bc4288971013202844b380b90f7d259e0b78797009212b425581ab100a25cc0c883fb07fa219c198896710d2021c20c84e7098a14f40d3886b072a0bc415582de92e706ac40287970092143c26384e9010e051c0d3886a92e3002441f801b010a25bc428816f00d225ac3cb8049095a12ac23d847708e20a4c14a8251046202244948247031e028c0d5850f100a131c2748087028e21ac19b83330816219c43483fd08321c1c089878292df07c4345496d87fa0b524b5c4ab00c601944028851124607c4492c02303ad1efe3cb87a390c606d40df87a28f4b0124255818f128205a44848850817301a405c408580361e5c004883f00921efc33d806110a2021449287a5010e0a5404980b9903a04ec09e880501721fba4b3c4ad035620140a383c910d524960b78061009212b425584e709d2131426385170a1e06441fe8867066221a420c81c903c220bc0da8862810b002441f867b10a205bc3df801b0f2e0124118818f0a1e131c27480850f4b018409c8086810b20fc33d885102de0124118818f0a1e131c27487bf00c21e5c04280868f2f12b42558329065a148e434833110cd021604281ab100a04ec40e41ab80d602e20d3c4ad079102163f7813d103900260fa800902721a2a004c01b12ce148c0fa800905520a3c1498231048205640a880650fe206ac3d2400980ca19ec0fa819d0476069c1478295052e05640aa80850f4600243db87b30f72253c3cb47a3903a20bc3d1894f0fdd002603281dd0011021625684ab010a0ca4197832d124a25a6198888c92cf19ec498496589e6038a4b1c0a70156172c4014961901a0cc4407495f80ae000c0714207840e021a4aec5830a39240e481808692b715c4279472389561ca439284430e45256627989458ae213a23d2c7a5008e207c403894501ee02ac481c4eb0cab240c0714523833e1952103c4ed040e132c291495792aa204c0a587e492ab050c0a387f892a7001c16a4009895a12ac100893d0a360024023804b09821fb43fa851506620724499c4190fed1ebe0318065100519560fa86550f5d)) (q (ReplayFast.packedGroup 6 0x12ac32886890506197216dc1a3033606cc40484ab05b6194434482830cba094415142db85b6202228ec6910d9d0b6e25586a30ca106e6255859a8347066c48d87911009066e0d9847b08e212ac0dc89470a3a066c0d5898b02a20b6c14982470426065c3438453124e1a120cdc1b30372066c147829f100d066e0d9851d0372251c255819b042619ec3438803034a12ac40085b507f6175a0cdc1b30372251c23d8471052605540cd81bb048d066e4a3829302b2204c0aa87e5027202443fe819b034614a448f87ff0f36006c3d7832f129d147625586888373147440481b908f611c4255868905060a1c32e864304a2069412146a38d120a1c321469189561a4414082870e4d1a4625586c505061ab228ec1bb035606e423d8471095609143448643050e21ba0dcc4ab0ca106ce23d8471095609cc47d81b30a3a251c0dc81ab1316054416d8293048e084c0cb870d0e0e175e2298926837314740d98273100e1ff44a384ab04aa06e43d189930bad14760d982730a3a06ec40345a9850a1a8a2d3c19b0485147647d847b08e212ac0d581bb048a1a8c152898d0d9d06ce13988fb08f611c425589630a3a06ac4ca81b310ca0a9c2d386ce8367265425581b30d9e096c13d8690836726540d588fb08f611c425581b30b4f0a1435181a9049106ce4bd81ab095616a42d387f310aa263c0ec81dd108620cc3e1816f036604bc0e687a70fb614644ae80f50ae2136c02b4995835623ec23d847109560a8c12286cf0d462636142886e8a3b201c402827312c612ac4ca851d0ffe076440181f3131a1c340ff82a70d9d263625784668a3b09cc4b18805132a12ac2d5819d131a20040508809100a12ac2d485a711f6200c0fd816f039a146428b85710b06143c28e89410f7e0a141fd820908ba11424cac4ab04e616ac0e9880303b206d43ff4963895619ec4a3891b1006201c12a87a312c6175c3fe89938fca03dc3cd491b928e054448d82db10c512f624a83b709792646437898f833a068441981d910c925ee03584ab12f526360b981d49317251c4c4c151052925ee0ea81d300460274491497182d207524b1c1b9036620140ec87fe8357053c0d5412f80d612b4097495d80d612b4016802f0f861f6c097c0b3025e048a4a3c1f9125f07ac0254927887a006a48dc15103fa012c0fc868a91d303dc07a87d08b0f16242c3891a8f2f200c20c880e8f231e440fe87970f2223a40fe804b03f211ec238824702aa249a476c40508b51e76255879c91d307f402582a90a511eae023885f10b2258c0a589468f530ab40094529851e065c29444c186560c9c26047a382aa08f414a47a18166172a3cfc08b012224ba3c8c79103f212ac16d809f0f3b116c20884568f3312ac229845b08ba0c6c103479183fa012a3bac825027a1fda3b9c9890fca04ec3f346558272206c09d813d100606ac3f644498caa01242758511010e11240ca472381ee015a360c4ad0956216c19888588bef12ac0e945bb8ac625022dbc7ed0fae1e842c6c0f501c514562b884da898f01243ba44c588322122260c8490662211a225c047010e25640734085895a0dbc1e4884c8097021400485bb1092006c02587a3098220f403284ab095a112a042c04b00121e8c0da8084898301bc25684ab03e2075c01382ff013e0b6e14982510529021602482db0b76012c00d8085095a12ac0df84c506621fdc41b87ab02d600c42c684c7040a10dc26044c78092147c26384db0a2916360ec8722898b06fc00d8085001212bc23b84710816131441a83fd12f513060c8850b0982136428ac05701ee2092262c01b0096131412a82db095e14541fe843708861ea4233858d0bed14560b5800908e211dc20580490322142c26084d90a2a1ea401880570b1b03dc411451580360cb428584c10a36132c00d8085095e119c22f87910cf61e82262c0490fd21e643fa816b065a0ff4265819085b7002423885bb05b60a3c23d804b048e131425585150b1a011c1478231003612b4255847708e201bc198840b0d8202840f882ff107a2164012832d07fa172c2db81930f3a2532360c4ab095a0cc40378293013e056417f802703ae1dcc41e4515895a12ac3fb87ed00de07c40eb8293004e027c17f42db8b76012c00484ad0956145416d87f70fda01bc36042db8a2a16ec0258009003612b4255847708e21c8c037833108160b6c41e86c183e2075c01387a305fe09442f9c09f05290b6e23d847105b6091c4b8879e85b712ac256833100de011c12a82510f3e02840f882ff10b2206c01282ab065a0ff409e85cb0d8217cc06f82db0a6e1ebc4bb479f895612b4198806f052a027c0ac82ff004e075c3b9c85910be0ff41b787728e4712ac2c6c58d10b51456004804b0f46131603285bb0096006c00484ad09561314424844b8fd62064198844b065a211a262c085036a01942dd804b003612b425584c503b21fa441b8515066204f441a832d11d916ee00d898b083225743cf85bb0652019c04288ed027a13140ec85148e4312ac3908723087a1c9a28ac1b5102d13160b780490392145428b84c1098a146c28688e9040109561318255051d23b60b781db11d9262e4ae879f00360ca4033867b1036262c0df87a0931704f44a781b51059262609e81430ff925763cf85bb0036012c04284ab12ba16343f6495d80ce) (q (ReplayFast.packedGroup 6 0x13f22d6c0f7008a0172280c4ad09f6160c280816309fb0f2c1e0415f852e0384118828f01ee01d409c804509622004421806301560a0414288410bb2057c0938131022e032c08284fd09f61bc442585710b0613cc28080e506ea058a0afc075100212c430f812902be1f54382810507ad038607b807502720114070812f10021a44278858109b216b2344c03100ad16b60458091008a015c015802d00f21eea2a3c0f704ad150e1fd845a89bf2184362883a81c30384097c0f70272095a070c4b100ea04cc09380f701ba04e404f8091008a12b4255880100c602ac34884f109ea13cc2c085650ae2136427584fd0232038442482fb06122114019805881c3018c09c847b08e20e5442681590492210c2d482e9010d01d60a9868900ea262442640758f66054c3b880e101721c8c03a40b989620194033881b0d820dbc1ea83cf0b5901d63b880b90f6604e40228075103603dc04384e9025e15c40018964825f1ecc3b8881b01ee0b5a03ac7b3035604e40488045095a151c2a180f7103e04bc3e8802d0166021c09184e5024e160426f807503ba26322a3c0b90f6604e402285470006240a2a3c1390a6701144a542d7808a151a097c7b7025e1f42070c77101721ecc0a9815102720114440882710be0194070808709ca13a42c0857109fe13cc47b829d10ee068443540e182a612b4255898f11220cc418f888c81731ecc34481530272027c04e80970122011425684ab046202e442688270ee203dc42f887700ca067441c803102da253c02b84d90b0214cc25f898f11220cc417f888d004e0aac0cc801307f6038416b498f813e027425583250652223444a84098812116a05cc689017226264c4897b10792626344883509821ecc40c80f702720114032894a906b00b401787bb025e1f52260c4ad0956130205cc0b90e470cbc48d892c8173262401880b90a66160426c87710f66011441a8723103520d605c85370ae213a409c8834931b068440e4989817214dc2b884e9027201144c48065010d20d60328045010d05c614e820881731ecc05c8171033e027c0488045095a12ac41b833105fe20d4155836f05a526263b88853033a20b20b8c771126201943d98139129e06a440f40b98ee21ecc087819b0272019c05c84191036214c0ce894f105902e611887b3008a26240b883fb0172262c2048835033a21c24c5c83b033a21e20b8c09f013a025c255819908b605c441d498980ce1ecc09c809f013a12ac4c4845b00ce01141fd80b90812253c4114989929e20a24b3c3cf068d246e04f809d095620be203845a8d13054c0d58139013a011441786890ff223ec48d808709d215c42878963813a02442558941031e259c3f64689905e054c0d58139008a095c2a180f70fa2209c09787b700c2257c289854f0d11257e04e8091095625040c7895b92ce206a12bc04509ee153c289818f001a001412b44f7808a137427b895e926f0cbc49645638ac6064a493c82908ae1afe23188288d3f12b435f82830d3d247e41283311045205e40d86c5102d23de09c8091008a12b407b80e302c2029c47b482f905e1ece0d581530ff223ec09c809f013a024402284ad0956246c04384e50b02137c48f87b3005a249c2a187cd0166048c093807706020bec18287f6924f06ac48f87b3005a054c3fc88fb0272011404e891b1295247e0d581530ff223ec3f38139008a027448d808709ca160426c812f0f9a00bc07e80569237019403087ed0f821eca47dc4ad09560c9c19587f706621fd2417c151008a08cc4ae882101ee015c26c858109ca13c441748f7824e048a417c151104203dc0a988810272011425684ab105e1f6c05480e506de21f4198887f00ce0c9c043482f82a2054c4408139008a04bc3e180610d0920ae43282330fdd1f660f589888d0712ac417885100da1a0a3e9c7d710be02c43e9453b8a762052362c1730d891f4e027815701d514ee13588608a6314c429d47c180d217da3d8c1ed0f4f118c22b479b810e0d1c47b84e48f23214413588648ee301b40ba44cd824e04ac26687c08d8b12ac351c06d03a9150e07a854289c701142714515805a00bc3e987b1099a1f62271c07500b2145427146918156038a0bac4ab02e91a2627686858642021a295c5850a5516d6022813d02c2038c4ad85028ad7248c05981ab11d21f342a1c0fd0fcd133603480a50ad507be266854282eb05d40f745778ff212dc3fd4547926e016216dc29f051d09462bc8576837320240d587f2836706ac40341a38b0a151a0cdc4ad095606cc0cd81a303720b6c0d5825110ca1fcc0238821027a1a2404e809f02a622042da885503ae009c0b982ff106621fc03383270d0916d625580650d22220c22b845b08ba0fec49d85b50656210c204887c8d230cbc3514689835609443f98821027a011c0dc84ad09560494012897b10aa1a2434888830d460c6c19482ff10fd1a8e032808709ce21bc2c18517035207240b788428d2320843f984b109561e7419d833911020f5443e83cf06de1dc2344c86510aa019425580a10d1207dc42185b502de0fec0e484510a2e1174415468983f61a1e0d4886e8d0b253c43781bf0f4d190e41985d7833a21ba2cdc1d710a909460d585d70b3611ec238824504a214a22ebc2970a5116a614b84ab0d2216a447d459b854e1476255851c8a53) (ReplayFast.packedGroup 6 0x27c04e80970122011425581d70f82009c0b487b500c20b741fd83fd05be2032097c32f025a04e404e8097012201142558063010e139427485810ae21364287812f099a206440d881703ae056c011895f01e608c407644cd865e04e40228063010e13a42b88537025e133427585650a9a04b40aa809d012212ac28284b70a020e54288c1d310b5141604e80910956140e0e988548a0304e41e783ba89e3099c38144cd813e02740488045095a12ac17282ff004e0aac0eb883d12da1b02144c3fd0f7d04be048809f095a12ac0968155065e04e40228063010e13ac2b2852f025e0bfc155833109d215c429b8289103225b44114289825a12ac04884ad013e05541978139008a018c04384eb0aca14bc09782fb060213942c0853f051112fe1e7870485130f3c1a0412f827212b4255812f05360a2443f429b896e09ac14d828a825f12b4255812f104110fe20c86fe825f20941358419072a1bfa096c001012212ac04e812d03a61fb2096c00101ba1fe447d87eb025a01d43f280630272027c04e8045095604bc3fd83cd88b60ba61fd82dd929a0642097c0010fd603743fc88fb00ea1f9425684ab025e1fdc144c39502bf10644be412f80ea1f940318139013e024402284ad09560cc417f87f505560ff427782d481c312ac3d340dd8002055c0ac87f30fce03743f8829d03761fba06ec00102ae1fac09680750fca018c0ac87f30272027c04e8045095a12ac06e819107f6116c3fd83fd0fea0cc43fb8329010e139c2c1851701c21fb41358419039904b604e8091095605a40b781d70fd90376022800102ae05643f980750fca1fac06e806308f611c41248139013e027425585130a16153c2c084ed0a3604b441582a70412147422e88e708ae1fea096c157000201d43f280630fd605643f98139008a144c2a784ed010e143c2b8852d0a32027c04e84ab01c21fb40b7826b0516073422387a70ff5038604e80910bed03760318139013e027404884ad0956258c289850f0a9e15c4276852d010e0a2413587ed03ae009c17f831d0fed000623d847101ba0004070815f025a09fc124813904660b74031809f013a0114255812f12be144c2a784ed010e249c100c4ad09560ca4196891e825f08cc16e827f09560a9c054812f0d59064e100819285bb01d43fe412d825a000441042db813e12ac04e87a6844f027c04e84ab08b6115c1fd845d032208064828208825b0004113882702be038403a87fd025a027c04e8091008a12ac40f829f103a0804414845b08ae0fec22e82090a3e15c428781910f7e256a12ac1d71035080621a804a82bf000403a815f044e08043fe422782b22082100c00102be209c14b812d104106b62c281678ade11b2096c0e100020a3c11880450156059c412832700c604e409641678272027c04e8091095a12ac19882ff1046009c1b781d701ce254440d415f81c2000406e807508f611c413f823304921a7c2d487fd025f08cc031812f104604e4022831f025904be0318139008a12b42558331104a0ba4096c08709d215c4287895e81c3000440c40d7895a1a7c14082850e0502a625686ab0e3e0a1c366400181c204b400080a901ae08c416d884081af0384096800102b2213403a880101ee04e4022869109e2160427f83cf02cd02a6096815901c2000404f809d0956012c22d884d096210141ea8847079e0dbc39e400182b203dc022815f040202a428185050ae2159426d84f30a1e13ac290805701ee04e4022800301ca03dc04f809d012e0114000868310d61efc1b783fb05c2219a000c02d000a00040158139013e027402284ab01ae08240438191024e117421f84570b3d02a60af815901ee04e4022816702c2049c05484f109ea16042b284d90a3613ac288805700560004002802d01ae0f3c43540d78272027c045809d012212ac10480870322117421f807908ae1f2a054c13901ee05840938167040204bc118828f02be0aa40ac8075008a09543ff8813079a06b440880e5014e02a43e78041044e041406b4201825e08c4147815f055203dc03a8139013a024402284ab02b6136426d85810ae213c4281851f02ce058412a8805040207640e9880284ab049c0ac8139015604a409580e5035a1f243cf87e0835b12b41d983b704aa17c20afc12f0462056407b80750272027c04b804505b6201c43b80630156057c418803102d6056c26c8581097e13c400980e505560dbc16e887082bf01d4403806301ee04e402284cd0b9e1a120adc0450d1104b609c812d0a8e04b406e807502b6038407b8801108602ac28085b50f76049c094879f0fa904b606e807502b603840af8801108604b403a880101ee04e404e8091095606b2280c075100203dc09c809d012212ac09581ad82c609ac0e9883c82c702ac0318501022d057e07b8139008a08cc437815f024e058c0b082a70a0615c426d8059006206b4419415f8466166c04580910b5a00ac01680790f85038607b80750272022c0488045052e0384118828f02be08cc404806302c6166c2d6802b005a00cc3e1887b00f60c2443f831d129201722d6c075101202ac03180f7013e025c0488045095a12ac02c84d90b0212fc00982ab05fe21fc15682dd10f9166e04e8091095605a40b7859a82c703dc09c81270bb2058c281857109b616b22ecc07504620a3c06e815b095a)))) (q (q (ReplayFast.packedGroup 6 0x1a0e19a879c8cbf0f341ca8215022a0444000857710fe07e414a829304620a5c0968824842b045408982150bae22040fc86438f4621da2ebc063095609ac42f806d02ea07cc31081d7109a22440b48173107200c402284ab063a0b7404383fb09ce116c2c1833909861ea44464215809e0f342eb854703f2000414987a3072a12ac2f8806f066a028c22b82151251175e1e684ab072a17c403784ad0bad17c643f81f90f4621ca1e6c3950226018c255826b0be214a4036817503e6075c0b483cd0c4301b425581f303ae009c256833505fd0f3602284ab1116212419c8321079917c613581130bb30cac1ca8063095a12ac2d6806f0baf0cd42e7c2fb05fe0c0415585b580c618122d6c0450956216c03681f303ae05cc41b851d810e00c428e45a9912a0dbc3fd459f895a21543f6885f10c20dbc25b876e8b3723c442941cb84d610640e545778ff20e543fb456f895a12ac4954547895a12ac43e888106620e5443f45298d820e5442f422785fe089c158887a877b1ebc25683bd0e0604740558576877b14ec13587ed10be12dc1b783bc8a3f021c28ec4e50b02136402d44e386020bea094c81b02521f5a26dc0f500b113261808340807703d407240018002069401d4447808a00ac02d41cb84fa072a220c4ad0e061be41ca843b86de1fda204c19b0f2e205216dc41905e1089e272858109b20114103c03300b508061e7879a83ff13f41a3419d91e221da0b8c419039a072c006827d022d058e255840882af09ac0078011023a0bac0e6403b807600040d4886281bb0dbc25b86f88077000448d803a80eb01144b9403b80760004004882102ae00043b88009007601d43d78139008a12ac4148201010e13a43fe881b054e15c413586d30d9e14dc20c80dc82af000401d80090532208206ec201013e024402284ad0956110c412833105fe208c15582d4812f0dbc225403b8002027c04e84ab0076115c0048097053a1a1a04bc03b0002027c255809d08ae0024153809701ba1dc403a87af02720114264807500021dc43d78139008a24f4255843b08821c9a06ec0010ee2037442a81d90c8503760ff809f0956027422b80010ee201d406e86cf0a3a14ec0cb872081bb07fc04f84ab013a115c000877101ba1b4c21c886103b2262a06ec0010ee2071449840978002027c255809d0076115c00482a70ee201d4256809701ba1ca438e86d10e4a0714430880310aa12dc08a8111050e217c0ab87ed025b03dc2da40dd8ee20a744c88854812f00043b8809f0956027401d845700120a9c03a8139008a025c3d784ab040e1ca43688725088e14ec4414097853a220c191807500021dc43d78139008a24ea01dc00101ba025c00482a7007504ae07b86908117254c4478325112500ee22e807500021dc43d78139008a00ec07980f701fa022c095812d03b2089a095c7d30fd9022e44081570fe500ee22e807500021dc43d78139008a022c0ce803b005a058c0ee812d101204ac271412d853a04b429482070cbe111c40a4163896201d4038813302ae00043b88139100621543f6812b053a02ac0b185b5050e1882045c0450062015c26d85710a3e08140b881d910a900ee000877100ea04e4045819d02ae0b6c3f488330ffe1ee401d882d04d6058a16dc19f0001089e000822702ae067641c819d10ed089e07b87e9033a1fc20f7c00500b504b614e826b0c8d0376000872308ba01d400087710f5e04e402280970012021c06e84e50b02146c0b885d681bb021c49d84e50b02146c0b8885503b220ca04bc91b000301d409c809f013a011425580dd025a055404b845708ba00044008819108621342608063010e13942c0851b03de05c441f41ef85b6025a000c09d0956025c06e8091008a00040f7882705b621ac14e822702d205bc0eb885e83df027c04e84ab012e116c1fd80750272024402284ad03de09542a381d7004e05a417f82dd00ce203a2a3c7af100614b60b782dc84ab12b42558327065625820f7c09f013a12ac04b845b07f604e402284ad00c607bc12a82dd064e0cac48f4255813a0244255816902de09520f7c0630002027c255809d012e115c22e8139008a0b6c29681ef010e0a7449c82088a5b027c04e84ab08b60244193832b0a420a74113816902de075c3604521880a219a0f7c075012e151c0318435013e12ac04e84570a5a04e402281ef0a41151e16d88048a5b1afc40e4521813e12ac04e809708ae141622e8966825f09ac37d4001813e0274255809708b60fec096815501ba000409c80450372166c440806306420b7204bc12d02aa037404e80910956025c4148883112a04bc266c1d310c1059610982a6825f01d440a806302720114496808709ce160c27d809f0116024425684ab04d6059408b811b001e0e54449833105f6223c1808604812f04b40aa80dd00ea12b4255812f109a2204409809710be09ac2668329065a14064b48890899b025c42f816f00ea204c0318139013e024402284ad0956021c27384e90b0615c428b8537039a1064448833105fe2234155896c812f01d440980630272027c04e80970122011425684ab03ae009c0b482ff11220ca416e83fb07fa0b7c446412f865e01d409c809f0122011425684ab025e066c40084cd0f5e200c3cb808708320cc417f84e90f26203415585710a6e0b52266c0750272) (ReplayFast.packedGroup 6 0x11404384e509d216042b8853f0a6e06940fd84b709561c3c256833100de24dc02284af08ce1c4c21b845f10ce081e2da82d905560ecc26482fc83f706a443c41bb80e604ac0ea8207037601bc25684ab01420bfc1558937028e018c022808709d215c429b892f00e60a2c022854712da210a0ddc4ad09560cc40e1827f04d607ec2388477081612ac0dd84b70e161c3c21b820d0e25081e0ea8073040e12ac256812b066214bc2bb893700c6051c1458045010e13a42b8850f0512012c4214577809621f2297c073126e018c0a381d5040e0a2c022808709d215c429b84e50b0214fc23884ab095a04ac1988477081612c429482690e161c3c21b852f097f208c1ea84be8a5f0ff44b388188a5312ac25683310002085428fc87d05260a7c43844cd80020e56421851f05250c261188294840f01cc09581d5028e018c1358207126e011404384e50b0214fc18443198562029418c4309896e12ac23884ad066211dc205870b126e12ac3878437072a0d1a103c84f02de12ac256806f126e011404384e509ce16042c184d90a2e071c0dd886d040e077415887cb06120bf210ac045042906ee0dd8878842b01bc25684ab07720ed4169834105560c0417e41d580e624dc0a380630002075410a87710a5221540fa8295046209043f680ab012d085603981d5051624dc0a38063042a13340f885470536210a266c215099a04aa28fc29f10811336255806f03a50a2e00d8882842b075425584ad02560cc40398937028e018c0228855051625dc10a428b8a5204ac03784ad095602842e7421589e6000414a82310f561fb43d1885283ab04ac0378073126e051c0318045095a12ac10a80a105fe0ac40ea877110ae00cc28f41d5825601bc25684ab042a028417f802703aa0a2a1cac3b30df1081e022820711110a2e039828b10c10856039821504cf1dc443084b7095e099c0d284670d0a214210ac073095604ac037821503a60a2a14dc3fd00e90a2e25b807308e212ac256812b066211dc2058529107a0ff4133870a842b01bc25584cc825701cc1ca8937028e018c022812b010e13ac2b2852f042a216c14d894710fd085644984af03e2079c43f846710d212dc22f82670e2504ae1ca8073112624dc0a380630002011410a865f10b6021c27384e909d6160c2b885650a2e13cc287852f05161a0c43f8295046209042bb812b10491a0e449826b096e1a0a342c45f0e251a0e25883d5097e2092145c00110920a2c43f829504621102145c84902de051c031826b096e071c13b828a8cbf0114255806d02ea075c424801f004e05a416e83fb05be080a10ac39500e624dc0a380630002011419e82cf042a216c04384e909d615c42b2850f0a5e0a6c2a3829504621104424823b10e51106022894085370e544498147072a0a6c4124215813602540398395126e051c0318001008a12ac0ba81d71092008c0b48173106e021c01884e509d216042b884d90a1e015c0c780f3046203a414a8577046621fa039c4ad095601cc10a806f06620cd417d82ff111a0c0415582b1110e00cc0318045063e11040fc8881028a147a220c31f0956115c22d845d07f60d0c47c85b4842b01cc4488063008a12ac18e8441014207b40fb81f903e621ac426888110be05bc0a282148c87114422e81db12751106220879c8c0b082448289408be30c7402282ad05a916d602282d4888301cc4488095011e0ce444685b51102110432189548a17250428584cb0baf16041fd851b0c0a114a220c07311220ab418e8063008a12ac2eb82d507f6114c22e84408bb30a7c43b4441863a021c27285810a7e11022ebc891063a018c02284ee8b6b01cc19c888d055a023c04a831d00c601142558145010e139427485810ae214fc29b82d507f6114c22e844186860c041818305110e26043e443cd808a12ac0eb81730a3a20e2107c1db038d01ce03981f703da02840498395028e018c25684ab041e0f3419882fb05fe0c04155844107f6114422e814700c60114190808709ca16042cbc53f068511060a38063008a0c842da852d108d0f3602284ab10d22124190816f042b021c16e84e507f61604228851b08ba076c102420f80e607cc1ca8147079901ce039879c822b000414a8231080e21240b7859710490226107829f011101ce08a8073072a12c419c8335111617c42bb844106de0ed41ea86f480e71a0c10a85d7072a051c08a8063008a12ac2bb80ab0642021c27284e709d216042c1857109b214fc27d85170a6e143c08b807308ae116c22e83fb0bb2222c0b18849046605bc0ca4073812a023c03f8073038d175e08a82150d060e540a38063008a12ac190808709ca13a42c085710a7e14dc28785d708ae116c22e83fb0bb2222c0b187bf109117661908045068e0ecc16c45d780c60e540a380450642021c27385830a2e13ec27285810a7e13640278001012a023c03f81c700e6045c0538003061f01640f7c0f301d501fe02281ee80e7049c25884af00e601e403f803f061d01ce19084b1095e0c543e380730dde0ed41a04215872a051c03182150c420f362ec86c0842b0c842d641158226044408a8215079a197c0fc85d71101197e3fc80010bae220414a829304620a5c09688268c0b117410443cd879a018c25684ab0cbe01bc19a82fb05fe0c04155868503f218142a346858cbe)) (q (ReplayFast.packedGroup 6 0x139c27485830ae213ec29b830905a5118e0a2831f00c60114043833501420c7c25584e709d2160c2b884fb0a6e0c242da839587f6118c2294103813611ec238812901e203ac081824282530514050809500c612ac01180a70162075c08e811904d604a2184c14500e2018c00782ad023a09ac2d64193851607e4000868a81cb021c4ac80e480e7000402284ab03f20a4c14a845708b60a5c118845d07f610142908193108d01c603984ad000201c41e441f7821e04ec3b988210227090414a407f895a12ac03782fe80e301fc0398337067601c443e804b0002028403f8073066e147c038c07f00e60cec1458333095e12ac03881f708ce044c004887f10ca106422f82690e19044e039833b095e07dc233807f051601c419983370636018c087804508ee11c4255840b061210640ff808702260444387843d0e190c260228869040625ba0ffc4e90ae214dc27285810a7e12b42f883fd03fe20fa0fbc07f00e60ccc0fb830910fe23c44394309861201fc039833b051601c420c84ab0dc50c26134807083ef01fc03980710666028400081f7061221fc149829f10e50c26039833b08e20cdc23b840b00fe0a2c05080010956106438383fd072907de03f807306760a2c0388333063602840318001008a044c04384e90ae214dc28784cd02de0ff42f88195061221fa038c073067601fc03881f70ee2002442a41f780e60cec257807108ce01fc145833701420254087847708e212ac20581d300ed04464bf870880ef011402a8851107a0ff44ba407180fe01c43b8859b10a901c603f807306760a2c19983370636028404a8063008a11dc238840b00ee07dc03884e1053220f426f865509dd01c625884af00e20c1418a811083ef12ac288411189561bb437784430dd501de03f8073063602840318001022207dc03b84e105322154149829f10a513860ea87bc83ef01cc19981d510b501de016830500ee13842c18541097d07364c2882282e301440f480a280ff12b403980010d0201fa010c06f095a12ac17f82b100420bec25781e90146029447e407f80e60004256807f06360f220b1c1f702c503a625587b080ff03a40a2807300c6000402284ad010e139c2c184fb0a2e01fc0e681711242222a222c4ab088903860f480e08a8f011417444fd866e0cec44741c784fa071a03fc0e900c60514022808709ce160c27d8517039a05c427e84e50b021364135807f038e06940ed88688a5b0114003805a89fb073416780e900c60514022808709ce160c28b84fb02e22124264c2030a5905c6135814500c605c20e6c0730956073427e8893067611160fb882e839b13240748063028a011404384e70b06145c13581cd109221a40b78445038d13260318145008a021c27285810a7e01cc00084ad095613240f484fd11260cec22b83c508ba0f2c1a344fd81d2018c0a28045010e13942c0853f09b209ac0398001095a12ac25f830105ce0c1422385ab0792023c19d807d0f95132603984ab039a224c19d87b0839b03a40318145008a021c27385830a2e13942c0853f04d601cc00084ad097e0b9c0e683c902de0cec42744bf895a13f41a040e980e603a425680010d0103a603980010256132425f814500e6018c022808709ca160429f80e90a5f1dc425681a510a207fe22f81fe8a5300040d340e9897e01cc29480e900e51136022844c8a53018c0a28045010e13a42b88537000212b442d883d09be248442c44df87fa17c225fc073025612fa264c985011512fe43080e980da000425684ab079202840e9401f89d215c428784e50b021364430806d02ea213c00080450956137c0f3816b02b6075c0c780f3003e008c118823301d21fea0fdc4ab03e623b20cec0450956211c42c806d03e625aa095c4ad0002045e19d83c880eb08cc2254073895a12ac039812b022e0cc444681fb00ea22040e58895033a0cb4031804502de11361fe82dc80eb018c0a2826b112a12ac2568331111a0cb4226886b00ea12bc255845f08ce1c4c221870c889b12ac2568331112a22341968045010e13942c084d909d215c429b850f034a2254446832d0002011423b8471109a102c0b783fd032a169416a82310466001c3fc805901e603ba0fdc0730256225425584ad022e0cc4446832d00de018c42f8175109a0ff40fd8881028a12ac256833100ea223214cc1e70f81045e0958891022e0a64440419d909a0674004429980e604ac0258289800207ac2ec829283f7018c0008045095601b40ba81f1109a075c14a81690462063c289854f09da021c0e5c13b104d045e039812b112a0ca40318045028a021c273858309f6145c0fd877110be106413581cb039a003408b41fb80e604ac44a832900c60514022808709ce160c28b884d03f6217c20c826b02de07320fdc12b00e622541948063028a01140ea886b08be021c27285810a360a6410441d580da12ac0ddc1e703a504ae0ea8073025606ec0fd828b126e051c0318045010e139427484ed0b0215c42a7853f0a6e159c144800910ca151c10ac21508be0834226428980e624dc031814703aa04ac0dd81fb0516011404384e90ae214dc27285810a7e07a413484ab095a0cc425885290e1e12fc106c06f008a12b42558207086e0832103c06f008a12b42558206841b0d1c1a183b306020b4c15582fc83f7051c031826b126e) (q (ReplayFast.packedGroup 6 0x7a4000801f04fe0a5447881f7046209040e5c063008a021c274857109e61fc434880f7103d065619c887081cf0ab416d400f85a6003c15680e70fed040625687030df60edc379401f832a007c0a28157066e21f200fc19500221dc40808071095a12ac00f815f90aa21f4145833102be21fa0d3c4ad09c106560088195028a069a0cac10100e2018c0228087032a139c2c1853d003e2204145833310fe0ab4226401f802204040318045010e139c2c184fb09ca160426c819500e2007c13581c7823a000c02d401f8ee2217c27285810a7e14bc00f4195820200440ca81a7834221ba0cac071095a0b641338010820300443b8807100c6011419d833902ae040443e885904d6021c273858309f6145c08d811d001a071a0abc145028e2202080c063008a021c0808335067600440f4877109561394044858107f614fc229845d068e21dc19a885310de04ee03884ad099a09ac1db870282030684008408989d215c429b84e70b0613ec2f885b5061221fa008c00100220c6c18f81a706410046008810103d600041498071096212b425581a707aa04ec40c884d079e1e043be85b10112115c3bf8439003504ee0ab81eb00020a4c13f84ab032a0a2c1098456802300040e58011027607340ab401183960404008801b03d60004149829f108207ac0008293053e06544c28870832b0a6c00081eb052a08c425883d5032a0a2214dc00103d60a4c14f881e832b018c0228071095a12ac1e787810efa110c0ca41cb820200040f58293053e072c09d881e83970044080801b03d60004149829f1082000408081eb052a08c4031804507fa06562b180868023040419d8157067207ac0008293053e00444384157828e072a008c10103d60004149829f10820cec08081eb00020a4c14f88770202018c00081eb052a08c4022808709ca13a42c085710a7e14dc28781570b6a00440ca4157886a07ac25583fb08a6141435f41018202055c18d852882af055c4218101000212b41e4807100c60cdc19d833310fa0a2c43f83fd055a17c422685350b0614f20abc15706360c7c191831d01d215ba0abc101000212b40ab83c882bb01bc17d4129808a04a20abc145020201c40318045066e0cec199808709ca139c2c085830a7e14f40ab88471092213c15683bd097d055e0318145008a021c27385830a7a13942c084d908e20cec23b833708160ccc04d807102ae222c0ae81d58a5a0bb20abc063028a011404384e70b0613ec272858109b201c400084ad02ae09ac08e86fd014e000c05583fd00b207bc3fd415780c6051402280870536007a080c07100c6011425684ab0202055c19081d51102210c43e814700a60cc443f80e90516021c27385830a7a0ba42264321895a12ac190831d0a0107560ab810100e203a40ea8063028a0114231808685d30aac00882e905bd118e25584ad0662139c2c1853d00e2018c23184f104d61c0c09782db0a2913c625584ad0662139c2c1853d00e2018c00f851109e10756256888d111e12dc381826b03aa216226fc045010e13942c084d900b6001416e4157820201c40318045095a12ac18d8157110221f40a38331067221fc145808709ce160c27d853d089a003c08e82750231113616d82ed10aa0c1414c87c282af0c6c080807100c601140a28157010e137c2264515896e2242278c89110be0bb414c83050f91138625b84f089bf12ac256833109ce160c29e807108c6138426f8511896e1d3a26fc1450636028404a807100c6137a270c4e70b0614f427d81450636023c04a807100c615bc00f82ed04d60c041818305023622243e58127007e01ea26fc3cd11220b6c42f446389ca160426c852c889b028404a8071095a12ac446888f096e1c0c135844c82af051418d80a1012a018c25583350672222c04384e70b0613ec28b853d02ba0bb40ab844d83a621620aec08f012a0c041818305110a26043e2410180e2018c02284ad08ee11c425582cf063e0404074840b02ba2204421828b028e0ff404387870f06139427484390b0215c429f8537068e0edc094415d82020c7c0318045028a057404343bd85b60c1441e82990f750b6613586da85a312dc3c3415d808a0c7c16780e909d215c429b812909ce160c29e84fb09ca160429f84d9028a11c423b840b00e212b4255812f02ba01bc17d82ff06020aac1a189450b69057625883d5063e0b3c038806302ba16d410183fd05e2213440c843712cd04be25883d500e212b444a8829003e0f3c097415d80e2018c02284ad000e003c15682d100b20464412815d0ef504a616782d305b20aac156807f0406224a080c31f059e01c40318045095a11dc23884ab02022204421814702520a2c20583fd010e1e1c3c184e509d210e42c085710a7e14dc1a383b705b104a6050831f00c60114255833510fe13bc1ca85f082030c7c16781fd00c601140a28463067a021c27284e70b02160c26c84fb09be0ef404d8071021e000402284b108f611c409480f101d6090c079810100b204c40188514877b018c0a28045010e13ac2b2854d09ce160c27d80a1012a01c408784ab077a16a41e681d706de05a422687ea89bf13a42b8853709ce160c27d84e50b0214fc26c8145012a0c7c0388063008a12b425582d305b20aac003800f05fa016408e8119060209ac1a0801f02ba0ff440c44cd808a) (ReplayFast.packedGroup 6 0x114002800f010e13a42b8850f003e01dc25581f303f6116c1fd819c803f01c4031804509560254050833b0672055c423887d010e139427485810ae2146c287801f07f6114c22e820901ae074c118894110b1007e42380450f7e0672007c435002201c40318045095a12ac4328867028a0cc419c81fb10d2058c4288791107e05bc37f87030a8e021c20d86fd09ce124c2c183ff09f6157408e8585015e02b40b34005802201c4256847708e212bc25582cf003e119c00280090036102c02e81c3107e0ff44c18782800b003c00084ad01c2007c002877100e2004425784670202003c0318045095a12ac04384e509ce16042c1853f0a7a0224145885508be039c2d9834309c621fa044c01f000a1dc40318045010e139c2c184fb09ca160429f84d900e2004425784670202003c000808904d6040a044c4ad10c2117c3c68347096e0f2c1e2885e800b0044257801f08ce003c167807100c6011423b8471081600140438145051601744324005859e11c423b840b095e119c00084ad09ca13a42c0857109b214dc28781290792022402e85a9009e001202ec45f038500160008045109e16a402d805d000a03cc0c7823101dd0226167847108ee102c2568865107e21b443584b707fa1e1a00fc00f00e212b42558435003e09fc0fc845708b6103c3a788ef0e99007e0078445000212b4070800f00c6000402284ab003e021c27284e709d216042c1857109b213ec29b850f020609ac42184df1282016c02e83fb0462001c079845b05a6026406f80ef0fe5007e00f800f00c60114255808700ee18840f98543011101de0318045010e13a42b8850f09ce160c27d84e50b02146c26c8071095620f442a84df00b60fec001800508a204740c7845d0502082200fc01110ca214431081f3025607dc435400f802201c425684af0956007c3b8800f0012119c0808077028a055c14588550666117c089c87f08321e2203bc0710022007c3b8800f0012018c022808709ca139c27485810b0615c426c84fb0a6e01dc134810380e2018c02281c6820312b4255879110da1bfc38184390e0101de2578467095a12ac42a885110c2117c3c68789096e110c42f85f10666216a007c01f0142000419d800f02ae044c4aa400f866a0cec00f877101420004022807705260a5414b823104760904081801100c6011404384e90ae214dc279800f022221dc080843a822321ac1b787ee82070b3c42f885b0fda0ab43d5836f09f214c41694077866a0cec04780a1012a01c40318045095601dc04384e509ce02242c0858307f6136429f84fb08a6111c22e834706860c04081889111020c1413587c90236049c03d410389d215c429b8071008a12b409d887f055a040c1694077866a0cec00f8771014201c40318045095a12ac42a81cd10bd007e167801100e211dc23884af003e119c2058077028a0a2c0e1845f022221920e1c4ad09561e343c484430f090446022883f04020ff426540778022007c0258011003e01dc0e18063008a021c167847108ee102c25784670396089c4268843109e0ccc13581ff040604420e5c1c300e2089c42181cb109d089e0318045010e139c2c184fb09ca160426c8071021e137c02d83fd00060a2c29d811c80ef004425580a1012a043c00f81d3059e11c423b840b095e119c03b8860803f02840088001008a12ac19d801f028e055c426886b05260a5414b82310042142c42f4021814202542fb401f8676028400880630002011400f82950462008442680870b76089a010c0210002028400f829504620a4c14b83350022018c022808709d215c429b850f04ce040422088488203018c022808709d215c429b84e70b0614f427285810a7e01c425582ad0be20bc41fd84530f3211740e2834707960402133c0a1008a21a415682d310c60dbc3d187ee80430284000801f05260a5c04a801100c612ac01042278956028404a800105260a5c010c1d30041080600080a1052a08c404a87a5107d008602284ab10a220f404384df0bae139200fc33b014202540388063095a007c44083cd0401007e19a80a1012a018c02284ab0042007c0eb817303ee147441941f780e2018c02284ad0956073604384e5011213342c083fb0a7e114c22e834702070edc3a74021866a023c050809500c60114255808709ca02242c083fb0a7e114c22e8347068604ec180887f060a0c0c3e1898110f5007e19a807100c600040228855010e139c266858306de0db427d87ed02062172008c0010022007c18d84ad063e0c8c18e83210ade0f140b180211115072e256826b096e1c0a00fc01103d2000400f814503ed03861e48156803f007c008800103d20a54120823111e2072a00fc01f002200040e680e1088a089c440898510f9089e3b88071000212b40afc3c9025f12b4255888d10be2254198826b087e2242070c063008a00440e680870ee201c425684ab01c204bc0af40e1803e038400841cd803e073400887710a52220403884ad04030b6442f41cd803e00443b8807100c6011425684ab039a021c27385830a7a04bc42a828b01ce21fc0378226825f13ac2b2854d076200443b88071095a04bc25b8703077609ac1e7881a839b007c00881e900c60114255845708ba07341008820839b00440f4801f0956115c22e877100e2018c02284ad04020b6440d401f8022))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec238824900ba0ccc00380e982921fec3fb807588321fb2003c31b0006066c02280750152019404384e90ae213cc003804507fa1fec3f180e78466163203ac2cf08e211dc205831b01420254022802d1126212404687f70fbe05bc032807480bb06ac23d847104920b3c23b840b014212ac04a84ad0002049401181d70166029c012831b0006066c0228071067a0bf418080ad00ba167c032808709ca160429f834306820f3c07384371051039e2568787076e1db2056c00300e20b3c23884770816011444a885f109a1fe43f0806507fa05bc03ac23301ea1124361405d8006066c022805d0152019404384e509d216042b8853f0a6e0d0410683b30ff601d442740a990c20ff441e405d859e11c423b840b008a025c032805c812f218441e87ed096e08cc3614081834a000c40a82cf0636066c256847708e2102c40083fd012e1e5c199881301020b4204bc003008a0a644bc87b48103000c40a880107fa0b3c238847708160c6c0228071067a204c25b85b900bb021c27284e90b0215c429f8537040d01660018001096212b40f6805d101201ac0908125003a02cc054800303722024256806b0002049405987db01ea2574022831b066a0cec19c887f110221f4156805880bb03a402e8003067601c419c831b012a07b4022809900ca021c272858109b2039a02ec003067601c419a831b012a02040f68001095a0174046880f112201940d581250fee029c1b7876f0de60a1c225405d812e000c19d80710636026c04a81ed000212b402e81ab024a008c05683fb005902b623d847103320684122405d80060cec038831b011e02540f6805d06020c0c182880b13021ed204bc003067601c419a831b012a07b400084ad015a2124046880f1122019404b40ad80060cec038831b03da12ac1ca802c810307b40018001096212b4040880900d60484092801d016602a400181b9101212b40358001024a02cc3ed80f512ba066c022831b066a0cec19c887f110202b443e40af80d60484092801d016602a605780a2810303a4001833b00e20ce419a831b012a02a403281ed008a021c27284e90b0215c426c84f30102039e0018001008a12b440681ab024a1fd405987dd01c300bc26d40818006000402284ad0102203c44881ab024a1fdc05380b306de00ec3ef40d780060cec03883350636025400084ad0102203c4488849012f06ac09287f7014e08cc04b40af814a04da056c2eb00b30dbc02c82d30cf21362044c003000212b4255880910aa01ac04440a981d207b40018095066a0cec19c8099011a01c418d81ed010102660018001095a12ac406808910b102360018001095a12ac407885b0113249409240818006066c173805c80e305240a687f90356204a02ec067008a12ac016808707f61394229858108ba165a016c04500ce13bc2f8401f808a1812008c3c91101003e25684ab0a01003606b82a70151001e262884e8007000c18f8323063a0c84095856e800b12b4255852280070044006804b002212bc0068467000a01c400084ad001e007c0018771015a001c03b815e800f0034001877100c601140388005002212bc233800f015a051404384e70b0613ec272858109b2043c0444003803e000425680e1001a003c00884af08ce00140388063008a12ac001828b108602b402e806d07f625c416e4003801a018c022808709ca160428d800f002212bc2338071095a000c22f878d0e020a0c1044003811a01b40068063008a021c272858109b200142b7805b00c6011404384e70b0614f427d80710056001c001802d05da04643e58301024e0202046c4ad001e007c00083c90119007e0078011095e0034233800500e2007c3b880ad028a0262056c4ad09560a2c43e885508be0cc4089409980c6011404384e70b0613ec272858109b21dc400884af001a119c0028071021e026419b812f034e022204cc4ad111e216422f826b0e01007e0078011095e0034233800500e2007c19b8157095612b40388005001a00442578467001e007c19880a1012a0264145887f08be1e2420c8502813301c4002800d002212bc233801f066e028404a84ab03a602360318045010e139c2c184fb09ca160426c8011095e0034233800500e2043c0978077011314ec0814077895a117c25b878c803f11dc238888f08160172007c011095e0034233800500e212b4255886510ce21b4080833110d2007c294886b096e003c0a28063008a021c276854f0ace13ac2b2854d09ce160c29e84e50b02136403884b70776113c19f81d4803f00440368175107e05140388063008a12b425580a1066e075c4358169096e0b74007c78b086e1e32006c005000200340fc8295001e111411d8194801f0044039800103f20a541188063008a0cec19c8847111a051c33d80870b762162006c00500e2018c022800f003e1dc4222833b0672055c43e8859010e09ac273858309f6145c08e800d041d007e002800f000212b400f80e1000a003c00f807100c6011425684ab00ee21f4421833103f621fc42a808702de139c2a3858308b6114427d853d0126023422e893b03ba07643e18833007a01f403c8301024e0bbc0e2811a80ef001421a807100c6011425684ab010e139c2c184fb00ee09ac37f8703023a003405780ad01121bf41ef849307fe06b42ae4089880a151c423407780c6) (ReplayFast.packedGroup 6 0xac4491880b101a1ebc019805b09b21604272831f010d0036001819b001a00743b88099035603a4006801d0ee20264256806b0002049405981ab008a00b43fb87df10b600bc07a806505ae021c18d893707922242016c00d003a1dc404c84ad00d6000409280b303560114033802d010e0c6c1938329127d00b6001819b0ee200ec02284e50b021364016841901c21f5a016c4e50b02136402280e10fc5007600e800d00060004256802d035601540a4807112421fd202ac00d003a00b4256806b0002049405981ab015e003400e802d12f612b40358001024a02cc05381ab02020232016c0030002205404c880f101a20040338329005a2614038402d80da000c02284ab010e139427485810ae21364287802d0fca08cc4b8818e805b000c01680b10f9e131c07e87fc805b014c0368003008a00b40ad80570ffe00ac019817300520abc405402d8002014c0f7401d801a0164001819b003a1dc404c81ab005a03a404c84ad00d6000409280b303560b3c045804500aa216c3fb87df00bb019404d4055808a019c04384e50b0213fc26c8003033606ac01d84ad00d6000409280b30242049c02e841911d220a414e8160807701d43fd402d90d2214420c886c803b003400e802d000e0212016c00d003a12b40358001024a02cc0538023035600b41e4800d003a01ac0d584ad0002049401180a7016600b4167808b008a020404384e90ae213cc01d800d003a06ac23d8471049225ec02a408188e20b3c23b840b00ce224c3fb889104060dbc2d74055803a01ac0d584ad0002049401180a7016600b4167808b008a0154040810300ca1322016c4ab0142075c073401d859e022c0018815101e200400e813f0ff900761fe80670006011416e816b0ffe06d4403400d801a11140068085001a000425683c900b2003401680d700d606ac00084ad024a02cc08c81f3008a007441e88350fd61f54426806501ea13044a5401d80b2003401680d700d606ac00084ad024a0074059811903e60094089809505be02b40b78065008a0fec2a387bf064e144c3fc87e10a9e08cc07a84f6823312ac22d8405108e021404ac7f5012a1f72089c7d7012a1fb206bc003000212b440788010792000c40681fb100605bc0338805008a12ac038881304aa151c321402d801a1114006802d03560214256806b00020494059879d03e60154057c849015b1fdc3ef8095846603d412b40858006000425683c900e10156156832500ce12b40358001024a02cc05381ab008a021c27284e709d216042c1857109b2130c279850f00aa025401dc7eb0faa021401d4095895a01ac00081250166029c0d5804502de004c01787cd0466250202ac4ad00d6000409280b303561f5c3f68055107900b60068003101e111402c8003100a000425683c9000620043ce81f3100605bc19280670336011425684ab00e2021c16e84e509d20fec2c0857108a2146c29f850f08ba0814104818f038a0a141a182e70e0500360018001008a12b404a831b06760ce4038802d03560494059800d11161fd43ee8067013700bc07a894a801b028404a84ad000200b409280230356026c006840708f611c40cc81a90489017602287d701c21fb202ac0f5098d003602c8003067601c405084ab012a12b4000802d024a008c0eb81ab014e02cc02a806508f611c412480d7001900b6001833b00e20ce418d80a1008a12ac4078813101a019c016808707f61394229858108ba14fc4b387fc80b3000c0cd8001008a12b4255805900ba20240dc828b00d604944ae802501661f6c07a80ad00ca106443f82ff06360ccc440814b129502b602e808903ce215202ec059000212c425684af09560174056877103d202a404c806f05f60bfc18c8170815b01740018001095a12ac05680af00de0cc417f880d004a0492057c0ad00b2017400084ad08f611c405781ab015209241e48112811b01143fd8861109e052411989510119044e0f381ab0006066c038810302021b0400788490fee12dc11986a5038a1912080c4ad00d6000409280b3014e06ac001819b008a019c1948419107a1f5c08087ec8207000c03884ad00d6000409280b3014e06ac0228861112a0234032893709ea15942758086815f12ac04c806d037502b602e8001095a0f24238805908ee0b3c205805d0006000402284ad095601c405682e500de0bfc01282ab124620544098793065a12dc16a85b909dd02b602c82cf0116000c038805d0336000402284ad08f611c4057806b035604940548249014e02cc0f38081015a019404384e90ae214dc2798129011a0dbc49940af859e022c00188151002203c1fe802c815312c425680ae8133000c20440978fda04b440d408188e211dc167840b10be02a404b405d834a000c02e809900e20164040409981420254001819b000213f44c283330132106444540818636028404a8001008a12b425580810356049401180a70166075c07382e506621b0442387f50fba0194080c23301ea240a073c31b0006066c022805500ca021c274857109e6023420c88490fee039c3ef408d808a1fec3f180e7109d015618d80a1012a011402a808d107a1fb40338233010e25642db408181420254001819b095a12ac40688150662074c3cb405d80b202040d28007814212ac04a84ad0002049401181d70166029c0d580030336)) (q (ReplayFast.packedGroup 6 0x420a3c5870ae5051638b82770ce105061fa88f3094904fe1ee83f281cb1184268857a810700ec2168082808f011c072413d814a01f209dc287123904be3ec8130825704ac1db854511d612e2096c12d04de09d413985fc825b04b430882770bf504b613c827d0c8d04ae1a5837506b904a61d483d2824f0ea41eb4125819209840174123874a0132090c0b30039047e21c84ba823b09fc152411b885212d208cc265003d02360468560822f0b1c00c82cc822b068c2ab83ef08d20d6a089c25d005904460c3802c82070b0c02a4101891612d207ec213055103d62ba84a681e30d5402f40ef81a60202076c0cb00ed039e13182a880cf019c03280e681d7096c01640e984a2129a073c3dd083d038e1d48136817b02f400e40a9885602a2070c15500ad037610c800481b7087401040d7885a01ca05cc0d901b602d401040af8162013a056c337002102a61f18072814f121425a409b83f2116204cc3ab096900e601c8002812f10b425a4095804602ec017818a80b70eb4099404980920b72022c04500b5023e03281c8811b15e42ac408b8ae2141a044c5530a9102162c48084810f153c28440138b06004a042c56d08d9004e261801280db01b4487408380de0be203ec06900f90206245822c80ff12ac211405180a2066203dc06d039d01e603681d080ef12241b34075895a0e62039c4ab084901c6256839a80bf12b41cb404f809e03c202ec06900f50166034807880af013c0754055890e0fe2029c48906d501362448364809712241b4403b8956109a019c4ab084100be245822a805b122c1174021891608a200fc48509510076035811e803701ac091401180a60b82007c2b31201000600087ac801b02c4005c04f01d9002602780ee800f014c171400580920642001c04d00bd000600080050016000c0fa8293052a0a5c1188241000e00243b98011066602a2004c007000600240024007800a000c00081f5052a08ec14982a9000e0014001800103ea0a54120823105260a5c3b880a9005a004419d801a800f0014001800103ea0a5412087710016255c00680988007001400084ad0956003c0378003024a009417f80a106660a4c14a829704620042001c00f00de001400184ad0956001c40181f103ae009c01082fe800f001c00188051002003c002804b000a000425581f9066a0a4c14a8457052e08c422e801e801f003c0038005003a012a016c00b0006066c32a84190ee900760028001095a07e41498295052e08c408b8011895a01ac0008125014e048409381ab00160044096814b104d00463f381410ff1003e003800500062004402867b0006203c0058005000212ac04c880303f20a4c14a82970462007c041845d0a26115c229854f06720fec29c85f11019002e002800b0022003c004c02d0011003e008802f0002001400780118016001c002801d0095002e002800b000207d414a823b05260044154802f895a01ac0008125014e048409380050f4207d414a824104620a4c14b877100a20114054856b012e023c18d80650b32021c3e8802f05ad0046002800b0002003e0fa82950476000c403400b800a000425684ab001601ac09280231212001c002804b001e0c6c256800b00d6000409280a70242049c00281ab000e12ac0fc845b05260a5414b8231012e01cc19281150fed003e002800b128e12b40358001024a029c0118121024e06ac002804509560a4c14a81d7052e08c42b5809700ca021c27284e90b0215c427f84f302c2038c3f3400b800e001413f8003101e200400583290325002e001880f00ce00140008045010e19ec2748099100615c40fc850f130e0a52003c0050006000423d847103d60a4c14a829f0366091a002c0030002011425684ab00b200144048865037201ac0928025000e21fc17f82fd01420c6c19a833306020224145888100ca052c02e8086800f000c00281b9101212b40358001024a02cc3ed80f512ba066c033800710861dc442a84190516002c299814b1102003619d844480170c6c192816310f9001e00180050372001c09e8820800f001400181b9101212b40358001024a02cc3ed80f5098e13642c084e500ce0114043831b064e0042002c05900060004256800d000e01443b8802d001612ac256833100de0b940018001008a12bc019856f000a2034360812500ca009417f82fd06360ccc180808708ce003c272845f00ee12dc2c087790a7e0ecc1a24033895612b40378001008a00cc01d8125004a02cc17f82fd06360ccc180805500ae017404380650fda02e442f405d89ca160429f845f0685015e02288610ff601743f140558006066c43587ef0222214443684b701ba071433f403b8006000402284ad0fca1ebc40a832d010e139427484ed0b0215c42a7853f0a6e159c01d807f05560b4c1b783c9102500ce0018001008a06ac3d78815065a021c27284e909da16042b8854f09b214fc29b8567007601fc01282b1101600cc187403b800620541968805095e0ccc2338813042a01da016c3350889001e256800d00060004003800b8d0201c2003c4ab095a0034198806f00060004003880d108e06ac09280b30129001e006801d095612b4037800100160494012800705fd002e00e82e50006011440a88010f260cb426f84cb0016064200ec4ab095a0cc40018001008a0cd4310807f004a) (q (ReplayFast.packedGroup 6 0x44a03dc273055d01ce139866a806700cc03981f300f501e60f88078859f184c13e8648859b193c13e861880c70eb4029404780c6011a150c25d05410b2e18f8323063a238a05ec15101790b1e1da83b30e890ace33882b3070219a2162c3eb05ee00ea161c00f08150aee13a827d0c950ad60e9875506fa17aa159c05f0ced0a76240835706b207dc077428383a61d0a118c1350dd102ee141814680f311d4237847b090201e2038c0bb009d006e00d807084330a1c25e409989120262103c3ab040d03c61cf80f080c3018414e414f829e250a023c32b008d025624a8218802b005404a41e983d208c214dc73b0e9e0edc3a341e583ca0fd2120c2810481058606f828704360582120c21b02e908a624d811884130dfc11441dd91a222bc0ee88d283d307a41bf83850e6107a62ef83770bc105c60b881e90e6507d613886368333066431b82710c9101460e081f500a106660cc865704de19220ccc29b04be07f415680210c92085c0cc85c504820aba0ccc37304be199431f8663069602fc152827f03320822157c2750bfd0ab612f82ab804211d400f429b81a617fc13a864880cb10ac032405f80be198a0a9c21b0359017e1ba8664803b1d943ab837b0e89006e00e801b02a6017a00bc01700460362142c25d0041093e14082870e31092e31882750dd108ce1308240823712ac08d419d858a0672117c21d03fa092c2d382a281f70fa41f18416815702ac07d42018572029206ec03101b900fe165803f026d056e143821b01be0dfc0ad41c986ee07220bfc47508e6034c040817b01f20ae41fa408782b20f1a022c16b006201140bf808709b901961f18054800f10141e1800708aa105c15a842b00a9013e0aa804e8093019402441678806059a0fdc0211232010406c40fb9176226407d88b2826b0a14127406f81a60eb409a406b86960ddc1ae4069886201ba02dc06900d6016a037c3ab058601ba0f7c22f04ee08ca0ccc49903dd06461a4846903f603e20bec3ab0586066408140a582fa064202ec0a500b906f60de82a881ff080408f40b787560a6a059c211055101d605980b700e903e61d6804a81ef093406d40ab81f203fc07b88b480f702ac03d429f8922123c358429d80ca018c45240e986f603a2061c2450052030c017429b895610b40534299830e07f213cc27f04f109a6125891883fb092c06d41cf887209a415381fd039d06ae1cf81aa82c312540b084bc81db0eb4076429784c6042a149c21701090a2e1a584d284f307f41514079815601e2081c4310205096624e825904f10a2618984b3062109e61c5801e84a30884017409f876a245204ec09d013e115a037c06900de0c5a0c4c18904a109ae16083570095099e037826683cf079c03d426984fe23ba133c2b10051099613982710c71095e14386d6808f0dbc02342558d5e1ad41c086ba82b712340ad891684a3060c12280c5005d093e141869a83a707540e94249818a00a2122c21f044200a20f6c76503da1ce2120c0c9005908ee1dc86d883db0e043ab417182e207b211bc3a9014d02d605a80b7090508ce119837704660e142ee42338e360dfc2ed42318e6e17ac1bc8742845f08bc1bb83850b9108be33a837f0b8d08b645e88c5083222fa10cc3b9043108ae12d80fc8453037c45a422783ee0082072c43901ca245a10cc34f1221085612f82a4841f10dc046420d875a01da104c54506b9081e15e804a840b10e40464147891a051a074c4bd01d2162a0fbc181030a00a20efc26301f9023604685690aae157c0b181df03ed080e25188f302c507fe2ab81a302c607fc1ae42018aaa058a0ffc0bf03cb05ec04041db833e091a046c3dd08c2076c0f2808d03ed07ee15c83f283ef0f7420e41ef81be149411b41ed8e620df42ef41e98e7a0de42f141d9866605720ebc3750e81070e131810c82f3075c0bc81c30e6d06860eb817903aa17bc0d0876683af1ccc3aa83770e7907561c3837b0bc1074e2f1837f0e7904d6035806902690746248848f0d51073e0728290839b0edc1e841cb814a01620bec8f30945045615d81148117022c0be41c985762432074c48d01d1071e19a8456838b10e4221875c82e30e0c0b841c386f61cc2004c0090215051e0a384a6837710e426b408d811a0fc20bcc38106ea1d0a0b8c3750bc104ee24b813a812b02c404a412b892a04aa088c34b02e102be12d8110810703240bc407f810601fa004c009015e04320dcc63304ea1be20d9c1b30ebe10dc3b041b3887a10e43ad41ab86aa01d2003c405000d069e22880a108a506861bc837d06fe1da20cec3ab0095066e47088db0832233a0ccc47d009506560a382908287122c47a40478286011a0c9c3db07dd05be01681b1054503e644f80f9112d02662178098800f0ce4003404982de01220c8c3dd07dd063e1d483d482f3093c48c41738442031c04040dd81ba0112049c0c102e502460bc809301220a54152418b80de01a4218831482f305e40c5825b04e2163a0c5c59302f309cc12d827b0b4105de1a6835c82eb1264293417386960de41ae41718932037c1bc80c106e2244c1ae4169896604ca0b3c4010905058e1ee83f082bf12440af4161899e162a0adc15b046d057e11b84a702b713542bf415780d201ac1d48132815705dc0bc8482808f02ac023414d84ba033401641498672) (ReplayFast.packedGroup 6 0x392087c185008600b2002c3530009018e0378062821700a40fb802c820b087c014819d048903e632c864b0cea09042e3402384c2091401140c384b612041ac8357044d021616682730af9004e009861d04e61822009c27504fa194a002c52501be08e40b580050a1a004c1f083510109008e0618023044d01f61d4825b05520a9406e8211004a0064219807d0202172c099403d807a04f2078c10b01e2013a004c26105b200240aa829681eb06140a640f1821a02c408540ed8baa09cc2e640eb817a0544090802e80c7034c03140dd81d206140c080dc81d3008401680d1048903761248245005d032e065827704de18ea065c69904e618f200bc21f002d02ee1d680d304d60abc03b8359030502d60c38232813f0b0410f80288133027414a401b873a006a04bc1050549025605a80d8807b00f40208136811f0f941f3802881030efc1ea4073830e03da02bc247043a08f402b80b1005d00a606a8028802b091c00a81fa8053031c014404b851a015a024c433020100ae01f802b0dce012411582ea8093051401fc01d028209d4167801d85c600ac04a808100920dcc00e88e50096075406580ed007e11e404c404b8dba02ec06780f080930eb4244811b011e053c04b807301ba07d414389170ae623ac04f821b0a4a123411a813b09ae0cbc0af814b076215d429583ad0912046c0258273035619b40878443009209b2025c48d0e920f74025815281bb245c24685750ea20f740a9804b017709c434a404b86920eb406982010095025e04786df0dba09ec06785d3075a122408d86e3122e15d42ab80d3012e1b6c1aa804b057202ec09f4097876a096c08e408f875a122408d86e90eb21af43b0849107ba129c2ba855702a6099406980bb0321020604a802b05c6068401582e3012a023c04b808103be04ec07580dd0746022a06ec13b122e15cc4758575011612b406e80f1043203a2078c5e302b61cf206ec1a3020210bc13981c90cc5020601582e3012a025c0b2827f01010256171802b012e025406e837302ed03a6138869281bb063c0a340978dd208ac132408f85c600ac047869a812b09fc0b2408f84e208ac346408b85360ed41dc873c81031b7407486d8805700ac1734063853a01da015c02b00f60b3c015c1f5012e0eb40a7849101a6037407a808104e600ac1b98062805719bc143821b00de034c1118917028e06ec2ba83b10aae14ac04a866706aa06ac07880f9021e0ac415c826d07ea07940b6808f048a1464015808a812b0ee43324081812e053c06e80f501a612440408373122e02542ba86db0aae0d540bf80f90572064c1fa83ef0dc205ec1ec846b005a045412d8134822b245c2b985250922135c0a38235086a0ec40c682c301e1020606983ad00c70abc031817b0101025648b85730a96045409a80cf0ba6025436c41158476051a07ac6df05be033c075c5e502b61cfa06ec1290dd102ee0bd80ea812f07d408a82ed022a092c08f80bb059e09d413986230c5a18a406e8287092e03d40dd80970c55045617380bb026209cc0ca8373035204541438177056506a61b9812703d9065613986730cd6198c139863f0cde0a1c24680f504e606ec3368097895a122c04b86608263122c36f86d705ca1a6c24886e90dca03d436a82e3095a073c04b86e2817702ec03d80bb059d047e177869a822b0dcc093825481770b9c05d81a90aea0b8408f827f022a0654098838504ae1ce2098c27f02620a1c16c85d2832b1abc1c282d90ba104560a78115050e04a61398672822b1b5c37286e9022a1b541d78649040a1b8c255842d0201047e05d811f02520ec40ca8739070a04c2094c373025205e2098c3730bda07b412e80c9026105de1698194823f02ec0d4857311d60b842ba814f0922047c13986670cc6096c0d18115069a05dc0a980bf07ba00bc336866108f606d208fc6d70dca1ba408a811f0daa1b8c25581b5885a050a0a7c69b04e618fa098c3a90262053c08441a9894a0a4424886bc817702ec09640dd85b6188a05dc0dd04c202ec11980c904c20ea4098814f036e041a06ec135051e07a41c880dd11a904d609a82310d4d02ee0bc838d051e02ec11888d481bb105c0d481bf036a0fec46588a3118e05ac06e4231826a093c36340bb8d7a1aec353869b0d661ac41dc80ba826b08c414081350d790b9e17386e685db0bb437342ef84ea183a0fac1f504f5050603d861281030ae40a0405380a60c1418188a680a7235c18388a8807f0eb403b805306ae00fa00bc01701010b6e31783770c490a7616d829c81870b6c061426785b6099a0c4c2db0311091616d824483ef0b6c0fb418385b6060a051c2db014500a616d8028839319c433081c90cc903d608a80f48343077c0d042ed84ea18ba175c2710d2d07d613981f485d3085c01042e784e619c213dc68f04f61922172c3770db1063e1d8818e85c70b8c139826f0cad0b8e32482770d8d0b7e16f86de85c301cc36f42df84de1c5215ac33b078d089e16d8226812f0e8404b4283856a0a0a124c2db01a2092216ec13d026d0b6e2ca82730b450b6612e82a485af10c41d3810085ab096c15442d3876204a208ec387023a051a168c34b02a503be06980ef090203e2157c0d301de120403b426381a6018a0f9c0d301f212040174033896600ca0f8c2630165033e067825d126a)))) (q (q (ReplayFast.packedGroup 6 0x33c1c9835f014e1194025401780120014010821f005a03540fe8091003e11ec00b809f06c60af40244017800a00c415680090042120402684b308fe01540fe802a800b08ac0028023002d001600480cf000a104c17640318012033c1c980238046002200fc245003d0026004825b0379005e0c38416801b00ec03682a280130b5412d8009001a084c10581b103fa005c0218021005a019423f80b90032016c20b82ad071e00c410a405b882600aa02cc72f0e5a0ee4395403183ce028414a809b00d601fa004c25b00b607f4142821f006e002401840118826011a004c00d01ea016c1428221043e079c02c8009082e07f4008405980ca099c0544011881a00aa004c05b022603d4108805904b60a1410f81e703fa0244122822108fe12040068413082a002410a801100c201c415b82f5013501c608b826701ad018601d82c505ea021c0cc805100bf22b446181e1119d01760a4803a80b7096c49a404f8362012e12f82a8806f084c2088046803b097402782a4801b08ac006401181420042009c29f0515003601a848b003a003412d81b7120e00b423d847508fe00dc04a400d8026128400e839104b60034055804a808b078c022401d803a09740de403184ba0aa200ec01300be0974038802d019a008423d80db00ea0aa416c82d703d601e405e805d00c20074079829500b6028409c806b0022057403e822d059600c4299407584ba036c250838d01e20a92038c1870026017e250801d082d0036006821d011d015e10e849f04860a3410e849f00ad016e0fc809880a3022c14d82c70ead013e017805b020d012e2e0827d0b89011e02882a2808310cc0e58288807300e400180d5005900a60598058804b0d8415e80708047097c0118373126a0ab2011c0230826069c0678085004a06cc023825f001a22dc10a80a501422384008836f11b100963a987630bd21ae43a081610dc9008e12f838910ea020200fc029005d004e009801f00460bb200ac21d093e0052011c4130046097c025800d034e06cc45b81b3082a009402080df008f01ec36c40418c7e023435b40258bce171410785e48047097c025800d0ec617a431686b90e821cd404980c101be04442a288b107620ee4292874b073a01d410a80d904fe01041748174803f096c011801f0eca1d0c31787370eaa17ac21c80c10255007e0b8838f003e126c0d381b311bd008e0b880230f1e17d431a87770ed61e5404985510399008e0b8838f003e126c0d388df038a1d8a009c01305da002612e82a904b20e2c15581af0011004e12e801302f20e3401187650e861d5421c83b711be237404e82b4804718d413a87108027004c01186268027097400982ad023211d40178229034e00940d988df019a09740f881b100b2017c153890b03b9009612e82290ec61cd40e281d711bd004e12e8013126a07f2009c4130025008e13a86dc8027097400980970142004412e80eb015e069c07980f50122008c012804f036622dc45c88d9008e2382050c0a10be502be12e80a5012f025c0b740a582b2021c0508294811f0084017804111fd022649a802c810b127410e81fd04be08bc146819f00ad020e05682b68087010c016408184be007c23a802f08e60ab412983a50246031c08083f70122060408582bd0865012e12f81fd04d2087424e804b0162076a03ec89d1142106444d407180e200ba034c10300d2023c0be407189020412035c39d0101019e03780ba80b708fc03840078672001a025c21d03f500fe0c480e8803b007412d8005019e00fc24f821d032e0a6407b89190106090c0bd80bf014a00d4042827f01fa058c009855b011201ac0dc848d01fd00fe002801d019e096c25080b5024a0324119803f071a043408481af00e20a8201fc0c901ce0b641d4812e800b001410e849f003a096c00ac197048e2464058804b0485001600e800506e6096c0068067024e074a002c015018a001200ac01d04b60054250800d072200fc20680ed00b609cc37b82090d41016e33e82090c810056002801d0942034c03783ad018601dc1c980d3015e01bc12d80dd045601f2002c01d04b6016c2068005093e08740cb801501ed02d6206803f0109010e02180b8807f12841f6803e814b0aec30a82730c01003600682510015019e033827d04e616fc30682090c2d019e03382750b861934104863a80cf17e430182090b79016e00e800504b6127c10e81971232090c12380c70095001601a829f094615d42ab800502f6061c0b18084800b007412d8021042e00142068084800b0a7c01a801d04b60fec101800504fa09cc208861f01ca004a01ac05b04fa09cc30d4005853e128c2ba855f0ae6016c05283dd00ce00d40d680050c7609d42fc4005816a09d42c885c3000a193205ac5fb0c0616f40ad860a80b7194413a8606803b128402d812d016a020c00e405b825a046c06280cb06e607bc02d80d3053a0832062c49f043a065c12689190486091c06280e08197032c20682de8197045425185730a4a15d4065812d014a080c1ee82b902f603bc08f80f904e61b2408e86ca81f303e432d82d10c8d047e0968115014a0ae4101817b01de0f7425185730a4a15d4065827704de03e4326811d86960a4c0ff411b8236197413986ce823709dc1378650822b123c24881d104de1a7206ec29d040e0372072c1bb04f2) (ReplayFast.packedGroup 4 0xeb41d78116800f032400e400584b600240678005016600e2002c22b0012001c007800503fa00840168091013e00aa002c009000a001c007801101f6043c25580cf0916061c0c080170122007c06182b1001a00bc03b847500650036003810f0012001400780cf030e005c0488181003e0ac40618417036203ec255848b044a059c006401186c20222007c0070012013c01683610559001e0028007126a07f4032802a800f00140048413016e013c0fe8021005a0ab4048848108fe087c06a8389003e004409e81e7000e0adc17b819900a20f0402f4007801e0172002c009000a0e9449a81fd004200b4048847b043e0354080801f000e0af404f80370865001e0028009074a24d4010847b020216740e084650416001c0e38005126a07f40488009005a0354010821f003e02cc2ce81c10416001c00d800f074a11ec08084650902048c1c4847f08ea102c20b806903b20f5200dc06b05e6028a003c59d126a0704105800500120e94010847b0202119401680d500521204091838903fa024410f801f0d4611fc0b9801b056e0104003840d015a00d4144819b00a6016200bc417033e015a002c009000a0084016847b002e008c1b1810108ca0aa2011c00503fa008400b8023055a11fc2408009009a12cc02a802a80470024016802108f6)) (q (ReplayFast.packedGroup 3 0x34c0f9810f05ba012a004c001000a096c004815707520aa4003839101a607cc09b810f004a04f2004c38d019e0e4a000c001009e0ab2000c001000a096c00483af00160fdc15f818b01d1002e115800504b60044006841680130014008825b024e0a0c000800900ce0fdc0fe802d017e002c2f585df00261782005c001000a019c00881fd0592002c05540098012018c08b4001801e01cc0028263024e05e4000800f002a003c002825b012200fc00c802704c6049c0bc83ed030e103403280470d4604f40d2889f118223344558045119100562188142802303240e1400f800a001c115841704b6003600a802a8013) (q (ReplayFast.packedGroup 2 0xa941548157075e07f40748021090211ec23f82370fb204cc186830b0826020c1ea400d80de00940f9400b800a002412f800b001a0aa41d4802d007a038a006c00904be0aa400681b103f9003600280d10012002c12f893504be0a94154802108f608dc09e87d902d1002e0028009000e00041c783ad04be) (ReplayFast.packedGroup 1 0x7d4171800104b60222000c25b0002001406480d10166000a000c00500020024005800704be00341c7893504be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20753 : (runProg 6 (evenMask 217) (s20753,get4 s20753 0) p20753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h36 h40 h64 h80 h84 h86 h93 h100 h104 h107 h116 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s20753 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6244,(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R (R Z1203 u8 8) u20 20) u23 23),(R u116 Z2640 116),(R Z4927 u86 86)⟩,⟨⟨(R Z298 u86 86),Z6592,(R Z298 u86 86),(R Z298 u86 86)⟩,Z1554,(R u121 Z2963 121),(R Z5290 u86 86)⟩,⟨Z575,Z1924,Z3470,(R Z5563 u93 93)⟩,⟨(R u84 Z892 84),Z2254,Z3866,(R Z5822 u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6316 u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1271 121),Z2766,(R Z4990 u127 127)⟩,⟨⟨(R u71 Z332 71),(R Z6847 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1653 u80 80) u94 94),Z3071,(R Z5425 u93 93)⟩,⟨(R Z649 u93 93),(R u40 (R u7 Z1986 7) 40),Z3548,Z5643⟩,⟨(R u84 Z1001 84),(R u126 Z2382 126),(R Z4260 u93 93),Z5984⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6412 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1384,Z2833,(R Z5216 u86 86)⟩,⟨⟨Z453,(R Z7527 u28 28),Z453,Z453⟩,Z1746,Z3318,Z5499⟩,⟨(R u7 Z714 7),(R u40 (R (R Z2052 u8 8) u36 36) 40),Z3690,(R (R (R Z5677 u36 36) u100 100) u107 107)⟩,⟨(R u84 Z1017 84),(R (R Z2448 u107 107) u127 127),(R (R Z4739 u36 36) u100 100),(R Z6064 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6492,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u84 Z1434 84),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z5247 u36 36) u86 86) u100 100)⟩,⟨⟨Z509,(R Z7767 u28 28),Z509,Z509⟩,(R (R Z1816 u100 100) u107 107),Z3373,(R (R (R Z5527 u36 36) u93 93) u100 100)⟩,⟨(R Z779 u8 8),Z2177,Z3805,(R (R (R Z5704 u36 36) u100 100) u127 127)⟩,⟨Z1082,(R u57 Z2524 57),(R (R (R Z4840 u36 36) u100 100) u107 107),Z6160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6260,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R (R Z1207 u8 8) u20 20) u23 23),Z2658,(R Z4934 u86 86)⟩,⟨⟨(R u71 Z319 71),Z6628,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1574 u23 23),(R u126 (R u121 Z2997 121) 126),(R (R Z5309 u86 86) u127 127)⟩,⟨(R Z595 u80 80),Z1957,Z3495,(R Z5578 u93 93)⟩,⟨Z910,Z2280,Z3881,Z5832⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6348 u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1336 u94 94),(R u126 Z2800 126),(R (R Z4996 u36 36) u100 100)⟩,⟨⟨(R u1 Z389 1),(R Z6995 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z3120 u128 128),(R Z5434 u107 107)⟩,⟨Z653,(R u7 Z1993 7),Z3579,(R Z5651 u127 127)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R u126 Z2390 126),(R Z4407 u93 93),Z6004⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6428,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1393,Z2842,(R (R (R (R Z5223 u36 36) u86 86) u93 93) u100 100)⟩,⟨⟨Z478,(R Z7593 u28 28),Z478,Z478⟩,(R Z1760 u100 100),Z3324,(R Z5511 u93 93)⟩,⟨(R u7 Z722 7),Z2083,Z3713,(R (R Z5683 u36 36) u100 100)⟩,⟨(R Z1046 u23 23),(R (R Z2453 u107 107) u127 127),(R (R Z4775 u86 86) u107 107),Z6092⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6512,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u30 Z1455 30),(R u57 Z2945 57),(R (R (R Z5251 u36 36) u86 86) u100 100)⟩,⟨Z540,Z1885,Z3385,(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127)⟩,⟨Z811,Z2187,Z3827,Z5772⟩,⟨(R u71 Z1161 71),(R u121 Z2544 121),(R (R Z4846 u36 36) u100 100),Z6180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6280,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z1225 84),(R u116 (R u84 Z2699 84) 116),(R Z4966 u93 93)⟩,⟨⟨(R u71 Z324 71),Z6664,(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R Z1602 u93 93) u127 127),(R u57 Z3022 57),(R Z5336 u93 93)⟩,⟨Z609,(R Z1972 u104 104),Z3503,(R Z5584 u93 93)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z2292 u100 100) u107 107),(R (R Z4197 u86 86) u93 93),Z5863⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6364 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1341,(R u126 Z2815 126),(R (R (R Z5001 u36 36) u100 100) u127 127)⟩,⟨⟨(R u65 Z415 65),(R Z7043 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1692 65),(R u126 Z3198 126),(R (R (R Z5445 u36 36) u100 100) u107 107)⟩,⟨(R (R Z701 u80 80) u94 94),(R u71 Z2016 71),Z3613,(R (R (R Z5663 u36 36) u100 100) u107 107)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2401,Z4624,Z6032⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6452,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1425 84),(R Z2872 u127 127),(R (R Z5231 u86 86) u93 93)⟩,⟨⟨Z483,(R Z7651 u28 28),Z483,Z483⟩,Z1779,Z3335,(R Z5518 u93 93)⟩,⟨(R u71 Z745 71),(R u57 Z2097 57),Z3759,(R (R Z5689 u36 36) u100 100)⟩,⟨(R Z1072 u86 86),(R (R Z2477 u46 46) u64 64),(R (R Z4801 u36 36) u100 100),(R Z6112 u80 80)⟩⟩,⟨⟨⟨Z247,(R Z6544 u28 28),Z247,Z247⟩,(R u62 (R u30 Z1507 30) 62),(R u121 Z2954 121),(R (R (R Z5256 u36 36) u86 86) u100 100)⟩,⟨(R Z545 u107 107),Z1897,Z3422,(R (R Z5550 u93 93) u127 127)⟩,⟨(R u65 Z840 65),Z2212,Z3854,(R Z5798 u107 107)⟩,⟨(R u71 Z1169 71),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4882 u127 127),(R Z6196 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6300 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1242 57),Z2735,(R Z4973 u93 93)⟩,⟨⟨(R u71 Z328 71),(R (R Z6783 u28 28) u80 80),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u30 Z1608 30),(R u57 Z3034 57),(R Z5418 u93 93)⟩,⟨Z621,(R Z1976 u104 104),Z3521,(R (R (R Z5597 u36 36) u100 100) u127 127)⟩,⟨Z969,Z2344,(R Z4224 u86 86),Z5964⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6392,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1365 u28 28),Z2827,(R (R Z5207 u86 86) u127 127)⟩,⟨⟨(R u65 Z424 65),(R Z7361 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1712,(R (R Z3232 u61 61) u64 64),(R (R Z5451 u36 36) u100 100)⟩,⟨Z705,(R u71 Z2022 71),Z3649,(R (R (R Z5671 u36 36) u100 100) u127 127)⟩,⟨(R u84 Z1013 84),Z2413,(R Z4707 u127 127),Z6048⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6468,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1430,(R Z2876 u127 127),(R Z5237 u86 86)⟩,⟨⟨Z488,(R Z7753 u28 28),Z488,Z488⟩,(R Z1790 u36 36),Z3351,(R (R (R (R Z5523 u36 36) u93 93) u100 100) u107 107)⟩,⟨(R u71 Z751 71),(R u121 Z2119 121),Z3778,(R (R (R Z5697 u36 36) u100 100) u127 127)⟩,⟨Z1077,Z2507,(R (R Z4825 u93 93) u127 127),Z6128⟩⟩,⟨⟨⟨(R Z294 u86 86),(R Z6568 u28 28),(R Z294 u86 86),(R Z294 u86 86)⟩,(R u62 (R u30 Z1516 30) 62),(R u121 Z2959 121),(R (R Z5277 u86 86) u107 107)⟩,⟨Z553,Z1919,Z3430,(R (R (R Z5558 u93 93) u107 107) u127 127)⟩,⟨(R u65 Z856 65),Z2246,Z3861,(R (R Z5815 u107 107) u127 127)⟩,⟨(R u71 Z1175 71),Z2611,(R Z4922 u86 86),Z6224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6248,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1204 u20 20) u23 23),(R u116 Z2644 116),(R (R Z4928 u86 86) u107 107)⟩,⟨⟨(R u7 Z311 7),Z6600,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1557,(R u121 Z2964 121),(R (R Z5291 u86 86) u127 127)⟩,⟨Z582,(R u40 Z1925 40),Z3471,(R (R Z5565 u93 93) u127 127)⟩,⟨Z899,Z2255,Z3868,Z5828⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6324 u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1288,Z2767,(R (R Z4992 u36 36) u100 100)⟩,⟨⟨(R u71 Z333 71),Z6852,(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1654 u94 94) u128 128),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5427 u93 93)⟩,⟨(R Z650 u93 93),(R u40 (R u7 Z1987 7) 40),Z3550,Z5644⟩,⟨(R u84 Z1002 84),(R u126 Z2384 126),(R (R (R Z4374 u36 36) u93 93) u100 100),Z5988⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6416,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1389,Z2836,(R Z5218 u86 86)⟩,⟨⟨Z469,(R Z7528 u28 28),Z469,Z469⟩,Z1755,Z3319,(R Z5502 u127 127)⟩,⟨(R u7 Z716 7),(R u40 (R (R Z2053 u8 8) u36 36) 40),Z3696,(R (R (R Z5678 u36 36) u100 100) u107 107)⟩,⟨Z1023,(R (R Z2450 u107 107) u127 127),(R (R Z4770 u86 86) u93 93),Z6068⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6496 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u84 Z1437 84),(R u116 Z2911 116),(R (R (R Z5248 u36 36) u86 86) u100 100)⟩,⟨⟨Z514,Z7822,Z514,Z514⟩,(R Z1817 u107 107),Z3375,(R (R (R Z5528 u36 36) u93 93) u100 100)⟩,⟨(R Z780 u8 8),Z2180,Z3821,(R (R (R Z5706 u36 36) u100 100) u127 127)⟩,⟨(R u30 Z1084 30),(R u121 Z2538 121),(R (R Z4842 u36 36) u100 100),Z6168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6264,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u84 Z1213 84),Z2665,(R (R Z4936 u86 86) u127 127)⟩,⟨⟨(R u71 Z320 71),Z6632,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1577 u23 23),(R u126 (R u121 Z2998 121) 126),(R (R Z5312 u86 86) u127 127)⟩,⟨(R Z597 u80 80),Z1960,Z3498,(R (R Z5580 u93 93) u127 127)⟩,⟨(R Z915 u86 86),Z2287,Z3883,(R Z5834 u127 127)⟩⟩,⟨⟨⟨Z35,Z6352,Z35,Z35⟩,(R Z1337 u94 94),(R u126 Z2803 126),(R (R Z4998 u36 36) u100 100)⟩,⟨⟨(R u1 Z398 1),(R Z6997 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1659,(R u126 (R u121 Z3155 121) 126),Z5435⟩,⟨Z654,(R u7 Z1995 7),Z3591,(R (R (R Z5654 u36 36) u100 100) u107 107)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u126 Z2391 126),(R Z4408 u93 93),Z6008⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6436,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1421,(R Z2848 u23 23),(R (R Z5225 u86 86) u93 93)⟩,⟨⟨Z479,Z7601,Z479,Z479⟩,(R Z1761 u100 100),Z3326,(R (R Z5512 u93 93) u107 107)⟩,⟨(R u7 Z723 7),(R u57 Z2086 57),Z3716,(R (R Z5684 u36 36) u100 100)⟩,⟨(R Z1047 u23 23),Z2454,(R Z4776 u86 86),Z6100⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6524,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1461,(R u57 Z2946 57),(R (R (R Z5252 u36 36) u86 86) u100 100)⟩,⟨(R Z541 u107 107),Z1888,Z3386,(R Z5537 u93 93)⟩,⟨(R u1 Z814 1),Z2188,Z3829,Z5786⟩,⟨(R u71 Z1163 71),(R u121 Z2550 121),(R (R Z4847 u36 36) u100 100),Z6184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6284,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u84 Z1226 84),(R u116 (R u84 Z2701 84) 116),(R (R (R Z4967 u36 36) u93 93) u100 100)⟩,⟨⟨(R u71 Z325 71),Z6672,(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1603 u93 93) u127 127),(R u57 Z3029 57),(R (R (R Z5354 u36 36) u100 100) u107 107)⟩,⟨Z615,(R Z1973 u104 104),Z3505,(R (R Z5585 u93 93) u127 127)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z2293 u100 100) u107 107),(R (R Z4200 u86 86) u93 93),(R Z5870 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6368,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1358,(R Z2821 u86 86),(R (R Z5028 u107 107) u127 127)⟩,⟨⟨(R u65 Z418 65),(R (R Z7192 u28 28) u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1698 65),(R u126 Z3207 126),(R (R Z5446 u36 36) u100 100)⟩,⟨(R (R Z702 u80 80) u94 94),(R u71 Z2018 71),Z3642,(R (R Z5665 u36 36) u100 100)⟩,⟨(R u84 Z1010 84),Z2402,Z4640,Z6036⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6456 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1427,(R Z2873 u127 127),(R (R Z5232 u86 86) u93 93)⟩,⟨⟨Z485,(R Z7696 u28 28),Z485,Z485⟩,(R Z1787 u36 36),Z3337,(R (R Z5520 u93 93) u127 127)⟩,⟨(R u71 Z746 71),(R u57 Z2099 57),Z3763,(R (R Z5690 u36 36) u100 100)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z2503 u80 80) u128 128),(R (R (R Z4814 u36 36) u93 93) u100 100),Z6116⟩⟩,⟨⟨⟨Z267,(R Z6548 u28 28),Z267,Z267⟩,(R u62 (R u30 Z1509 30) 62),(R u121 Z2956 121),(R (R (R (R Z5257 u36 36) u86 86) u100 100) u127 127)⟩,⟨Z546,Z1908,Z3425,(R (R Z5551 u93 93) u107 107)⟩,⟨(R u65 Z843 65),Z2242,Z3858,(R Z5807 u107 107)⟩,⟨(R u71 Z1171 71),(R (R Z2585 u54 54) u58 58),Z4894,Z6200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6304 u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u57 Z1248 57),Z2738,(R Z4975 u93 93)⟩,⟨⟨(R u71 Z329 71),(R Z6819 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u30 Z1609 30),(R u121 Z3046 121),(R (R (R Z5419 u36 36) u93 93) u100 100)⟩,⟨Z623,Z1977,Z3545,(R Z5608 u107 107)⟩,⟨(R u84 Z997 84),Z2346,(R Z4240 u86 86),Z5968⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6400,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1372,Z2828,(R (R Z5208 u86 86) u93 93)⟩,⟨⟨(R u65 Z427 65),(R (R Z7449 u28 28) u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1729,(R (R Z3233 u61 61) u64 64),(R (R Z5452 u36 36) u100 100)⟩,⟨(R u7 Z707 7),(R u71 Z2023 71),Z3651,(R (R (R Z5672 u36 36) u100 100) u107 107)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z2425,Z4709,Z6052⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z6472,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,(R u84 Z1431 84),(R Z2877 u127 127),(R (R Z5238 u86 86) u107 107)⟩,⟨⟨Z492,(R Z7756 u28 28),Z492,Z492⟩,Z1791,Z3353,(R (R (R Z5524 u36 36) u93 93) u100 100)⟩,⟨(R Z754 u80 80),(R (R Z2157 u46 46) u58 58),Z3782,(R (R Z5698 u36 36) u100 100)⟩,⟨(R u30 Z1078 30),(R u57 Z2509 57),Z4828,Z6136⟩⟩,⟨⟨⟨Z295,Z6572,Z295,Z295⟩,(R u62 (R u30 Z1518 30) 62),(R u121 Z2960 121),(R (R Z5278 u86 86) u107 107)⟩,⟨Z555,Z1921,Z3443,(R Z5559 u93 93)⟩,⟨Z864,Z2248,Z3862,Z5818⟩,⟨Z1177,Z2613,(R (R Z4923 u86 86) u93 93),Z6232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6252,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1205 u8 8) u20 20) u23 23),(R u116 Z2645 116),(R Z4931 u86 86)⟩,⟨⟨(R u7 Z313 7),Z6604,(R u7 Z313 7),(R u7 Z313 7)⟩,Z1560,(R u126 (R u121 Z2992 121) 126),(R Z5303 u86 86)⟩,⟨Z588,(R u40 Z1928 40),Z3472,(R (R Z5571 u93 93) u127 127)⟩,⟨(R u84 Z904 84),Z2258,Z3875,Z5829⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6328 u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1322,Z2770,(R (R (R Z4993 u36 36) u100 100) u107 107)⟩,⟨⟨(R u71 Z363 71),Z6920,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5430 u93 93) u127 127)⟩,⟨(R Z651 u93 93),(R u7 Z1990 7),Z3572,Z5647⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u126 Z2386 126),(R Z4402 u93 93),(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6420,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1390,Z2837,(R (R Z5221 u86 86) u127 127)⟩,⟨⟨Z472,(R Z7530 u28 28),Z472,Z472⟩,Z1756,Z3320,(R Z5505 u127 127)⟩,⟨(R u7 Z719 7),(R u40 (R Z2054 u8 8) 40),Z3707,(R (R (R (R Z5679 u36 36) u100 100) u107 107) u127 127)⟩,⟨Z1032,(R Z2451 u127 127),(R (R (R Z4772 u36 36) u86 86) u100 100),Z6076⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6500,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1439,(R u116 Z2917 116),(R (R (R (R Z5249 u36 36) u86 86) u100 100) u107 107)⟩,⟨Z515,Z1871,Z3382,(R (R (R Z5529 u36 36) u93 93) u100 100)⟩,⟨(R Z782 u8 8),Z2183,Z3823,(R (R (R Z5707 u36 36) u100 100) u127 127)⟩,⟨(R u30 Z1087 30),(R u121 Z2541 121),(R (R Z4843 u36 36) u100 100),Z6172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6268,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z1215 84),(R u116 (R u84 Z2696 84) 116),(R Z4952 u93 93)⟩,⟨⟨(R u71 Z321 71),Z6644,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1585,(R u57 Z3019 57),(R (R Z5315 u36 36) u100 100)⟩,⟨(R Z598 u80 80),Z1969,Z3500,(R Z5581 u93 93)⟩,⟨Z917,(R (R Z2289 u100 100) u107 107),(R Z4056 u86 86),(R Z5836 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6356,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1339 u94 94),(R u126 Z2806 126),(R (R Z4999 u36 36) u100 100)⟩,⟨⟨(R u1 Z404 1),(R Z6998 u28 28),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u1 Z1672 1),(R u126 (R u121 Z3156 121) 126),Z5439⟩,⟨(R u30 Z655 30),(R u7 Z1996 7),Z3609,(R (R Z5655 u36 36) u100 100)⟩,⟨(R u84 Z1007 84),(R u126 Z2393 126),(R Z4595 u107 107),Z6016⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6440,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1422 84),(R Z2849 u23 23),(R (R (R Z5226 u86 86) u93 93) u107 107)⟩,⟨⟨Z480,(R Z7648 u28 28),Z480,Z480⟩,(R Z1764 u100 100),Z3328,(R Z5513 u93 93)⟩,⟨(R u7 Z725 7),(R u57 Z2089 57),Z3754,(R (R Z5685 u36 36) u100 100)⟩,⟨(R Z1049 u23 23),Z2461,(R Z4778 u86 86),Z6104⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6532,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1473 u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5254 u36 36) u86 86) u100 100)⟩,⟨(R Z543 u107 107),Z1893,Z3388,(R Z5538 u93 93)⟩,⟨(R u1 Z817 1),Z2194,Z3833,(R Z5791 u107 107)⟩,⟨(R u71 Z1165 71),Z2560,(R (R (R Z4848 u36 36) u100 100) u127 127),Z6188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6292,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1228,(R u116 (R u84 Z2707 84) 116),(R Z4969 u93 93)⟩,⟨⟨(R u71 Z326 71),Z6708,(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1605 u93 93) u127 127),(R u57 Z3030 57),(R (R Z5356 u36 36) u100 100)⟩,⟨Z618,(R Z1974 u104 104),Z3517,(R (R Z5592 u36 36) u100 100)⟩,⟨(R Z943 u23 23),Z2310,(R (R (R Z4206 u36 36) u86 86) u100 100),(R Z5872 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6376,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1363 u28 28),Z2825,Z5054⟩,⟨⟨(R u65 Z421 65),(R Z7253 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1701 65),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z5447 u36 36) u100 100)⟩,⟨(R Z703 u94 94),(R u71 Z2019 71),Z3644,(R (R Z5669 u36 36) u100 100)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z2404,Z4693,Z6040⟩⟩,⟨⟨⟨Z141,Z6460,Z141,Z141⟩,(R u84 Z1428 84),Z2874,(R (R (R Z5234 u86 86) u93 93) u127 127)⟩,⟨⟨Z486,(R Z7737 u28 28),Z486,Z486⟩,(R Z1788 u36 36),Z3339,(R (R (R Z5521 u36 36) u93 93) u100 100)⟩,⟨(R u71 Z748 71),(R u121 Z2115 121),Z3775,(R (R Z5691 u36 36) u100 100)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z4820 u93 93),Z6120⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z6556 u28 28),(R Z268 u8 8),(R Z268 u8 8)⟩,(R u62 (R u30 Z1510 30) 62),(R u121 Z2957 121),(R (R Z5268 u86 86) u107 107)⟩,⟨Z548,Z1909,Z3427,(R (R Z5552 u93 93) u107 107)⟩,⟨(R u65 Z849 65),Z2243,Z3859,(R Z5811 u107 107)⟩,⟨(R u71 Z1172 71),(R (R (R Z2586 u52 52) u54 54) u58 58),Z4901,Z6208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6308 u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1265 121),(R (R Z2741 u54 54) u61 61),(R Z4976 u93 93)⟩,⟨⟨(R u71 Z330 71),(R Z6842 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1614,(R u121 Z3048 121),(R (R Z5422 u93 93) u107 107)⟩,⟨Z625,(R u40 (R u7 Z1981 7) 40),Z3546,Z5629⟩,⟨(R u84 Z998 84),(R u126 Z2377 126),(R (R Z4249 u86 86) u127 127),Z5976⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6404,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1373,Z2830,(R Z5209 u86 86)⟩,⟨⟨(R u65 Z430 65),(R Z7502 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1743,(R (R Z3234 u61 61) u64 64),(R (R (R Z5453 u36 36) u100 100) u127 127)⟩,⟨(R u7 Z710 7),(R Z2024 u104 104),Z3663,(R (R (R Z5673 u36 36) u100 100) u107 107)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z2427,(R Z4734 u86 86),Z6056⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z6480,(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,Z1432,Z2878,(R Z5243 u86 86)⟩,⟨⟨Z493,(R Z7763 u28 28),Z493,Z493⟩,(R (R Z1813 u100 100) u107 107),Z3357,(R (R (R Z5525 u36 36) u93 93) u100 100)⟩,⟨Z771,(R (R Z2159 u46 46) u58 58),Z3786,(R (R Z5699 u36 36) u100 100)⟩,⟨Z1079,(R u57 Z2512 57),(R Z4829 u107 107),Z6144⟩⟩,⟨⟨⟨(R Z296 u86 86),Z6576,(R Z296 u86 86),(R Z296 u86 86)⟩,(R u62 (R u30 Z1520 30) 62),(R u121 Z2961 121),(R (R Z5279 u86 86) u107 107)⟩,⟨Z557,Z1922,Z3445,(R Z5561 u93 93)⟩,⟨(R Z885 u20 20),Z2249,Z3863,Z5819⟩,⟨Z1182,Z2632,(R Z4924 u86 86),(R Z6236 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6256 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1206 u8 8) u23 23),(R u116 Z2646 116),(R Z4933 u86 86)⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),Z6620,(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,Z1566,(R u126 (R u121 Z2996 121) 126),(R Z5307 u86 86)⟩,⟨(R Z593 u80 80),(R u40 Z1937 40),Z3491,(R Z5577 u93 93)⟩,⟨(R u84 Z905 84),Z2261,Z3880,(R Z5831 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6340 u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1328,Z2771,(R (R Z4995 u36 36) u100 100)⟩,⟨⟨Z387,(R Z6993 u28 28),Z387,Z387⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5431 u36 36) u100 100)⟩,⟨Z652,(R u7 Z1992 7),Z3575,(R Z5649 u127 127)⟩,⟨(R u84 Z1004 84),(R u126 Z2388 126),(R Z4405 u93 93),Z5996⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6424,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1391,Z2839,(R (R Z5222 u86 86) u93 93)⟩,⟨⟨Z476,Z7535,Z476,Z476⟩,(R Z1759 u100 100),Z3322,(R (R (R Z5509 u36 36) u93 93) u100 100)⟩,⟨(R u7 Z720 7),(R u40 (R (R Z2055 u8 8) u36 36) 40),Z3708,(R (R Z5680 u36 36) u100 100)⟩,⟨(R Z1044 u23 23),(R (R Z2452 u107 107) u127 127),(R Z4774 u86 86),Z6080⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6508,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u30 Z1450 30),(R (R Z2928 u104 104) u128 128),(R (R (R Z5250 u36 36) u86 86) u100 100)⟩,⟨Z519,Z1879,Z3384,(R (R (R Z5530 u36 36) u93 93) u100 100)⟩,⟨(R Z783 u8 8),Z2185,Z3824,(R Z5759 u107 107)⟩,⟨(R u71 Z1158 71),(R u121 Z2542 121),(R (R Z4844 u36 36) u100 100),(R Z6176 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6272,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1217,(R u116 Z2697 116),(R (R Z4954 u36 36) u100 100)⟩,⟨⟨(R u71 Z322 71),Z6652,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1601 u93 93) u127 127),(R u57 Z3021 57),(R (R (R Z5328 u36 36) u93 93) u100 100)⟩,⟨Z599,(R Z1971 u104 104),Z3501,(R (R Z5583 u93 93) u127 127)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z2290 u100 100) u107 107),(R Z4192 u86 86),Z5850⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6360,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1340 u94 94),(R u126 Z2812 126),(R (R Z5000 u36 36) u100 100)⟩,⟨⟨(R u1 Z405 1),(R Z7000 u28 28),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u65 Z1689 65),(R u126 Z3197 126),(R (R Z5444 u36 36) u100 100)⟩,⟨Z683,(R u7 Z1997 7),Z3610,(R (R (R Z5662 u36 36) u100 100) u127 127)⟩,⟨(R u84 Z1008 84),(R u126 Z2394 126),(R Z4603 u107 107),Z6028⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6448,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1423,(R Z2850 u23 23),(R (R Z5229 u86 86) u93 93)⟩,⟨⟨Z482,(R Z7649 u28 28),Z482,Z482⟩,Z1765,Z3333,(R Z5517 u93 93)⟩,⟨(R u71 Z742 71),(R u57 Z2095 57),Z3756,(R (R (R Z5686 u36 36) u100 100) u127 127)⟩,⟨(R (R Z1070 u86 86) u93 93),(R u40 Z2463 40),(R (R Z4783 u86 86) u127 127),Z6108⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6536 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u62 (R u30 Z1504 30) 62),(R u121 Z2953 121),(R (R (R Z5255 u36 36) u86 86) u100 100)⟩,⟨(R Z544 u107 107),Z1895,Z3390,(R (R Z5541 u93 93) u127 127)⟩,⟨(R u1 Z823 1),Z2207,Z3835,(R (R Z5795 u107 107) u127 127)⟩,⟨(R u71 Z1167 71),(R (R (R Z2581 u52 52) u54 54) u58 58),Z4866,Z6192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6296 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1235,(R u116 (R Z2713 u100 100) 116),(R (R Z4970 u93 93) u107 107)⟩,⟨⟨(R u71 Z327 71),(R Z6754 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1606,(R u57 Z3031 57),(R (R Z5361 u36 36) u100 100)⟩,⟨Z620,Z1975,Z3519,(R (R Z5596 u36 36) u100 100)⟩,⟨(R u84 Z952 84),Z2342,(R Z4221 u86 86),Z5956⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6380,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1364 u28 28),Z2826,(R (R (R Z5196 u36 36) u86 86) u100 100)⟩,⟨⟨(R u65 Z422 65),(R Z7256 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1706,Z3231,(R (R Z5448 u36 36) u100 100)⟩,⟨(R (R Z704 u80 80) u94 94),(R u71 Z2021 71),Z3645,(R (R Z5670 u36 36) u100 100)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z2407,Z4695,(R Z6044 u80 80)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z6464,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,(R u84 Z1429 84),(R Z2875 u127 127),(R (R (R Z5235 u36 36) u86 86) u100 100)⟩,⟨⟨Z487,(R Z7742 u28 28),Z487,Z487⟩,(R Z1789 u36 36),Z3341,(R (R (R Z5522 u36 36) u93 93) u100 100)⟩,⟨(R u71 Z749 71),(R u121 Z2117 121),Z3776,(R (R (R Z5692 u36 36) u100 100) u127 127)⟩,⟨(R Z1075 u93 93),(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z4822 u93 93),Z6124⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z6560 u28 28),(R Z269 u8 8),(R Z269 u8 8)⟩,(R u62 (R u30 Z1515 30) 62),(R u121 Z2958 121),(R Z5270 u86 86)⟩,⟨Z551,Z1914,Z3428,(R (R Z5553 u93 93) u107 107)⟩,⟨(R u65 Z854 65),Z2245,Z3860,(R Z5814 u107 107)⟩,⟨(R u71 Z1174 71),(R u116 Z2602 116),(R Z4902 u127 127),Z6212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6312 u28 28) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1270 121),(R (R Z2744 u54 54) u61 61),(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u71 Z331 71),(R Z6844 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1637,(R u121 Z3059 121),(R Z5423 u93 93)⟩,⟨(R Z646 u93 93),(R u40 (R u7 Z1984 7) 40),Z3547,(R Z5631 u127 127)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u126 Z2380 126),(R (R Z4252 u86 86) u127 127),Z5980⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6408,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1379,Z2831,(R (R (R Z5210 u36 36) u86 86) u100 100)⟩,⟨⟨Z440,(R Z7525 u28 28),Z440,Z440⟩,Z1744,Z3317,(R Z5487 u127 127)⟩,⟨(R u7 Z713 7),(R u40 Z2044 40),Z3689,(R (R (R Z5674 u36 36) u100 100) u107 107)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z2431,(R Z4737 u93 93),Z6060⟩⟩,⟨⟨⟨(R Z189 u100 100),Z6484,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1433,(R u40 Z2888 40),(R (R Z5246 u86 86) u127 127)⟩,⟨⟨Z503,(R Z7765 u28 28),Z503,Z503⟩,(R Z1814 u100 100),Z3372,(R (R (R Z5526 u36 36) u93 93) u100 100)⟩,⟨Z774,Z2175,Z3803,(R (R (R Z5701 u36 36) u100 100) u127 127)⟩,⟨(R u30 Z1081 30),(R u57 Z2518 57),(R (R Z4839 u36 36) u100 100),Z6148⟩⟩,⟨⟨⟨(R Z297 u86 86),Z6580,(R Z297 u86 86),(R Z297 u86 86)⟩,Z1553,(R u121 Z2962 121),(R (R (R Z5284 u86 86) u107 107) u127 127)⟩,⟨Z564,Z1923,Z3469,(R Z5562 u93 93)⟩,⟨(R Z887 u20 20),Z2252,Z3864,Z5820⟩,⟨Z1197,(R Z2634 u52 52),(R (R (R Z4925 u36 36) u86 86) u100 100),Z6240⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20753 ok20753)
