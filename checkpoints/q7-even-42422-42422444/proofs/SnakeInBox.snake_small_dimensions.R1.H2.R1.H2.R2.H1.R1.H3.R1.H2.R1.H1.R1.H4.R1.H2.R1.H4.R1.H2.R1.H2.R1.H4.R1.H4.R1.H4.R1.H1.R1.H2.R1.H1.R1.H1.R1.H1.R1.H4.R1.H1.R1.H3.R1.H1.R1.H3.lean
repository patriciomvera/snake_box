import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s18509 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112158239719496) (lf 155653) (lf 155653)) (node (lf 792726454291169416) (lf 127556503060548) (lf 792726454291169416) (lf 792726454291169416)) (lf 9003002018649834406084) (lf 3359091)) (node (node (lf 95118293049477) (lf 134701181403148) (lf 95118293049477) (lf 95118293049477)) (lf 106114751733905) (lf 123710025113761) (lf 819747501627588648)) (node (node (lf 12282224791) (lf 134705745264708) (lf 12282224791) (lf 12282224791)) (lf 14161584323) (lf 132507057856689) (lf 92367030386728)) (node (node (lf 123705863954589) (lf 1044953870201716748) (lf 123705863954589) (lf 123705863954589)) (lf 121510062301387) (lf 3178785) (lf 100063611895862))) (node (node (node (lf 1597603) (lf 1008918473428697164) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 66526426865737) (lf 819747500218302504)) (node (node (lf 1433739) (lf 134704134258768) (lf 1433739) (lf 1433739)) (lf 3691307031) (lf 15772442787) (lf 1008906382558887990)) (node (node (lf 118757994430600) (lf 16443572334) (lf 118757994430600) (lf 118757994430600)) (lf 116561454579844) (lf 2023635) (lf 981884785868357686)) (node (node (lf 2886000675) (lf 936838893184614432) (lf 2886000675) (lf 2886000675)) (lf 5436465227) (lf 3162439) (lf 12483231816))) (node (node (node (lf 7231862348606289805445) (lf 1080980466855444564) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1062944631225090188) (lf 990912328639266970) (lf 981884783385329718)) (node (node (lf 5436088337) (lf 1103503965234642976) (lf 5436088337) (lf 5436088337)) (lf 105015911276699) (lf 1044962122311188646) (lf 123158188490848)) (node (node (lf 121506840682651) (lf 882795696045457416) (lf 121506840682651) (lf 121506840682651)) (lf 44535120453641) (lf 16577781943) (lf 112161729740876)) (node (node (lf 94569275629700) (lf 127557308809296) (lf 94569275629700) (lf 94569275629700)) (lf 62128917192781) (lf 3473749) (lf 12885885000))) (node (node (node (lf 756683911430455428) (lf 134700107628552) (lf 756683911430455428) (lf 756683911430455428)) (lf 1450033) (lf 15101321435) (lf 12886040696)) (node (node (lf 14161191059) (lf 1103500667102363686) (lf 14161191059) (lf 14161191059)) (lf 12819325103) (lf 1062978719843958954) (lf 8855256902879259574312)) (node (node (lf 10805829783) (lf 7674728314962298044424) (lf 10805829783) (lf 10805829783)) (lf 120410416439491) (lf 3178761) (lf 105565330784310)) (node (node (lf 8486322024707295297670) (lf 1044949474168406058) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8855446076609906966672) (lf 3391845) (lf 128655746220118)))) (node (node (node (node (lf 1138821) (lf 123151745466440) (lf 1138821) (lf 1138821)) (node (lf 1044931881915957384) (lf 1044953874094030918) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 48934106488855) (lf 3375481)) (node (node (lf 6346382602072256233604) (lf 1103489670241091596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 7084346957107568115856) (lf 1013431976714764496) (lf 12483657884)) (node (node (lf 14563860629) (lf 134705745281094) (lf 14563860629) (lf 14563860629)) (lf 15235342531) (lf 132506990739632) (lf 954855486690852904)) (node (node (lf 10805813393) (lf 127557308678224) (lf 10805813393) (lf 10805813393)) (lf 112713566560397) (lf 3162407) (lf 1080963973644058678))) (node (node (node (lf 4630585349) (lf 1053954471044661324) (lf 4630585349) (lf 4630585349)) (lf 8633913991695749628042) (lf 1794139) (lf 92368037412904)) (node (node (lf 1695879) (lf 1103496267982045206) (lf 1695879) (lf 1695879)) (lf 135802505322647) (lf 195719848542276) (lf 116560716070996)) (node (node (lf 120407194837147) (lf 7969624018563054534664) (lf 120407194837147) (lf 120407194837147)) (lf 56630687899719) (lf 1728691) (lf 12483657848)) (node (node (lf 15235063971) (lf 1044943975939096608) (lf 15235063971) (lf 15235063971)) (lf 7449731147) (lf 3490121) (lf 12483231844))) (node (node (node (lf 581639) (lf 8053882966) (lf 581639) (lf 581639)) (lf 7449485359) (lf 14832853149) (lf 1080963975187660854)) (node (node (lf 11879456909) (lf 134701986906160) (lf 11879456909) (lf 11879456909)) (lf 104466155389082) (lf 132506789404841) (lf 12886179960)) (node (node (lf 720662262378037388) (lf 7231871349203642138632) (lf 720662262378037388) (lf 720662262378037388)) (lf 48933166948361) (lf 1941725) (lf 119858311135322)) (node (node (lf 88859811120682653817520134) (lf 1044939578295173158) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 101553901350691461298487312) (lf 3490135) (lf 1035940077366984780))) (node (node (node (lf 614411) (lf 134701181370376) (lf 614411) (lf 614411)) (lf 97318524526761) (lf 14967070927) (lf 116557292945492)) (node (node (lf 7748434236364146507923) (lf 134705745051690) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7084410014100092207262) (lf 15906726061) (lf 105564391145512)) (node (node (lf 12819095707) (lf 7674737322161552801800) (lf 12819095707) (lf 12819095707)) (lf 8634004080183119200394) (lf 3293449) (lf 1035933479626129462)) (node (node (lf 2751782921) (lf 7969930285327948841008) (lf 2751782921) (lf 2751782921)) (lf 6107603027) (lf 3359079) (lf 1035947773948379226)))) (node (node (node (node (lf 1204359) (lf 123153356161096) (lf 1204359) (lf 1204359)) (node (lf 96218878664867) (lf 1044953874765119568) (lf 96218878664867) (lf 96218878664867)) (lf 53332287348821) (lf 3473785)) (node (node (lf 253969) (lf 1103500665357533196) (lf 253969) (lf 253969)) (lf 12282388643) (lf 1013430876934635680) (lf 123156846313568)) (node (node (lf 10805747849) (lf 134705745313866) (lf 10805747849) (lf 10805747849)) (lf 55530505183301) (lf 974931) (lf 1008898683561574440)) (node (node (lf 123705863938193) (lf 1044926383081701398) (lf 123705863938193) (lf 123705863938193)) (lf 130305886822541) (lf 3309863) (lf 1080963974181027894))) (node (node (node (lf 11074084997) (lf 1053958868151484500) (lf 11074084997) (lf 11074084997)) (lf 95119232770189) (lf 122610379350171) (lf 11543830648)) (node (node (lf 7600842271574581133446) (lf 134701181517850) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1107986125593821334) (lf 61029808136231) (lf 128655343976554)) (node (node (lf 120409073901723) (lf 738672811387830280) (lf 120409073901723) (lf 120409073901723)) (lf 113263053914246) (lf 8121147495) (lf 12886311012)) (node (node (lf 8338730055520019054755) (lf 792724804888559654) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14027448519) (lf 3457357) (lf 112163071557704))) (node (node (node (lf 1630343) (lf 119854821310554) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 14832804045) (lf 12483387512)) (node (node (lf 14026940553) (lf 134704134389840) (lf 14026940553) (lf 14026940553)) (lf 12953575611) (lf 131957033582760) (lf 128653330415722)) (node (node (lf 990879889489035404) (lf 1044926382142177288) (lf 990879889489035404) (lf 990879889489035404)) (lf 1663051) (lf 2015422) (lf 105565600006198)) (node (node (lf 127004935774371) (lf 1044942876830105638) (lf 127004935774371) (lf 127004935774371)) (lf 132506252353743) (lf 3490139) (lf 116561118265428))) (node (node (node (lf 1663115) (lf 1103489669972656136) (lf 1663115) (lf 1663115)) (lf 132503030849705) (lf 53332690018385) (lf 9060679766)) (node (node (lf 14295474325) (lf 1103500667773452336) (lf 14295474325) (lf 14295474325)) (lf 12953567392) (lf 1080994218401956012) (lf 1008911880922333224)) (node (node (lf 14966841503) (lf 7674755336560062316552) (lf 14966841503) (lf 14966841503)) (lf 1679437) (lf 3244301) (lf 954863182198407222)) (node (node (lf 128104447402149) (lf 7674737355146901635140) (lf 128104447402149) (lf 128104447402149)) (lf 14295916691) (lf 3441003) (lf 123158188195936)))) (node (node (node (node (lf 1335435) (lf 954875279242330188) (lf 1335435) (lf 1335435)) (lf 129204227498147) (lf 66526963769431) (lf 3416479)) (node (node (lf 1302673) (lf 134700913033248) (lf 1302673) (lf 1302673)) (lf 837769598262853778) (lf 15772475619) (lf 105565331357750)) (node (node (lf 87970997764232) (lf 1103503968992739416) (lf 87970997764232) (lf 87970997764232)) (lf 117111747289221) (lf 2007267) (lf 1080956277599633448)) (node (node (lf 15101075617) (lf 1044949472826228758) (lf 15101075617) (lf 15101075617)) (lf 8707854109071898132620) (lf 3260721) (lf 123158188736608))) (node (node (node (lf 13221601413) (lf 1008922872817385556) (lf 13221601413) (lf 13221601413)) (lf 130303739076749) (lf 122610245001371) (lf 105565330522123)) (node (node (lf 2214731785) (lf 1103489671583268896) (lf 2214731785) (lf 2214731785)) (lf 991287) (lf 135805324288199) (lf 112163072213068)) (node (node (lf 8043618172539944263818) (lf 7969714090555602108424) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 44535120453701) (lf 7986798647) (lf 954875282731991116)) (node (node (lf 94569275629730) (lf 127554490236966) (lf 94569275629730) (lf 94569275629730)) (lf 14966972615) (lf 3244369) (lf 123158187999304))) (node (node (node (lf 79791760605864921497911300) (lf 1080987063925211232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819243183) (lf 1826911) (lf 123158188318816)) (node (node (lf 7674638256168252833928) (lf 16443015278) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953575599) (lf 1630361895557480490) (lf 7822239234749645635624)) (node (node (lf 4228128799) (lf 1044931879700398088) (lf 4228128799) (lf 4228128799)) (lf 129206509478091) (lf 3318163) (lf 102266796179510)) (node (node (lf 127005875298467) (lf 1044946175365038118) (lf 127005875298467) (lf 127005875298467)) (lf 132506252353681) (lf 3440993) (lf 116561118429268))) (node (node (node (lf 1207006482449645572) (lf 134705744773128) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 132503030833321) (lf 1585320401457315872) (lf 131950455947364)) (node (node (lf 10256632915856606773254) (lf 1103490773510832196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 5033730115) (lf 62129856716849) (lf 105564391538728)) (node (node (lf 158336117121054) (lf 972867688861466636) (lf 158336117121054) (lf 158336117121054)) (lf 44535388872717) (lf 3227927) (lf 8265096208204882935862)) (node (node (lf 97318121808009) (lf 7969930296323065118788) (lf 97318121808009) (lf 97318121808009)) (lf 1531272257522516036) (lf 3408241) (lf 1053968769527660646))))) (node (node (node (node (node (lf 548869) (lf 116554004594760) (lf 548869) (lf 548869)) (node (lf 1044931881915957412) (lf 1044946177512521798) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 9003002018649834406036) (lf 3424627)) (node (node (lf 112710479093893) (lf 1103473177566429196) (lf 112710479093893) (lf 112710479093893)) (lf 132504104607913) (lf 123709890961617) (lf 102265856950312)) (node (node (lf 819742003734659206) (lf 134703328641092) (lf 819742003734659206) (lf 819742003734659206)) (lf 15235326147) (lf 132507057660081) (lf 7822338313941447966760)) (node (node (lf 12953329823) (lf 891820488291565636) (lf 12953329823) (lf 12953329823)) (lf 130306155323595) (lf 3211553) (lf 981884781036519478))) (node (node (node (lf 7158066364012550996100) (lf 1008918474770874444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 6862972516324592599178) (lf 66526963769417) (lf 105564391694376)) (node (node (lf 1695883) (lf 134704671129688) (lf 1695883) (lf 1695883)) (lf 105015642841239) (lf 1053968771877191842) (lf 100066027929654)) (node (node (lf 1269787) (lf 7231754255613330292744) (lf 1269787) (lf 1269787)) (lf 954875284410613892) (lf 2023603) (lf 100067101671478)) (node (node (lf 11208532131) (lf 747685506456010784) (lf 11208532131) (lf 11208532131)) (lf 5436465223) (lf 3227975) (lf 112162669264972))) (node (node (node (lf 73735) (lf 119854821228630) (lf 73735) (lf 73735)) (lf 1062946280693858444) (lf 15101305051) (lf 1008906381149601846)) (node (node (lf 5436219409) (lf 134705744969760) (lf 5436219409) (lf 5436219409)) (lf 105015911211163) (lf 9076843046387410583718) (lf 12886179940)) (node (node (lf 86322065875085) (lf 891802895300214792) (lf 86322065875085) (lf 86322065875085)) (lf 48933166964745) (lf 206716307161176) (lf 116559776251988)) (node (node (lf 56628540153895) (lf 127557845680216) (lf 56628540153895) (lf 56628540153895)) (lf 62128917192777) (lf 3490133) (lf 954875284074168396))) (node (node (node (lf 106507) (lf 1103464381204840456) (lf 106507) (lf 106507)) (lf 1369121227842846736) (lf 123710025195679) (lf 9060401224)) (node (node (lf 10403111059) (lf 134705745018918) (lf 10403111059) (lf 10403111059)) (lf 12819325087) (lf 129207784521898) (lf 819747499211669544)) (node (node (lf 12819112095) (lf 7969876220142187741192) (lf 12819112095) (lf 12819112095)) (lf 129206509461699) (lf 3211529) (lf 981890284097585206)) (node (node (lf 1384489) (lf 1044953872214982698) (lf 1384489) (lf 1384489)) (lf 1080987069898670224) (lf 3424613) (lf 131954281152598)))) (node (node (node (node (lf 1204357) (lf 6711590984) (lf 1204357) (lf 1204357)) (node (lf 1044931881915941000) (lf 972886378545872966) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 103367511432038939215151174) (lf 3408249)) (node (node (lf 7526974222789667537028) (lf 1103490769752735756) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 8855234388183685070992) (lf 1013431976714764448) (lf 12886311068)) (node (node (lf 10805764233) (lf 134703462858822) (lf 10805764233) (lf 10805764233)) (lf 14161633475) (lf 132506990543024) (lf 954855488033030184)) (node (node (lf 12953329821) (lf 882795696984981526) (lf 12953329821) (lf 12953329821)) (lf 121509793849485) (lf 3211559) (lf 100063612010550))) (node (node (node (lf 4630618117) (lf 1080976068808933452) (lf 4630618117) (lf 4630618117)) (lf 97318390292645) (lf 1558297154224275530) (lf 12483657867)) (node (node (lf 1433759) (lf 1103500666028621846) (lf 1433759) (lf 1433759)) (lf 855784546461073558) (lf 23891583044) (lf 119859250954330)) (node (node (lf 102814874558611) (lf 882786899952435208) (lf 102814874558611) (lf 102814874558611)) (lf 98530627489893313900199942) (lf 1108019663920054450) (lf 12886310984)) (node (node (lf 11476983971) (lf 7969930276531855818784) (lf 11476983971) (lf 11476983971)) (lf 7449731143) (lf 3195211) (lf 126456320426086))) (node (node (node (lf 1122439) (lf 1053968763756265558) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 15101305045) (lf 100064618807350)) (node (node (lf 14026940557) (lf 134703329083460) (lf 14026940557) (lf 14026940557)) (lf 102816283967642) (lf 16108036326) (lf 10469965896)) (node (node (lf 990879889489084564) (lf 7305658325498614562824) (lf 990879889489084564) (lf 990879889489084564)) (lf 48933703852041) (lf 16376496348) (lf 126455380754532)) (node (node (lf 88859811120685952419553286) (lf 7305793449980110340134) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 101553901350691461298454544) (lf 3359067) (lf 112163071918156))) (node (node (node (lf 1155211) (lf 1103473177297993736) (lf 1155211) (lf 1155211)) (lf 106114751783085) (lf 14967070879) (lf 1008922873824018516)) (node (node (lf 10537312403) (lf 1103489672657010736) (lf 10537312403) (lf 10537312403)) (lf 106115691323553) (lf 16175177933) (lf 918839888374759464)) (node (node (lf 14966579355) (lf 7969885227341442498568) (lf 14966579355) (lf 14966579355)) (lf 8634058124478226456714) (lf 3326217) (lf 1053947878135644214)) (node (node (lf 3288670217) (lf 7969876249829001691198) (lf 3288670217) (lf 3288670217)) (lf 6107619411) (lf 3408231) (lf 119859653312602)))) (node (node (node (node (lf 1335431) (lf 8053882952) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 1044957173300052048) (lf 102816082665643) (lf 102816082665643)) (lf 48934106603593) (lf 3506553)) (node (node (lf 81605370723245044590002182) (lf 1103503963892465676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12282388627) (lf 6913040483) (lf 11544002660)) (node (node (lf 14563942549) (lf 1103500669920936016) (lf 14563942549) (lf 14563942549)) (lf 55531042054213) (lf 811091) (lf 92367030616104)) (node (node (lf 123708011454621) (lf 1044939577221431318) (lf 123708011454621) (lf 123708011454621)) (lf 8707854109071898132676) (lf 3162411) (lf 12886425672))) (node (node (node (lf 13221568645) (lf 116556286312532) (lf 13221568645) (lf 13221568645)) (lf 130303739125901) (lf 121510733373595) (lf 102266796302390)) (node (node (lf 1140957193) (lf 134701181567008) (lf 1140957193) (lf 1140957193)) (lf 1107989974220062870) (lf 13208400242012121219142) (lf 131953878859888)) (node (node (lf 120409073868947) (lf 7305586267904576503816) (lf 120409073868947) (lf 120409073868947)) (lf 126457193447558) (lf 8121147479) (lf 126456723505254)) (node (node (lf 95119098552483) (lf 882796797436133414) (lf 95119098552483) (lf 95119098552483)) (lf 14966989007) (lf 3490125) (lf 116561118134344))) (node (node (node (lf 1122313) (lf 1080983765390327898) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 14832803997) (lf 116561118552148)) (node (node (lf 11879587985) (lf 134704671260760) (lf 11879587985) (lf 11879587985)) (lf 106115691372719) (lf 16108036264) (lf 102266125484072)) (node (node (lf 1302559) (lf 7231916385199915925512) (lf 1302559) (lf 1302559)) (lf 58829979623499) (lf 16510599358) (lf 102266795786294)) (node (node (lf 100617059377319) (lf 7969885243834116915238) (lf 100617059377319) (lf 100617059377319)) (lf 132506252353741) (lf 3318163) (lf 1035944475413495892))) (node (node (node (lf 1155085) (lf 1103490769484300296) (lf 1155085) (lf 1155085)) (lf 132504104607919) (lf 53332689952801) (lf 119855827943514)) (node (node (lf 14295408773) (lf 134705745100848) (lf 14295408773) (lf 14295408773)) (lf 106115624206496) (lf 62129856929895) (lf 105564391374888)) (node (node (lf 1318945) (lf 7969930263337716285448) (lf 1318945) (lf 1318945)) (lf 44535388921925) (lf 3162383) (lf 1008906378532159542)) (node (node (lf 97318121824393) (lf 7969885260326791331908) (lf 97318121824393) (lf 97318121824393)) (lf 14698569923) (lf 3285391) (lf 126456722931812)))) (node (node (node (node (lf 1597579) (lf 112156897624140) (lf 1597579) (lf 1597579)) (lf 129205167038635) (lf 66526426882121) (lf 3383707)) (node (node (lf 1433745) (lf 16443015316) (lf 1433745) (lf 1433745)) (lf 1499191) (lf 15504007363) (lf 100066027700278)) (node (node (lf 118757994446996) (lf 134705745428568) (lf 118757994446996) (lf 118757994446996)) (lf 116561924366530) (lf 2007251) (lf 102266796605494)) (node (node (lf 123708011454609) (lf 1044953870872805398) (lf 123708011454609) (lf 123708011454609)) (lf 8707854107422429315212) (lf 3309873) (lf 12886425700))) (node (node (node (lf 11074183301) (lf 116556286427220) (lf 11074183301) (lf 11074183301)) (lf 792728653582860428) (lf 999920078253867210) (lf 100064618414134)) (node (node (lf 3288473609) (lf 1103490771094913056) (lf 3288473609) (lf 3288473609)) (lf 8120623145) (lf 128108608413863) (lf 116561118724180)) (node (node (lf 8043618172539877081226) (lf 1044923083607244808) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 48933166964805) (lf 7986667575) (lf 112161729462348)) (node (node (lf 774711505958748292) (lf 127555161325616) (lf 774711505958748292) (lf 774711505958748292)) (lf 1712209) (lf 3342673) (lf 12885721160))) (node (node (node (lf 9740205152083120300038) (lf 126451891093604) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11745452199) (lf 53332690034775) (lf 12886040676)) (node (node (lf 1812127763) (lf 1103475378334548006) (lf 1812127763) (lf 1812127763)) (lf 12953575583) (lf 129758144512202) (lf 819747496929968168)) (node (node (lf 6375612447) (lf 7969849198544423469064) (lf 6375612447) (lf 6375612447)) (lf 120410282221763) (lf 3350935) (lf 105565330669622)) (node (node (lf 6715398561535624495238) (lf 7969930279830390702118) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1080987069898670284) (lf 3490145) (lf 123158187999318))) (node (node (node (lf 95118293082253) (lf 134699302109192) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766673) (lf 1585320401054597152) (lf 9060679780)) (node (node (lf 10256777044239291965446) (lf 1103492972534120516) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 5033746499) (lf 202317723713616) (lf 918826688061177896)) (node (node (lf 158336117121040) (lf 7969876222341210996748) (lf 158336117121040) (lf 158336117121040)) (lf 1495239061920104516) (lf 3277079) (lf 954863184614424630)) (node (node (lf 128104984289445) (lf 1044949475913236548) (lf 128104984289445) (lf 128104984289445)) (lf 186922882998354) (lf 3441009) (lf 126456723079270))))) (node (node (node (node (node (lf 286739) (lf 1008922871206674504) (lf 286739) (lf 286739)) (node (lf 8560081976655523119240) (lf 7969930297422576746566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9003002017000365523092) (lf 3506547)) (node (node (lf 112711552835717) (lf 1103475376589717516) (lf 112711552835717) (lf 112711552835717)) (lf 132503030800529) (lf 123709890896033) (lf 92369446699048)) (node (node (lf 10805764245) (lf 1103496271203270726) (lf 10805764245) (lf 10805764245)) (lf 13624729795) (lf 132506789224625) (lf 918826689671823400)) (node (node (lf 15100813471) (lf 936856484565352516) (lf 15100813471) (lf 15100813471)) (lf 114912724082829) (lf 3244321) (lf 981884782378696758))) (node (node (node (lf 1089541) (lf 112158239916108) (lf 1089541) (lf 1089541)) (lf 8633859947400709554314) (lf 15101272277) (lf 954855489039663144)) (node (node (lf 1302663) (lf 1103469879702585366) (lf 1302663) (lf 1302663)) (lf 100617327796375) (lf 195719848542276) (lf 12886425756)) (node (node (lf 10404368998033136959498) (lf 7453115184498247565320) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 116561924366468) (lf 1859795) (lf 100067101835318)) (node (node (lf 11476967587) (lf 7969876233336327274528) (lf 11476967587) (lf 11476967587)) (lf 6376005711) (lf 3293511) (lf 12483231830))) (node (node (node (lf 188423) (lf 123152013983830) (lf 188423) (lf 188423)) (lf 3288719403) (lf 14832853205) (lf 100062269456395)) (node (node (lf 9731940489) (lf 134701315817510) (lf 9731940489) (lf 9731940489)) (lf 104466155454634) (lf 1108013067185733798) (lf 126456723374182)) (node (node (lf 121506572230797) (lf 936838891574001672) (lf 121506572230797) (lf 121506572230797)) (lf 48933703852101) (lf 2007277) (lf 123156845822038)) (node (node (lf 88858040197222780681601030) (lf 7674638259462424887334) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 101553310987325458780586000) (lf 3359063) (lf 112163071639628))) (node (node (node (lf 221195) (lf 1103466580228128776) (lf 221195) (lf 221195)) (lf 11216124826914795094032) (lf 15101321423) (lf 9060679752)) (node (node (lf 12013756563) (lf 1103489672254357546) (lf 12013756563) (lf 12013756563)) (lf 12819292335) (lf 16175177963) (lf 105565599891496)) (node (node (lf 14966595743) (lf 1044942874816839688) (lf 14966595743) (lf 14966595743)) (lf 129207314800843) (lf 3227913) (lf 1008911881861857334)) (node (node (lf 3288670247) (lf 7674728336952530599984) (lf 3288670247) (lf 3288670247)) (lf 1080987069898653840) (lf 3457381) (lf 12885885014)))) (node (node (node (node (lf 1335429) (lf 8053768264) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1044949476315889738) (lf 1400875) (lf 1400875)) (lf 103367511405016791359471638) (lf 3424633)) (node (node (lf 7527046280383705464964) (lf 1103492968776024076) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 8855301943827497320592) (lf 1013431976714698912) (lf 11544002632)) (node (node (lf 14563942551) (lf 1103496271471706186) (lf 14563942551) (lf 14563942551)) (lf 1613893) (lf 132506722107568) (lf 92367030501416)) (node (node (lf 15100813469) (lf 891802896239738902) (lf 15100813469) (lf 15100813469)) (lf 114912724033677) (lf 3227943) (lf 1035927977907241014))) (node (node (node (lf 9463472261) (lf 1008922871206690900) (lf 9463472261) (lf 9463472261)) (lf 97318390292621) (lf 1558297154224275482) (lf 12886311051)) (node (node (lf 1695903) (lf 134705744887830) (lf 1695903) (lf 1695903)) (lf 1107989974220161190) (lf 1892455) (lf 123157785837664)) (node (node (lf 120407060603027) (lf 891794099207192584) (lf 120407060603027) (lf 120407060603027)) (lf 98531217785703672605851654) (lf 2007253) (lf 116561118855252)) (node (node (lf 12013887651) (lf 1044949473497317408) (lf 12013887651) (lf 12013887651)) (lf 7449862223) (lf 3293515) (lf 128655343681642))) (node (node (node (lf 1237127) (lf 128650914381910) (lf 1237127) (lf 1237127)) (lf 7449468971) (lf 15101305037) (lf 12886425735)) (node (node (lf 10805715081) (lf 134703463301190) (lf 10805715081) (lf 10805715081)) (lf 1432179319744348190) (lf 131957033582760) (lf 119857237393498)) (node (node (lf 990879889489084556) (lf 7674593206973476683784) (lf 990879889489084556) (lf 990879889489084556)) (lf 12101460473106039095364) (lf 16577716415) (lf 11543707748)) (node (node (lf 88859811120685952352403462) (lf 7674728331454972461094) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 123709085573325) (lf 3391835) (lf 116561118150740))) (node (node (node (lf 1269899) (lf 1103475376321282056) (lf 1269899) (lf 1269899)) (lf 132503030849709) (lf 1008928926708908190) (lf 116557293224020)) (node (node (lf 14295408787) (lf 1103490772168654896) (lf 14295408787) (lf 14295408787)) (lf 106115624206496) (lf 16175177901) (lf 954868685393788968)) (node (node (lf 12819095703) (lf 1044943974328483848) (lf 12819095703) (lf 12819095703)) (lf 8634058123378647646346) (lf 3178765) (lf 1080969475899916342)) (node (node (lf 97318121824421) (lf 7969930293024530235454) (lf 97318121824421) (lf 97318121824421)) (lf 14698586323) (lf 3424615) (lf 123158188032096)))) (node (node (node (node (lf 1597575) (lf 1053968763756265544) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 127557308366928) (lf 129204361732267) (lf 129204361732267)) (lf 66526426882133) (lf 3187075)) (node (node (lf 1187979) (lf 134705744805900) (lf 1187979) (lf 1187979)) (lf 12550824099) (lf 7181475939) (lf 11544002680)) (node (node (lf 14563844233) (lf 134705745363024) (lf 14563844233) (lf 14563844233)) (lf 55531042086981) (lf 203417570787410) (lf 1035920281325846568)) (node (node (lf 12953329809) (lf 8191246163922941165590) (lf 12953329809) (lf 12953329809)) (lf 8117504253868195217548) (lf 3178801) (lf 112163072458828))) (node (node (node (lf 10000375941) (lf 981901275053113428) (lf 10000375941) (lf 10000375941)) (lf 97318390243469) (lf 122610245066955) (lf 102266796335158)) (node (node (lf 2214731789) (lf 1103473178908606496) (lf 2214731789) (lf 2214731789)) (lf 9076653868811560468630) (lf 13208400242012121219110) (lf 12483526776)) (node (node (lf 6862900449933387776138) (lf 1044917586049024008) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 126457663250566) (lf 8121147447) (lf 128655746760810)) (node (node (lf 95119098552453) (lf 891803996690890790) (lf 95119098552453) (lf 95119098552453)) (lf 13893198023) (lf 3178833) (lf 12885606472))) (node (node (node (lf 9740061023700435124228) (lf 123153356193888) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702699) (lf 14832738461) (lf 12886007894)) (node (node (lf 14027071633) (lf 134705073913950) (lf 14027071633) (lf 14027071633)) (lf 106115691372703) (lf 61030076604459) (lf 864791195287994408)) (node (node (lf 2214846491) (lf 7674638242969750470664) (lf 2214846491) (lf 2214846491)) (lf 99740291179273090748661770) (lf 1818814) (lf 102266795900982)) (node (node (lf 127005338443943) (lf 8191246172719034187814) (lf 127005338443943) (lf 127005338443943)) (lf 123709085556881) (lf 3375457) (lf 1053958873923010644))) (node (node (node (lf 1206973497100812292) (lf 1103496267042521096) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 106114751766697) (lf 53332287299617) (lf 119855828107354)) (node (node (lf 117108525670533) (lf 1103500668712976446) (lf 117108525670533) (lf 117108525670533)) (lf 12953452704) (lf 110620845065368920025317422) (lf 1035933478686605352)) (node (node (lf 158331889238032) (lf 1044949471886704648) (lf 158331889238032) (lf 158331889238032)) (lf 44535388921869) (lf 3260687) (lf 100063611781174)) (node (node (lf 128104984289447) (lf 1044943978355015748) (lf 128104984289447) (lf 128104984289447)) (lf 14698569875) (lf 3309935) (lf 131954281152612)))) (node (node (node (node (lf 1335443) (lf 112158239801420) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 53332287332425) (lf 10470088824)) (node (node (lf 1695889) (lf 134703328952388) (lf 1695889) (lf 1695889)) (lf 4228309031) (lf 15504007331) (lf 918834390011314230)) (node (node (lf 118757323341960) (lf 134704670818392) (lf 118757323341960) (lf 118757323341960)) (lf 954875284410613892) (lf 2007219) (lf 105565331488822)) (node (node (lf 8265006124671624773776) (lf 1044953871141240858) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8707854109071898083468) (lf 3277119) (lf 131954281758832))) (node (node (node (lf 13221666949) (lf 8634112170965712289876) (lf 13221666949) (lf 13221666949)) (lf 1062946280693907620) (lf 999920078253867162) (lf 954863185621057590)) (node (node (lf 5435957257) (lf 1103496268653133856) (lf 5435957257) (lf 5435957257)) (lf 991273) (lf 1108013067185963206) (lf 12886179926)) (node (node (lf 88521223397525) (lf 747687707224096776) (lf 88521223397525) (lf 88521223397525)) (lf 40136939708425) (lf 2023655) (lf 112161729577036)) (node (node (lf 92370051022980) (lf 127556503502916) (lf 92370051022980) (lf 92370051022980)) (lf 53331750395977) (lf 3375445) (lf 126456722931784))) (node (node (node (lf 11342520453) (lf 128650914381924) (lf 11342520453) (lf 11342520453)) (lf 12819226795) (lf 53332690001951) (lf 12886007928)) (node (node (lf 10134659219) (lf 1103489671985922086) (lf 10134659219) (lf 10134659219)) (lf 105015911309471) (lf 129758144512170) (lf 8264961092519480180776)) (node (node (lf 2080595991) (lf 7305793433487435923464) (lf 2080595991) (lf 2080595991)) (lf 129206375243971) (lf 3482023) (lf 918839889314283574)) (node (node (lf 8486285992611741450374) (lf 1044949473899970598) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1008921229322190992) (lf 3514795) (lf 12885721174))) (node (node (node (lf 112710479126669) (lf 134700107661324) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607917) (lf 123710025179345) (lf 9329115236)) (node (node (lf 10671546515) (lf 1103496271069052996) (lf 10671546515) (lf 10671546515)) (lf 13356277955) (lf 202317723467824) (lf 954855485617012776)) (node (node (lf 10805829789) (lf 1044942875085275148) (lf 10805829789) (lf 10805829789)) (lf 1495239061920055308) (lf 3326231) (lf 100062269718582)) (node (node (lf 128104447385737) (lf 1044953873959813188) (lf 128104447385737) (lf 128104447385737)) (lf 186922882998340) (lf 3457393) (lf 128655746334826))))) (node (node (node (node (node (lf 1106053) (lf 116556286296136) (lf 1106053) (lf 1106053)) (node (lf 1044928033423917192) (lf 1044949476047454278) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9003002018649834291348) (lf 3252619)) (node (node (lf 112711552966797) (lf 1103478675124649996) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607889) (lf 123709622460577) (lf 100067102130230)) (node (node (lf 10134659209) (lf 1103500669249847366) (lf 10134659209) (lf 10134659209)) (lf 14161600707) (lf 132506990739664) (lf 918826691014000680)) (node (node (lf 123708011454623) (lf 936857584076980294) (lf 123708011454623) (lf 123708011454623)) (lf 130305886871749) (lf 3277089) (lf 1008906380142968886))) (node (node (node (lf 872488965) (lf 8634112166567665778764) (lf 872488965) (lf 872488965)) (lf 8633913991695816810634) (lf 15034163412) (lf 92368037134376)) (node (node (lf 1433735) (lf 134701181485078) (lf 1433735) (lf 1433735)) (lf 105015642742935) (lf 23891583074) (lf 12483526728)) (node (node (lf 102815008792731) (lf 7674476113383164837896) (lf 102815008792731) (lf 102815008792731)) (lf 1630279) (lf 1859763) (lf 12886425772)) (node (node (lf 12013838499) (lf 1044942876427452448) (lf 12013838499) (lf 12013838499)) (lf 7449747535) (lf 3408201) (lf 123157785542752))) (node (node (node (lf 319495) (lf 123153356161110) (lf 319495) (lf 319495)) (lf 3288719399) (lf 14832853197) (lf 1035927978913873974)) (node (node (lf 10805715085) (lf 134701584252970) (lf 10805715085) (lf 10805715085)) (lf 104466155454618) (lf 1108012517094375590) (lf 128655746629738)) (node (node (lf 121506840682637) (lf 127554355789832) (lf 121506840682637) (lf 121506840682637)) (lf 44535120437257) (lf 2007261) (lf 11543707734)) (node (node (lf 88859811084653856798556166) (lf 1044931881713664038) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 101553901283135817486237712) (lf 3424599) (lf 112163071754316))) (node (node (node (lf 352267) (lf 1103469878763061256) (lf 352267) (lf 352267)) (lf 11216124826914795094032) (lf 15101321375) (lf 112159246712908)) (node (node (lf 14161240211) (lf 1103496269324222506) (lf 14161240211) (lf 14161240211)) (lf 12819292319) (lf 15906726093) (lf 102265856655400)) (node (node (lf 10671579287) (lf 7453376393276635529224) (lf 10671579287) (lf 10671579287)) (lf 8043708269824413548682) (lf 3260681) (lf 105565330898998)) (node (node (lf 26940786663433) (lf 7969876242132420296752) (lf 26940786663433) (lf 26940786663433)) (lf 5839167571) (lf 3506533) (lf 119859653148762)))) (node (node (node (node (lf 1597573) (lf 1053965465221333064) (lf 1597573) (lf 1597573)) (node (lf 10994736874783047434250) (lf 127556905713738) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1777753) (lf 3449251)) (node (node (lf 7527046286980976582794) (lf 1103496267310956556) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12550856883) (lf 1013431976446263456) (lf 116559776546900)) (node (node (lf 14563860617) (lf 1103500669518282826) (lf 14563860617) (lf 14563860617)) (lf 46734412161093) (lf 974947) (lf 981877085797302312)) (node (node (lf 106113677893777) (lf 936838892513525782) (lf 106113677893777) (lf 106113677893777)) (lf 121510062301325) (lf 3260711) (lf 1053942376416755766))) (node (node (node (lf 10000343173) (lf 116554944135252) (lf 10000343173) (lf 10000343173)) (lf 130304007577771) (lf 1558295504352788506) (lf 116559776374868)) (node (node (lf 1695919) (lf 1103469879971020826) (lf 1695919) (lf 1695919)) (lf 1107989974220161174) (lf 61029808365607) (lf 12483526756)) (node (node (lf 120409073885339) (lf 936830095480979464) (lf 120409073885339) (lf 120409073885339)) (lf 127007486173379) (lf 2023543) (lf 119859653738586)) (node (node (lf 15235113123) (lf 1044953871543894048) (lf 15235113123) (lf 15235113123)) (lf 14027448523) (lf 3440973) (lf 131953878564976))) (node (node (node (lf 1368199) (lf 131949449314390) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 15101304989) (lf 12483231755)) (node (node (lf 11879456905) (lf 134703731736650) (lf 11879456905) (lf 11879456905)) (lf 106115691405495) (lf 15638249640) (lf 10469965924)) (node (node (lf 990878240020267148) (lf 7969741112153366380552) (lf 990878240020267148) (lf 990878240020267148)) (lf 12101460473106039078920) (lf 2015454) (lf 126455380901990)) (node (node (lf 100616656707747) (lf 7969876236634862157862) (lf 100616656707747) (lf 100616656707747)) (lf 132505178595533) (lf 3440987) (lf 1008922877649223764))) (node (node (node (lf 1400971) (lf 1103478674856214536) (lf 1400971) (lf 1400971)) (lf 106114751783081) (lf 1843297) (lf 123154362794070)) (node (node (lf 10537312389) (lf 1103496269726875696) (lf 10537312389) (lf 10537312389)) (lf 12953567408) (lf 15906480301) (lf 105564391260200)) (node (node (lf 14966579351) (lf 891787500392595464) (lf 14966579351) (lf 14966579351)) (lf 8634058124478159274122) (lf 3195149) (lf 105565331062838)) (node (node (lf 92919941079177) (lf 1044953873557159998) (lf 92919941079177) (lf 92919941079177)) (lf 14295916739) (lf 3391851) (lf 1080987068757049440)))) (node (node (node (node (lf 1204363) (lf 131949449314376) (lf 1204363) (lf 1204363)) (lf 102815948431523) (lf 53332287348809) (lf 3219847)) (node (node (lf 1187975) (lf 134699570544652) (lf 1187975) (lf 1187975)) (lf 12550824083) (lf 7181492323) (lf 102266796474422)) (node (node (lf 14563942537) (lf 134704133947472) (lf 14563942537) (lf 14563942537)) (lf 117111747289283) (lf 2023669) (lf 1053934679835361320)) (node (node (lf 15100813457) (lf 1044943975268007958) (lf 15100813457) (lf 15100813457)) (lf 8707800064226900869260) (lf 3244337) (lf 116561118969940))) (node (node (node (lf 11074117765) (lf 8634085149367948017748) (lf 11074117765) (lf 11074117765)) (lf 130304007577741) (lf 122610245066907) (lf 105565331185718)) (node (node (lf 5435957261) (lf 1103475377931894816) (lf 5435957261) (lf 5435957261)) (lf 450601) (lf 128108608643271) (lf 12886179912)) (node (node (lf 8043492070650799079562) (lf 738678308946051080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1035941177349128326) (lf 7986798679) (lf 12886311032)) (node (node (lf 774711505958748292) (lf 936839992964677670) (lf 774711505958748292) (lf 774711505958748292)) (lf 14966972619) (lf 3211601) (lf 119859653066824))) (node (node (node (lf 9740205138888510980100) (lf 1053965466160939104) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702695) (lf 8265136760400524181660) (lf 12886040662)) (node (node (lf 14027202705) (lf 16443572388) (lf 14027202705) (lf 14027202705)) (lf 12953575607) (lf 1630363545429098570) (lf 7527091329569755938856)) (node (node (lf 2214846487) (lf 7969786148149640167432) (lf 2214846487) (lf 2214846487)) (lf 120410416455883) (lf 16510599358) (lf 1008908583326974006)) (node (node (lf 127005875314855) (lf 1044943976341749798) (lf 127005875314855) (lf 127005875314855)) (lf 132505178579089) (lf 3408225) (lf 1080980471687282772))) (node (node (node (lf 9887797105876965343236) (lf 1103500665089097736) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 97318390276241) (lf 1585320401457315920) (lf 123154362990688)) (node (node (lf 954848892909928580) (lf 134705745215550) (lf 954848892909928580) (lf 954848892909928580)) (lf 4765294659) (lf 1974385) (lf 1053947877196120104)) (node (node (lf 1297089471455674384) (lf 1044953869933281288) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 42336231399437) (lf 3326223) (lf 918834387595395126)) (node (node (lf 128104447402121) (lf 891820485741428804) (lf 128104447402121) (lf 128104447402121)) (lf 981901281160872082) (lf 3375473) (lf 12885885028)))) (node (node (node (node (lf 1597587) (lf 981896877006602316) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 66526963769429) (lf 10469965835)) (node (node (lf 1302667) (lf 134703463170118) (lf 1302667) (lf 1302667)) (lf 4228309015) (lf 15772442819) (lf 981884784794615862)) (node (node (lf 118757994446984) (lf 134705745477726) (lf 118757994446984) (lf 118757994446984)) (lf 112163408068740) (lf 2023651) (lf 954863188104085558)) (node (node (lf 1335331) (lf 891802896910827552) (lf 1335331) (lf 1335331)) (lf 1695823) (lf 3350935) (lf 12886425720))) (node (node (node (lf 13221798021) (lf 1053958869091172436) (lf 13221798021) (lf 13221798021)) (lf 1062946280693907596) (lf 999920078253801626) (lf 100064618528822)) (node (node (lf 3288604689) (lf 1103500666699710496) (lf 3288604689) (lf 3288604689)) (lf 105015911276715) (lf 1108013067185963174) (lf 119859653607514)) (node (node (lf 88521223397517) (lf 792723703497883656) (lf 88521223397517) (lf 88521223397517)) (lf 48933703852103) (lf 2023607) (lf 1053954474534322252)) (node (node (lf 94569074278532) (lf 127556637720646) (lf 94569074278532) (lf 94569074278532)) (lf 62127843418185) (lf 3391829) (lf 131954281152584))) (node (node (node (lf 11342585993) (lf 131949449314404) (lf 11342585993) (lf 11342585993)) (lf 12819226791) (lf 123710025195727) (lf 12885884939)) (node (node (lf 10403094675) (lf 1103496269055787046) (lf 10403094675) (lf 10403094675)) (lf 12819325111) (lf 129758144315562) (lf 819747497869492264)) (node (node (lf 10805829787) (lf 7453367386077380771848) (lf 10805829787) (lf 10805829787)) (lf 129207314784459) (lf 3514795) (lf 954868686333313078)) (node (node (lf 8486322024707362447494) (lf 1044953871946547238) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1080978823360118928) (lf 3375461) (lf 126456722931798))) (node (node (node (lf 112711552868493) (lf 1103469879031496716) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833297) (lf 123710025179297) (lf 126452897874022)) (node (node (lf 12282159251) (lf 1103500669115629636) (lf 12282159251) (lf 12282159251)) (lf 13624713411) (lf 132507057856721) (lf 92365688209448)) (node (node (lf 106113677910173) (lf 7969930265536739541004) (lf 106113677910173) (lf 106113677910173)) (lf 114912724082885) (lf 3162395) (lf 1035927976699150390)) (node (node (lf 128104984289417) (lf 972885279034245188) (lf 128104984289417) (lf 128104984289417)) (lf 117112149942421) (lf 3482023) (lf 131954281218160))))))
set_option maxRecDepth 524288 in
private def p18509 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2de06f815f027a04d203bc0b700560de403b4139826a04e4073843a959312845644afb894614aa57cc45114e12bde229854a95eb09641464af38a7e153a184c309060e14aa578c44d07252bbe1d8833695db114c0a64aeb8bda173c2154ae983fe0182573c04d02da02c20a3c1470a952b9627384e095c7139426f45038a06152a570c17105d12b7e228854a95bb08dc2a54adb89da090255cc25902e22ae256cc4eb0a952b5e06e810295ab00fc18e42a987722b12151c2a9054614aa569c3b9066915ee150815d0af6072a568c4e509c12b3e1dc833082ef11d40bb44ff89fe152a562c2fd06612af6010831e8b6b024c2da4abb86e20f1a555c1a7037d071615081c50af605722e4c5c90a292aa606280609547032c1c6808c953b0bf41904a1b89d208fa30dcacb01190c0618183010a55185611c854a82eb161c0ba42b381aa0f72155c2ab0a460aca2c8c5910659183e0078ac48b4b018c2d243c5817a0f12302c3a51545073602481cc8c07018c54e46018fb6286a2ffc04b157917d60288aba89730e8c554435580c62aaa092c34b09710166021805880ab010c02a40578086015a03bc06300ed01e6031807880cb0194092432d80920cb203ac06300e90cae0348354839301241954047808e07220e3c047038d072e02381ca81f7011407d45f387820dea107c067041d17b630786028bc7183c2f645c78c1e171a2eec60f0bc5024e30a80928bb717742ed45d18bba17422e4c5dd0b91170e2ee85c28b6717742d945a98bba16a22d8c5ff0b6117962ff85e48bd3186c30045bb8c3617a22cfc59f0b75174e2e985f48b0f17cc2c345158c0a1452300c6010a292a7e05c8043153d2b361688228838b011c0e2415d81b601140ae4619809e186252cc06f14b1296e0378a5a948300fc5204a3b80a228ea1b3c07106cd0236035808c83b7013c0ed436980e20da21b6c07106d9078602781e083bb013c0ee41df809e077a114c06f0451088e0378222844b01bc112422780de089a519c06f1465100e296840282070134081408b80d6022a044c06b0111023e035808e880f14b420344018a5a1002202c52d0809289e0368a26826f01b409b413580da04d2199c05106650cd60288334866301441984a4d860a2932542c0d11509288e0278a22959711540a54a9f953e0152564c49f00452b1e273854a958b00840df433780a20cda2bfc6150afd2b0e036816b15712b0600f800b064101860258060948700c45214abf8772131a55ec4c900c12aee06b83b101612ae606b8ab7876602c22d2c5a500ed2ad605880c901a6054230bc5a10ac1016e021805a838b092c0e245ab8c2e16aa559c06f04aa02c21b5c07106d52ac613f80b086df01c41b74aaf809e095c05843c5868e0f12556c19905e5000e02180029557009c03b4aa980860d0419645b58b6a0f1a001c00300ad2a9e08082ae8ae715942dc40938ae6024a552c5650b2d2a8e23983ca8b3b17cc2ce4aa1834a08fa2d2c5a5012506de01b8231034a06da54fca8b02e92a7602180b300ea015c54dc5650ae110b61f5845b085917f602785fc81f3010c05c815702ea03e42ba85849533032411a8288952f0664248455b8ab616ea54ac17305e1186612b81da8abf157c2e145fd84ae17f21f2c3e508f1173630c85cc8c1b183c30645bf8c3216fa549c1d305592a460c982f2951f0f4c2854a8d831605422c9c6150b25181e0b880b0839b068425881cc8b1b181c2c64a8b8b0a159630385648adf185c2b74a89894e2a0628a8a810bbd2a1e0c982f48b4b15cc30a856c8aef00b4017814e8ab7024c2ad85768b47181c2d145918b22174c2d244b7808a12da542c0311481166e0388579875e02c225bc4b7012515d63038578896f15d425b80f88ab315642cd4a8383160bd20aec15d01f1162630a85888b4318542d0413980da04e22bdc57b0be6163a540c61b0c01070603781c094ff011407c45ef8c3217ba53ec0c102e9070612e8226837306e400681c0827701b409d41c58342071209dc0e30275165613180930b2a18542b94a7b809e097c2fec1a303b515762ae85fc947b00cc51e4a7980da04ea53bc3b9091129d60cc82f494e7108c1e18a5694bf115452f455f8abe184a538c52d0a9529be03e839c94db14c42a14a6b8a6e0ca42054a69888e152a533c4170652282a301c6030a2929962de85cb8c36172a531c5150b9e183c30145c58c361712530c28704e602c252fc18f00fa053252ec5191469296e12e822294b3096c1124a578a8611dc1f2c60d0c1e17621edc3db013a0f9252ac41314a70f9c1fc4a518016007c18e4a4f85a20b1a25cc33f12d912de2f9857a835312dc25c852a834f069c0d4852a949b01441da8330949711341cc4a49889a0e72523c4ef0a9529161d983e29487012c06781f900c1290602581fd00c128fe29e84ca890b12142a54a3d809603440304a3b87620cc251cc4ef146f146c51ac4550a9528ce0d582229463182c2f0c6190bc128be2778a2d889a152a515c5290a42075c1584a2981c2039c0a54a2781ce04da512c3ef07e2008a511c1ab04b60782510c45b07d610aa50bc417077a285a3edc7db0832106c3dc47db8f6a108c3ed4a1f8dba106436d4a1d943a0aec3b084190ec9287637784190de1286e3f287f1082e1f0250cc3bf0786208a50bc3290699) (ReplayFast.packedGroup 6 0xd5c0388473189e2e1c2aa46f7857a1bda62ac2b90ecd314e13e82ee98a306ac12d8228989f026c04c8229003a04d2460c41d083e10444064473888e0b0c626447188e611c423a88c0970f09745c38169002202c248cc7fd0ed70ae43b54473917e11cc48c4c4d8a96145c2a944f5875213d25efc44f17bd312e0b7810297d315145f4437b86220dea603c0bf04c52ffe1dd8bfe8cdf13a43374c05980a301a2d9c4470b652df606b8b7c970b09645c24605818218120e6c24d0399180e01386029877111461d4bf988aa2fe21aac0b306a910de0b58436955300b45544a3384b628ca624c36b06d20fb417f8404988f0f0423b4b23964610f2622c4250911310e29182c498830b442aa4c3f8332122a61ec19317b130ee0978c229873154461bc523149d30d614782ac98670b5c2d64c3184ae077a617c01d001606f2616c527098530ae29482b08bfb07b42fe4c2995ae0482613c0cb011d309601d80f6981b0c542544c038896100a5ffc341181904965ff8975024a25da5ffcc0317fd1bee18a83130df52056413831110292dde0138b76886f039c21b4aff818a2bfa611c3ed0879308624e8022983f0bf451d4a59835629625bbc0b316ee015260ec0b900a92bce57982e89837139c24f835d09b530662278970982f068c0f0466f843608f2335c039011119a6337866b083219a2337c41f082a19ba60ac45502a1304e228840498230fa41fc4c0f802a001c1c3831e8907120c2a54c0d93ea0d1c5034c0b888e0e62604c051000e004c0de88cc8ab70044003842501ed0f262ad83c88abf157c2a14c0793ea0d245044c05867a0d0c4fe4c0386860d045084c0192da0cec4b2497189da152a493c97106ee249a5f3c12f17cd0ad629f82b497ff281c1a58a0897fb0d3c2d48612898b140426944c1898a147c2604bfb86be136a5fcc4ef010e0e725f8c53d17e12fde27584e506d1260e1b88322925b124c252492b80a224ac1a08347130524ae028804b125a0ce44954bf5802a001c190432d85ee0cb2534c0a9012e0f7453489d58152025c1f184eb07b92656028804f009a265415089d497e71124097814a97e3014402784c497df0b441794bed8892152a15ac04f009a0b7c14782b4967709f40dd49b1809e2cec0f589b09677013c025893c94d72f4c59d45c98a6e172453545d587ce29ac23b85c50ba92fae027804d05ae0aaa5f4c1bd04812f9e14782c68ba7126425e45ad8a7e154221bc43714f113d619584f50ba616b25f2c089146a02325f1c19b17c30f542464bdf829a185c06f8a7897bb14f42a74bdb862612a25ecc44f09192f5e29f82d70aa52f5618884a497a710745e8c31316912f3e0a6814b006a02322d9c35f07350dee24984a506f616cc2f344d789e6125c26b4bcd89de021c11f4bcb884a2d2a5e4c06b00da062c0a449b38a7a15424c5c98b054226ca5e3c44902992f1622c854e975f11345d74bc3850629d25e0c19905e12efe18a84a4977b14545ddc5c307f12ee622a8398976f11b42aa4bb58932138a5ccc4e517312eb62218bac975f13ac5d74bb386420e6a5d8c06b00de09f45cf4bab80d601b45d54baf80e201ac1e98398975b01c40368461087d2eae227819302992ea61f483fa974f01c4036844517452e961a984d897470fb42204ba1804e01525cfc4ed047d2e762f284a4973712542534b9980e201bc26f4b9794860bd25cac60b0a852e4e1f183989723009c02b8a9b06a92e3e0c582f0971b01ac036844f031a0532328c55f07f518d631a82b90ca12e2e12d81ab03b91c2612b81a303da0772381c03901191bf6384870306221bf20d6c1ad035e14aa5c4c0c9045a02325c3c169058604d25c2c0d302c602c25c1c0d3170305940584b7f84aa089414584e509b52df628283b107bd271e0b1825905d60ba24accb7d12b207a44e34b7d83ca07ac4a844a9892a12a25bdcb75016201b41654b7984b20ba25bbca9b00e92dd6037825d01612dce27384dc96e3039453c4b6f807e008a5b6c49b0a8214aa5b5c0af013a0774006806096d3059c071810296a30ed45a84b6782d20b0c12e82e896cb08dc064808c96c71154043815096c30f7c2464b5f96be0bd2192c19908960c925afcab9092100be017806096bb124c2534b5b87ce10441fd4a8989262a22593c453164d2d66225854a96af112c2004b5581be04d25a9c4e50a952d461828336864b124424582f515720bc218dc31b001e0c925a7c55d09f92d361c482ff06392d2e22283ed08052d262df85e1094a144c1fc4b4787da10125a2c447010e04bc0a74b4384360b2a5a0c51d0a952cfe0c982f0967b111c1af843a9673112459c4b3b8bae11da59cc12f08792cde14182f4966b03d42024b33883e0fea598c3ed08752cbe290843a956309b45584b2d8a9e2cae28b854a9653146c2a541918a2e153a0c0c191030202c2593c0f108052c9621d8b238a42153a590c4610a9d2c7e13e82f4963b086c26e4b1b84360b1258cc2d10aa12c5e13e850a962b09d41774b138a9a0b1a54aca9508f12c461d983d901612c3e24a84d8961b13a42a54b0b87d210ba584c0690752024a583c06b018e02c2582c45514be02c4035814c9607111c2204ab782ca035455b4b018932136a30bc44f02a10cb6014833d065a185c02b4aff805a022a57ec4ef07352ba6067803315d1)) (q (ReplayFast.packedGroup 6 0x1b723e7c7cf08461eca404c77908421dca37cc6d50ede0adc37c46d5857a0ae436a46ed857a1bb2402c06b00e202540518b928ea320144608751192920164028809108d2016416883908362012404c41508422022423c8110826211a64ac833082e201a649c163029532465b48118991b0b1c164806f052931be036806f0591319604e846c852b0a5414b802298b301b4035814e988b14d42998760986f30dc58b4bbb85a20bc2596c25504492c5e1688552961f0ef4211847694df03c45464a598fe20ae43b2442f824610ba48cc28f05be0b1a421c28f05be0b122e3c28f05be14fc48c4595859e0bc21b6c40b0b8e173a053c2490b2900565378a5910860dac1d7814106da0bfc18580a7002a2c2c3634a5994de210c1b6802106d602bc112801f015a005452c8c6e95ef14b457b4a5986da0c2c17f8b0a9233296416246df8a82127429546c185960b1c12e8224814f310405346bf85720af436f40a790860054537836b06da0c2c17f89190a9e14bc5ee8b0b06a21b0435f86c50d7a125c0534b0b88a603c42024adf877a11da538ca310a852466225891894df0054532c52d14c713ac56f4a1d8a4e0b12421cc4110850c9621283249087210c00a8c3b0d1524661d78c44908713b400a8745888a29c22abc44507da00fc01d8404802b310400a414189da2c5a00ac0150aae1d7a053c3eb0dc9005648c8c41002a0504053438b851212a21b7c31317b60a265dd85e6828311342758b2c814f0e2c00a8c8d06d60db40578021003e029c1128140828b0f9c42141418a9e14bc29183510282152424482cb081e048c0a287308283153c29180ad0282113c5964141826e0b2a053c38b06d60db42a7852f0a2e148c00a801f015a0d44276854b089e04dc165820d0d862c3c2f886c90d7a183420a8542802b0e2c0a080a718820a241b7802100290a262758557015e027405683cf0a9e10cc2838517051228d40ff819d084e30a2397c45514dd0056275801500e215542a782e105c6148c28b80b1044a28d463282ca814f13ac0538b2c8dcb298c510414197ba0e2c1a8836b06da02bc2a780210aaa148c29782d1028213b411282cb02461cc462c8145083e10543a24145828a182c2a187410e920c5437241458b9a2c2c397414187160dac2aa82d106da007c010800f075e0d44219850714ca155c056854f020614bc28b8523013a02bc5ee8145044a0a240ff8427028204720a2c54b04f2115c0de81450482083458785f118b2183450e854294cb0b4453241418aae02b42a781030a4603dc08f8b2d02820b2a0a2c145045a0b2a532c7ed0fba29943f343f9883a0c4c1fc40a788aa029a646c3af19192f660c68bd8991f0c545a44c7583ae31d2646c3d306d5322e09b801d0449322628b851909790e2e1c5855505a213b439b855709da1c72643c00d0c311c7615c871c990b14e42f44c8385060bba640c54105611a8615c86a098ff0a0c2854c7d87a6123263dca6105e931e61e9850684e30a1413880b094b3296461a4c77851e0b3c1634c758a8230d2639c03701151d7e3af87d88de30af43784c4d84162bfc12146eb857a1baa219c3af0a150e2e1c582d1189a154c2198c36989f0ebc1b4438b8716155c6274c71862a294a635c28f16d90c1618283b506d10e2e224812f1651029e0538c6b165a0e2c11f824104f230bc62182e318df04dc2a785230595310e621855298db0b140b4813698d7111c5964c6581323192634c3af09111b8615c82bd0dc1319e62a87f698cb04dc04e801f06dd2cd622883191669318615c878898bf197415c863698b31fac3fd87f10fca0fa462c4b3383262f7a3b1c00f03791d7e15c875e8d530ae43b14015802a1aa2357c2750485029e35780a68d6305f405846af88aa2cb2355c50f0a851aa6054836e8aaf0b7c2ab45ed8c1616fc59945d181aa053226ccab10a15029e053820d06a2174435886a90d56136424a86ae89b30fa426c85f10a9e14bc2f645578a7e155a62ec5c30bcd316e29e84c6901f10844074c599442125c5314a65944229945ad4be181aa0f8a2e8c0a70ba2113459645d18aaa0b4435d89190aaa0b441a8854f0a5e1af435f86c307ce125428a85d114421b0248cc55505a20b7c48c48038bf213ea3a8c4190846200a372c3e9161629941fc4473807e0c82108c3cf0a15029e038835b06ae111c239808718ba0844630812d02521d44053808700e22f8403881a50452316412e81b50dc91d46038835b06ae111c0438c5d18c204b462d8c6518be090a372c5570f3e14fc37282bb0ea13196038835b06ae111c0438c5d18c204a4108825518c72bcc2aa4be184860954559818117c131860a7814d087a0fd46308243034a00ec62c4c61814e034c0be8ab2985330a408f4c5f834a08a462c809b18bd084662e80a7010e111c1ab835b00e23184108818f02fe2acc1774211814e021c2238b6304220532630c0a704ba31840b4817f0299029e00980a70451317e01f83e317f10846096812918c2084412a8c5f18b1318611480b1034a09ec1214c5f8076090a62dcc5f088e316a62fc07106ae3174043812918be08a412e855498bf004c0d28ab104853176223812f18b728e421e44b3865212ca62bc31314a911ce2398c5698b308a4053802298af111c594cb290879313e36482b90d312e1e0cc848c88e7) (ReplayFast.packedGroup 6 0x1d426a4c52d1539351e2a283b30a0d2ad62a38ab49a8b03240a84c37832e124229cc4e91a89070e29c81c282cb05940af8c369a8b126426e4d4385ae2c526a0c2751a7f0b441774c7585be31d269ecb49172934ee10b82ca957b003455e4d37868e279a670c3b7160131a60b58ce0984714f425f49bb928e26e40f389ba9267010c02280491265295e299845b14ad303e212840697b7152411f40c5805a03125accbdb084229c259cc49919c9038606f80e108792c4e229840495e30f4c57842ad8a420ab20edc25f03b5283e1d88334940734742a949d993b2280c2588a0e952b0b5c1784a8b8a5a2d62536c01b063d296e0d68a5a932b2a2c02a467f81ae0f7a12dc00b04b519c600f800b09ce0c7a32ec16b0269096e00f831e82ef03040bb41ab8356096c0ed447781ae07cc03043ad875a0e9c23b465389da08f2326c35f1605192622184610879191e22f8c690875190615c875c8c6f0e841e34607807e06fa2e2c3b706cd15e653884aa886710cc26d42ed87ae181a16ac18305aa0bb22afc03f19e9087e10f82130b8d10360af806d01aa15e2113c15f026906be1138223035e136a052c55f014a10342e2861c881b1974052c6530abe103432182b9057a029431b82b5856a1932310c4e909b90f9613c81be814b14cc027804b000e004c5f585c50c4218ec0528a730c920a0c1008209099206fc3238b1f02e60f92052c0a50022116422d8b170c8204d432ac4451845194e338865505722fac31f455f8c8601340258011000e1d44213811f023a03dc0c586550cba194c299855f16b519a629b8bbc8b8b013402585c48c7b126458e46338a4614840978b1316711036206865d081a0ae429f86368b8b062c0788118881b18cc2a68643081a14f429f85c50cd2184c2ed863d152918ce2068c410a7e0ae431945c58a7e190c20c85c48c7b190c20684590a7a14fc33f841908b619a430585bf057219045ad863d1882145c29080a50022111421d843d0a9604d40788c0f080919fe29f85c48cd329b469b45c5857218fa206c67f132a14fc32586710cd219b429786431a760f9c5ad85bd0b8a0a842064d3b8cfe2654338866900a2013c21389d28cff19c429e867f0652199269cc33d13f52656321853d0a7e19c4332867f0c960ca469c89950a9a2e3c30e4d398a2e1484052801108b2116c33a8445087610f42a58c0f18821014078813487cb108c1f28a6c9a6f0ae4323467781ee047232cc18b023d190e33b86590c8519de15c86768cb32fac32c46518ca2150a69ac4ed1a6709f42844d318116090a697cb1d0436287258ec4e9163934b62b280568cd319a433684110ced339627284dc99a7021c6724cab8892334a2d9c44719550e5e27385b2825b11240964395872e15241ca4d2b868e00a402b427b84f609ac0584d1988863462694c71d1365349e01e831c9a4b119c2464d2383363472601c425180534861ab843a9a3f154468ec2db05b202c268dc2d90aa130fe2128c3e9a3311842464d17807200f40a44d1589ba28cc2634d1380d601c41cd4d1180da01c42204d0f980a25da686c4270235342e07f82b09a1315040eb84be818b03140464d07822e0542648cc91029134160c986169183150426147718ee223021eec3ed07e229e2054c45301e2316204bc09701520f72374c2bd0dd133ee67d850a8f9b1f34681c41508421ed2680c0f1179533fe036806f059533f6077804099eb01c467a4ce182e20b1a096c12d19c133ee12a84dc99f309541114ca78132329a67bc16914f133d617f8022997b0c3c408480984ba08a2107c4d5041d0c2e18583668ee320242118770828b32f40a288348ee704a421e47718ee21dcc20f877499e71504677852a89eb135427a4c4b98960462377c2bd0ddd33be1488cee954700e45514cf182de047a677c293004533b61d983dc99d704fc0a1812099d304a40be814a99cf05440a7817d14f12ee60438bb8855b14a415648c191821dea3e7c7cf0842107c3dc46b183121ac2672c45515f9338e224843a8de31bc43f84cdf877a337a0c0c181016201ec5ef4ce187ea10f266fc30f083a27e266ec07b047d336e2748cd099b30b7c2d647cd8f66106c3e64cd78706152a66acb690295334e097844099a3113c2a54ccf89a612f2666c18d0921332e17e833299930f441ec8b7a998f0c5466344b389e612ca663c31310013316232855499870b842aa4cc188ca153a65fc193177532f61f483eb106532ee170855099730f541e680b08efb0ae43be4cb78a4a12fa610c49b1841074624e81d1098532d609782c699670c5c2024cb189d60e7238ecbdd0a122ae428345c7992a1cdc2e3871c87170f9c1c54a318a8628c45cd46098b8a182228ac53b0a2932be0418c1494d710745354cad8b52179a535c3c314d5200e1e18bd3100512d624b853909e6070e0e184b4995711a41ab843e88db0edc23643f780420fda216c12308592e8e229812f1745172e21685cb0bbd304618a8c1119533174255438b862a0e2a653c0ad07b932961948a08994702bc5db47bf87820ef43df45f78072053a2ddc5bb0bed328612a82c498730b4461c4c9f876e0da264ec5330abe295264dc30f14a932660c58b36992f148c2a84c9585a22e3a5c9c14b029e031c04648c18f0e10743ba48478ef60adc385482d857a0ae436c46dd8572))) (q (q (ReplayFast.packedGroup 6 0x19407f8235045a13b427b808b010a00e40bbc8cb118e146426e88d9060a0e9c46782f902ed022e0aa805100ca0eec07f8235045a231c03380570086151c296827f04da13b427b808b06e22a7446c8393074e09341da85b502a62c1a0d0c03501ed05560328235119a0d041d180ff045a231c27b88d90342073446784d505f6083c1b88155078d083e296831a839b00e42968b4c834308d411688c711b201944668341074603fc035805704da13dc46582f702ee233c0d0804f118a12c419641a183220edc5c1417786e60eac26a81558b6e16ac1954065846a098403240ff846a098405e80659ac6235a02bc27904da09f402b80b9016622cc54c887e80af09e427680ff00ae019401284cf02aa08d446588d11b4a35d20aac5470a5a042446588d106360d041cc8a4d119904262a385190456368c26e88fd073a23944818341049a23e46d084bb060a15b446e88fb0b260684107406580ae03fc296827904da09f403288d111fa2a64115803f111e2fa44c18b9080cb015c032810902aa180c444415584f208ac5f4852d007e0c8c1b88155172221fa0aac279007e06f40d180130a5a08ac5f4832306e203a40aa8c25172221f20aac52d04f22fa419183710a8e0534301888302aa16e42b281e900b5055627b8605078e224c1cf816b02b90426301888081fb00f407b406580ae08d4465803901d214b444d80f7010e0c6a02bc0ff04f209b413e84f7005203f40e6823511a20d1c02b85650ad616e403283ab119d019611a88d1045a13b427b859f0c0a23541db806502120dc41e383a711b1042628c84dd06d5019621484391162055402b85610ace226c2bf858702ee019446980db0212229a0e6c27d04da09e407f80fd00520c342a384ed09ee0e740e6888f11020d1c1158be900ae15ac2cf860506ee224a1d5c3730c6d0dde28c889709ba0e9c64f83c706e622320e6c27909ee180c0128347067a133c4688917120a12b411588e7167209340afc30502be243207ec029116622f454c834710fe03f403b40ff8a0a146428b84ed01fe12fc25e804f0762057404f8d2881ff141407f870911ad03fe07f8505004a09e4136827d11ae2a641158be915de240437c892111c623a4484829b05ee0eac0e684b10b21057e17c837709e903fe29680ff0635057613f84ed15622acc03583e5048103fe282802504f213b41b8838d075208ac5c8888081fb34b42b840e981fa09b400e82790a2e147407480dd04fa1be415881dd095a0a6c06f85a5185e13b427b80ff1b5614b445388b111a223340ae83a306820cb42be88cb0b3e2aec52840ff84f230bc28288d681fb09e428b851d01d2037413e86f9055e03ac2d28c2f003e002c008801704fe13b405e80b9016622cc2a3852d170a058c089819d07a212244478321076e0e4c04540e98b4a014c28e851b01fe03f4074815f023136ae25d850681ff09e461785a501fe004400b8ab11b5636bc00f800b09ee23441cf852d0642232c1a38d2b0ad6167c1e58db188de109a6d7c0bd114136ae29683d1084d03fe2d2805304f209f407f4da98a5a0f443a840ff81fe04726d3c4750de1169613c800b04fe01842d24d818a2e14746d54471922611c43784d618a2e23de28e82b081ff03fc37c45f58a0a21e22d2c279185e21a2012cda7004a245216ec03300c100966b08901004a09e4296831b147a0f4c16e43a98a5a09045f4847286ff2e2c384824085bb35bc43c89090686246a012cda91ac2369c28c852d04f209b413e84ed1202245443c86f9063635246d2804306e20dfc0068009004a00fc44a89211222136c2fa824101660ea411481530b4a0b7412988f69ac3358411a88d69ac3358413c8da7122a0cf44848d8117d228ea6c0c22b11ad358628c85170a3a09e413e84ed10f21be46b08aa91b5212f4120890917160cec6c04be98042003c5f44dad85361be26d4cda704f209fc030800f1b5136ae15886f89b5328ec48a4da789da0eec2834da5807235226d1c5470a5a0c6c01f839905fe0c826d0c3bb073a222447c830506aa0dd447d4d9f830a122a6cec0e50269366e1a0833912c92b6e56d83e5173d2b46038806f15a10fee1f3841507f52bb6035806d15d92b6e035806f15b50f96004801907ca06f26ccc0a300360cc26cbc07100de2ed25cfc06b00de2e7a6cacd9105a218d2616c5231859364e1478cfe9b2331bc31a4d8f8a7a174a6c6c021003e0a62581c53314e1197600f83f31606197421d4a7194e212a2646c4ef146904ce011813319192bf618b835b15f9362e1ab845f0875362610d866f048203240454d878a92141a6c2c4c7149a136a4cac99502f5360e38682b70f0136066be82b09aff146428b84d3099607d42634d7190f235c448a4d7d821e246a6bdc48d084d35e654d83549aef15142854d5986820d1c6ac4d75868223326b9c35909b535666ac89089ae30d044844d6f8a5a109a6b6c6ef0fc935ae26384ce908f14b4423852d105935a628e8cff0c69359e05e80bb11dd359655282669ac7234428288c89ac300c40de81a5037215145548a43047d357e28284d2828305042e34d5d870a032c1d783de9ab7064c2454a81950212926acc901007e35226abc4c7099535561a4834b11f9071e12381c69aa70aa40c84d51817a34aa6a7c5170aa1353629687cc986f0f6461b4d4b8a5a) (ReplayFast.packedGroup 6 0x25a2328c9f106962572166c2cd13e518de12f81de8c1b0c5420f8d3c8bb3108c56f85d70bb2178430686ab17a917b61f385ec8c3709841dd84fc8c0b32b450b460389da2bda2fdcc8d0b8d16962d28a52836307640d845f58b4a315a2f1c44f16be2cfa2dcc0f1024116de2128b268b6b113c6ad45ab86662822063c5a107a613ac0c2854f0aaa142c28b853f04b20ba42d083d3089a13ac4b8801515e20e6401c80c717c9169662e84a48b47112c61f45a1889a31f2166c2cd1409167e37b87fc8b271db415c87fe8b2311a42a745879602138c2748a328aff126424e82288afb11442004571840215b612f81e08ad7031408c456789ce28d20e1c5fb0bc6070a27ac419146112f61868b0289730f9c2998650896f055c54f44758a7a33021bac96106ea257a238c47108ea1c12015c02700562502184c309066111de12f8ae088eb1bf4238830f0dfd11c637d86fc88db07cc0ee44298176359460e4409875e0d9a1f2c03b006e053a1e5c199163d0f1e27687448757037c09b43a986120cca1d2c9b903d2251a017c463005d0e8e2738bfa873f145c523437f8a7a133a1bbc35f15c50dae274821b04810d561e084fa865b13ac51640e3859e31dc07182ae86570c64609430589de090a17dc44b09210be603883b717010bde0b5846c859b01a41a3896a854f13b427783de84ff330461b80b082c3013c0b0425389e613ea11ac27505e908b630d81488457335408c420f89d2086c27041cd8046289418b8b12839313bc5dc41ad853a0b320bbc03919e905be1c4870282c3068c05e405980520d1c02c415f80a202c400d833680c701845b5806282bb361c24641598a9e147c26d415583fe07cc2604153835a08a2084c1f709762dac19b40bd86022dba02cc0bd00b103fe0f98c8700c103a6275850881b701ec0a840938162153c1d9850a80d301a44b1834113f101a619c833d12e5019603281de80cf234446583791101019660b820a805f11243b9402d88aa0e4a001c27d04f2000c01786f9005a219c28b851d00ca21dc03382b1009a05840ae8da900d2151c28c85170a5a133c3a88a77098d01a6001802f10f1019e01780030bea000c01784ed00d236ac03340698e1221a2033c02f00060194016886704fa21dc43a8873067e019c6a6880c80cf1024431810510c101960178003005a219c089886080af133c2834049890e35ba017c27904fa1be4017802d0092042c44c404980ae012413e8279005e012c07485470a32145c28e827f04da13b408d82b1055e022c0b1815d15522dac12084bd0a0a01940ce814f058629e42348af280cb151c232848880af09e401685170a3a045c08782b1011622ca024c2790a2e14742768aa90092043c158837f012636aa024c02d0092042c0328d4b117d012613c827f00c2003c55485170a3a13b4158837f147636aa017c27904fe00ba016c27904fa36b40b980ff005a046413c8003005a03fc431806910ea015c074826d09da019c6d5837f03ba0124010839f066d019e07f827d04f2000c01686f910c601a443a805701d213b443983a300920dfc0ec8067007606f2033c003005a21a2024c157018214b411681a1028621b4432806701b612dc126887a805b09e413e86f904f2015c045804901fe01a402781730a2e147413f826d09da0abc030800d005a0774120810902e2057467082df18a104262a3852d1af5022e018808a81ff015c13c827d0df20a9c6a7406980ae01a4049c5050006024c0078a3a812711dc43c40698a0a015c00185190a2e09e413f826d097a0774006806110f101260b9827904fe024c02480ff00ca352c282891a809305cc2a3849100ae013c13c827d0212352c37c82a702e6151c248809304f209f427b86f911ea244c238810102b203040ae839f0772351c1db890715d22474487804911fe094c0348373067216d2084c09304f209fc0b980ff805e046a049c1730126047a045c1a30379015e0b985470a32145c13c827d00ae013404586f9020205740498d6f07a212346a383b91ad5024e026827d04f2000c37c810102ba05cc43b80651b52369c43a408b80ae01340b9827904fa041c087806511461be4378810108ea05746d488a080cb01342a3849109160f440b7815c80c7003c19b405784f209f46c040259242242425888e2800709e4276806500c6022c1dd8003004a0d1c08484ce8007022c05e827900ca018c1158be907ca015c13684ed09ee180c0498003111234ac2b5859f078e0e7c1d283a3112630245c1400389da0194031822b04f22fa40458603012602f429684f7007e06f40d18883112e0e9c54e83c7111616e425885a30aca000c25c40938a5a0dc456a8371017a010c27b888906e634ac44685610ad6167c2d0888500ce146426e889706ee0c141d3824d1126222c1e5809305ee11740e4408b84f20194031822b09da0ea40458063045601942a3827909da13dc01284cf0a0a12b459c8109111e239c1ce8917067a09340af890481170194301888f0a0a2252031c0651102180c03288810166018c27682410086151c296827904fe098401284cf0a0a358c46c834706820e9c46588cd18120c6c25d8371073223141aa83b504a215b455981530125019611a806502aa022c1a38da51195022e0aa806501fe08d4116852d09da13dc0458081010e2a740bb408b82aa)) (q (ReplayFast.packedGroup 6 0x1e0038404930b001c68f48c7800e231a436c00710d917ee00385fa8bc7001c2f14271800e09c217cc00705f125ce0038c2084ff001c13f459b800e166a0bbc00702ed02f600380bc8abf001c2af41cd800e0732049c007012525b60038cf28267001c099496b800e2ad24b4c007140509ee003827a92c7001c68e493f800e348a206c00708191ac600386b0925f001c67a492b800e32e2491c007199122660038cee8303001c0c047b3800e31ea14ac00705291e860038b748ea7001c5bd4325800e0c9233dc007156119e60038b048cef001c55b4675800e2ae2339c007158519b60038a608163001c0584023800e008a2f7c007144917ae2f785ea8ccf0ad458e466588c22cf2312c4eb06be0ddc1d181af0a3e1892047cc27011e198e064850a8cb315542a785210a3e14fc21e8b6719c919365978b208c9711840c8464388c22c841ba85550a4214fc6728b670c9104e609c843e8c7f14fc590463b83323462287c0070e120f3468e855485130c541448628894b0c5430682898a1e144414484a48c631e84317c793057230cc3a94629991e2e5226cc007175e0f4c275846709b1189e1eb82870a1508460038bb104fa13ac6298b1f032a084468e42ed991a145c0018305179a069417682290c4b09742a842ed800e32340018b9f179a146428b84eb0aa210cc10a850b05da153a217c08719a6053c1a8842e8c3b126468a45c589de021c120457d800e330458884d8897309740d784b914b506ee57181bb19c9156e00384e50a0e05ec5cc815909b62ae428f855087ef00741fb44c589b612e6290830b0a9d12ce2968b5287fb086c50e820e87f70fec161864c87f7139c1af84de87f3111c52343e9900e331c40943758a3e2c8215ac007159107a618a87b283cb0bdc26d41bb893e17120bdc4e50a11029616b8b8e812f11842454051862e15f2027c0d7155d01361ba89228027125c25940118a7a2c82003c0a5002225a4207804f000e0ad4009827512d6066431786110aba182c2df83fb07fa2ea433183130099013e15a8beb0c7d013615a828304c219e4339889909f9004e009801112d2103c4b5862709721892025c3131315004600380130c520ad413a8630800f001c15a801100960664052404b809a012c08c855b0149004615a818b05ea0ad2003c2b5009a012c32c804f000e25a4008404f809a19da008c9d515f2025a003c993009e0ad40088007150603da027c051009e258c15c863a809f2fd40274051856a2a0c30e404f80a2012c4958987130a0cf44974013857a19944dc864302f6004c0dd804f03c906ee15e817b056a004c17a81730a8e26e432186650776025c53484510cea19b41f4841d08f6175c2df83f90cf5004e0f189b1002614144b640139372190c15e866502f6004c027c3bd0cce115430e4013856a26c413e81e30096001c009804f03762512027c1e3009e001c00981e9037626da0f2c1e5009e012c4e281e912a905ee0f184c512e605ea262c2bd03c6013c0258973056e0e9432584c5127d26e615e861d056a0af40c989b1163e18c24d8c1e3009e012c003801309a606f41d2499392d602924c8cbc5188d18fe31f854293072d4c2e3493f927e152a4b9c007002606f249fc04f009a35820bdc93f03d226c20bcc17b012205e20f2c04f009607ac0f2496d856a013c02580070026256459d83a48beb0c4c24985f492d710944b4c2b5009a012c0cc811e92c72fac15a4961888a2d1a182c0870609257e2498b9c856b0ad462f41e583ca253249fc04b1362079449f429d853e0a744c848b1916227224aec41514a517de01e85f6928313a45a08b428c7f14cc29a863e8cab11a432a49178502245a474c8e912ea34e45034917832a0bd2487c1f11aad23d6188857891d32ffc6cd896c8ad72da42b548e788a6101a472c0cd022e0b7420340e981d233b246ac33107722f72467c52d0ea2246a21ac1490b8e29e20f7c9fd14120ce4508408b83de022a185c435076e0c2a202ca25080913d629984f4918f0fd41f9802281a7034c175828c81b3017c0cb80d889430f6428542198132026c2308c6283bb13a4250821909b9042610d8a1a80c707dc08484bb0042018c04d81dc917f05a41608d9c917b026c0578b6091670b4416248b18542264a453c14902a2112467b43e381ae0f8a451c5491999226e2918527097d19ae1cc866b072522661dd8d189127124c5ea488f85ca26ca2e4c41707d6116c2e4488d892622161898bbc9107132437e4881801229b243fc01f001e03da33bc0070022012c33b487d807e2a72436c1b3036a008a059c0b31741219e15c875a90cb096c20248638c821f2a304cc6110bd102e29983eb08b6150c304840a901b0cc41dc8bdd066517ee07680f30045161e24c85868acf159c2fd40e38526038a37fc44515f919761ad865c8c8f110c323443389ca10ca37ec6ff136511b605586fc873f11341cf425784ae11b207fc0cf01fd1dce2288cb28edb110c6c5471d8932308a329c27d0ca51c262268be28e0b1114598416789ca2c0209dc16702751bfe5f8871c8dfb0b6465146fb89ca33ea37bc44919d11b7e14886de860f0bf418384048d57293460f83988d531aa43f542f788720bda328c44d09210e2601c82ff07120c7a166c521185501a6166806906860cfc19d8960859b0b343288349068a) (q (ReplayFast.packedGroup 6 0x301460047658766122a3aec70706a61c3a1dec3bd10551d6e5f082f48b8b04445cb4355862632a462b41c383860d5226cc3d309b21232288c28f0852226212acb6d12e625b20a9c3050b8a09540a944bd8a6214cc3ef441f8a7e075c5ee84c909810b263b58c5505921d7c15c87610a662ad2164cc550572107c34c842501e21d8447384bd0591107e3ad875f083e315428882c88eb71d6c228852d148e26523adc2b90eba1d9c3b28761188a106453883110eb5025e2218096882b105431440db8312036a55acb59059107a618881e8883f296420f875e95671aec31486b89563106c0744a9984e2142a390cbf9125e072230dc61b06091c7e38f8ba90e41094e1e1825290430f0c4104a5780f602c24caca990d151dce21284048c4f13ac3134365884a0d92338c2d10ce1129620f84a48817106420546778832295a32ec5230ced034e12c80d28853111c32e424f87de1dca05cc0b9132907ae0f58428835b093c0d6413398de04ca555c4e91b112a9e20d8b02941b1da43fd40138a6e004a288cb590a220dba4f3c4ed151527864fc89e709f227fa45fc269040519de29488bf0c910ffe295830107fe349a286cb3719062f7416c86770a1912f620d84bc8ea70b8c170875289ab13ec50684d513c12a662e3872694ef08ac22a8a76951b03c4229814a8457062c1154a778316324448b808c94db007c1b4416d985205b408f4a698a6a1b6a530c3b30a9d037609080dd023d20c620f8419106104c60988a51087e14a46344a5182621102519c00d036634c2432c4ed10ca194a032c065041124fe2a88cc105b624fc3d9477f8a621dfa3b4c2b90ed1289e0b882f08eff14cc29a877e828309f40a04a2590ca08f250ec4ef15f122fe23088bf0aa515ae22980f1031605442b5814a914706344518aa30c2d286e4b984be942f0bbc17881830cd909fe4c1853f08960ad4212827e940b03140a8427784ee280e02f820a93ab0b9c553498385ca16b2463c8c70875250613a8a86924f17bc49340ab8156026414544638886118a493c5fb1805118e231848c924b061408c486598e608fa406c3d7079e02c215ac53f05ce0ad23dfc44b0a5a03c40c6842511ce12444b88aa302a119be13c866e8f6b002c04641af835e137a17dc42503320bea3b8c30710191c0601c81508d970434158463184ba15fa317c10105550c5e228862f0806100418b85fa8c5f11441f785ef0bf60c6420345b9893a149424d85fb0805088e11e8223047d155e2758c78898312fc260849b159d073607881cc88bf0fb42ab4365831a16e2149c2931a150d8622f843b0eda30f41b08365189d178e16f8be68aaf14b42ab8aaa8ba70ae43b8419b83360a0417a45b5810e11540a644b98f7e021c3da442f84ea29d2202c1931756178c2da43b588aa10ba09dc44f031a052c09d811a8757174c1da8b00844700dc0de41e589ca12e42a840e984461014074863105a230cc3ba8c83056e1c020bfc4e50aa21554291851f03ca0b1a074c4050c5e088c0bf82d113660eac36580e8875729941688c6f0896261c61c892513162a44513813707562192492c2d105e51b2e301852d08a6260a353c4671b3d136623284d8897312e40dd469b850209bc0584223880a088c36586a705720b442d6869a90cf0cac01147b984d209dc05847b798360cc46c7442d8aaa058c57942c990ce1f02119c4250339049e5f782d118de04fc0a6812704f5088e111842d1776062c216413f85a208dc1198bef027e0b223dac4531696100c1f88ce686f30bac2a8404d809a249c1b983791249088e216817f04460a6607882988e071edc2a9467185ae18d44b142f388ce155215ac4670aa50a66229852d0a960a64229852107da0fc40c587b902950a662298b1307222a32111c42d02fe114c296854b0f6a13c407884530316054414c85210a3e2c4c55e83890e06026c11184e28533114c0c5814b05320fb41f887b88533114c0c5815118b214b42a58b13157a19c401c82b516ca14ac17982d705311efe2298b4b0806101c1f883ef13a91ed60bf80f10f691ee667b84370aa51ede3828cf68f6b10b40bf84530a5a152c0c58151046e0bd23c9c0d7150d195613d8a86885b10b4395460181e2114c0c6842502a2124455188e6885b05fc3c989f101e2114c3dc86010f821ed429985430c16173432a8087168a053c21687b68cab1ec432a87bf14ae1eda32ac453025e2e8c32a8941189127c607884530a5a06342a584250916124406d8465054d186e30d8bf8839b2cd40e649ef860e30b24eac31f0072339a4e4cd8d061127162928d08936305a4649429f88a616dc0788425031a122c21b814a82ff18c4202829f02fe0b444d989b101d3320c26789b905a2320c63780e9050e09f433685510aaa148c28f8469076e0b145278137003a2dfa074c2f3032a1554074850c937305945dd49b18c62101414f82d118de34fc5dd828704e6061c66280b081c7261c29f8c7717ae038c233813682ff0b444d98cbf028209f414185c7099e15442ad85550a460bdc527414185a20504319855082830b44179817f16322edc2aa851f076610cc0a0498b998a19b214fc98b0ea2262c2138631080a325416885511866148c51f8a4f13de2da44cd829f0d35264e29f8b18931718c420282d11781261e2308c40880b18c43e08cd910cd) (ReplayFast.packedGroup 6 0xf42e3850f08c211942338b3300fa19c459f403d975611542738ac7146e145c33285eb08ca119c055809b00fa0f543978d05149600f41ae8320815719c405546078c0e171c287846108ca119c0ae8b33152201f4338450f9756143c61e4607832611542738ac7146e145c33285eb08ca119c0ae8a910ce22fbc03e8b328bd72eac61e8709079a25a22d1c0210ec505de55e825b02ed168656a87b514f115f616d82d912c6024c28f84328ae30c6c4a989fc8a6b139c6b9450d833211341e98baf0b42349423287b287fb0574556405798fe015a1fdc35f041e0ff429283fa89af09f44e68c53163e2ec4276853d0c1a0b6c0ca8092898b2af4303449f899234d2071c2b9057a1a6434086871a821a5a01ac03501c61b0a23cc525098900d607186b901c61af435b80e30d4a1a2c1888aa7125e1b1c01a86ba87a31f0c3e284d90f610b3e29f82b51732260c2be854e842b18f410a423b85721d82071c2bd0476038c4c9868284770af4071849e84530af415c86d681c7038c61982290a7a0b3c58c86ad0d6603a45ee845909ae29ca114c0e304521a4423c4229922e09d458a823b07a234fc16c84ed0ca628cc11444798d120b4458c8bbb0a5e05cc2a186130bb6155422c84790d410b3e29e8b19050630cc26486350a1908ee26582750a6a082c10182ef15fe08ec51182cf18a114d613a84e91899038e071819915291366189892e882b1afc15e82b90bd61b5c36d84150db1038e07182bd093f0ae434040e381c6127c0cc842505f6168c1d98187156d127e21786930d1e2b2424f82890a6a1a7224fcac90d1a2e521e8c27509d21abc5198aff0ae1061e06883de82bb0a041378d950161038e0ae819908ea2f7407184670c6a1eca0aecbc30332038c31a818705b61ecc26783d108ca057224ec44d09b106c624e81b086c7127c1b1405187de01422bec4ed0af91bae48784d2824f1524093467384fa21922adc6eb0f95141e08888e484e70cf447f40df829a054406f8cf681570bbc2a880ab13da145c6688bb683cb156c0bd84e504fa09cc14385070b360b6c2a885550a46145c339846b149e07920c3c55508ca119c33682ee81c70b4463780e31a7e262c056818686d72eac227836112f100d610d8aab06d600d40058961163a149c6368b4295df0b3c6294ae9862203a2346c68f17a21a320c3cd9105e2061c336492f88423272463c92f118d0526062814895c700243588d1695c3020467e470181de1c023b2c76509211bd615e86f48c470af43114adf81ee048207ac453001603d46734a6f88a629ba3dac7b516652b560c9844f179d06c614881b093d704544f54ac98d1a108434746dd857a1b7250fc2bd0572287a0bfc2d102fd1a4634684230d2127ee2338185091902ce6bc80b286d72aac01c836a8c3b139430e4837888610f22e8c07b0ba100de41b8ce7006e27ea0d4c49916e606a2185c44715b106a60d48bdd06162ed2561c47d12560b942a94a99813231923b3c0e90ece2bbc40080e894db0ecc2aa42f785ee3102534c4991b091c76412885106a621720d4c4990e3a06a462d45cb8b962e6a4c8c7cb0ffa0d4c3f5484d834e2bea41bc3e517251e662eb89908f2b1394285460d85b226ca25ac35309690e3e3ca87970f3218343cd426d89da026c136825d144a08fc1c7850a8eab2f5407445eb8a6629a226bc5330a6a1d5225ac4d70bd612d2407c80f106d10464268857082220fa05bc097016e2c8229cc5ef1805137616d813485e70b6c17942158a722f744d9821509b9292e4958a4a945b13ac5cc880d1531275629f89d490970c4c0744821877e20821f4c81907d120ae18d80e90ea2109c1ed882a8adb15b42a8440994da089a0f2c55b03ca102428f8ce489bb119c174436789ba137c24f836686c70d8c26d4035955600d41b548158a86182c2f084ab14622d7440a483d801228b2413c5430c1616fc2f08a3116ba212c4138c7110792a4e3b380e8945b006c1908d1293f314fc1728a92816f148405b8648881313940bd850719f2008420441e583ca153a4d5c4e7145926962738af892f300bc058467f815e0782241c3b10cfd0a3606b8af519420a321c1c48308fa0e0c21d402b805625e2201c4030a4232da49cc9a513560d1c49c482b905620644fc4abb941e141a55cc02703d52ade6788c289433017410049fb99ce023404c8a7893d7031468349e580be04824adc0e9068b01a40fe81ee823f017c0cb811e83df07bc1a289fb067e27d21a2c3450676281a40cc81912b620ea4edc4e709b5256e187831310492066188831310310f0650c83c092af132c032495593d6256a4a9c31106261ce24a7c20b097608024a4c949129d140e281895306920d2c4f2495392aa0d144a9450393b6255a245c4910916035c28183b307bd27b6057809d05151d763ae871693d727b41a389ea956b26b41a089a88ecf1d9c687480190022ad41a4834512e92ad64b2834b13f525de1c98b5111d120064fe8a11068e25da1e0c81710020f044084aa594ca0c7a4f4c9630aa927362678d348d5f13a4357494d80d203a24a4c949129a0d244e6494986960d144a4482b943220ac4208cdf10b1276e69b89e8929f253c4e7834713b5099e1338aa500a926562fe8a7b05dd25b619780b08fbf23a4074476b87620f8a0b6c16d05e115c62b882ee8ecf))))) (q (q (q (ReplayFast.packedGroup 6 0x27e400b81b5113100660048035036606d408484250032006c04a80a311020cdc1ef895a821312f43e681890af100660048425089617bc29c892708020c0c296853f07fe0a3c352401783a622fa004c4bd021200640378009002e06b40548adb0f9e08dc2a18721179a184414383bb04c22d3a0d6c1091b261a920bdc2e71019042625e81090de21bbc20c85430c1616fc0bd8b5b0dd905ee08484bd0de21bbc20c8a1d01421ba2084c1ad038201a408483a302f607060d681090f9e12f42a1860b0c2217842e6855d046e0a1c1398b49061a186c5ae84a70a26070451887f88383334c043839706ba21b407583b50fd105ee13c802b02f506b608487cf038104261458109035a06c62968c8c835b12f43ed881482130a2c2748af68143150c30585e116ba23d43e4409188a2050c28889f913aa02c2020c05d008100ae048802b014229d413e84d28143024401586ef0a66042437680a10dd2053e5ac82cf0b3d04260158623012209fc2694091805602840a784ed021202440be827d18a60b54169804c82fb1ba4377815389b21bb2048c02b0142053c048827d15de2c7c62982d505a6065454180b1006a04040be84ce821300ac050852d0212298c0a9417d834a20242bf843282a7135c0748bdd0ab61bc422c85d8829f2ec431141098056133a080cb1f032a19ca050c02b09a502462ad86f1094a1bb2026c80d0a1500ae6a1802b057613bc02680a10f9a01e40c6849d06c2132a03cc04d00f2021c1b881e3084e323444880b310ed01e60ff81fd060901a666c82ec809b02a40788b6302fa021c22a814f049e14b429f86030996075c1c38c7505260f74436815280570aec32982bb00562e34084854103ae31d41928475111e2c840c0402b81220404213831b021213241ed87db0a82075c14982bb01d231d419281ad03fe01a45268ae11b32075c18d894900d2078c3dc832f063612b414d8023033e06c40238b890b1600ac2b7804d00f224a44bf834712f50136574804d16ee25ea0d6c42706360f6c3ed83d115d227843ce40918202109c18d810909920f6c3ed82bb03f607f4048418983d20f42048c54103ae0a4c25681e3053603a41928503068a252412381cb0b1e16342ce8597180e24e40c4809112aa0b946cc896d10d9024612381ad0122098a080c10903ae0aec07884530152105407ac4b30402075c08087b90a820a4c63a84290102181c07a44b3815212ca080c45301e204044d882aa896715040eb829300ba10a64b9845301e21dc462d44158a82075c14984c9036606d44368973000e0bf437540db88a603c406d41098996105408482cf0745042620a810907471f3425e83d115d20e8a084c415084e1f3426584bd07a218a4084866f0f2d042620a84cb04f212f415d81fd08520a3c0848ceb168510a63e683d10c521e5a20ac2bb0c06132a1c3c4e914d10aee6a182ba86c3075c1928475111e036649580b10f7201fc06c42bb810a0aec265827906c20e1a1d1c54314e2182c3f085bf14a61f521c7c10112490d86276838f0a7e03a44c18361097a1f342a1860b0b7e0e8c5ac86ba87471f8462b87d4871f01bc004801b00d601c45ed8bb2870f12f415d87cd15650aee04282ba863314b41f684290dbe17ec433408598ea1a92020c08501e60c6402043618f2a15442a7817110190c96173862e8577132c296828b089625c214cc44b09650a2e3ed81c1897a150c30585e103810a1e3f787d70bda1f8a139c60b0bc22d743e94237897a1f3c1c784bd1086086c413422b889a34443b680b0843f0b7c61a41c196ba1b120cdc4991672059c0cd821f06b21ac20cdc4550335028622a806d0036028405181c11a25071609582ca83832b8c190419b81de0a1c139416d9062203a01ec0e3007a066c5d58a8704ea0c940b684148337066c071818b007a0bd432981c114de08dc57b419b807a038c0b6c18b08aa021c0a6806d171e2eec16d8a3905ea07141ca827a807b038c0b6844f007a10144f58b3f150e2eac2b5818b082a066c1158ad501d605a434d8b3f089e2eec2328cf70a9e08a6290836082db038c01e856b0ba600f40b681c18dba20b4252822882db038c0c582f5007a03a4213857103fe05b201ec03d0a5a038c2b3829882870fb41ca403d8286143401e814381c6062c07181c102850a1e09580eb029507065dd86350381050e0a1828b05ea0a1c59b842705ba05b2145c0e305e20b6c17a85c708aa0a2c1c38a37072a057415d439588d234821c3c0e305ea0bc416d85c7028611541c382bb02ba11a4592428b81c60bc417a85c7028611540e2807d0722152c52e8b2b0ba60b6414580e30b8e18d44b1854f07720e5464481f518b5071622a8c15029a03ac67b414381c611540a184e71a260706273845517762b1c17882f514ba096416d81c1074603ac4ed835912d507062738a5d0a6a19e20a1c0e308aa050c2f5814a8287038c07585d30b8e0bc40e082db05ea2b5c15d842703c605b40ff81f31336277c4f18143038a29e44ce43958efe19945ca414385ea0bc416d815d0b66050c1ca42bb8da60aec38d46658b7e0ae438f43a3874633da329c275150518f61dc85548c0f11a45ee4143828617ae5b48d0c872b11a41ab839519c61484530427398362dcc110802281df03bc65740ab94f203ac60a409b84e6241a01ec0e30c0e) (ReplayFast.packedGroup 6 0xd543e0412189da09e429f82b51306128404940d98826036206dc31b11d1013e1f3841306dd010e6198009000e010c06d804f083e17044af87fa820b124c2d240f588aa021c03c80d31411010e00480070086036e42587d88027004c12940178f3e005c3fe40a790da029a06cc3e70cd1034e52686ab0735029e103805d1435010e00380090ffe1f6402187f0809f1fc43ec8b5b0fc9010e0f1865f00861f02009c5bb0025010e1e18a6b17a6200c20e85a70bae17e41d6834f08f613f402180bb02b6029a003cc33000e09fc02740a18222061c248404f800e013c00489f10d91024615a853f0a9e11943dc8c030a520fc41f789f9012221b405881d7099609da048c4250896300c20383ef10da286418f404f800e02440508007012203cc212853f056a153c23280d301d2132c569804f01b2073c0e981bf140602c206cc0d9041213140c38344809f03a42658ad301b6036402781f30249036e26281f91525034e225853f084a153c23282b50a5a075c44780b1032e017c069848b040102462128c030a4214a415a854f13f21194058819713c9001e6198006806f024401b807f0dfd02f61e08859077a205a003c00700121b2201bc041113214fc29683ed0122213413b4017851e0b7c58d4007806e194c01b81b1006e036c07884530a5a002400b81b3036a001c2f7830d04b60c7c593855f06060c1c29f8603017a0f6c14780f5099612ac2f085f9020a0484673823904621ffc27083c109aa1ff2090c6f7118e11a4058410585ca074c082805081eb14fc0eb84c6802f00dc07884530a5a14fc30180e907b603d42658017051e0b7c1d482af0242239c08788e882430c0418f805d0e0204340924017806e14fc30180f50996005c09083db01d203c4229852d0972053c12d8ce7027605dc1058117029629e40b58702829f14fc07884530a5a2c2c29483f113aa0ea453c88e9022e052a09dc25b15ba339a090c0db01e21bdc2c880b081eb075c07a4037814a00da082c10f055500de39b800998660024316803681df075c6404037986603bc01b817c81df00dc00487cd01de12f42a1860b01d22f4439640a1884a0c5c0e782910a7e0ad44fc82b11256028206cc203040e041c02f8af50555028621281050ca100de00480370d15021629683ed0632021463586df0bf5021629683ed06320cac1478254806f00dc00480f1049e02843df87db010a06e437786e90a6628c42cf80d90dea133c1998109865226fa06cc5410336059c526861c814300dc04286ef0dd2106c29985430c16178426984ab14620c342cf8b0b09ce2d7429080d90de9021601b8009010a1f6c00480ef097a0282077c0090a82075c10f8726810b03c4212818d0b6e0d94680831711ce149402f813b0c2e05bc2e3822115c900de01b80090f9a0f44144872c806f00dc0048085006a034e2258425098a2d5c20383ef0bf6068c0d282cd020e09fc5ab83ef0a52034c265876681a714b454581a909e10216225818d01e228141b24037806e021425e87db001202862a1860b0e6617845ae40858012021420f81b8810b14b4004803508a60214377855b0dd20c445538b530e69021622980f10992075c10389eb080500de00480a10fb61a2c01b80d30dde021437440d388a615040eb8293021208040778121029e1c0408680d30555053e22980f10a8225cc18f8307098d04860788b270242034c156410988a603c406289eb02a22c9c0858a2a81df114c0788b0b11ce14a415686cb1a8a2bd201bc0090d16114c07885410372117c0eb829318ea00da050c4bd0fb6150c30585e101420422015c06f00d608fa00ccaa900c200cc1ce4009986600643778623001200ac07786e9029e054c2268541084a16e425f81d9062d053e374841b010b14cc04240ef80321bbc29986f108321ba404284ef00321bc437780090a8200ac27a859f01b30eac3db408591ea156a00cc009083e00242a081d7052600ac0428019031a2e344f880d901de25cc4608a4d153a334a06cc019010a27c418d80d9036a017457040d98012021400c8b8d0a82075c149802b14350216004854103ae0a4c0158019010a13bc22a8087100a036421388cf1919036622a8541138a2c2c0e686ab03a1021600c87db001200ac0428427063606244fe40858a82075c14989c5015203c42298b0b157a02142598206810b14b443689ef01790066042800981b21bd43778009003213b425e802b0dd22aec20d8329141210940a786ec81b30064276802b04f2142200cc0090032036437786e913e2054a06cc00900320364075c18d16c603ac2278087029a14fc31f855119b233da06cc02b001200644f8831b031224045c6818d0a7e0ad4668863f19b22f7c11c80170a9e11940c0405183a609a41044019897a002401580190dde1ba420d85430c1616fc05086f506520144376831312b9014621280510b55006625e80090056078c00c837109de113406c806b00e220f46898399084a0c341dd865701d2106c4c0854301662ff2084cb5d0f7903660048019005614fc15a8109002e330406c410980120064074853f02121f3425e802b035a07040f4830d0af107a622684ef12ee2924087808b11ee18520e0c2b50a7e2b0a0d6c009003204243e6844d09de00ac48d854a808306d402041098056002421280510a7e0ad42a7846501b2)) (q (ReplayFast.packedGroup 6 0x19aa004c4eb088e0024098854b15b6000c005823d04260132005c00909d6111c2a58adb0262002c10982310235002e001851d09d608fc162807f0a160f3c3a94009836213ac223843906ae00242a5851d000631a416382cb0f4201fc1eb81ae801306c41ad8357087201c422384eb003a002c14b813318d20b2c3d0867b042601fc1218009001606020d8c1b1088e10ec28d8ad883630fec00a41af89d608fc1218cb1042e157a0d6c4ed025e11244b886330a3a000c2c88cb50ea6174428541a9800e18640ed82ee834f153c2d0852106d5066e00386e081f703ec0c4c0070b2505ee4c184eb0a1605ec2d64181954a11ca0b6c16d082105f627484da82ef001c3bc82b910710246048871082e3277450a84b1140d057e2408cec818b2bfc60c80c4810f35442b9808682ab2a6c03b411b901a302a083c007007a1afa07dc007007903e6209802c81cf1e842a840e5800e2de2060c1210e9e039400380c10f19039616887aa81832c5415b8714813f001c3af4085800e218a02ec00718a9011e15c870c805b001c11d87e4800b001c30440018316001c6ca81a7000a07ec000899f000a062c074828304de0a040bb800103f600b41a089a0805b00140ff818b000207ec49b4005850609bc140818b01d205dc000819b034e26a44d68ab5067e24ec01689ae800303a400081ff050609bc140818b02ee00140238a431386270419f89be808f0004016c26f01d20a0c140818b02ee01740ff800504ea06040aa8047015a027c042802d177602b422a8a79086e0e52016c18b04de09d40c080e900ba07fc0028155008e02b4141828102ee027c0428455003a007c0728a29005a151427380c105e100b61378275030203a402e81ff000a055402380ad05060a040c58177013e00b404240a3853a22c2016c01f15ee00b2042c115031627ac06285490a8e10c417880850146007400f812b01ce06bc060c4a30a9a14aa051c8a7086a0b0c26f409f8316041c04f81150459027e0c5811b03de03c418d840508aa05341c888cf0a95011e13780e905060a040c5817700ba07fc002817d031601b400d809f01462bb45e48679063a04540f7400583e607fc1378281031609d41dc8b8f02e2057a000c281171e00041dc867080032e3c0b88275000e06240038281050609bc0c580e902ee078c0d48005096e000407c82a1008e03044df85fd13ad03060fd81f51369011e1a080470bfa07ec4ee4047868227040fa89b6800b062c141826f050205dc002894503f625d2002c18b030203a4141826f050205dc00381a902ae24cc0f180c114fa16142c085750b1a06b400281b103da07d44a34005854203ec53f8329000a011a0d8c93d03f625420d6c96f12ce250c58482510bfa252a0d4c1a9126a07ec49841a9835226640fd898e83530d044c681fb132d05de1d98177167e0f8a0bbc1710cea2eac0bb415f82be1a6c44d806d1b2a041c07741a783160ee40be419b800e36520c4c10315ae002c53b4181831601c41db817d944e1a6a0a4c791007a1e22083c1071596041c0a4417780da028c33c83e082df0adc3bb416b800e1b520b0ca851486142a041c0070df100b622a8399005a020c190413b8276001c0a9c03d059104ee00384e509322b4437e803d09921b52091c007059104860038a0c823f0b4469740f59686149c10740f3825e2fb428e82ca81db29345078ccb072503ae4e48330814f03c40c68616814303c46074091856e1e1a043c3a106e60f12042c2c116e101e61fb81a680d30e0466b405188fe089c41b4041953233b200bcad30a9d001e6198017000e196a01bc3c30ba9005e00b80070276048a00bc017006e04840038c330fda01043e380070a7e048c3ee85330832150c30985db01d22f145874041800e00dc619801700d21b0a01bc017006e01042178051000e1f743e887bb0fee1f1c187892e80a3010400b80370a5a112c212853f056a02442a780f301da119405087b900a2075c44785b9040202c40d9811f0bde0a8c2d64051856a11943dc853f09962b4c104805104162a4c0588161054a047a020c041006e005c00383db0ea220ac21380790a66150c074860b0b7e350c3e88c9b0f8d01e618d8845105e202c66f881a8083001c01b83db18661eec3fa87ed104202143ee87bb09961fcc1948a0716a22b4c3828a1308b61f9a01bc017006e03ac00b8037085e001c3614037800e005c01b8c3309de115404380d30f761fb43ee841700f2010421380f50a82075c26182930936029a07ac0070fba1fb43dd841709de03d419487f2808306c400b4037800e30cc3dd87ed0fba1fd41e18037084e0104042cc750f35010620b84cb0fe628441948a0f141100de0038c330fda1eec3ee83c30a7e00dc0eb8293010a05ac3674037800e30cc3dd87ed0786005c02087dd099626940a9803702d719dc3f3415390aa2124409885b002621720a8c0cf05b904ee61982bd0de5048e0038c330fed005e61980070e6100264068cb0800f001c0a980a5001205444f887d9001204ea003c15102a605ac0b780071ada001c00486f10bc6246400b87eb0246172a0b7c16b00121e7a0b5c0a502a7002461986c882a300246198736829f0fac5754043862218144494007800e364c3158d43000e002433040078012010c003842f0332165439440078012001c3ec813b8fca) (ReplayFast.packedGroup 6 0x1f405541cd839a001c0af41cf84ea004a0e6c1cd0316073a0acc3b902b1074e61c82d11a7e2c645dd801304de148c0b28c8b1165074607487df022e07ba0e7c2f504ea031a0e6c007007a0ae4351415f8572057a0e0c5510c4e258a000c001150506fe58a801282fb26e434d8d3e82f7092c12689a282e714140bd4153884605da073c5191aad025e04b83c881471194073409983c6020c15b800703c6031c00982d10eb102461688012809b0134104895900ff34fc373404d8412256469a8a75000e0bd40b98a1f013214c405685430c26176c23d83c301d1011e29f853d0c6e004a00ac7290c661a52009c5550106028c17882ef000e054c2a8853d018e0304135851f008e065403f801501220be40be804d002603a20a1c1430e1d028e0a9807f0106028c17882ef030627b45db41539782020a03fc0c70146020c0038d9105de2f044d980470182024403f85490aa2285c28f8555076e136c026849702a61c3c0d9c5c901d1054e0418c5302a501fe4d980c10106001c5e080a3186206cc1bc81830a2e2edc5958b5315b2155431e8501009a01fc1db89d90eba0d4c0a141b381062eec0924153800e0adc3924143800e0adc3c24125800e1d6415b86e680ff001c03f4015802a02b2023c125056e011a092c00702861b6a051c08302a6060c092819502ea028c2688083024a15542348a16824b001c6c840a3800e3644051800b0106109c0a98183032a05d40d9812508d21552092c3350cda2f84074812502a207ba0bac60d0c0e02c2051c551088a020c29e815302ea060c0ca8507174e002c2aa8469142e2f840748125021a06cc13d8aaf000e031c0dc80a3074a1b8a0d9c2ef010505d61bf855082a70bc4041413b81c20c4c04f411589920a0c0904097822a001c04b803d0572191208ac097000e0ae431c40fb88b628841f585370652105c1b64097812e197a05fcb43052e199a04bc64f05a22e3c30f4009818e078c04b8007007a03a40168009017e03ea004c007007a03a421180e30366027c01685330a86182c2f081530276180c08a88930652041c2058009015d02fe21185330a86184c2ed86110aba29cc1e1845d09fa13ec23d8249180e02fc0ba8598836703a4003803d09b200b20d8cb3f00160b6c2d041af89d62a3a0d5caa10485069e13c80828047008c14a8d3a824b0494665880083370ccc19a80210cfd065e558800702a61df20c0c2750e9505ae0608007007a04820afc723007a1c920a1c007057a1e0209ec02118362cb209cc17f0b8d04d65bb837c8253001c11d411d8a662d6208ac0070ed100260048624820f001c32040e1800e319a06dc0d502bd031e083816a8143114c05040c5888e050a05bc007108d02be00386a8815b066c38c409d800e296204cc0070db9025e003803d14b100be17c8587157d005600382b70f2100463d3800705721d5a005c01108c215540178015015a2fcc09688a708c2155404c8b210a4219240b48af3088610ec28b8d19013a0e146ae8b2b012e031400540ad802a11842aa8099164214843248169015a2bcc09a801f012f110c23085210876145c68c809d012e0e0c5958bf7117902b6230802f002a155431f8b210a4219240b48b69088610ec68c82e10b36034408c409d88c2110c1d7864c805f110c2308099013a19641ba802f0cba005404b8d19022a18fc59085550a4219245b381690c422d5404182e1051a255a04ec0151a32025c221809d1642148428b8382813b00bc00a8b211a32025c23084430a4210ec627842510fd00be00a80971a32045423084431642148428b8633087600bc1d78383165602741b4800b81321184221855504322bcc12c825f07be0a9c27f860f0015027668c83af01321184221865904320f7a034c87900a3242419e8900802b0054028813d030101462218461002a0384034854f016e1484028406988861184590852108761924034848919861032034c113002b001c034809d02c60264321846108862c84290843b0c92005417480af002a031c0c6840880d302740cb8163015a02bc1708b210a4219245b4844308c210ec5a885171796063411380db022e1224034818681b7036c243811c81b703a42658ac111d102b622184611642148421d8b5101322eb421680b10456166c31986470466045c07484cb01b5027623085548133066404e809908c22f5c68c80ad0022155433882d90e120f6406b80d1099601940ef81b9006a26ec34240ad88c2155468c809d0f2619c204ec09908c2261c22180af013a02b40cc8d19075e0f340d38138813311844c38443030204a40d5843b01320ebc31d4099888604a45d681af0132192c5864129830211845d68c3d02521954221822914c106be221864b148d02662218461130e06040d5843b06d2007c09a809913d106ae29083f509ba154a0c0c46108862c8a0b7cc5718ba224a099c1ab14f608f2026c007009a1c5a098c2c91321046e003863480ff05bc383404d856e1e3a005c20501050026005837709d6002c22380090a961474459400999b20b2400487368017002c1af844709d60134594835700de00242a5851d0d8231a410e880d1872142c1388082809b10e400a400b89d6111c2a5806f09d6111c28d851714a2002c0268c0a8017146c2238a510a2e01bc005804d99762032005c51b1956002422384eb0cc6))) (q (q (ReplayFast.packedGroup 6 0x6e40348a6910d206e4067815115520064033406980a6134c0018069000e03fa034c1b9000221a2029c0010a32145c25f8c8900a601a443c401f800214b400f4069819e018400788d480a7000401ac1f310f1007e18d83e910e1000604485470a8a00040698da5149a00d4669808d01020e4c1d887b91476007c296800f01ee000c3b580530a2e06141c780dd019a153a01ac0890a8a29342a3800101a636941c98a3b00e60234307806880030234296831b010e07ec465852d063603a4044808716fa355452685450a32136c04681fb068e0fa44898035000e000416440878a5a0c6c0448a4d01d202e448d842708de023c2418086811f023404480810a8a220c55d408d8112146428b808d1abe28ec5078021097e001c30c408d811229342a38545011a023c069408d811a0224526805301d214b418d8801084e11bc043c911122a021c480408d811229342a3852d0a8a134c267800302ce06e404680d30636019e03380e90a5a1ce43a0873d0e7e047439d4089817e022448484d3000606e44664089811202fc0748341122a134c00181b911a1022605f8d5f0132022205fc1e3011207ec46681e3011207ec074834111a2078c05f808980a603a4296805106360dc46b8838d01662252034c069183e078c074852d01ea022405c891b084e11f4243891f1186056c54f40b986922402044ca0f095a28ec00783b101ae151c2a281f50a0a2df43b5813d01a6022423780d703c6020405c80fb04de2cfc0c9869b15ce05a406c40fb81ae145c57a855081eb00a446540d9916e22d40bd88a50af622ba034c0d901d202fc44a8aa300d103660ff88d6819b11fc625408f9b4a0e4a046c4d311a203a41a083470696233406485470a5a15145268da5072623fc046808f084e003c5678bd88003109c0008bd8817f14146bf40bd81f2027a055c52d012300741f440818a3a33fc08d40198a8e151400c407f850a020a036c86b10e612c443d4037843613a403f8241036a00dc07a8071017d00de10d84e900fe09040da806d006d01fe0358081017e00de0958666803b00dc00e40658842054a02ec4ed19ba024a01bc007039a00dc032821501d2027c02e802d02d61f341898104806f00dc02b81cd025213643954057839a0172027c057002a145c4d5807f039a013c681807f009e073402e8289020d01fe29e8057002a147c04884e509b601fc22683d30aae0d6437d84cf13f628b203fc015001614f402b809109ca147c26d8b510a7e3394511807f028a030402780e907d20c6c19489cb14aa27dc25785bd190a02f40b78776812301fc29e80c1009e14fc0748a3f065202441f4831b14aa27d42e0819b0bca28044e8892d095e02f2048c057002a145c4d5407f802a002c0a2853d0182015c027852f0a2e212424985e90bbe2efc4d5881c80af015c03f853f00ca14f40608015009e03a451f8091073e02ac1e683d5141e19c43a380cd08fa1552066c413194902ae00a807f01220e7c226853d0a7e019402b8a3f01d20bcc0608b870a9a2b4c0cc80ab037204246c1405780fe005429e809107a613ac02b40918a7e0194074853d0182024400a800b028a013c29783e9150202f606c884880ff14f429f8015009e002c03281450182024429780e901c20c4c5404065839a0b22027c0150a7e00dc3bd82b70e16013c21787d8809f1d0c01bc1cd013d005600a801d839a002402e4015806e007428b83f90029007600e80371056145c00a84ed04f22fb435a86c900262fba021c013177500de29e80c10a5e051403280370a7a0304027807f017a03a4021881e817b14f4060807f092606cc027407f90a2013c01b81450a7a0304297845b00fe1fdc3d4811f0e9901fe38e809115d5013e01b81450a7a03043a8852f02ee208c027849310a9013e65e8bbc806f14f4060852f006e02f403f817710aa215c0278810817b0514032407f8a7a030401b809100fe14fc3bd878b0f1e013c3ba40918926125c42e407f828a14f406085150b8603a42e4883518ae214201bc0370a7a030403f8859109e217c048885280ff01fc27381450a7a03043a8853f0a5e147c672842701d2136c511835116a203ec19480cd13a6282c05e885481f7223442440cd865203ec53389d310a202f6257888480ff14f403f80c08123124c0d940378a7a030401b807f82ee20cc41a883b092617244034037828a14f4060852f006e01965448848806f14f4060806510aa14f4060806510a214f4060875108b600dc07440658bea03a2017c0910105007604180910249004e58c81cd05a231bc00e81990a46004c5278c8302fa0bdc234870510550076168818b033205940158b190a4622cc527846d026e00740df8224805700ac0ca853d0aa20b446cb8bdd093218340178984805700ac0ca81990996139402b81d714da0aca015c1e500fe02f46a1827509d200ac58a82d900ca03344b1836303ba078410181b5022210bc1ed831f03a104465a88158817b04440ca81830332001c0f281cd018201fc137815d05d60de4536863d0aaa147c17c84e3144602f40b8411180fe06640f281cd0222183c26283db06660742088c20b02220f6c05e898880ff004c16882d7138e073404c807e83af13945cc8c3305a2271c2be418f818202f41ed84d102e1037606e8ade8157113429f848d08ca0ff203ec18f14be) (ReplayFast.packedGroup 6 0x14b446c88cd11ae00140fb85ff035e23140328050802f000c00088f9120200140078a75010607dc26488dd024212c4481400f9a960036001800d021e00042a2800f0a12000c2858a8511a5003e00680030002003c07480051aa6042c08782f5007e23fa007c00d1afa000a006c00f1236005c074800f11560004478891d0322000c28e84d3000a132c0fb80ef1aa60ee447088ff054200fc006814909f2244a00bc00f0002000c2a2850902c2234a007c191000600042a2800f002e142400c8001000614b40748921115a23cc48a890904920e9c02284f901860ce4480831b022e0dc446181571b62025a00cc0d108fa291200bc00f032200042968545000a014c285400f8322000c00085470a32145c28e852d0a8a35bc1548ad3149a0ee4074847f08fa136c1c98acf0a16008400d8a75002e003c03182b10592206447e890309f20622007c0e90322000c28b84c10116003c0008a750a8a151c1c9851909b6000c28e852d00be03bc09181d5103202c447d84630261005e000803f11d5003e0038099018e020c05b86e30e2606a402540058006145c26981f701cd000e0c8800301d2005c00c834900520ee4002801f05522b4c19884c90042003c0de88ca805300a400b80e900320d0c1a4834b000600d41e989048053352c00b4019802e000c00c802907a6352a014c01701d20644001852d063621c419d881910e62b4c5268167032d005e00b804910ed005e29680170052012447f82fd08e6234a024c191000600042a28d6f08fa142a014c01701d206441dc80030a8e14b42a280ab107a145c0e0803e802f03a40c8800309ee000400b8035068e00a419e890511da036c45d890b049207aa01ac0e90a5a0c6c0268191000613dc000803511d6036c23e8ced1172032c481888904922ae200bc0e9002e0154000833d11da000c485824909ee0264000833d11da00a4024405581d201342968191006a014e23e8426802f0dc40298019071a222c05981e3002e2332029c003000206bc29685450a8e20f40748341084e244c48d8003123a0f5c0c883b30a2e1474296801d038205cc2a887530df211dc26488e100a312c4060404d81360d241a188f8809302ec133403f8a5a04ea01ac8f911fa0d044384019800600160008d76800703a401a801900020804296804d000a21c4560831b0006151c2a28473007e008417f860f07321c840d08860800b000c026887500920004296887b09f2001c0c4800515060c4c0718840809b012401a81e30032000c02888df048e013447e8d55067a244c4828915099612b447e80290002359c2a385190a8a146c00380550ac216240e582a1115229345b4810d121a0e4c26d844105ea04c2026c00300a214b418d8ac1009a11cc01f80210c1e1c8407e88a080a30d041a583470092000c000804d00a223fc48184f903120bd4089889c80a314b418d8ac108e600fc43e80210c1e1c8443f889e809b00d400c804c8093000c000852d11de21bc0748347068223ac476887d119100d600080610132014401a801900060124029805909a6245202cc0011ace15140dc8223033e12b402c805b0ac215a42c48559038e098c12288da80b3134c6ac40518006000403381a5037a00fc02888ef10de23ac1a380e880a3016400c805303ce014202cc067036e000c0d281bd007e02b4034805910ea13e443d40598a8a151c1ce852d00b211c447e405989f2240c02c85630ade01dc44b4069800223bc437888711d6055402c406780020124030c4d311e5014e269887880a3134c471404980320124056800311a213e446c4049809221a40f388c48093000446440358032000c00084cd10f223cc48a88e303ce02b427c8920803300d402484cd1716235c000854503460062024c001009200d4265820a8093001c0d180350a2e15b201ac04900a2012400180350976014a01ac0010006359c0248035122a24840f1824909f209942cb88d70aca356402d405383e203a46ba88d080a321e40f888688093014401a800309762454024892080a3146428b8cce809313e404c80ac806b000c00088f311de21bc25d88ed068203a2001c0030092235c26980010996253c01a80e88093012407480010a2e14b417a818901c2027c0298a6b00a20272029c5171789014623e854e809b0004100403590d223341a188d2803f0ec40748ac50171006611181b880070eec001801910e2007c19383b1001a03a429680e1013e12ac2f385a901f20d3200fc0e90a32145c37580508033006401f8d490a32145c3758878803314b418d803f1a92026428c851706e20e3405986eb1129005e01f80010a5a15140dc85a3037a0c8c1c681aa8007000c0dc80010a32145c00380990106031c4ca871309a6013425f816a800714b4001800105ea0bbc0b180d5000e35a400b81f10346097c0f08c89076202c200bc0010a32145c104800d07621baa006c00114ea1d6a001c0e11096027a000c0010006005c26788791242033c030800d001e095c19988e3121212c406380c0802f000400b81f50069005e0018517002e00640ff80031212248447184b1024205ac0c040198006000428c8545003e006426d8a4d00da21e408a84ca803f000c00085470a8a030400f80ed00d9000e0008053000607ec0ff88688033001c164827502bd000e02980010a2e15146af84d30006)) (q (ReplayFast.packedGroup 6 0x64168800900060b8c1708025000200bc007800b002a00340a6806d0d6100360358a568007002400c82d1004a0004016802f001e002c001801b004e0034038802307ca0072017c051010a0d4c0c4809d013e0c542f985af0bba3032016c01905a201440128495009200a6016808506a60fac02d809d0a761b9200cc019002e010a00cc0170052084c6378025005e003c00582c70a52000c00a8019016201ec358814c805f15540288459092a016c042802d06a614ec0a74029992e0b12012c013006e00ba00dc00f0016006a010c41701d1000e21e8002803710fc001401988d6000a00ac4690005003e0978002801b0fcc001400b8892000a000c00d0002002c00c8139001d0036006805880030034345800d001e002c0bf81d30002010a006c4ed0016008400a800f001a2be43a2802f09da002c13c801b0a150086007800d0aa1006e0208554801f018400c80548017003c00d800b0032003c042401b80be002e00583710042013c660802509ca006c23c855106ce00641688032804b008402780510016000c009849506a601942a784590856173c2ee875480432a2c2768059004233042a88671012a24fa010ca8b09ca03a429e80730016000c009835300a20dec1dd82fa803713941b8800b0532013c2a781bb00a601fc250400d801a0064301803e801b008400c84ed001a069c11e400d8042003400d801905c60b8416f8015007e2b6c276802501e60174081804d04f206f401d80310231009614b81c48043009413c8020804b006c16180250b6a00a2012c025057e0b0c12e806f001a006c276804b035a2bfc1718745063600540498591084e032c01a894c809700645e3803e804b086c0098051092a03a41068019000602145d283110be2177425440218032020a006c04b09da0094006802109422892010c04b05c613b4012802104da0afc491850a80970b8c03b8adb0cf5006e00d804b04f200ba03bccc113ce013a025c01b02c60064072401b89da006c2854029803200fa00dc1630032006c06a819d173e13b43018029002a08fc12e8092803713b400d850a803309f453a827d150609f4276850b1a6a0844653807709da01e400c8457176209f426789b3186605d4168837f0c0e04cc065804b098e18c411f407984fa13b42858007093e01cc58a823502c6245c64c8077176213b400c826d016220341d8810101220c6c5118751084e27cc4e784b113fd01de1e5827d09da142c03b83c709da28740208bdd099e34ca03bcc530c0609f42768235032a006450e826d020228cc0158acc809330ec001400980120122028c00900a101d6004812480e70024060406d80121982034c0090d29019e00486b480cb00240a2406380121e92030c0090f3d017e004874080b700243b7405980121cda02bc0090f4501560048728808f00243d7404580121d6201fc0090d9100f600486e6803b15dc2fb8ae08027002436880090f5a00243fe8cbf0026007400485c702821ff2009c0090b8e1124097803d008a1ff4009813f029900760048051007e009401e87fd003a13c201fc00900aa00fc1db85c7076607241dc87fd0ca62c64023853d031d015600485c7000600f441487fd0026049c57b883f02da304201fc0090b8e00f43fe801305a22c5c5f78c43002a08bc57b4027825a000a004c007001100763b98653002e007404c8470803b1dcc00b831b0ca6064c227846f007e134c4d381790b0615bc00e8d0512fa02d403a8027137a17144b2401d803a26f2024c0510132015402b84050ee6005c0248941081e1c1c38b870b07161c3202bc05500ae27c404f4057889e0154010818900a2026402b840f005a03a4189800d010a31c41df8c8f0b82169c2d88135069d015e02a8007089e00840c686a7002e12443b28187185101560c6805517761cda02ac05100aa0a7c04f802d06aa03a202acb8d031a113c5438b3f0016015402b81b080a3038402887a880ab1804287804f08ca119c68d807d016101460288055008501463d482d100b2014400981cf17dd01663d48059023e2174168885f00061b3c01e8993104a004c3c58bef04ea1c4c25a89b3018101663a6827d0f520b445f7801314ca013c2a840578192037a02ac055134a001202ac03d0cfa001c3c582b70e2605f400280c503a5014e23380a280030004185405180020fe2026c00100f1012e00080ea8093000466d404580022fb201fc001183100f6000856680730004523403580020c22019c00114b500a60008146804b00046684021800225c200fc0011469007600086148037000424240198002152a004c01d01c603c402b800901c60734164844f084a16dc053818d01422e344f888a30a4a0e2401c8aa30296138429c848f044210da00bc0011919000e0018007015e0ae401e87828007000c3a480af0ca6050a007c001065900360008a2e800b013c58c40038d9a001c15c869e800303a40068003000214b42a280170a1600640078033153a0014484833f1229006600b80e9001a103c2a3803f152e352a007c0010a8a005c28588fd120623ac00784f914ea062200bc0e9001a14b405e80170762000c06880070a2e35a44c2401781d20034000852d0032005c01f8a750ea1006600180d10a32145c29680190116290425f8025003a030200cc003147a14b418d803301a203a400680030002) (q (ReplayFast.packedGroup 3 0x32001c0050006019a002c0050015000e0008017001900060008003008600fa001c0090003015400180610006000421780748003001c00180570002011c009801100ce003c039849709e6000402380a50ca601140e1803c801f14f400380130006015c00080470022018c0288b9b0bc200843cc40038086000c01f4007802a13a4003800e802b0184015823500e9003e08f803e801b01540048068801700fc03080098006325402c40078006171c02c801f00562eea001c007002e002c0018a8d00320b440048051004a1254014800e8007002c004800300320b440128051001a12540148014801b02a417086b08017) (ReplayFast.packedGroup 0 0x400184510072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18509 : (runProg 6 (evenMask 217) (s18509,get4 s18509 0) p18509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h46 h52 h54 h64 h76 h90 h94 h100 h107 h114 h119 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u25 := (R u30 (R u28 (R u26 Z1289 26) 28) 30)
  have u18 := (R u30 (R u28 (R u26 Z1299 26) 28) 30)
  have u10 := (R u30 (R u28 (R u26 Z1300 26) 28) 30)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18509 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5661 u100 100) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1017 u92 92),(R (R Z7817 u52 52) u119 119),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2183,Z3833⟩,⟨⟨Z290,(R Z6046 u18 18),Z290,Z290⟩,Z1225,Z2489,(R Z4906 u14 14)⟩,⟨⟨(R u76 Z525 76),(R Z6622 u52 52),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u65 Z1694 65),Z2917,(R (R Z5136 u100 100) u124 124)⟩,⟨⟨Z788,(R Z7032 u52 52),Z788,Z788⟩,Z1952,Z3469,(R (R Z5479 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5732 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1067,Z2256,Z4130⟩,⟨⟨(R u71 Z325 71),(R Z6150 u10 10),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u28 Z1349 28),(R u121 Z2551 121),(R Z4959 u14 14)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z6710 u52 52) u119 119),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,(R (R Z1762 u100 100) u114 114),(R u121 Z2956 121),(R Z5214 u22 22)⟩,⟨⟨(R u1 Z823 1),(R Z7406 u18 18),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1981 7),Z3642,(R (R (R Z5530 u29 29) u100 100) u124 124)⟩⟩,⟨⟨⟨Z87,(R Z5786 u124 124),Z87,Z87⟩,(R Z1127 u94 94),(R Z2346 u125 125),Z4338⟩,⟨⟨(R u7 Z343 7),Z6338,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1485,(R Z2662 u119 119),(R (R Z4984 u14 14) u32 32)⟩,⟨⟨Z682,(R Z6798 u18 18),Z682,Z682⟩,Z1825,(R u121 Z3059 121),(R (R Z5266 u22 22) u124 124)⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z7559 u18 18) u52 52),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,Z2044,Z3712,(R (R (R Z5596 u32 32) u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5958 u10 10),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1182,(R u127 Z2430 127),(R (R Z4464 u32 32) u124 124)⟩,⟨⟨(R u65 Z422 65),Z6434,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u127 Z1594 127),(R Z2770 u125 125),Z5099⟩,⟨⟨(R u71 Z736 71),Z6858,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1908,Z3351,(R (R Z5434 u32 32) u107 107)⟩,⟨⟨Z969,(R Z7680 u52 52),Z969,Z969⟩,Z2080,Z3776,(R (R Z5621 u32 32) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5673 u100 100) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1021 u92 92),(R Z7828 u52 52),(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2198,Z3858⟩,⟨⟨Z294,Z6070,Z294,Z294⟩,Z1229,(R Z2501 u128 128),(R (R (R Z4923 u14 14) u22 22) u29 29)⟩,⟨⟨(R u76 Z576 76),(R Z6646 u52 52),(R u76 Z576 76),(R u76 Z576 76)⟩,(R u65 Z1701 65),(R (R Z2926 u119 119) u128 128),(R Z5151 u114 114)⟩,⟨⟨(R u76 Z795 76),(R (R Z7165 u10 10) u52 52),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1957,Z3498,(R Z5496 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5748 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1075,Z2295,(R Z4182 u124 124)⟩,⟨⟨(R u71 Z329 71),Z6214,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1386,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R Z4969 u14 14) u29 29)⟩,⟨⟨Z629,Z6727,Z629,Z629⟩,Z1773,(R u121 Z2963 121),(R (R (R Z5233 u22 22) u29 29) u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z7472 u52 52),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1993 7),Z3658,(R (R (R Z5575 u29 29) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1139 7),(R u126 Z2384 126),Z4358⟩,⟨⟨(R u71 Z363 71),(R Z6358 u18 18),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1497 u94 94) u125 125),Z2699,(R (R (R Z4989 u14 14) u32 32) u124 124)⟩,⟨⟨(R Z699 u94 94),Z6810,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1833,(R u126 Z3207 126),(R (R Z5290 u22 22) u124 124)⟩,⟨⟨Z941,(R Z7603 u52 52),Z941,Z941⟩,Z2054,Z3722,(R Z5603 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5974 u18 18),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1209,(R u127 Z2441 127),(R Z4554 u107 107)⟩,⟨⟨Z436,(R Z6486 u52 52),Z436,Z436⟩,Z1600,(R u126 Z2807 126),(R (R Z5115 u32 32) u100 100)⟩,⟨⟨(R u71 Z745 71),Z6864,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1920,Z3357,(R Z5438 u32 32)⟩,⟨⟨(R u28 Z978 28),Z7723,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u57 Z2089 57),Z3784,(R Z5627 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5691 u100 100) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1050,(R Z7844 u52 52),Z1050,Z1050⟩,Z2243,Z3862⟩,⟨⟨(R u7 Z304 7),Z6086,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u121 Z1276 121),(R Z2506 u128 128),(R (R Z4930 u14 14) u22 22)⟩,⟨⟨(R u76 Z583 76),(R Z6666 u52 52),(R u76 Z583 76),(R u76 Z583 76)⟩,Z1724,(R u57 Z2940 57),(R Z5176 u124 124)⟩,⟨⟨Z799,(R Z7225 u52 52),Z799,Z799⟩,Z1969,Z3505,(R Z5506 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5757 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1108,Z2325,(R (R Z4246 u22 22) u124 124)⟩,⟨⟨(R u71 Z333 71),(R Z6238 u18 18),(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1391 u92 92),Z2632,(R (R Z4975 u14 14) u29 29)⟩,⟨⟨Z641,(R Z6750 u18 18),Z641,Z641⟩,(R (R Z1813 u100 100) u107 107),(R u57 Z3020 57),(R (R (R Z5241 u22 22) u32 32) u114 114)⟩,⟨⟨Z859,(R Z7490 u18 18),Z859,Z859⟩,(R u71 Z2010 71),Z3675,(R (R Z5587 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5826 u114 114) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1148 7),(R u126 Z2391 126),(R (R Z4416 u29 29) u124 124)⟩,⟨⟨(R u71 Z367 71),(R Z6382 u18 18),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u127 Z1583 127),(R (R Z2717 u100 100) u124 124),(R (R Z5052 u14 14) u124 124)⟩,⟨⟨(R Z704 u94 94),(R Z6816 u52 52),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1871,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R Z5418 u29 29) u32 32)⟩,⟨⟨Z947,(R Z7610 u52 52),Z947,Z947⟩,Z2064,Z3739,(R (R Z5611 u32 32) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5998,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1215,Z2459,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u76 Z479 76),Z6518,(R u76 Z479 76),(R u76 Z479 76)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2821 u114 114),(R Z5120 u32 32)⟩,⟨⟨(R u71 Z751 71),Z6869,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1924,Z3375,(R Z5444 u100 100)⟩,⟨⟨Z1000,Z7798,Z1000,Z1000⟩,(R u121 Z2119 121),Z3805,(R (R Z5636 u32 32) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5715 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1056,Z2248,Z3875⟩,⟨⟨(R u71 Z320 71),(R Z6110 u10 10),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1282 u90 90),(R u121 Z2544 121),(R (R Z4953 u14 14) u32 32)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z6690,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,Z1756,(R u121 Z2951 121),(R Z5190 u124 124)⟩,⟨⟨(R u76 Z803 76),(R Z7285 u52 52),(R u76 Z803 76),(R u76 Z803 76)⟩,Z1974,Z3548,(R (R Z5514 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5772 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1121,Z2336,(R Z4319 u32 32)⟩,⟨⟨(R u7 Z339 7),Z6318,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u28 (R u26 Z1398 26) 28),Z2647,(R (R Z4980 u14 14) u32 32)⟩,⟨⟨Z649,Z6789,Z649,Z649⟩,Z1819,(R u57 Z3033 57),(R Z5258 u22 22)⟩,⟨⟨(R (R Z912 u90 90) u114 114),(R (R Z7499 u18 18) u52 52),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,(R u71 Z2021 71),Z3691,(R (R Z5591 u32 32) u100 100)⟩⟩,⟨⟨⟨Z164,(R Z5850 u124 124),Z164,Z164⟩,(R u71 Z1163 71),Z2401,(R Z4442 u32 32)⟩,⟨⟨Z386,(R (R Z6398 u18 18) u119 119),Z386,Z386⟩,(R u127 Z1588 127),(R (R Z2744 u54 54) u61 61),Z5092⟩,⟨⟨(R u7 Z713 7),(R Z6837 u52 52),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1900,Z3326,(R (R Z5429 u29 29) u124 124)⟩,⟨⟨Z958,(R Z7621 u52 52),Z958,Z958⟩,Z2076,Z3760,(R (R Z5615 u32 32) u124 124)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z6022 u52 52),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,Z1221,(R (R Z2477 u46 46) u64 64),(R Z4682 u114 114)⟩,⟨⟨(R Z514 u12 12),Z6602,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u1 Z1666 1),Z2888,(R (R Z5125 u32 32) u124 124)⟩,⟨⟨(R (R (R Z781 u12 12) u14 14) u32 32),(R Z6955 u18 18),(R (R (R Z781 u12 12) u14 14) u32 32),(R (R (R Z781 u12 12) u14 14) u32 32)⟩,Z1937,Z3425,Z5466⟩,⟨⟨Z1008,Z7808,Z1008,Z1008⟩,(R (R Z2157 u46 46) u58 58),Z3827,(R Z5643 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5663 u100 100) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1018 u92 92),(R Z7821 u52 52),(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2185,Z3837⟩,⟨⟨Z291,Z6050,Z291,Z291⟩,Z1226,Z2491,(R (R Z4907 u14 14) u29 29)⟩,⟨⟨(R Z545 u107 107),(R Z6626 u119 119),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u65 Z1695 65),Z2920,Z5138⟩,⟨⟨(R u76 Z790 76),(R Z7145 u10 10),(R u76 Z790 76),(R u76 Z790 76)⟩,Z1953,Z3470,(R Z5482 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5736 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1070,Z2259,(R Z4140 u32 32)⟩,⟨⟨(R u71 Z326 71),(R Z6154 u10 10),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1379,(R Z2556 u114 114),(R (R Z4960 u14 14) u114 114)⟩,⟨⟨Z599,Z6723,Z599,Z599⟩,(R Z1763 u114 114),(R u121 Z2957 121),(R (R Z5216 u22 22) u114 114)⟩,⟨⟨(R u65 Z840 65),(R Z7422 u119 119),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1984 7),Z3645,(R (R Z5540 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5794 u107 107) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1128 u94 94),(R u126 Z2377 126),Z4342⟩,⟨⟨(R u7 Z344 7),(R Z6342 u52 52),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1487,Z2663,(R (R (R Z4985 u14 14) u32 32) u114 114)⟩,⟨⟨Z683,(R Z6799 u18 18),Z683,Z683⟩,Z1827,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5275 u22 22) u124 124)⟩,⟨⟨Z926,(R (R Z7562 u18 18) u52 52),Z926,Z926⟩,Z2047,Z3713,(R Z5598 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5962,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1203 u22 22) u32 32),Z2431,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u65 Z424 65),(R Z6442 u52 52),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u127 Z1595 127),(R (R Z2771 u119 119) u125 125),(R Z5100 u124 124)⟩,⟨⟨(R u71 Z739 71),Z6859,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1909,Z3352,(R Z5435 u32 32)⟩,⟨⟨Z970,(R Z7683 u52 52),Z970,Z970⟩,(R Z2081 u100 100),Z3778,(R (R Z5622 u32 32) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1022 u92 92),(R Z7829 u119 119),(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2210,Z3859⟩,⟨⟨Z295,Z6074,Z295,Z295⟩,Z1231,(R Z2503 u128 128),(R (R (R Z4924 u14 14) u22 22) u32 32)⟩,⟨⟨(R u76 Z577 76),(R Z6650 u119 119),(R u76 Z577 76),(R u76 Z577 76)⟩,(R u65 Z1703 65),(R (R Z2928 u119 119) u128 128),(R Z5155 u124 124)⟩,⟨⟨(R u76 Z796 76),(R Z7207 u18 18),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1959,Z3500,(R (R Z5497 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5750 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1103,(R (R Z2316 u46 46) u61 61),(R (R Z4200 u22 22) u29 29)⟩,⟨⟨(R u71 Z330 71),Z6218,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1388 u92 92),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R (R Z4971 u14 14) u29 29)⟩,⟨⟨Z631,(R Z6740 u10 10),Z631,Z631⟩,Z1787,(R (R u121 Z2964 121) u125 125),(R (R (R Z5235 u22 22) u32 32) u100 100)⟩,⟨⟨(R u65 Z849 65),Z7479,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1996 7),Z3663,(R (R Z5579 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5807 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1141 7),(R u126 Z2386 126),(R Z4362 u124 124)⟩,⟨⟨(R u71 Z364 71),(R Z6370 u18 18),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1498 u94 94) u125 125),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z5000 u14 14) u100 100) u124 124)⟩,⟨⟨(R Z701 u94 94),Z6811,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1836,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z5298 u22 22) u114 114)⟩,⟨⟨Z942,Z7605,Z942,Z942⟩,Z2055,Z3733,(R (R Z5606 u32 32) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5978,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1210,(R u127 Z2443 127),Z4562⟩,⟨⟨(R u76 Z467 76),Z6502,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1640,(R u126 Z2812 126),(R Z5116 u32 32)⟩,⟨⟨(R u71 Z746 71),Z6865,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1921,Z3359,(R Z5439 u32 32)⟩,⟨⟨(R u28 Z987 28),Z7772,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u57 Z2095 57),Z3786,(R (R Z5630 u32 32) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1051,(R Z7846 u52 52),Z1051,Z1051⟩,Z2244,Z3863⟩,⟨⟨(R u7 Z317 7),Z6090,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z1277 121),(R u57 Z2509 57),(R (R (R Z4931 u14 14) u22 22) u114 114)⟩,⟨⟨(R u76 Z585 76),Z6674,(R u76 Z585 76),(R u76 Z585 76)⟩,Z1726,(R u57 Z2945 57),(R (R Z5181 u114 114) u124 124)⟩,⟨⟨Z800,(R Z7263 u52 52),Z800,Z800⟩,Z1971,Z3517,(R (R (R Z5509 u29 29) u32 32) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5759 u107 107) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1112,Z2330,(R Z4314 u29 29)⟩,⟨⟨(R u7 Z335 7),(R Z6294 u18 18),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1392 u92 92),(R Z2634 u52 52),(R (R Z4976 u14 14) u29 29)⟩,⟨⟨Z644,Z6757,Z644,Z644⟩,(R (R Z1815 u100 100) u107 107),(R u57 Z3021 57),(R (R Z5242 u22 22) u32 32)⟩,⟨⟨Z891,(R Z7493 u18 18),Z891,Z891⟩,(R u71 Z2012 71),Z3677,(R (R Z5588 u32 32) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5835 u124 124),Z141,Z141⟩,(R u7 Z1149 7),(R u126 Z2393 126),(R Z4430 u32 32)⟩,⟨⟨(R u71 Z368 71),(R Z6386 u18 18),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1584,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R Z5059 u22 22) u29 29)⟩,⟨⟨Z705,Z6831,Z705,Z705⟩,Z1879,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z5419 u29 29) u100 100)⟩,⟨⟨Z948,Z7614,Z948,Z948⟩,Z2070,Z3756,(R Z5612 u32 32)⟩⟩,⟨⟨⟨Z247,Z6002,Z247,Z247⟩,Z1217,Z2463,(R Z4626 u114 114)⟩,⟨⟨(R u76 Z481 76),(R Z6526 u52 52),(R u76 Z481 76),(R u76 Z481 76)⟩,(R (R Z1656 u94 94) u128 128),Z2826,(R (R Z5121 u32 32) u114 114)⟩,⟨⟨Z758,Z6874,Z758,Z758⟩,Z1925,Z3382,(R Z5447 u100 100)⟩,⟨⟨Z1002,Z7799,Z1002,Z1002⟩,(R u121 Z2126 121),Z3823,(R (R Z5638 u32 32) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5719 u107 107) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1058,Z2250,Z3881⟩,⟨⟨(R u71 Z321 71),(R (R Z6114 u10 10) u18 18),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1341,(R u121 Z2547 121),(R (R Z4954 u14 14) u100 100)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z6694 u52 52),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R (R Z1759 u100 100) u114 114),(R u121 Z2952 121),(R (R Z5208 u22 22) u29 29)⟩,⟨⟨Z804,(R Z7288 u52 52),Z804,Z804⟩,Z1975,Z3550,(R (R (R Z5515 u29 29) u32 32) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5777 u114 114) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1123 u94 94),(R Z2342 u125 125),(R Z4322 u100 100)⟩,⟨⟨(R u7 Z340 7),Z6322,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u28 Z1403 28),Z2649,(R (R Z4981 u14 14) u32 32)⟩,⟨⟨Z651,(R Z6791 u52 52),Z651,Z651⟩,Z1820,(R u57 Z3034 57),(R (R Z5259 u22 22) u107 107)⟩,⟨⟨(R Z913 u114 114),(R (R Z7520 u18 18) u52 52),(R Z913 u114 114),(R Z913 u114 114)⟩,Z2030,Z3696,(R (R (R Z5592 u32 32) u100 100) u114 114)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5855 u114 114) u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,(R u71 Z1167 71),Z2402,(R (R Z4448 u32 32) u114 114)⟩,⟨⟨(R u1 Z398 1),Z6402,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u127 Z1589 127),(R (R Z2766 u119 119) u125 125),(R Z5093 u107 107)⟩,⟨⟨(R u7 Z714 7),Z6852,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1902,Z3328,(R (R Z5431 u32 32) u100 100)⟩,⟨⟨Z964,Z7623,Z964,Z964⟩,(R Z2077 u100 100),Z3762,(R (R Z5618 u32 32) u107 107)⟩⟩,⟨⟨⟨Z287,(R Z6026 u119 119),Z287,Z287⟩,Z1222,(R (R Z2480 u46 46) u64 64),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R Z518 u12 12),Z6606,(R Z518 u12 12),(R Z518 u12 12)⟩,(R u1 Z1672 1),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5127 u100 100)⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u32 32),Z7012,(R (R (R Z784 u12 12) u14 14) u32 32),(R (R (R Z784 u12 12) u14 14) u32 32)⟩,(R (R Z1945 u46 46) u54 54),Z3427,(R Z5471 u124 124)⟩,⟨⟨Z1009,(R Z7810 u52 52),Z1009,Z1009⟩,(R (R (R Z2159 u10 10) u46 46) u58 58),Z3828,(R (R Z5645 u32 32) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5665 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1019,Z7823,Z1019,Z1019⟩,Z2187,Z3840⟩,⟨⟨Z292,Z6054,Z292,Z292⟩,Z1227,Z2495,(R (R Z4919 u14 14) u124 124)⟩,⟨⟨(R u76 Z573 76),Z6634,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u65 Z1698 65),Z2923,(R Z5142 u114 114)⟩,⟨⟨(R u76 Z791 76),(R Z7147 u10 10),(R u76 Z791 76),(R u76 Z791 76)⟩,Z1954,Z3471,(R Z5486 u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z5741 u114 114) u124 124),Z35,Z35⟩,Z1072,(R u76 Z2281 76),Z4150⟩,⟨⟨(R u71 Z327 71),Z6174,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1381,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z4966 u14 14) u29 29) u32 32)⟩,⟨⟨(R Z625 u29 29),Z6725,(R Z625 u29 29),(R Z625 u29 29)⟩,(R (R Z1764 u100 100) u114 114),(R u121 Z2961 121),(R (R Z5220 u22 22) u124 124)⟩,⟨⟨(R u65 Z843 65),Z7464,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1986 7),Z3649,(R (R (R Z5557 u29 29) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5796 u107 107) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1132 7),(R u126 Z2380 126),(R Z4347 u114 114)⟩,⟨⟨(R u71 Z361 71),(R Z6350 u18 18),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1495 u94 94) u125 125),(R Z2664 u119 119),(R (R Z4986 u14 14) u32 32)⟩,⟨⟨Z687,(R Z6801 u18 18),Z687,Z687⟩,Z1829,(R u126 Z3204 126),(R (R Z5278 u22 22) u107 107)⟩,⟨⟨Z938,Z7583,Z938,Z938⟩,Z2052,Z3716,(R (R Z5599 u32 32) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5966,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1205 u22 22),(R u127 Z2435 127),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u65 Z430 65),Z6462,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u127 Z1597 127),(R u126 Z2800 126),(R (R Z5102 u29 29) u32 32)⟩,⟨⟨(R u71 Z740 71),(R Z6861 u52 52),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1911,Z3353,(R Z5436 u32 32)⟩,⟨⟨(R u28 Z975 28),Z7707,(R u28 Z975 28),(R u28 Z975 28)⟩,(R Z2082 u100 100),Z3780,(R (R (R Z5623 u32 32) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z7835 u52 52),Z1023,Z1023⟩,Z2213,Z3860⟩,⟨⟨Z296,Z6078,Z296,Z296⟩,Z1232,(R Z2504 u128 128),(R (R (R Z4925 u14 14) u22 22) u100 100)⟩,⟨⟨(R u76 Z579 76),Z6654,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1712,(R (R Z2929 u119 119) u128 128),(R (R Z5163 u107 107) u124 124)⟩,⟨⟨(R u76 Z797 76),(R Z7208 u18 18),(R u76 Z797 76),(R u76 Z797 76)⟩,Z1963,Z3501,(R Z5501 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5754 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1105,(R (R Z2318 u46 46) u61 61),(R (R Z4204 u22 22) u32 32)⟩,⟨⟨(R u71 Z331 71),(R Z6226 u52 52),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1389 u92 92),Z2613,(R (R Z4972 u14 14) u29 29)⟩,⟨⟨Z632,(R Z6741 u10 10),Z632,Z632⟩,Z1788,(R u126 (R u121 Z2997 121) 126),(R (R Z5237 u22 22) u32 32)⟩,⟨⟨(R u65 Z854 65),(R Z7481 u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1997 7),Z3668,(R (R Z5582 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5812 u107 107) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1145 7),(R u126 Z2388 126),(R (R Z4370 u29 29) u32 32)⟩,⟨⟨(R u71 Z365 71),(R Z6374 u18 18),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1578 u32 32) u63 63),(R (R Z2714 u114 114) u124 124),(R (R Z5034 u14 14) u124 124)⟩,⟨⟨(R Z702 u94 94),Z6813,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1839 u52 52),(R u127 Z3256 127),(R (R (R Z5301 u22 22) u114 114) u124 124)⟩,⟨⟨Z943,Z7607,Z943,Z943⟩,Z2058,Z3735,(R (R Z5608 u32 32) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5982,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1212,(R Z2449 u107 107),(R Z4582 u124 124)⟩,⟨⟨(R u76 Z470 76),Z6506,(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R Z1653 u92 92) u94 94),(R u126 Z2813 126),(R Z5117 u32 32)⟩,⟨⟨(R u71 Z748 71),(R Z6867 u52 52),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1922,Z3372,(R Z5440 u32 32)⟩,⟨⟨Z997,Z7787,Z997,Z997⟩,(R u121 Z2115 121),Z3787,(R (R Z5632 u32 32) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5698 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1053,(R (R Z7848 u52 52) u119 119),Z1053,Z1053⟩,Z2245,Z3866⟩,⟨⟨(R u71 Z318 71),(R Z6094 u52 52),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u121 Z1279 121),(R u57 Z2512 57),(R (R (R Z4935 u14 14) u22 22) u124 124)⟩,⟨⟨(R u76 Z587 76),(R Z6682 u52 52),(R u76 Z587 76),(R u76 Z587 76)⟩,Z1729,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z5185 u124 124)⟩,⟨⟨(R u76 Z801 76),Z7275,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1972,Z3545,(R (R Z5510 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5766 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1114,Z2332,(R Z4316 u29 29)⟩,⟨⟨(R u7 Z336 7),Z6298,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1393,(R Z2635 u52 52),(R (R (R Z4977 u14 14) u29 29) u124 124)⟩,⟨⟨Z646,(R Z6762 u52 52),Z646,Z646⟩,(R (R Z1816 u100 100) u107 107),(R u57 Z3022 57),(R (R Z5243 u22 22) u32 32)⟩,⟨⟨Z902,(R Z7494 u18 18),Z902,Z902⟩,(R u71 Z2016 71),Z3689,(R (R (R Z5589 u32 32) u100 100) u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5841 u114 114) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u71 Z1158 71),(R u126 Z2394 126),(R (R Z4434 u32 32) u107 107)⟩,⟨⟨(R u71 Z369 71),(R Z6390 u18 18),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1585,Z2735,(R Z5089 u32 32)⟩,⟨⟨(R u7 Z707 7),Z6834,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1894,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R Z5422 u29 29) u107 107)⟩,⟨⟨Z950,Z7615,Z950,Z950⟩,Z2071,Z3758,(R Z5613 u32 32)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),Z6010,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,Z1219,Z2472,(R Z4642 u124 124)⟩,⟨⟨Z484,Z6586,Z484,Z484⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2848,(R Z5122 u32 32)⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R Z6876 u52 52),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,Z1928,Z3386,(R (R Z5452 u100 100) u124 124)⟩,⟨⟨Z1003,(R Z7801 u52 52),Z1003,Z1003⟩,(R u121 Z2128 121),Z3824,(R (R Z5640 u32 32) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5723 u107 107) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1060,Z2253,(R (R Z4114 u14 14) u124 124)⟩,⟨⟨(R u71 Z322 71),(R Z6138 u10 10),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u28 Z1346 28),(R u121 Z2548 121),(R Z4955 u14 14)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z6698 u119 119),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R Z1760 u100 100),(R u121 Z2953 121),(R (R Z5209 u22 22) u32 32)⟩,⟨⟨Z808,(R Z7393 u52 52),Z808,Z808⟩,Z1976,Z3610,(R (R Z5518 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5779,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1124 u94 94),(R Z2344 u125 125),Z4330⟩,⟨⟨(R u7 Z341 7),Z6330,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u28 (R u26 Z1409 26) 28),(R Z2660 u119 119),(R (R (R Z4982 u14 14) u32 32) u107 107)⟩,⟨⟨Z679,(R Z6793 u18 18),Z679,Z679⟩,Z1822,(R u127 (R u121 Z3055 121) 127),(R (R Z5262 u22 22) u114 114)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z7544 u18 18) u52 52),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z2041,Z3707,(R (R Z5593 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5858 u114 114) u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u71 Z1169 71),Z2408,(R (R Z4462 u32 32) u124 124)⟩,⟨⟨(R u65 Z415 65),Z6418,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1591,(R (R Z2767 u119 119) u125 125),Z5095⟩,⟨⟨(R u7 Z716 7),Z6856,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1903,Z3335,(R Z5432 u32 32)⟩,⟨⟨Z966,(R Z7625 u52 52),Z966,Z966⟩,(R Z2078 u100 100),Z3763,(R (R (R Z5619 u32 32) u107 107) u114 114)⟩⟩,⟨⟨⟨Z288,(R Z6030 u10 10),Z288,Z288⟩,Z1223,Z2485,(R (R Z4688 u114 114) u124 124)⟩,⟨⟨(R u76 Z520 76),Z6610,(R u76 Z520 76),(R u76 Z520 76)⟩,(R u65 Z1689 65),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5128 u100 100)⟩,⟨⟨(R u76 Z785 76),(R Z7014 u52 52),(R u76 Z785 76),(R u76 Z785 76)⟩,(R (R Z1950 u46 46) u54 54),Z3430,(R (R Z5475 u107 107) u114 114)⟩,⟨⟨Z1012,(R Z7813 u52 52),Z1012,Z1012⟩,(R (R (R Z2162 u10 10) u46 46) u58 58),Z3829,(R (R Z5648 u32 32) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5670 u100 100) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1020 u92 92),(R Z7825 u52 52),(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2188,Z3854⟩,⟨⟨Z293,Z6058,Z293,Z293⟩,Z1228,Z2498,(R (R Z4922 u14 14) u22 22)⟩,⟨⟨(R u76 Z574 76),Z6638,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u65 Z1700 65),(R (R Z2925 u119 119) u128 128),(R Z5146 u124 124)⟩,⟨⟨Z794,(R Z7153 u10 10),Z794,Z794⟩,Z1956,Z3472,(R Z5492 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5743,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1073,(R (R (R Z2289 u100 100) u107 107) u124 124),(R Z4154 u107 107)⟩,⟨⟨(R u71 Z328 71),(R Z6178 u18 18),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1384,(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R Z4967 u14 14) u29 29) u100 100)⟩,⟨⟨Z628,Z6726,Z628,Z628⟩,Z1765,(R u121 Z2962 121),(R (R (R Z5222 u22 22) u29 29) u32 32)⟩,⟨⟨(R u65 Z845 65),(R Z7466 u52 52),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1987 7),Z3653,(R (R Z5570 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5800 u107 107) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1135 7),(R u126 Z2382 126),Z4350⟩,⟨⟨(R u71 Z362 71),(R Z6354 u18 18),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1496 u94 94) u125 125),(R Z2665 u119 119),(R (R Z4987 u14 14) u32 32)⟩,⟨⟨Z693,(R (R Z6804 u18 18) u52 52),Z693,Z693⟩,Z1831,(R u126 Z3205 126),(R (R (R Z5283 u22 22) u107 107) u124 124)⟩,⟨⟨Z940,(R Z7586 u52 52),Z940,Z940⟩,Z2053,Z3719,(R (R Z5602 u32 32) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5970,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1207 u32 32),(R u127 Z2437 127),(R Z4546 u124 124)⟩,⟨⟨(R u65 Z431 65),Z6474,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u127 Z1598 127),(R u126 Z2806 126),(R (R Z5113 u29 29) u124 124)⟩,⟨⟨(R u71 Z742 71),Z6863,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1919,Z3355,(R (R Z5437 u32 32) u114 114)⟩,⟨⟨Z976,Z7708,Z976,Z976⟩,(R u57 Z2086 57),Z3782,(R (R Z5626 u32 32) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5689 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1049 u29 29),(R (R Z7842 u52 52) u119 119),(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2242,Z3861⟩,⟨⟨Z297,Z6082,Z297,Z297⟩,(R u121 Z1274 121),(R Z2505 u128 128),(R (R Z4927 u14 14) u22 22)⟩,⟨⟨(R u76 Z581 76),Z6658,(R u76 Z581 76),(R u76 Z581 76)⟩,Z1723,(R u57 Z2939 57),(R Z5170 u124 124)⟩,⟨⟨Z798,(R Z7210 u18 18),Z798,Z798⟩,Z1965,Z3503,(R Z5504 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5755 u107 107) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1106,(R (R Z2320 u46 46) u61 61),(R Z4214 u22 22)⟩,⟨⟨(R u71 Z332 71),Z6234,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1390 u92 92),Z2626,(R (R (R Z4973 u14 14) u29 29) u114 114)⟩,⟨⟨Z635,(R Z6743 u10 10),Z635,Z635⟩,Z1803,Z3018,(R (R Z5239 u22 22) u32 32)⟩,⟨⟨(R u65 Z856 65),(R Z7484 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2007 71),Z3674,(R (R Z5584 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5814 u107 107) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1146 7),(R u126 Z2390 126),(R (R Z4415 u29 29) u124 124)⟩,⟨⟨(R u71 Z366 71),(R Z6378 u18 18),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1580,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z5045 u14 14) u114 114) u124 124)⟩,⟨⟨(R Z703 u94 94),Z6814,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1844 u52 52),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R Z5305 u22 22) u124 124)⟩,⟨⟨Z945,Z7608,Z945,Z945⟩,Z2059,Z3737,(R Z5610 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5986,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1213,Z2454,(R Z4594 u107 107)⟩,⟨⟨(R u76 Z477 76),Z6514,(R u76 Z477 76),(R u76 Z477 76)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u126 Z2818 126),(R (R Z5118 u32 32) u107 107)⟩,⟨⟨(R u71 Z749 71),(R Z6868 u119 119),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1923,Z3373,(R (R Z5441 u32 32) u124 124)⟩,⟨⟨Z999,(R Z7792 u52 52),Z999,Z999⟩,(R u121 Z2117 121),Z3803,(R Z5635 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5705 u100 100) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1054,Z2247,Z3868⟩,⟨⟨(R u71 Z319 71),(R Z6098 u119 119),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1280 121),(R u57 Z2518 57),(R (R Z4952 u14 14) u29 29)⟩,⟨⟨(R u76 Z590 76),(R Z6686 u119 119),(R u76 Z590 76),(R u76 Z590 76)⟩,Z1743,(R u121 Z2949 121),(R Z5188 u124 124)⟩,⟨⟨(R u76 Z802 76),(R Z7276 u52 52),(R u76 Z802 76),(R u76 Z802 76)⟩,Z1973,Z3547,(R (R Z5511 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5770,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1118,Z2334,(R Z4318 u32 32)⟩,⟨⟨(R u7 Z338 7),Z6302,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u28 (R u26 Z1396 26) 28),Z2642,(R (R (R Z4979 u14 14) u32 32) u100 100)⟩,⟨⟨Z647,(R Z6779 u18 18),Z647,Z647⟩,(R Z1817 u107 107),(R u57 Z3032 57),(R (R (R Z5245 u22 22) u32 32) u124 124)⟩,⟨⟨(R Z911 u90 90),(R Z7496 u18 18),(R Z911 u90 90),(R Z911 u90 90)⟩,(R u71 Z2018 71),Z3690,(R (R Z5590 u32 32) u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5848 u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u71 Z1161 71),Z2396,(R (R Z4436 u32 32) u107 107)⟩,⟨⟨(R u71 Z370 71),(R (R Z6394 u18 18) u52 52),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u127 Z1586 127),(R (R Z2740 u54 54) u61 61),Z5091⟩,⟨⟨(R u7 Z710 7),Z6835,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1899,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z5424 u29 29)⟩,⟨⟨Z952,(R Z7616 u52 52),Z952,Z952⟩,Z2072,Z3759,(R Z5614 u32 32)⟩⟩,⟨⟨⟨(R Z270 u22 22),Z6014,(R Z270 u22 22),(R Z270 u22 22)⟩,Z1220,(R (R Z2475 u46 46) u64 64),(R Z4666 u124 124)⟩,⟨⟨(R Z491 u90 90),(R Z6594 u52 52),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u1 Z1663 1),Z2878,(R Z5123 u32 32)⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z6879 u52 52),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,Z1931,Z3390,(R Z5462 u124 124)⟩,⟨⟨Z1006,(R Z7802 u119 119),Z1006,Z1006⟩,(R Z2131 u107 107),Z3826,(R (R (R Z5641 u32 32) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5730 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1064,Z2254,(R (R Z4115 u14 14) u124 124)⟩,⟨⟨(R u71 Z324 71),(R Z6142 u10 10),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u28 Z1347 28),(R u121 Z2550 121),(R Z4958 u14 14)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z6702 u52 52),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,(R (R Z1761 u100 100) u114 114),(R u121 Z2955 121),(R Z5212 u22 22)⟩,⟨⟨Z811,(R Z7404 u18 18),Z811,Z811⟩,Z1977,Z3613,(R (R (R Z5519 u29 29) u32 32) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5784 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1126 u94 94),(R Z2345 u125 125),(R Z4334 u107 107)⟩,⟨⟨(R u7 Z342 7),Z6334,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1484,(R Z2661 u119 119),(R (R Z4983 u14 14) u32 32)⟩,⟨⟨Z680,(R Z6795 u18 18),Z680,Z680⟩,Z1823,(R u127 (R u121 Z3057 121) 127),(R Z5264 u22 22)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z7550 u18 18) u52 52),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,Z2042,Z3708,(R (R Z5595 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5860 u114 114) u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u71 Z1172 71),Z2429,(R (R Z4463 u32 32) u124 124)⟩,⟨⟨(R u65 Z418 65),Z6430,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u127 Z1592 127),(R (R Z2769 u119 119) u125 125),(R Z5096 u114 114)⟩,⟨⟨(R u71 Z733 71),Z6857,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1905,Z3337,(R Z5433 u32 32)⟩,⟨⟨Z968,(R Z7628 u52 52),Z968,Z968⟩,(R Z2079 u100 100),Z3775,(R (R Z5620 u32 32) u107 107)⟩⟩,⟨⟨⟨Z289,Z6042,Z289,Z289⟩,Z1224,Z2487,(R Z4702 u124 124)⟩,⟨⟨(R u76 Z522 76),Z6614,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u65 Z1692 65),Z2916,(R (R Z5132 u100 100) u114 114)⟩,⟨⟨Z787,Z7027,Z787,Z787⟩,Z1951,Z3441,(R Z5476 u107 107)⟩,⟨⟨Z1015,(R Z7814 u119 119),Z1015,Z1015⟩,Z2171,Z3830,(R (R Z5650 u32 32) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18509 ok18509)
