import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s38261 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457383) (lf 7010528441314304147476) (lf 155653)) (node (lf 4228112407) (lf 9150359763266782461976) (lf 4228112407) (lf 4228112407)) (node (lf 5436399685) (lf 105560230330422) (lf 5436399685) (lf 5436399685)) (node (lf 15168209060) (lf 138001863180320) (lf 15168209060) (lf 15168209060))) (node (node (lf 106507) (lf 810733698323546123) (lf 7969741122048971030554) (lf 106507)) (node (lf 58827831877675) (lf 774704904928591900) (lf 58827831877675) (lf 58827831877675)) (node (lf 990906280989720716) (lf 9150593969139103825978) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7584211047) (lf 1130525566220091472) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 131950455947318) (lf 8560172046994641551398) (lf 10403094675)) (node (lf 12550824083) (lf 1116978477548781596) (lf 12550824083) (lf 12550824083)) (node (lf 990910679573217428) (lf 8486511196778003169364) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2039929) (lf 6272640657369000624136) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233365) (lf 1008923973335646294) (lf 8781623070961850581072) (lf 48930482233365)) (node (lf 4362575901) (lf 8264979113515059462196) (lf 4362575901) (lf 4362575901)) (node (lf 52232909840411) (lf 1130534357481406472) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 7453178237092054122508) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3391859) (lf 747680004065984534) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 954846689523843096) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047159889) (lf 1080980466318344246) (lf 7047159889) (lf 7047159889)) (node (lf 135805324288167) (lf 1130531060825522212) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112710479093893) (lf 864785690750451723) (lf 8781650062872800903194) (lf 112710479093893)) (node (lf 33538124898317) (lf 85767947206684) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893198023) (lf 963875879414054976) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 7674476113383164837896) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657363) (lf 1035930178205564986) (lf 8781695105466144456742) (lf 86321931657363)) (node (lf 34638307581975) (lf 1035922479140749356) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653084887) (lf 9150593984532266614870) (lf 135804653084887) (lf 135804653084887)) (node (lf 7449862207) (lf 7305766411889671651336) (lf 7449862207) (lf 7449862207))) (node (node (lf 118757524668552) (lf 9329000538) (lf 118757524668552) (lf 118757524668552)) (node (lf 105565935583406) (lf 8486421107193269551156) (lf 105565935583406) (lf 105565935583406)) (node (lf 6510338139) (lf 999876090942701580) (lf 6510338139) (lf 6510338139)) (node (lf 3506491) (lf 7231871351402665394188) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 8781397859094644441110) (lf 2483134469)) (node (lf 1351717) (lf 8265006119719660945432) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 1117015860944044086) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 860263) (lf 1130517867088445482) (lf 860263) (lf 860263))) (node (node (lf 1433745) (lf 1008905281637974068) (lf 972891874627551264) (lf 1433745)) (node (lf 7449468967) (lf 864776896402423836) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 9150666030031676768320) (lf 132506252353743) (lf 132506252353743)) (node (lf 811059) (lf 6124994647185017716744) (lf 811059) (lf 811059))) (node (node (lf 6641530511650192507012) (lf 1035933476472012864) (lf 8781695118660283990078) (lf 6641530511650192507012)) (node (lf 991285) (lf 9150503889449974857772) (lf 991285) (lf 991285)) (node (lf 5973401685) (lf 1117015860944126048) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 8560181037701221892104) (lf 3244301) (lf 3244301))) (node (node (lf 837756402579759242) (lf 1080990363466727526) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 6644392003) (lf 9150548929844295155764) (lf 6644392003) (lf 6644392003)) (node (lf 53332287299617) (lf 1130534358286712852) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440973) (lf 7674737324360576057356) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 837753097467133963) (lf 8191291199919214952470) (lf 581639)) (node (lf 95668720124038) (lf 9150539907251877609496) (lf 95668720124038) (lf 95668720124038)) (node (lf 12249124497688531386380) (lf 918836585679126586) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 58830516477995) (lf 1130522266879852612) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731785) (lf 112159246352438) (lf 7969903257133114802212) (lf 2214731785)) (node (lf 16174817453) (lf 8486466129995403804700) (lf 16174817453) (lf 16174817453)) (node (lf 14430134467) (lf 9150593979034708475980) (lf 14430134467) (lf 14430134467)) (node (lf 958517) (lf 8781343808202534502408) (lf 958517) (lf 958517))) (node (node (lf 7895918115861830975622) (lf 1117004866834595916) (lf 8560199086184591867974) (lf 7895918115861830975622)) (node (lf 11584825526706189451290) (lf 8855473077860397006892) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709622509781) (lf 1130484879457419272) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195163) (lf 7231790286609372577804) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230805) (lf 7084252369413516525592) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295802051) (lf 864793387331960886) (lf 14295802051) (lf 14295802051)) (node (lf 6913024067) (lf 1130493676758532122) (lf 6913024067) (lf 6913024067)) (node (lf 3359067) (lf 7231817312605183361044) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 7674728321559367811092) (lf 155659)) (node (lf 12819095707) (lf 7527082313574408159256) (lf 12819095707) (lf 12819095707)) (node (lf 5973352519) (lf 963882476215304246) (lf 5973352519) (lf 5973352519)) (node (lf 61029942616103) (lf 138003205521440) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155211) (lf 918820090991050763) (lf 7674611231267590848538) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 7822230220953321111580) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 1080966172667363386) (lf 6376005711) (lf 6376005711)) (node (lf 7449960495) (lf 1130534362850115672) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013723795) (lf 136347495350283) (lf 8191246172719034187814) (lf 12013723795)) (node (lf 3557072917) (lf 7822230229749414133804) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 1035944469642133588) (lf 1761367) (lf 1761367)) (node (lf 16712122584) (lf 7453232278088559411208) (lf 16712122584) (lf 16712122584))) (node (node (lf 48930482233353) (lf 117654858416139) (lf 8781650096957661364312) (lf 48930482233353)) (node (lf 1564735) (lf 7527136372163099492404) (lf 1564735) (lf 1564735)) (node (lf 1558297154224209946) (lf 137998104789004) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260715) (lf 8781343810401557757964) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3252619) (lf 999881586956828694) (lf 1335435)) (node (lf 2886000675) (lf 1035911484024471576) (lf 2886000675) (lf 2886000675)) (node (lf 12101532535098593296452) (lf 1035945568885194806) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 131407143297191) (lf 1130511269750145062) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046280383705464964) (lf 94567328989228) (lf 972868784883023904) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 1080949679992520732) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714439) (lf 9150548936441364922432) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792527921232) (lf 5534689829625983565832) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 117108525670547) (lf 102263910383674) (lf 8191264189316566958122) (lf 117108525670547)) (node (lf 450613) (lf 8264979109117012951084) (lf 450613) (lf 450613)) (node (lf 135804250415255) (lf 1080987063388209242) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 8560145008904202862600) (lf 3187075) (lf 3187075))) (node (node (lf 32437539397651) (lf 136348770959450) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015844126878) (lf 7896161325630509187124) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025162959) (lf 1130485979774369812) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522881) (lf 8191102043237306908684) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 8560145016600784257046) (lf 10000343173)) (node (lf 12148056227) (lf 9150449835259330035736) (lf 12148056227) (lf 12148056227)) (node (lf 927853687049044106) (lf 131948912394294) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175145191) (lf 1130534359763107882) (lf 16175145191) (lf 16175145191))) (node (node (lf 1695883) (lf 98963160465419) (lf 7674593222366639472676) (lf 1695883)) (node (lf 1564847) (lf 918820091930968092) (lf 1564847) (lf 1564847)) (node (lf 1080987069898670284) (lf 9150539935839179931724) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023651) (lf 7453160220494521352200) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957683957892) (lf 1080969471201902603) (lf 8191246189211708604484) (lf 7822230220957683957892)) (node (lf 991257) (lf 954857686116761644) (lf 991257) (lf 991257)) (node (lf 66526963769431) (lf 1117024657037197418) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 7969930263337716285448) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 1117019160754192486) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 1080962874132348980) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 1130494776001740822) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342673) (lf 8191264172823892541452) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 954846689523597323) (lf 765696601867157530) (lf 1630343)) (node (lf 1035923583015338118) (lf 9150548914451132366872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 8855392020763685584954) (lf 121510062301387) (lf 121510062301387)) (node (lf 13355929156955920744490) (lf 1130517868967493702) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1187981) (lf 9060433974) (lf 8781623046772594769956) (lf 1187981)) (node (lf 131954281660588) (lf 1035913683048022044) (lf 131954281660588) (lf 131954281660588)) (node (lf 48933972254741) (lf 1080976068272013388) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 891787497707929608) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 116554273030155) (lf 8560226107782356140102) (lf 1253401)) (node (lf 102816351084699) (lf 918833285130797108) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622509721) (lf 1130493675550572552) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375389) (lf 7969660049559096819724) (lf 3375389) (lf 3375389))) (node (node (lf 120956816408724) (lf 702645110793535512) (lf 120956816408724) (lf 120956816408724)) (node (lf 14295801989) (lf 102260621656118) (lf 14295801989) (lf 14295801989)) (node (lf 1892579) (lf 1130511268944838682) (lf 1892579) (lf 1892579)) (node (lf 3490139) (lf 738671705165398036) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 8191264177221939052564) (lf 548899)) (node (lf 14966841503) (lf 8264952076524132401176) (lf 14966841503) (lf 14966841503)) (node (lf 5973270537) (lf 112157300195382) (lf 5973270537) (lf 5973270537)) (node (lf 108203214782563847118798918) (lf 138004682096672) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 1008892084880637963) (lf 7969849208440028119066) (lf 1155085)) (node (lf 102816082649251) (lf 810733701947621404) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731147) (lf 918839883140268096) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058063) (lf 5460866824533992112136) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220629) (lf 918836587893719098) (lf 8781559997477323096102) (lf 1220629)) (node (lf 12148162708) (lf 9150395803058917769260) (lf 12148162708) (lf 12148162708)) (node (lf 47834326425623) (lf 1117009263874359380) (lf 47834326425623) (lf 47834326425623)) (node (lf 958525) (lf 8560036922513145774088) (lf 958525) (lf 958525))) (node (node (lf 119307280507029) (lf 1117010363385823243) (lf 119307280507029) (lf 119307280507029)) (node (lf 35738356211759) (lf 8265006135112823734324) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305037) (lf 1130496974353940492) (lf 15101305037) (lf 15101305037)) (node (lf 3506477) (lf 882782497342226444) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597603) (lf 3449251) (lf 6272640665065582018582) (lf 1597603)) (node (lf 11476967587) (lf 7084387477402337886232) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 123151745499190) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076843046387410583718) (lf 1130522264866586662) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385041) (lf 98959670804491) (lf 891820483057057824) (lf 385041)) (node (lf 95119232770189) (lf 7822257242551085383708) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223439) (lf 1080969471202115648) (lf 6510223439) (lf 6510223439)) (node (lf 16175145169) (lf 7305577260705321746440) (lf 16175145169) (lf 16175145169))) (node (node (lf 117108525703317) (lf 1116994971498381370) (lf 7305793463174249873470) (lf 117108525703317)) (node (lf 4362526745) (lf 8265006130714777223212) (lf 4362526745) (lf 4362526745)) (node (lf 9076798002144061571270) (lf 1117019159478976602) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3252619) (lf 7674728314962298044424) (lf 3252619) (lf 3252619))) (node (node (lf 50031738707987) (lf 1080987064931844192) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592289) (lf 954862084163272756) (lf 4362592289) (lf 4362592289)) (node (lf 123160269340830) (lf 1130494775867523092) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227975) (lf 7453250294686092181516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 7674728322658879438870) (lf 11074117765)) (node (lf 12148056197) (lf 8486421091800106762264) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 7896071256936496496698) (lf 1679437) (lf 1679437)) (node (lf 136355549880550) (lf 1130517868430622782) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1433759) (lf 1116991671687872523) (lf 7969759141945038684196) (lf 1433759)) (node (lf 16040452267) (lf 7896161312436369653788) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898653840) (lf 1008918473160212556) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056403) (lf 8559964864919107715080) (lf 2056403) (lf 2056403))) (node (node (lf 84022336846697872777953286) (lf 963882476215304203) (lf 8191291225207982391364) (lf 84022336846697872777953286)) (node (lf 33539064422427) (lf 1035922479141044268) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288981) (lf 138000118751274) (lf 6510288981) (lf 6510288981)) (node (lf 3195157) (lf 8191327221019652587528) (lf 3195157) (lf 3195157))) (node (node (lf 33537051025429) (lf 136348770959466) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161633475) (lf 8855446060660679245876) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961617) (lf 1130512368188047382) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473749) (lf 8781650055176219508748) (lf 3473749) (lf 3473749)))) (node (node (node (lf 204809) (lf 1008889885857349643) (lf 909811792090497050) (lf 204809)) (node (lf 319497) (lf 1008889886529028120) (lf 319497) (lf 319497)) (node (lf 121509793849485) (lf 1008908577555562554) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315742765) (lf 1130534361642156102) (lf 7315742765) (lf 7315742765))) (node (node (lf 1712273) (lf 123151745204235) (lf 7969849215037097885734) (lf 1712273)) (node (lf 1466419) (lf 8486511165991677591580) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 8486466160781729382484) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974903) (lf 1044909887320227848) (lf 974903) (lf 974903))) (node (node (lf 18143619768329) (lf 116555346771979) (lf 8781623065464292442182) (lf 18143619768329)) (node (lf 1126002723126591642) (lf 1008905279020384308) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136903762026649) (lf 1130507969201946632) (lf 136903762026649) (lf 136903762026649)) (node (lf 3522845) (lf 7453160222693544607756) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 6641602569237720039448) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1080966172666970166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 1130522264061280282) (lf 15504007331) (lf 15504007331)) (node (lf 3375457) (lf 891794094777696276) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 8191327227616722354196) (lf 1204357)) (node (lf 53330676293661) (lf 9150395792063801491480) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436383241) (lf 116554273030198) (lf 5436383241) (lf 5436383241)) (node (lf 128108608643239) (lf 1130511269615927332) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000833945388945089052676) (lf 1116978478555529244) (lf 8781541976481743814682) (lf 81000833945388945089052676)) (node (lf 837764100167843978) (lf 864776894657511452) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448523) (lf 8265096213702441074752) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317645164718) (lf 6124949611188743929864) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801155093) (lf 102263910252602) (lf 8781587019075087368230) (lf 46732801155093)) (node (lf 4228309031) (lf 954857684640120876) (lf 4228309031) (lf 4228309031)) (node (lf 103367511405016791359471638) (lf 1080981565830021206) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2048220) (lf 7969759126551875895304) (lf 2048220) (lf 2048220))) (node (node (lf 972861642219094152) (lf 126450683035659) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 96111964126363120197550110) (lf 9150449850652492824628) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832738461) (lf 1130512367516958732) (lf 14832738461) (lf 14832738461)) (node (lf 3359035) (lf 972854491231813644) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 7674593214670058078230) (lf 1409359877)) (node (lf 12013854883) (lf 9150422813661565763608) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 136347495645238) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642343) (lf 1130507971483648042) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81605370723245044590002182) (lf 963869285364187188) (lf 936857579513495584) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 8486340029205837201436) (lf 3154468903) (lf 3154468903)) (node (lf 7584096337) (lf 8855446067257749012544) (lf 7584096337) (lf 7584096337)) (node (lf 974947) (lf 8781316786604770230280) (lf 974947) (lf 974947))) (node (node (lf 99516339626117) (lf 963875879145439243) (lf 7674737351848366751806) (lf 99516339626117)) (node (lf 532533) (lf 8265060173910305767468) (lf 532533) (lf 532533)) (node (lf 9076798002144061472918) (lf 1035951066711900256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 7453376393276635529224) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 1117015860944044043) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 8265105214304626065460) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1130512368053829652) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 7969849200743446724620) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 810731504870522904) (lf 8191246163922941165590) (lf 13221798021)) (node (lf 3691372583) (lf 7896161310237346398232) (lf 3691372583) (lf 3691372583)) (node (lf 42336231399437) (lf 864793390150582330) (lf 42336231399437) (lf 42336231399437)) (node (lf 59930564976683) (lf 1130534361105285182) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1187857) (lf 102263909990454) (lf 7674737337554715590692) (lf 1187857)) (node (lf 12953444525) (lf 954848890023739420) (lf 12953444525) (lf 12953444525)) (node (lf 6107619411) (lf 1117004865827717196) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 6125012661583527231496) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 1008918476045942860) (lf 8560262135479863541828) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 1008900881645305900) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385241) (lf 138002668888144) (lf 5973385241) (lf 5973385241)) (node (lf 3227927) (lf 8781695088973470040072) (lf 3227927) (lf 3227927))) (node (node (lf 10478020867438799962124) (lf 6346382606463792283672) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5704884293) (lf 9150620987438333214772) (lf 5704884293) (lf 5704884293)) (node (lf 123709958062288) (lf 1130525562327777302) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408215) (lf 693635708623208468) (lf 3408215) (lf 3408215)))) (node (node (node (lf 83572078723204) (lf 1080947482513244184) (lf 8560027925209495666714) (lf 83572078723204)) (node (lf 860197) (lf 1116976278525526040) (lf 860197) (lf 860197)) (node (lf 990906280989769924) (lf 1116994970223067194) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1957999) (lf 1130531063375659082) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 9060565046) (lf 7305793449980110340134) (lf 1812127763)) (node (lf 12550840499) (lf 1035913683316555804) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237781) (lf 1008922871206723668) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130791) (lf 7305649318299359805448) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945346057) (lf 1117009263874179083) (lf 8781587038866296668234) (lf 48929945346057)) (node (lf 4094124077) (lf 1116991671687888948) (lf 4094124077) (lf 4094124077)) (node (lf 1117012018962530456) (lf 1130517864806744072) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3277089) (lf 6272586616372495335436) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 7822194189957278826520) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 963875879145439286) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15637979301) (lf 137999715434528) (lf 15637979301) (lf 15637979301)) (node (lf 3514795) (lf 999880487445200916) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 8191120062033862934548) (lf 286725)) (node (lf 6375596055) (lf 810731499434704920) (lf 6375596055) (lf 6375596055)) (node (lf 5973270597) (lf 1080969471201902646) (lf 5973270597) (lf 5973270597)) (node (lf 15570862244) (lf 138001997414432) (lf 15570862244) (lf 15570862244))) (node (node (lf 221195) (lf 85765531074571) (lf 8560036932408750424090) (lf 221195)) (node (lf 58827831894059) (lf 9150359765465805717532) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 1035930175990972474) (lf 1695823) (lf 1695823)) (node (lf 7449960551) (lf 1130531063778312272) (lf 7449960551) (lf 7449960551))) (node (node (lf 12013707411) (lf 131948911968267) (lf 7453376409769309945894) (lf 12013707411)) (node (lf 1482805) (lf 9150666010240467468316) (lf 1482805) (lf 1482805)) (node (lf 972894631594852500) (lf 1008922871877861460) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13872496543863466164312) (lf 7010510420318724866056) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1677893641) (lf 1008923970718318603) (lf 8560289163674697580624) (lf 1677893641)) (node (lf 4094074925) (lf 837768493851426868) (lf 4094074925) (lf 4094074925)) (node (lf 50033349713947) (lf 1130484879725854732) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 7674539165976971395084) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 3424627) (lf 891795194289324054) (lf 1335431)) (node (lf 87046201075363972919787536) (lf 963853888912801816) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973352457) (lf 1117009263874179126) (lf 5973352457) (lf 5973352457)) (node (lf 128108608413863) (lf 1130534359360454692) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552966797) (lf 94564040146955) (lf 1044925280483049504) (lf 112711552966797)) (node (lf 11068316684945203691532) (lf 1008892084880850972) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14966972619) (lf 8265105220901695832128) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510992464) (lf 7969624018563054534664) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99516071190675) (lf 102261695397895) (lf 7674701312056231444522) (lf 99516071190675)) (node (lf 65425170161687) (lf 94565113970732) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610110881943) (lf 1117010363385987158) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014640652382) (lf 7453340364479616499720) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1269787) (lf 131948912263179) (lf 1269787) (lf 1269787)) (node (lf 105565935583390) (lf 918833287144243252) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510338135) (lf 1130525561656688652) (lf 6510338135) (lf 6510338135)) (node (lf 3522875) (lf 7453232280287582666764) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 7305766419586253045782) (lf 4630618117)) (node (lf 3557138469) (lf 8486367048604578218008) (lf 3557138469) (lf 3557138469)) (node (lf 99740291233317385788735498) (lf 126450951569462) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121098345) (lf 1130522265135022122) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695889) (lf 1008905279020367883) (lf 999917870841004064) (lf 1695889)) (node (lf 7449600047) (lf 864776897476165660) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 8265096220299510841420) (lf 132506252353741) (lf 132506252353741)) (node (lf 679987) (lf 7010438362724686807048) (lf 679987) (lf 679987))) (node (node (lf 7822122132367603810436) (lf 1035933474257109003) (lf 7453376426261984362564) (lf 7822122132367603810436)) (node (lf 8120606745) (lf 954857685043019820) (lf 8120606745) (lf 8120606745)) (node (lf 66526426882133) (lf 9150666047623862812768) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 8781541966586139164680) (lf 3260685) (lf 3260685))) (node (node (lf 837755303000948874) (lf 1080990361923141643) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 13356277955) (lf 1008905279020679220) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 1130488178931875862) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457357) (lf 8191246158425383026700) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122439) (lf 864774700399067160) (lf 8191327228716233981974) (lf 1122439)) (node (lf 1035923583015338118) (lf 963853889181499416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124496039062568972) (lf 9150503897146556252218) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13355938164705535475786) (lf 1130525565414785092) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 5435957257) (lf 112159514787894) (lf 7969930278730879074340) (lf 5435957257)) (node (lf 16174653585) (lf 963856089278496796) (lf 16174653585) (lf 16174653585)) (node (lf 14430134419) (lf 1035940071595622476) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 738665108095631368) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 1117004867103031372) (lf 8781560015069509140550) (lf 963853893275631750)) (node (lf 105015911276715) (lf 1080958476085968940) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043093) (lf 1130485978969063432) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244315) (lf 7305577262904345001996) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 7526974227183351070744) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295867589) (lf 918836583665713206) (lf 14295867589) (lf 14295867589)) (node (lf 6913024035) (lf 1130494776270176282) (lf 6913024035) (lf 6913024035)) (node (lf 3391835) (lf 7305604288900155785236) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3506539) (lf 7969885233938512265236) (lf 286731)) (node (lf 14966579355) (lf 7822230218754297856024) (lf 14966579355) (lf 14966579355)) (node (lf 7047094343) (lf 112156226453558) (lf 7047094343) (lf 7047094343)) (node (lf 57731273252903) (lf 138003608223776) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1269899) (lf 954848888546885643) (lf 8191120065332397817882) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 810733700873879580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 1116994970223198266) (lf 7449747535) (lf 7449747535)) (node (lf 7449927759) (lf 1130531064717836382) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 136348770959414) (lf 8560181054193896308774) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 810742496966901804) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 8855473099850629562452) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905708339416) (lf 7674593206973476683784) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 5972959257) (lf 1080981567373705302) (lf 5972959257) (lf 5972959257)) (node (lf 35738356244535) (lf 7822284277342989189172) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558295504352788506) (lf 738667312554737676) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375405) (lf 738667307118886924) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3375481) (lf 6125057705276382412822) (lf 1597579)) (node (lf 3422904355) (lf 83569997692952) (lf 3422904355) (lf 3422904355)) (node (lf 12101532535098593296392) (lf 117654858416182) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 9076870068535266394310) (lf 1130512369261789222) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046286980976582794) (lf 1116987274648551468) (lf 1044926379994693664) (lf 7527046286980976582794)) (node (lf 11068532865973856010252) (lf 1116978477548355612) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040845519) (lf 1008911876090445888) (lf 16040845519) (lf 16040845519)) (node (lf 132507192074449) (lf 5682263782215928414216) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136283283) (lf 1080966172666970123) (lf 8781587021274110623786) (lf 117110136283283)) (node (lf 3691421721) (lf 837764095804915756) (lf 3691421721) (lf 3691421721)) (node (lf 122609976533143) (lf 1117015860944044122) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 8781505937789120135176) (lf 3195139) (lf 3195139))) (node (node (lf 50029725442067) (lf 1035951068658057312) (lf 50029725442067) (lf 50029725442067)) (node (lf 1581121) (lf 954862083089530932) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 1130488178797658132) (lf 123710025162911) (lf 123710025162911)) (node (lf 3547567) (lf 8560036924712169029644) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 8781505945485701529622) (lf 11074084997)) (node (lf 99517413499013) (lf 7822338305145354944536) (lf 99517413499013) (lf 99517413499013)) (node (lf 113263389532298) (lf 136347495776310) (lf 113263389532298) (lf 113263389532298)) (node (lf 16712016103) (lf 1130511271360757822) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302663) (lf 98965375500340) (lf 7969741127546529169444) (lf 1302663)) (node (lf 1958063) (lf 8486421093999130017820) (lf 1958063) (lf 1958063)) (node (lf 1008921229322190992) (lf 963882476483821644) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 7674521149379438624776) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957885309060) (lf 1116998269764829248) (lf 8560181070686570725444) (lf 7822230220957885309060)) (node (lf 1531963) (lf 9150539918246993887276) (lf 1531963) (lf 1531963)) (node (lf 53332287348761) (lf 137998105485324) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 8191291192222633558024) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 131948912394251) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 1116991671688183860) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 1130496975025029142) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375445) (lf 8781559983183671934988) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 963853892201398296) (lf 855768595756744730) (lf 1122313)) (node (lf 319525) (lf 1008889885857890328) (lf 319525) (lf 319525)) (node (lf 114912724082829) (lf 9150539925943575281722) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164155175485482) (lf 1130522267014070342) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14026940557) (lf 6040240139) (lf 8560289139485441769508) (lf 14026940557)) (node (lf 131953073684624) (lf 85769021243420) (lf 131953073684624) (lf 131953073684624)) (node (lf 12544308436063486623812) (lf 1117004865827848268) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147447) (lf 936823494652723208) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768341) (lf 1008922873824018516) (lf 8781587036667273412678) (lf 18143619768341)) (node (lf 1126004372998078634) (lf 954862082686631988) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136903762043033) (lf 747672312786239496) (lf 136903762043033) (lf 136903762043033)) (node (lf 3440925) (lf 8559955859918876213260) (lf 3440925) (lf 3440925))) (node (node (lf 120956816408716) (lf 8486204919017992585240) (lf 120956816408716) (lf 120956816408716)) (node (lf 954875284410613892) (lf 1008908577555300406) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859779) (lf 1130512368456482842) (lf 1859779) (lf 1859779)) (node (lf 3539291) (lf 747678904554356756) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 7969930269934786052116) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 8486313005409049673752) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7047012361) (lf 1080976068271767606) (lf 7047012361) (lf 7047012361)) (node (lf 108203214782563847118798886) (lf 1130494776941264932) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 24740152582149) (lf 1035913683047514123) (lf 7305793443383040573466) (lf 24740152582149)) (node (lf 6862972516324592599178) (lf 8855247889082935050268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 8265060184905422045248) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 5534653800828964536328) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801122323) (lf 954865381221548043) (lf 7969930279830390702118) (lf 46732801122323)) (node (lf 99517749035156) (lf 837764092583657516) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232641372183) (lf 9150666041026793046100) (lf 52232641372183) (lf 52232641372183)) (node (lf 892989) (lf 8781397851398063046664) (lf 892989) (lf 892989))) (node (node (lf 119307280507017) (lf 123151745499147) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592311) (lf 8486367063997741006900) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 855760902866583564) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 891789696731185164) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7231871356900223533078) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 7822257240352062128152) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 126450683035702) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076870068535266164902) (lf 1130525563401519142) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647179) (lf 98965375074356) (lf 936856480001851424) (lf 647179)) (node (lf 11611185293) (lf 7896044218846057807900) (lf 11611185293) (lf 11611185293)) (node (lf 6510223437) (lf 1116998268757950528) (lf 6510223437) (lf 6510223437)) (node (lf 132507124957392) (lf 7674512142180183867400) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 99516071190661) (lf 918839882200645643) (lf 7674728344649111994430) (lf 99516071190661)) (node (lf 8120705079) (lf 9150449846254446313516) (lf 8120705079) (lf 8120705079)) (node (lf 8191327264458147414166) (lf 131948912394330) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 7969876220142187741192) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 1080987063388209163) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575905) (lf 8855392017465150701620) (lf 4362575905) (lf 4362575905)) (node (lf 123160269275294) (lf 1130496974890811412) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260743) (lf 8191120057635816423436) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 7969876227838769135638) (lf 13221601413)) (node (lf 810742502000967812) (lf 918817893981454360) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 864793389076840506) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030211084387) (lf 1130522266477199422) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1695903) (lf 1116991672963498036) (lf 7969849213937586257956) (lf 1695903)) (node (lf 12819226791) (lf 954848888949997596) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1035940071327088716) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 8781325793804024987656) (lf 2056371) (lf 2056371))) (node (node (lf 84023517438318590189256710) (lf 112156226453515) (lf 8560226106682844512324) (lf 84023517438318590189256710)) (node (lf 34638576115755) (lf 94565114265644) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769429) (lf 138001460928574) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 8560262102494514708488) (lf 3227925) (lf 3227925))) (node (node (lf 18143888187405) (lf 1117024658043895920) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 9150593965840568942644) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714764496) (lf 1130514567211335702) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490133) (lf 675621310113693716) (lf 3490133) (lf 3490133)))) (node (node (node (lf 684626317392527492) (lf 1035911486239457304) (lf 936833390257373210) (lf 684626317392527492)) (node (lf 860199) (lf 8855446045267516456984) (lf 860199) (lf 860199)) (node (lf 121510062301381) (lf 1035930175722438714) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 1130517869235929162) (lf 7584194637) (lf 7584194637))) (node (node (lf 1204243) (lf 126452897726518) (lf 8191210143922015158310) (lf 1204243)) (node (lf 3691421747) (lf 1008892085552283676) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486509076) (lf 963886875604074580) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798679) (lf 1071931485487104008) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797335) (lf 1080980467862077524) (lf 8560289158177139441734) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 1035926877187260468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930329) (lf 1130511267736879112) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178785) (lf 7674521151578461880332) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 774702702415675416) (lf 2214846491) (lf 2214846491)) (node (lf 127008023044291) (lf 1116994970222805046) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638225093) (lf 1130525562596212762) (lf 15638225093) (lf 15638225093)) (node (lf 3408225) (lf 909808493555613716) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 8560262109091584475156) (lf 1335429)) (node (lf 53328528744465) (lf 837753097467379736) (lf 53328528744465) (lf 53328528744465)) (node (lf 7047159877) (lf 1008922871206674486) (lf 7047159877) (lf 7047159877)) (node (lf 131407277777095) (lf 1130512369127571492) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017446539126980612) (lf 1116978477548142603) (lf 7674755346455666966554) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 918820090991263772) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448519) (lf 8486457142587358347328) (lf 14027448519) (lf 14027448519)) (node (lf 131957436039342) (lf 7231754255613330292744) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 46732801187861) (lf 1008908577555300359) (lf 8191327237512327004198) (lf 46732801187861)) (node (lf 4228309015) (lf 963864884029079596) (lf 4228309015) (lf 4228309015)) (node (lf 119311441748167) (lf 1117010363385856086) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986864223) (lf 8560054936911655288840) (lf 7986864223) (lf 7986864223))) (node (node (lf 118757524684948) (lf 126453166162010) (lf 118757524684948) (lf 118757524684948)) (node (lf 106115691405487) (lf 7822338320538517733428) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008927826794610844) (lf 1130514566540247052) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3391803) (lf 7453223273088327909388) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 7969741119849947774998) (lf 2483101701)) (node (lf 15235080355) (lf 7822284261949826400280) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 1035951066443415606) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584161895) (lf 1130511270018580522) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187979) (lf 963869282075574283) (lf 972886377069330464) (lf 1187979)) (node (lf 4228243499) (lf 837755299711893532) (lf 4228243499) (lf 4228243499)) (node (lf 6510223377) (lf 9150593972437638709312) (lf 6510223377) (lf 6510223377)) (node (lf 974931) (lf 5682272789415183171592) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 105559156588551) (lf 7969885257028256448574) (lf 117108525670533)) (node (lf 4362510361) (lf 8486421102795223040044) (lf 4362510361) (lf 4362510361)) (node (lf 9076798001593970114710) (lf 8855473106447699329120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 7674737322161552801800) (lf 3383707) (lf 3383707))) (node (node (lf 102815008792731) (lf 1117015862219309152) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 8486466143189543338036) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 1130514567077117972) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195211) (lf 7305793435686459179020) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 810731505138958360) (lf 8781541974282720559126) (lf 73735)) (node (lf 6912598055) (lf 954846689926742040) (lf 6912598055) (lf 6912598055)) (node (lf 59928551710733) (lf 9150449853951027707962) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030076801099) (lf 1130512371275055172) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1140957193) (lf 105562176487478) (lf 7969885242734605287460) (lf 1140957193)) (node (lf 16174669997) (lf 8855392004271011168284) (lf 16174669997) (lf 16174669997)) (node (lf 14430150867) (lf 8486511192379956658252) (lf 14430150867) (lf 14430150867)) (node (lf 1126035161941164210) (lf 7305604282303086018568) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 118207768879251) (lf 1035940071326973963) (lf 8781650085962545086532) (lf 118207768879251)) (node (lf 11584834534455804051498) (lf 8855446056262632734764) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8120967257) (lf 138003608412254) (lf 8120967257) (lf 8120967257)) (node (lf 3277079) (lf 6051198665889813790732) (lf 3277079) (lf 3277079))) (node (node (lf 10478020865789331144716) (lf 6641530511643681980440) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5704818693) (lf 1080962874132480052) (lf 5704818693) (lf 5704818693)) (node (lf 123709823844560) (lf 1130531059885998102) (lf 123709823844560) (lf 123709823844560)) (node (lf 3424599) (lf 6051225691885624573972) (lf 3424599) (lf 3424599)))) (node (node (node (lf 83572548509830) (lf 1116976279532273688) (lf 7231871359099246788634) (lf 83572548509830)) (node (lf 7046733833) (lf 774704901438930972) (lf 7046733833) (lf 7046733833)) (node (lf 936861435992506508) (lf 8486511182484352008250) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856929895) (lf 1130534361910591562) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3422773267) (lf 7113981963) (lf 7453367402570055188518) (lf 3422773267)) (node (lf 12148170915) (lf 8855473069064303984668) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 116555346821204) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130775) (lf 7674584199774221926408) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972893719) (lf 1117009265149542484) (lf 8781623067663315697738) (lf 5972893719)) (node (lf 4094124061) (lf 7084387492795500675124) (lf 4094124061) (lf 4094124061)) (node (lf 1117015867454570648) (lf 1130522262853320712) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3326241) (lf 7010456379322219577356) (lf 3326241) (lf 3326241))) (node (node (lf 2080595991) (lf 7895981166252251250712) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575395639430) (lf 105559156588598) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15571108036) (lf 137999849668640) (lf 15571108036) (lf 15571108036)) (node (lf 3359079) (lf 7305649324896429572116) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 7969849205141493235732) (lf 548869)) (node (lf 6375858207) (lf 6862999526919656341528) (lf 6375858207) (lf 6375858207)) (node (lf 7047012421) (lf 1116998268757737526) (lf 7047012421) (lf 7047012421)) (node (lf 1892455) (lf 138002265882656) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 837755296490422283) (lf 7010528444612839030810) (lf 352267)) (node (lf 90067113590792198824411146) (lf 810733698457960476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 8855473085556978401338) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833871) (lf 1130534362313244752) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161191059) (lf 131950724382774) (lf 7674737338654227218470) (lf 14161191059)) (node (lf 3557187605) (lf 810742494550982700) (lf 3557187605) (lf 3557187605)) (node (lf 990909030104334484) (lf 8855446078252865290324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775456473) (lf 7231871349203642138632) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893717) (lf 1035945571099918422) (lf 8781650092559614853200) (lf 5972893717)) (node (lf 4094074909) (lf 8855274923874838855732) (lf 4094074909) (lf 4094074909)) (node (lf 1558297154224275530) (lf 1130485979237498892) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 7969687071156861091852) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3473779) (lf 936831191234117654) (lf 1597575)) (node (lf 1335331) (lf 83568923951128) (lf 1335331) (lf 1335331)) (node (lf 7047094281) (lf 117653784674358) (lf 7047094281) (lf 7047094281)) (node (lf 131407143526599) (lf 1130496976098770982) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 6346382602072256233604) (lf 1008900880973791243) (lf 882796790993436704) (lf 6346382602072256233604)) (node (lf 11068532865973856059428) (lf 1035913683047727132) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16040714443) (lf 8486466149786613104704) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662171752) (lf 8559919828922833928200) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 117108257235091) (lf 102263641948218) (lf 8191210146121038413866) (lf 117108257235091)) (node (lf 93696104730988573316399126) (lf 1080958476085542956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 1035951066443415642) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640652350) (lf 7674701293364533772296) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 32437673631771) (lf 136348502523994) (lf 32437673631771) (lf 32437673631771)) (node (lf 864796144299262110) (lf 8855355988668131672116) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376087639) (lf 1044912087216488460) (lf 6376087639) (lf 6376087639)) (node (lf 3244351) (lf 7674593209172499939340) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 7969849206241004863510) (lf 4630814725)) (node (lf 99517413499043) (lf 864774698452910104) (lf 99517413499043) (lf 99517413499043)) (node (lf 113813212455107) (lf 1080990361923141686) (lf 113813212455107) (lf 113813212455107)) (node (lf 925801) (lf 1130525563669954602) (lf 925801) (lf 925801))) (node (node (lf 1302667) (lf 1035926877187244043) (lf 7010510435711887654948) (lf 1302667)) (node (lf 1433771) (lf 9150449837458353291292) (lf 1433771) (lf 1433771)) (node (lf 123709085556881) (lf 8486457149184428113996) (lf 123709085556881) (lf 123709085556881)) (node (lf 13651122103079349665842) (lf 7231799291609604079624) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7822230220957885309074) (lf 105560230330379) (lf 7674737355146901635140) (lf 7822230220957885309074)) (node (lf 532505) (lf 8265096202707324796972) (lf 532505) (lf 532505)) (node (lf 48934106603545) (lf 1117019159479009382) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 7674755336560062316552) (lf 3162383) (lf 3162383))) (node (node (lf 837756402512576650) (lf 1117019160485757030) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624713411) (lf 1035926877187555380) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315872) (lf 137998775877654) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490125) (lf 7674755338759085572108) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 864774695634010123) (lf 738675003700281370) (lf 1237127)) (node (lf 126455045701766) (lf 8265105198911463276568) (lf 126455045701766) (lf 126455045701766)) (node (lf 12249124497688531337228) (lf 8265096210403906191418) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13355938164705535475754) (lf 1130534361507938372) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 5436088337) (lf 116557292929078) (lf 8781587017975575740452) (lf 5436088337)) (node (lf 16174817425) (lf 9150548916650155622428) (lf 16174817425) (lf 16174817425)) (node (lf 963886882651390098) (lf 8855473095452583051340) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 991351) (lf 747672307484590088) (lf 991351) (lf 991351))) (node (node (lf 963857191877664902) (lf 963886877550231636) (lf 7969930297422576746566) (lf 963857191877664902)) (node (lf 105015911276699) (lf 1116987273641803820) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441764505) (lf 1130488177992351752) (lf 119311441764505) (lf 119311441764505)) (node (lf 3277083) (lf 7453151215494289850380) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 7822122132363240767512) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289221) (lf 954865381221548086) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181459523) (lf 1130496975293464602) (lf 7181459523) (lf 7181459523)) (node (lf 3440987) (lf 7674539170375017906196) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3539307) (lf 8560181044298291658772) (lf 286739)) (node (lf 12819095703) (lf 7896017195049270280216) (lf 12819095703) (lf 12819095703)) (node (lf 5436399625) (lf 1008918473160097846) (lf 5436399625) (lf 5436399625)) (node (lf 56631493189671) (lf 127551201411104) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1400971) (lf 963856087935844363) (lf 8781415875692177211418) (lf 1400971)) (node (lf 102816082665643) (lf 8264952078723155656732) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 9150666026733141884986) (lf 5302214727) (lf 5302214727)) (node (lf 7449927727) (lf 1130534363252768862) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 864793387331960843) (lf 8781541983078813581350) (lf 12013756563)) (node (lf 99517816152213) (lf 8264952087519248678956) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 9150621005030519259220) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712007896) (lf 7969741112153366380552) (lf 16712007896) (lf 16712007896))) (node (node (lf 5972893705) (lf 1080981565829988363) (lf 5972893705) (lf 5972893705)) (node (lf 35738356244527) (lf 7896071253637961613364) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765570287405265141786) (lf 1130493675819008012) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391789) (lf 747674506507845644) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3408249) (lf 7010501420816051503126) (lf 1335443)) (node (lf 6644129827) (lf 1080947480969265176) (lf 6644129827) (lf 6644129827)) (node (lf 12101532535098593280008) (lf 1080981565829988406) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 9076870068535266394278) (lf 1130514568285077542) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046286980775231620) (lf 1116987274916986924) (lf 855777391849848864) (lf 7527046286980775231620)) (node (lf 11611234469) (lf 7084387479601361141788) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092566125297862) (lf 1035933474257322048) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194345) (lf 666607513789169672) (lf 16175194345) (lf 16175194345))) (node (node (lf 86321931657349) (lf 1116994971229945914) (lf 8560262121186212380714) (lf 86321931657349)) (node (lf 8120623157) (lf 7822284272944942678060) (lf 8120623157) (lf 8120623157)) (node (lf 135804653068439) (lf 126450951569498) (lf 135804653068439) (lf 135804653068439)) (node (lf 3219847) (lf 7305793433487435923464) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 1035951066443415563) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592317) (lf 8265096207105371308084) (lf 4362592317) (lf 4362592317)) (node (lf 123160269340878) (lf 137998641659924) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162439) (lf 7010528436916257636364) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 7305793441184017317910) (lf 13221568645)) (node (lf 12148121765) (lf 7896125281440327368728) (lf 12148121765) (lf 12148121765)) (node (lf 112163810721930) (lf 1117024657037197366) (lf 112163810721930) (lf 112163810721930)) (node (lf 136905372803303) (lf 1130512370872401982) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433735) (lf 1080962874132037643) (lf 8191102056431446442020) (lf 1433735)) (node (lf 11745452199) (lf 918820093004709916) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118928) (lf 8265105227498765598796) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023603) (lf 7969669054559328321544) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1116998268757737483) (lf 8781541999571487998020) (lf 1237015)) (node (lf 34638710399019) (lf 963864884297777196) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901719) (lf 137999045009434) (lf 8120901719) (lf 8120901719)) (node (lf 3293455) (lf 8560226073697495678984) (lf 3293455) (lf 3293455))) (node (node (lf 33537319477275) (lf 136348502524010) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161600707) (lf 8486511179185817124916) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 1130507970141470742) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391829) (lf 8781587004781436207116) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73733) (lf 83568923705355) (lf 882790193923620890) (lf 73733)) (node (lf 2617548809) (lf 83569997987864) (lf 2617548809) (lf 2617548809)) (node (lf 121509793849541) (lf 963872580879171642) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194667) (lf 1130525565549002822) (lf 7584194667) (lf 7584194667))) (node (node (lf 1187977) (lf 9328869430) (lf 8560054953404329705510) (lf 1187977)) (node (lf 131954281660560) (lf 1080949679992815644) (lf 131954281660560) (lf 131954281660560)) (node (lf 12544308436063486623764) (lf 963886874530332756) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974951) (lf 972852292208558088) (lf 974951) (lf 974951))) (node (node (lf 13745439023113) (lf 1008922871206674443) (lf 8191327255104513048646) (lf 13745439023113)) (node (lf 1126004372998078618) (lf 963869282075590708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136904298930389) (lf 1130494775062216712) (lf 136904298930389) (lf 136904298930389)) (node (lf 3473693) (lf 6272568601973985820684) (lf 3473693) (lf 3473693))) (node (node (lf 990878240020267148) (lf 702645111867277336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 1035930175722176566) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 1130514567479771162) (lf 1859747) (lf 1859747)) (node (lf 3277151) (lf 855765297221861396) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 8191291198819703324692) (lf 1106053)) (node (lf 35736342732825) (lf 810731502924365848) (lf 35736342732825) (lf 35736342732825)) (node (lf 5973352517) (lf 1117004865827602486) (lf 5973352517) (lf 5973352517)) (node (lf 108203214755541699262988326) (lf 1130496975964553252) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 42334217805837) (lf 85769020735499) (lf 7674728324857902694426) (lf 42334217805837)) (node (lf 783720904639398026) (lf 9150395794262824747036) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 9150503900445091135552) (lf 7449731143) (lf 7449731143)) (node (lf 131957436235982) (lf 5682227753418909384712) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 29139004497941) (lf 963872580610506763) (lf 8191291208715307974694) (lf 29139004497941)) (node (lf 12148048020) (lf 864785690750533676) (lf 12148048020) (lf 12148048020)) (node (lf 103367511432038939215151174) (lf 1035945568885227606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 208914994790460) (lf 7010528434717234380808) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 119307280490633) (lf 123154631229530) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341815) (lf 864790091615698996) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 1130507969470382092) (lf 14832804045) (lf 14832804045)) (node (lf 3522869) (lf 909804095509102604) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3506553) (lf 7305658333195195957270) (lf 1089541)) (node (lf 15235063971) (lf 837753099614896152) (lf 15235063971) (lf 15235063971)) (node (lf 58829040083011) (lf 7114276918) (lf 58829040083011) (lf 58829040083011)) (node (lf 9076870067985174806694) (lf 1130531060959739942) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385055) (lf 864790088797028363) (lf 972885277557686304) (lf 385055)) (node (lf 95119165653132) (lf 837755298638151708) (lf 95119165653132) (lf 95119165653132)) (node (lf 7583965261) (lf 8486511185782886891584) (lf 7583965261) (lf 7583965261)) (node (lf 958563) (lf 7969660047360073564168) (lf 958563) (lf 958563))) (node (node (lf 117108257235077) (lf 954868679756480523) (lf 7969876249829001691198) (lf 117108257235077)) (node (lf 450585) (lf 7822338316140471222316) (lf 450585) (lf 450585)) (node (lf 9076798002144061571222) (lf 136347495776346) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3350935) (lf 8191237149027105013768) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 1117015860944044039) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047702560) (lf 9150539922645040398388) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1008928926440472734) (lf 1130507970007253012) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3408201) (lf 8781415867995595816972) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 7674737329858134196246) (lf 11074183301)) (node (lf 1368103) (lf 8855355973274968883224) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 8265006138411358617658) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030211084363) (lf 1130525565012131902) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1695919) (lf 102258474139655) (lf 8560145024297365651492) (lf 1695919)) (node (lf 16040452263) (lf 8265096193911231774748) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 112157300310092) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 693629111553441800) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 112159514902604) (lf 8781587035567761784900) (lf 84023517546404981246148614)) (node (lf 34638576115739) (lf 1116987273641672748) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287332377) (lf 138001997799494) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 8560289124092278980616) (lf 3162391) (lf 3162391))) (node (node (lf 33537319477269) (lf 1117024657037197323) (lf 33537319477269) (lf 33537319477269)) (node (lf 8338874188302428700867) (lf 1035926877456089140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958095064) (lf 1130517865746268182) (lf 123709958095064) (lf 123709958095064)) (node (lf 3539285) (lf 6124994653782087483412) (lf 3539285) (lf 3539285)))) (node (node (node (lf 684626317392527492) (lf 1035911484024225803) (lf 972862187813208090) (lf 684626317392527492)) (node (lf 7046750217) (lf 9150593950447406153752) (lf 7046750217) (lf 7046750217)) (node (lf 114912724033677) (lf 102261695660090) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194605) (lf 1130522267282505802) (lf 7584194605) (lf 7584194605))) (node (node (lf 1543675923) (lf 126450682740747) (lf 8560145025396877279270) (lf 1543675923)) (node (lf 3959857203) (lf 8855446047466539712540) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 8855401042256591503444) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 6125057697579801018376) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233367) (lf 1080980466318344203) (lf 8781650087062056714310) (lf 48930482233367)) (node (lf 4362575931) (lf 98963160481844) (lf 4362575931) (lf 4362575931)) (node (lf 1117015867454570708) (lf 1130512367248523272) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211553) (lf 6051225687487578062860) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 7084324427007554584600) (lf 2214846487) (lf 2214846487)) (node (lf 127008023109831) (lf 918839882200645686) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638225061) (lf 1130531060154433562) (lf 15638225061) (lf 15638225061)) (node (lf 3440993) (lf 936830091722489876) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 8781623037976501747732) (lf 1597573)) (node (lf 53330676293657) (lf 864774695634255896) (lf 53330676293657) (lf 53330676293657)) (node (lf 5973254153) (lf 1035944469373550646) (lf 5973254153) (lf 5973254153)) (node (lf 131407277777063) (lf 1130514568150859812) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112710479126669) (lf 1116978478823964700) (lf 8191264180520473935898) (lf 112710479126669)) (node (lf 1417261) (lf 954848888547098652) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 954868681233039424) (lf 14966989007) (lf 14966989007)) (node (lf 1080995317645164718) (lf 7305541231908302716936) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 83417800140907063963435012) (lf 1008908580441292858) (lf 8560289140584953397286) (lf 83417800140907063963435012)) (node (lf 3691307031) (lf 94564040228908) (lf 3691307031) (lf 3691307031)) (node (lf 119311441748119) (lf 1008923971389489238) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986864191) (lf 8781415865796572561416) (lf 7986864191) (lf 7986864191))) (node (node (lf 972861642219094152) (lf 7114276871) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691405471) (lf 918833286070501428) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 936825696159399948) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 8560027917512914272268) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 8191102048734865047574) (lf 4630585349)) (node (lf 12013887651) (lf 7896071238244798824472) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 123152416636982) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584161895) (lf 1130512369530224682) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187975) (lf 98965106933812) (lf 1071965570347876384) (lf 1187975)) (node (lf 7449468971) (lf 8855274910680699322396) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 9150620994035402981440) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974899) (lf 675614713043927048) (lf 974899) (lf 974899))) (node (node (lf 117110136348821) (lf 105559156588555) (lf 8560181067388035842110) (lf 117110136348821)) (node (lf 8120705077) (lf 918828889097732140) (lf 8120705077) (lf 8120705077)) (node (lf 1777753) (lf 9150621011627589025888) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 7969885227341442498568) (lf 3178765) (lf 3178765))) (node (node (lf 6862900449933387776138) (lf 126450951569419) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 963869283418030132) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 1130517865612050452) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375437) (lf 7969876222341210996748) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 83571943850008) (lf 7674755344256643710998) (lf 188423)) (node (lf 6912663591) (lf 8265096191712208519192) (lf 6912663591) (lf 6912663591)) (node (lf 44535388872717) (lf 918836584605384762) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076801067) (lf 1130514570298343492) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 2214731789) (lf 105557411676171) (lf 8191246171619522560036) (lf 2214731789)) (node (lf 16174817455) (lf 9150539909450900865052) (lf 16174817455) (lf 16174817455)) (node (lf 14295916739) (lf 1008918473831350348) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 7969687068957837836296) (lf 991349) (lf 991349))) (node (node (lf 118208171548823) (lf 112157300195339) (lf 7674755370644922777670) (lf 118208171548823)) (node (lf 11584834534455804051482) (lf 9150593961442522431532) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510288921) (lf 138004682154094) (lf 6510288921) (lf 6510288921)) (node (lf 3293463) (lf 6124985642184786214924) (lf 3293463) (lf 3293463))) (node (node (lf 10478020867438799912972) (lf 702645108377616408) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 117111747289283) (lf 1116991671688314932) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 1130534358420930582) (lf 1859683) (lf 1859683)) (node (lf 3473751) (lf 6125012668180596998164) (lf 3473751) (lf 3473751)))) (node (node (node (lf 83572548509828) (lf 1116976278524854283) (lf 7453232287984164061210) (lf 83572548509828)) (node (lf 860169) (lf 774704903854850076) (lf 860169) (lf 860169)) (node (lf 990906280989769868) (lf 1008908578226700346) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7584211051) (lf 972891876573773904) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570256915) (lf 9329000502) (lf 7674728331454972461094) (lf 5570256915)) (node (lf 12148170899) (lf 9150620974244193681436) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 1080980466318393428) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 7969732104954111623176) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619751945) (lf 117656804606038) (lf 8191327260602071187536) (lf 18143619751945)) (node (lf 4362575925) (lf 7822257255745224917044) (lf 4362575925) (lf 4362575925)) (node (lf 1117015867454554264) (lf 1130525561388253192) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227943) (lf 7231817308207136849932) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 774702704831594520) (lf 4228112411) (lf 4228112411)) (node (lf 1035945575865442438) (lf 1008911876090232886) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15571108004) (lf 138000118136864) (lf 15571108004) (lf 15571108004)) (node (lf 3408231) (lf 8560027921910960783380) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 548871) (lf 3441003) (lf 7453367392674450538516) (lf 548871)) (node (lf 10671579287) (lf 7084360455804573614104) (lf 10671579287) (lf 10671579287)) (node (lf 4765294601) (lf 954875276826345526) (lf 4765294601) (lf 4765294601)) (node (lf 61029942616135) (lf 138002668584992) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 864776894657298443) (lf 7453250302382673575962) (lf 614411)) (node (lf 90068884478223274941366282) (lf 6862999529118679597084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 9150620990736868098106) (lf 5436465223) (lf 5436465223)) (node (lf 7449960527) (lf 999917872384557144) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403111059) (lf 136348502523958) (lf 7969885243834116915238) (lf 10403111059)) (node (lf 4094074901) (lf 7527082324569524437036) (lf 4094074901) (lf 4094074901)) (node (lf 990910679573102740) (lf 9150593983432754987092) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712122600) (lf 7305658325498614562824) (lf 16712122600) (lf 16712122600))) (node (node (lf 2214797321) (lf 1035945568885194763) (lf 8560289168072744091736) (lf 2214797321)) (node (lf 4094009373) (lf 9150422829054728552500) (lf 4094009373) (lf 4094009373)) (node (lf 1558297154224275482) (lf 1130488178260787212) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 8191048000041778364428) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3506547) (lf 972859988789952534) (lf 1204363)) (node (lf 2885984291) (lf 1008889885857595416) (lf 2885984291) (lf 2885984291)) (node (lf 7047159817) (lf 1008923970718318646) (lf 7047159817) (lf 7047159817)) (node (lf 135805726941383) (lf 1130507971215212582) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7526974222789667537028) (lf 1035922479140667403) (lf 936839987327189024) (lf 7526974222789667537028)) (node (lf 11068532865973856059404) (lf 85769020948508) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14966972615) (lf 8855401031261475225664) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662138960) (lf 8781280757807751200776) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 99516339626131) (lf 102261695397899) (lf 8781541985277836836906) (lf 99516339626131)) (node (lf 4362526773) (lf 1116987273641377836) (lf 4362526773) (lf 4362526773)) (node (lf 119311441649815) (lf 123152416637018) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640521278) (lf 7969849198544423469064) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 50029859676187) (lf 136347495645195) (lf 50029859676187) (lf 50029859676187)) (node (lf 105565935485086) (lf 9150503893848021368884) (lf 105565935485086) (lf 105565935485086)) (node (lf 105784551419033653416149022) (lf 1130534357749841932) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 7969741114352389636108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 8191210135125922136086) (lf 9463472261)) (node (lf 11611185315) (lf 8855301930079440338968) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 1117019159478976566) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 991337) (lf 1130531061228175402) (lf 991337) (lf 991337))) (node (node (lf 1433739) (lf 98965107064884) (lf 7305658340891777351716) (lf 1433739)) (node (lf 1433767) (lf 7822338307344378200092) (lf 1433767) (lf 1433767)) (node (lf 132506252353681) (lf 954875278302806092) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056439) (lf 7305586267904576503816) (lf 2056439) (lf 2056439))) (node (node (lf 7822230218758660702340) (lf 105562445267008) (lf 7969885260326791331908) (lf 7822230218758660702340)) (node (lf 991297) (lf 8486457131592242069548) (lf 991297) (lf 991297)) (node (lf 6510288983) (lf 9150666050922397696102) (lf 6510288983) (lf 6510288983)) (node (lf 3211535) (lf 8560199052099731406856) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 1117019159478976523) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 98963160776756) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457250336) (lf 1130493676490096662) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178833) (lf 7969903243938975268876) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 918817891967762443) (lf 747682203089240090) (lf 1368199)) (node (lf 126455515504774) (lf 8486466127796380549144) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912724082885) (lf 954865382698156090) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164705535279146) (lf 1130514570432561222) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 9731940489) (lf 117656804573238) (lf 8191327236412815376420) (lf 9731940489)) (node (lf 105564794618000) (lf 1008892084881145884) (lf 105564794618000) (lf 105564794618000)) (node (lf 1744981) (lf 9150621000632472748108) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 882780298318970888) (lf 8121147495) (lf 8121147495))) (node (node (lf 963857191810515078) (lf 963886874261880843) (lf 8191291226307494019142) (lf 963857191810515078)) (node (lf 105015911211163) (lf 864790088797044788) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930391) (lf 137997836353544) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293467) (lf 7674512144379207122956) (lf 3293467) (lf 3293467))) (node (node (lf 86321998758028) (lf 7895909108658213191704) (lf 86321998758028) (lf 86321998758028)) (node (lf 13758931077) (lf 963872580610506806) (lf 13758931077) (lf 13758931077)) (node (lf 7181459491) (lf 1130507970409906202) (lf 7181459491) (lf 7181459491)) (node (lf 3473755) (lf 7969687075554907602964) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548883) (lf 3211631) (lf 7674755343157132083220) (lf 548883)) (node (lf 14966579351) (lf 810731501850624024) (lf 14966579351) (lf 14966579351)) (node (lf 7047159879) (lf 1035940071326974006) (lf 7047159879) (lf 7047159879)) (node (lf 61029808136231) (lf 138004279394336) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 85767946993675) (lf 7453340374375221149722) (lf 1663115)) (node (lf 102815948431523) (lf 8486313007608072929308) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 7822338327135587500096) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 1130534363923857512) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161240211) (lf 918836583665713163) (lf 8560199068592405823526) (lf 14161240211)) (node (lf 12148162724) (lf 810742498040643628) (lf 12148162724) (lf 12148162724)) (node (lf 48934106488855) (lf 1080980466318524500) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056379) (lf 8191102041038283653128) (lf 2056379) (lf 2056379))) (node (node (lf 84122774184073) (lf 1117010364392734806) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592315) (lf 864790090541957172) (lf 4362592315) (lf 4362592315)) (node (lf 15101305045) (lf 1130494775330652172) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 855760899175350284) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3424633) (lf 8560027923010472411158) (lf 1597587)) (node (lf 11208532131) (lf 1116976278525100056) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1117010363385823286) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 1130517866820010022) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 139275) (lf 98965106638900) (lf 891817184522125344) (lf 139275)) (node (lf 11611234445) (lf 7527109337371195686940) (lf 11611234445) (lf 11611234445)) (node (lf 1712209) (lf 105560230543424) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 7231790284410349322248) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516339658901) (lf 1116994970222805003) (lf 8781650071668893925418) (lf 99516339658901)) (node (lf 532535) (lf 864785692495446060) (lf 532535) (lf 532535)) (node (lf 135804116066455) (lf 1080990361923141722) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 7453367386077380771848) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 123152416636939) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356260897) (lf 8486457135990288580660) (lf 35738356260897) (lf 35738356260897)) (node (lf 1008928926440472734) (lf 1130493676355878932) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211591) (lf 7305676342096147333132) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 7453367393773962166294) (lf 10000375941)) (node (lf 11611185285) (lf 8265060162915189489688) (lf 11611185285) (lf 11611185285)) (node (lf 113263322349706) (lf 7822284280641524072506) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712081641) (lf 1130514569895690302) (lf 16712081641) (lf 16712081641))) (node (node (lf 1695879) (lf 1116991672695062580) (lf 8560036937906308562980) (lf 1695879)) (node (lf 12819226795) (lf 9150503880653881835548) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 9150548943038434689100) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056419) (lf 8191029983444245594120) (lf 2056419) (lf 2056419))) (node (node (lf 47832447000599) (lf 1116998270033264704) (lf 7969930296323065118788) (lf 47832447000599)) (node (lf 34638710399003) (lf 1008900880974168108) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973401625) (lf 137999716098084) (lf 5973401625) (lf 5973401625)) (node (lf 3326223) (lf 8781587002582412951560) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 136347495776267) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1008905279691817012) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179345) (lf 1130511268676403222) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424597) (lf 8191327223218675843084) (lf 3424597) (lf 3424597)))) (node (node (node (lf 139273) (lf 1008889888475185176) (lf 891797393312579610) (lf 139273)) (node (lf 7046750245) (lf 1116976278525394968) (lf 7046750245) (lf 7046750245)) (node (lf 112713566560397) (lf 8265105217603160948794) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742797) (lf 1130531063107223622) (lf 7315742797) (lf 7315742797))) (node (node (lf 14026940553) (lf 123154362794038) (lf 7305766428382346068006) (lf 14026940553)) (node (lf 131954281644176) (lf 1116978477548650524) (lf 131954281644176) (lf 131954281644176)) (node (lf 102762974708232082422267924) (lf 8265105231896812109908) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974935) (lf 999873890375434248) (lf 974935) (lf 974935))) (node (node (lf 1677910037) (lf 1035944469373550603) (lf 8560262136579375169606) (lf 1677910037)) (node (lf 1126004372998013082) (lf 98962086740020) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709622493337) (lf 1130496974085505032) (lf 123709622493337) (lf 123709622493337)) (node (lf 3490077) (lf 7231799293808627335180) (lf 3490077) (lf 3490077))) (node (node (lf 120956816359564) (lf 9150287705672744402968) (lf 120956816359564) (lf 120956816359564)) (node (lf 6912925767) (lf 102261695397942) (lf 6912925767) (lf 6912925767)) (node (lf 15504007363) (lf 1130517866014703642) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 882786895388737556) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 8781587009179482718228) (lf 1138821)) (node (lf 53328528777241) (lf 8855247886883911794712) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047094341) (lf 963886874261880886) (lf 7047094341) (lf 7047094341)) (node (lf 108203214782563847118569510) (lf 1130507971080994852) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 80999653353768227677749252) (lf 1080949679992307723) (lf 7674737332057157451802) (lf 80999653353768227677749252)) (node (lf 837765199746654346) (lf 837755296490635292) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449862223) (lf 954868680159297600) (lf 7449862223) (lf 7449862223)) (node (lf 131957436235950) (lf 630578716770140168) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 46731190542357) (lf 102260621656075) (lf 8560226090190170095654) (lf 46731190542357)) (node (lf 4228309043) (lf 918828887084285996) (lf 4228309043) (lf 4228309043)) (node (lf 103367511432038939215151126) (lf 117654858448982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056413) (lf 7305676339897124077576) (lf 2056413) (lf 2056413))) (node (node (lf 84122707067016) (lf 126452897726554) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228341807) (lf 8855301945472603127860) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 1130511268005314572) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 936825693675978764) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3187075) (lf 7453232285785140805654) (lf 872488965)) (node (lf 11476983971) (lf 8264979098121896673304) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 131948912263222) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908841) (lf 1130534359494672422) (lf 1908841) (lf 1908841))) (node (node (lf 647215) (lf 954862082686615563) (lf 999906875724562464) (lf 647215)) (node (lf 1433647) (lf 8264979100320919928860) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1008911876761583680) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 8559955857719852957704) (lf 958547) (lf 958547))) (node (node (lf 117110136316053) (lf 963875882433953856) (lf 8781532989073698357310) (lf 117110136316053)) (node (lf 991287) (lf 918828888023990316) (lf 991287) (lf 991287)) (node (lf 9076770979996205891734) (lf 1117024657037197402) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3482023) (lf 8560172030501967134728) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897477251082) (lf 1117015861950873696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581246) (lf 963869282344288308) (lf 1581246) (lf 1581246)) (node (lf 122609909481630) (lf 1130511268542185492) (lf 122609909481630) (lf 122609909481630)) (node (lf 3424585) (lf 7453340366678639755276) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221666949) (lf 702645106632753163) (lf 7969885235038023893014) (lf 13221666949)) (node (lf 3691307043) (lf 9150503878454858579992) (lf 3691307043) (lf 3691307043)) (node (lf 44535388921869) (lf 8486367067296275890234) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030211084331) (lf 1130531062570352702) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 7600842271574581133446) (lf 102258474139659) (lf 7453376408669798318116) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 8486457122796149047324) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 1080976068271882316) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 6051225685288554807304) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279848181766) (lf 1008918473160097803) (lf 8191327254005001420868) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 8486511174787770613804) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901717) (lf 138002266234954) (lf 8120901717) (lf 8120901717)) (node (lf 3211543) (lf 8781650052977196253192) (lf 3211543) (lf 3211543))) (node (node (lf 10478020867438799962132) (lf 1117024658312331376) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1613893) (lf 8855473082258443518004) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 1130522263792844822) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359063) (lf 7305586274501646270484) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79174032212100) (lf 83569997447179) (lf 1071941381091754010) (lf 79174032212100)) (node (lf 303113) (lf 9150620972045170425880) (lf 303113) (lf 303113)) (node (lf 121509793800333) (lf 1080966172667232314) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 1130525565817438282) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 126453166161974) (lf 8781505954281794551846) (lf 1812111379)) (node (lf 3959873587) (lf 9150593952646429409308) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237829) (lf 9150548947436481200212) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 6272631650169745866760) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910025) (lf 1117009264881107028) (lf 8191291228506517274698) (lf 1677910025)) (node (lf 4094124085) (lf 1080962874132054068) (lf 4094124085) (lf 4094124085)) (node (lf 1008925627905638552) (lf 1130514566271811592) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244321) (lf 6125012663782550487052) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 7527046284777389129752) (lf 4228128799) (lf 4228128799)) (node (lf 963883583311200390) (lf 954868679756480566) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15235326117) (lf 1130534358689366042) (lf 15235326117) (lf 15235326117)) (node (lf 3490145) (lf 972858889278324756) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 6125012669280108625942) (lf 1138823)) (node (lf 87045020344130017658339344) (lf 918817891968008216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7046995977) (lf 116555346772022) (lf 7046995977) (lf 7046995977)) (node (lf 135805324288199) (lf 1130525563267301412) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293049477) (lf 94561624227851) (lf 8191327230915257237530) (lf 95118293049477)) (node (lf 24741897609229) (lf 963856087936057372) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 9150539929242110165056) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 7453115184498247565320) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 83418980840614172431630340) (lf 1035930175722176523) (lf 8781650069469870669862) (lf 83418980840614172431630340)) (node (lf 34638307680279) (lf 1008900880973873196) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610110881991) (lf 8855446079352376918102) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986733119) (lf 7231979435594699227144) (lf 7986733119) (lf 7986733119))) (node (node (lf 118757524684936) (lf 7114276875) (lf 118757524684936) (lf 118757524684936)) (node (lf 864796144299262110) (lf 8265060178308352278580) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034775) (lf 1130517865075179532) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473723) (lf 6272640659568023879692) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 8560036930209727168534) (lf 1409392645)) (node (lf 15235113123) (lf 864774697379168280) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 1080987063388209206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032807) (lf 1130514568553513002) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302673) (lf 98962086723595) (lf 936859778536783904) (lf 1302673)) (node (lf 4228243495) (lf 9150422815860589019164) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 1116998268758081600) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 6051207670890045292552) (lf 811091) (lf 811091))) (node (node (lf 117110136283269) (lf 1008911876090232843) (lf 8781587032269226901566) (lf 117110136283269)) (node (lf 434201) (lf 8855355984270085161004) (lf 434201) (lf 434201)) (node (lf 53332287348821) (lf 1080987063388291168) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 8191246156226359771144) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 126453166194790) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570650179) (lf 8855401024664405458996) (lf 5570650179) (lf 5570650179)) (node (lf 53332689952801) (lf 1130525562193559572) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391821) (lf 7453376395475658784780) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 83566507786251) (lf 7969930271034297679894) (lf 319495)) (node (lf 88859811120685952352403462) (lf 954846691000483864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124497688531386436) (lf 8265060181606887161914) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61030076604459) (lf 1130517868833275972) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 105562444922934) (lf 8781541981979301953572) (lf 5435957261)) (node (lf 12953428113) (lf 963856088204754972) (lf 12953428113) (lf 12953428113)) (node (lf 14295916691) (lf 8855446073854818779212) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 8559982879317617229832) (lf 958549) (lf 958549))) (node (node (lf 711652314142883974) (lf 1080976068271767563) (lf 8191264204709729747014) (lf 711652314142883974)) (node (lf 11584834534455803985946) (lf 1035922479409578028) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8120901657) (lf 1130480481410842632) (lf 8120901657) (lf 8120901657)) (node (lf 3162395) (lf 7010429357724455305228) (lf 3162395) (lf 3162395))) (node (node (lf 86322065875085) (lf 6862891440528599253016) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931139) (lf 9150666023434607001652) (lf 13758931139) (lf 13758931139)) (node (lf 7181492323) (lf 137999044313114) (lf 7181492323) (lf 7181492323)) (node (lf 3490135) (lf 7010456383720266088468) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1138699) (lf 1116976279800709144) (lf 7674593216869081333786) (lf 1138699)) (node (lf 1400875) (lf 8264916049926136627228) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 8855446063959214129210) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929871) (lf 1130522267685158992) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10134659219) (lf 131948911968263) (lf 7969876236634862157862) (lf 10134659219)) (node (lf 12550824099) (lf 1080949679992946716) (lf 12550824099) (lf 12550824099)) (node (lf 990910679573217476) (lf 1117009263874228308) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136356019618006) (lf 8560027915313891016712) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 2214797333) (lf 117653784674315) (lf 8560262142076933308496) (lf 2214797333)) (node (lf 4362575917) (lf 837768492777685044) (lf 4362575917) (lf 4362575917)) (node (lf 52232909905995) (lf 1130531058946473992) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260711) (lf 7305604284502109274124) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 8486276976612030644248) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 1035933474257109046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127558517031076) (lf 138001460477984) (lf 127558517031076) (lf 127558517031076)) (node (lf 3424615) (lf 8560036929110215540756) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p38261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c8610483a8a63f0a6414b802d01a2492a98ec3b718014c6e18c8de2a4ef081c93b531781161c3c98b531981161c3c01b80391b2a36d498bc10103be070a98ac2f7072a0d72989c17102da36b241dc83b0e2921264258849247d4c466f2865f1bd947168e28d64a61f012403c52f78926123c97b52db81ce4b6a986c101250949c605f80c524e136ae9868dab1b0607246c34dab83a6072c6d5530d9b5a377c0e78d888d17017c3a5877f01721a2c12f530b850e4a5605c92950f091e0e41b8782a613012c03c53079c7e47e471e530588964bb42289303806e0262980c8290ef94bfe6e58db31ade4bf60b68150a5f735dc8fc8d74a5931c3c03f8083010a378c712820925914bc6978805d0e1e054c28483a10756088c2dc85ad0b4638ca97cc491092a4bde71691f91c554bd602e80b9255a0562978c0f301f24bc23ccc84b0f314bce1e28480a5e34a146f152ef863a310a976c08f23f2112c6cc846b1cd14bae716860f1ccd4ba641c873ea35b378c6f6860f23f237aa40fc6c50e2a46b440f52e78e4e4b9638a91ad10914b8e73492c51d0121064208714a5c3014405252c5894e4b1296fc1f3039602e404c92dd8e8a20dc39e52db8112011c05252d98e1e19f4641528f80ca1c5c94792d78e2e011c02481eca4ff126493f474f89221254733473581721cd43a752d58e9202e2969c8290f614b4602f80611c554b3e112829aa4ff022493f52cd877a4b2e28983f0a593492c16792c7805a0a6a962c52b0b6d4b0e32f83bd0b02110a93bc08b24ed4b068fc8e6ca57f1d640a852bd81e603e49428de4a57703e495552b98096470295bc04b23994ad60248072a567023c24c80d6a5634ab405c52aba55602e2957c8290eb14ab63ac88290e914aae3a591f102a14aa632f8dd2a54f020c0428de4a54b0c4412952a387be17ea70cc8370ea91ca602e87288ecb20443b243bb9c3235a42038e1a808b089c042847508d6399473d80450776004a950c60507e14a7e1d5821ea53b0eac1d0529b83f6054294cc06300e54a5e8fc846f08d639c473284011d094a5641c8746a5271dcc1105291843e02e493ad2750ee54a3e0f4928d831e01d2945c04700ed4a26387928781160702939d273039602246d347318e1e1cb616483a88e5303e405c87450e8e1d24394872d0e621dcc3b08759044206d42cf8152a50b082492552838eb620443bf5281843e04743ba875190721d4293dc70f011a49ea93fc46b0895479e04791e6a4fb2134402c83f100949de3879276a4f70b3c14b5279811649da932d26b24c949de08381c4a4eb20dc3a25273838e07240e58dc11b4e49c602780a4a4df124c247926d9ce247e473d526b8e1e032c06683a8a4cb49a492c92651b01496692c8076a4d31c3c933c0bf01820ea2932c27704e2388c71b926380ce4986169925f845e098292ec06324b5206635287378e6e206292dd1cf24b31b3c025804d0c01495e0738074a4ab1b94392919fa33e1c0a929c01d0062094a928c04d2381493e07380768e77212439d88130d49493607682eaa4971c3c1d1c08b03890e861d180d1074149262ad84b90c864812923c59509fd49162b18708a48708e411d86da8e731ce441a5241842e171231fc6e70c7e1c0a0ebc1ad03ad48fe3728726a4631bcc1f785148b8f1c542e39231107908ce1198032a47b1bec2b58708a4771bc43935239825e48de17c8310a46b170c919c7cd246320fc3f9522f89b61594916c59702621402915c2f9245304dc18852278d020fbc8b552258a8e0fbc8b8482390461b123b5c76b0f9f20c43e7522380e2153c76652218c9a487e37c8706a43b1fa43fc87a0a4371f2c3f0c84b0fc148663f0884b1055485e36287e51062208a90ac51524271f2c3ebc84b0fad4846387836d06de0bfc14a479390621e4a907c2e505ba035a04ec599013a07aa906c2cf0525482e2ca83e308f1482639186a3240f21244258812a40b1c0c901c5c309a320bc41887f48993132406184d0a4031b7c2a084d509d547fe00c802f07d547f61b6837123f7023411882cf052901e60318078888f0f2c22351f9811e12841e5844ea3ef47dc7a4840b1e7947de8fa8f4d081e3cea1b8c70f06e147d621084091e8147ce03483f90dfa0fda8f8c8110eb547be17c830ea3db03240678032846708cc11a86daa3d701a425083f6a3d3023c6be91e78946113a8f2c6fb0b59478e35982cb23c312ac06b51df8b2211f28eec6c90daa14d28edc6f90e15476624284bca3af00bc1e383c902920c3436d51d581fe050a8e9c5910901474603191cf81da01da8e6c06300ed14e6165869c888f023c25084468a6714e43658532a3971c5c2ed51c98b9a1c628e3c49d099e02fc2d951c59aee16046be51bb811e0f148dd51c3893616c603483c307f116b62d880d30b59470603180ef00ed46fe24e85b2a37b018c0778074a377119c24c8446a373126c1fb51b789c2138c36c830f236b09441248032a367166438c51b1886e19bc2c291af8e2a1f848d6c84b107546ae33784370ccd46a615291a78e2a1e3c40d8842a34b1b448d1c5910e31468621b858aa33f20ac8cec84b1091466e08781bea333137426f8032a32f19d43545195846e0b3413451938b3e13642c251918a9a156c613518f868e463619b8bf90a922ff28c5cca90a8e32ea381c6dd0e05) (ReplayFast.packedGroup 6 0x18743148ddb08263742979d277041637641048dcd02fa372413d8ddb25e610d606980d10c3a1a7a0bec20b041249dc0f880d301a2016c0be84351b8a37346ec80e1057e4e349c780b90e9220a43be826d1b8e4dac6e5822904be181434f92f38e423772965c49724dd10d60d1850d041209b413a939b2596385c21a8e56a5974b2c06880bf27360bb41368275272205f40d1850d041607c4069805b26964e1c408939d273e4bcc39093431c3d4e7e1058e0f272e3a343568e8a9c1f383c3568e10a73b1c3c1c78be8a5e709b413a81a30a1a0344069820b017e4e6c176934b018a1c5c32f87211cee3a2c225844f0d624bca9ccce0523f2380a9cbc7790eb607c4062805b0e1e05c40a8815701e6167c0e181c704414d2e9ce936b1c8a4e6472352cb81a202fc9cd82ed04da09d49c8820b25964d2c9cb939d9c3e388439086ad1c454e6e13682752722082c06980d107564b2c9a593971c2a387c98f82e10d361c84711539784164dac7228e47272e4e663569394a72f4dac06980d10d364e563908e48a72737f49b58df8a72302fc06880e101b6038c6fc8e0f1b12381c159938b8d620baa9a5c17d0346143410581f101a6034402d938710221d6c3bc92751c16383c390937b1c2149d60f880c500b61c3c0b89274a59705f40d1850d041608240f880d301a2031402d870f1bfe385c070817126d638e49c388110eb61de493ac151043e03cc9c5417d83461434105820903e2034c06880c500b605f41908dff1caa09b413a825904ba03840b88e171cae4dac71c8085086a0eac93a869b1cb2125c32f80b91c9e1d248fc844f105239341dc87b1259549d635686b11cb2394424b85bf11f302e493a8222886b4dac71c80d3017e0344062871705da4d0c35686b11cb2197c727825788964bcc227417da4ee082c6ec938d0412373415f8dc501c2068c28681f101a60344062805b0e1e4e3c05c8745106e1cf40be8d85006e095c9a58da90202070c0e38099012e114414e844b263e374c6e584570cbe37545228ddc84af49dc0be8d85006e082c6ec938d0412373415f8dc501c207c402d80d1271e02e43a388390e561d1441b87730e7a068c28680bf018a1c3c12b84350386071c10f809707560a741734435a4ee371406980c5005e03cc080844f002636a46e9843503a602620bed277041637649c682091b9a0afc6e280e103e2016c068938f01721d1441b8773262e36a40be826d1b8e23e4970538f810a02046e5937d1b094e3624784931ba647e46e8538b838e070a94fc2091bfe05c4070820b1caa07c402d929f1b6a03d40a985131c9a47e47278087091e02e294fc2091bfe03841058e5503e2034c062805b0e1e4c5c0808d95038602040e380b9091e122424993051c9d23e60e3927703e2371c6e2929f11f14e1e15c8229010a1d2c3bf80b904be1814342869f270d4e260fa92890e1e022c0e281010e2e07bc07480f3038e0ae4114808502a21d543ad883710221dcc3a5877f044202e412f85b90e1e022c0e2802109061a1406b85b305964e1e9378e8ca70b1c3c990c2c926414e0e07c81fb010a0d5c19081b326ca4abc3b153818d5a1a5a9bfc2cb0d3d4dae118936aa6fb022438782af052d4dee356869aa6f34b7405c537780a20ac41188252a6eb0b2c359537381c237ea9b8c0f701ea378c93b8dc8a6df023499e536d81d20b9a9b5c70f011a0ab414c534b82da4d2a6ebc1751bad4da61ab81b29b5f00dc01c8daf25c2360a9b3c0bf05cd4d9607c8150a6c70d5c142536189b2167c2c3535f8e1e4d6a9aec067128d4d6e104935985920e929abc70f06fa0dd45c141c181161c5c38782c705ce02fc07481c126ab492c08081eea6a70b1414d533d8e1e4cf29a8c84d0f3720fc3cd534f80b603840fa821f02a24d369578776a627492c0809277262636a49a5c17d1b894d2610482d307494d1e0318049239d4d166f0934381d20acc17353418dca4cfe2d09248a5c3022407482b325c11cd639a87c8a67b08dc166829aa66f4cdc08a811915b14cde52f811b13d94cae1638260a63b1c54416883f1079382600c804703de070a0bac1751b8a06246b1417582f205d46b34dd79bae38240b88d7aa56b02fc06592b48a1b1434993932b24c30e241db4a458d5e1a6a39cc7390fa5251e163925e8a1b1c3c286894717dd23e638b80d1017e4d0c173450d948a251c47c86d30d8e1c3c368931d16ea0c3c1888055261a49846f18271059235941d48079032a063c1088df10a6a370c6f9850d18554c764a3837705ea0d743d187ab10aa0d04625931d067e28aa98ec6c70e1215ac2b98c2b264a30f2522c947266e4c724a3d3370e1e4d041d08de7128e1b4c3878335267a291499f8310a6834d041db926b0e620b24104820d1b860c7492f8de2a6870acc0f753418da60c3c99e533f824604bc0e1533d8d8e0cdc19a8329142a2f1c5ee87090ad615cc5de8bcf09b21694992933b8b0e4ce642687e3907e1f8a99bc70f07560e843638347065e0d146258c3514561c242b58573185616b42d28e54905f20c441753358e9a02e2999cde724ee3732998c7df0ff2214a3e6c83f0f994cbe0978310a65b113c7275329853638e2993c3ab0e1e4ca4993532b8e1e3164994c395071e3002993c39317dd4c9637785a30e4d4c8e72784911cb14c7e045870f263d)) (q (ReplayFast.packedGroup 6 0x534109817101c207c406980bf00b649d40a98755106e1cf43b992f3044216e4265845108ea4c0c6ca52f3817e03140e481cb1b6a3654027929f88ea029a93ac0d3019614242d685cf1ca6143c93a8e4ca4bf000438783a10642379c07c814d042605c407081f101a6032c02d81c724be08843bb88290eb2054c28485ad257e39442e78e530a1e107494f52bf81a6032c2068419253f3934725927587860fda92fc717000207ac38783a10642053410980d3017e16e42d6925f1ca6147c7268407081a392c72884750995497e2dc80d3017e1704728841d099611d47254e298ec61d8441488390eb21dd40a98db1844214242dc85ac8d170eac387817d07420e3618d8e2682fb0eac0b8800103e2016c0be82571bc64d943aa88370e7a0e34342c2771c250e360008de301060eac07080bf01a24b841738d8f053a09a601b868a84af000406980bf01a2031438b8269071a14341368de126d609d41768df50d621ab46fb825726210e3602d817103e24d943ad88110eaa20dc39e8269071a1a123d9c6050d3d1a1607080bf01a2016c136827505ce0bb414e87b30d0a0b041dd86ad1c8e4dac71047b381060344062870f044a000c14d8d910d17072c04b4685810607c43bf80d301a2097c302869f0d160eee724936b1c450e3602d817103e24d943ad88110f121dfc3a5808301c2034c05f80d104520ae405c825f0c0a0b9c34f829d050e0a149c3868506ae084472c426982e203840f880bf01a2016c1c6808326ca1d6c408874b0efe1e24136827526fa0b9c1769343053a3854710822905721ab414380b904be1a14711417d8756000438b81eb02fa0e340418717000207ac02d817103e20e349b2826d0eb220a43b180f9038e09a40da858101a24df49a18e1f1c2a08449c18e16871b0004068826d268909a638b800103d60344035826d04d24d0c70e426981a6034406291f9089611bc9a183ba82fb1c5c00081eb038e05c407081f100b6378c04180f926ca1d6c3ac881110521d2c3b181b3036a05f471691f924fe38ac2068e2e82fb020c0f885811c6608447139327071a10e405c400183e2034c06880c50e1e0824105817d25e609a400093731c4e38cc6fd929f1c52389498f829b053a00b401881c3089e071c71680870f664e749cb937d1022363c3a180968f6705c494f9373043e4d3c3bc9371102236c43a19317012e363a000d2f3041649dc06980d1018a4dbc9d3873f24be000239fc7170d8e1b440428081010e37f46c88e3f260e47e493f85130a76175c72085bf130500069d3936f04d24bcc105820924ee07c402d873f1c7237f4070817124ea02e43a487b31052000495f5275a6de37f406980d10e2e1b1c38786d10586392434f869b0d5e18a42eb8e410a7638f42df8513072e31ba3d9d2f326de37f40b880e1274e09a40f880bf01a2031402d870f0e8a1d2441b88290e7a1dcc3ac815124ea03cc1d581c3038e0b9c9d4829d012d1cfe9798177272209a4979820903e2016c39f80012632054415d92b08e7f4e449d3826925e608240f880d301a2032c062805b0e1e1cfc0e1802d005e03cc22781510eb620443a587b301720aec15e82631c9e39643028629259a39329c8c0db27211cfe0e393a725e6068c286820b041249dc0f880d301a2016c38b86c70e1e1b4439f9391275202e415d82bd050637fc72c869f0d361abc31485d71ca214ec72685bf0a2631ba9d4c26925e607c402d87450e9220dc41487730eb205440ab80f52752168c11053a99b124c5c6d653918346143406980d101c2038c7038d8924fe4e44702473f838e082439f829d076e070239fc0db274e09a4979820903e2034c065805b012e1d0439f882910721d643a381570172142428982bb057a393472c862907f94e9e9b7826925e6082c10481f100b639547058e4501c2021415d93a701721d143a4883710521dcc3ac83b124e94e9e10580d3018a4e8c9d2ce7723f2113c73683c5080e398a134d2f304160824134831b1ca94e8e06980d1091a12447368e8d274318a434f43918cbe39da134d2f302fa08240f880d301a2031402d870f04d24dcc7138dfb02e24bdc94f8e291c4a4c7c14d829d005a00c40e1844f038e38b4043839110721cfc04b937d1b1d0e463a3877501720e4410f4e2982fa4bdc97982091c4e4dcc0d1850d03e2034c068805b010a0aec05c874910521ec47148e2d0cbe38dc34f869b0c0a4b34715861b273738d421286af1c5d4a7e01b80391b1e4c5c6d84e2982fa034c06291f9089e38ac1e284071c5109a606980d1018a09a492fc48f092e1224249926f0d3e18a421a8e671cde39a42258467083e396a134d36f25e6082413487ad0f621ecc41b882910221cf43a4875b24be4e6c71c929f057a396413d84351cad4e7e1618e48a7370c6c97953918cbe2914708525fa5e60824747831b1c2d3a3e06880cb24bd09a6979820900b63a3c18d8268a543034c062806b1c3a47e422783c5077509a606980d10196031472791f9089e393401883b90a264a841344e8fa6de4bcc0d1850d04123a3c32f938f863638e2747ce8f25e54e3618d8e589d1f0344065805b04c2099c1178605259a4d2c7388e230c4609ec747534b8c5210d470d827b1cdd373e1e284071b9d4bce93b820b1bb208246e6817d1b92034406592f31b8e08bc13187211bba) (q (ReplayFast.packedGroup 6 0x1b26f4c00100da4dbc95393ad03e2016c9d3939f01721d2441487590e8a20dc3b98de9276a4eec7248dfd27624a7c34593bd8e42391294fc06d26de071c0e48db3009e4a7c9d753bba74e37a49da800100da4dbc95393ad03e2016c9cf80b90e8e20e43c28357277a0a1414e93baa77b01b406880cb044a09829ddd3a700da0fb405f80d101961b3c36382eb04ce1ac431553b9845a08ac9dbc677103d4ed6036936f00024ece28693111bed110e32f8442a53f02fc062929e8d170004036936f1bca07c402d868aa76301b49b78dfd000237940f8805b1b22072c3908e450d17083c6e5817126ca1a2c1c5821ea73f0aec9cf4de980da4dbc06980c50896119c93f84511bd24ebe2038e3a9bd34eb4000806d26de4a9c02d82bb080e37a46cb803725be38029d6d3a707da01b49b7800103e2016c24a8493090e1d3c6fb8e4924ca3a34742927f1cb2083c6d383571c2237740e593ab82e21a2a9d4c3c50bf54e9e06980d10d361abc036843504fa103474153a582ee054a9ced25f1c154e6e1c3881e86470aec1ab800f002206e421d828a863f0c8c18f881ea73347e473b53978a264bd2996c06d26de38e400092a701a6031402d803b044e004c14383b90cbe4cb23a7c74f1ce2123473d52f39caa083c6e64e218e8a02e20bed27f1c9d01b60be80d301a201b434d9303273505f60be806d25e609d49818e8a82fb05f41368275000201b49c9867901a6034434d8e211c1d4e4e9818df49c4301b497980d301a21a6c34f87170d9e1b1c38793030d5e18c471085d71d0647e49b585bf1cf2391c2c0931986ae31c20bec06d02fa083498c5391a3f2393298cd30304ea395a036c17d041a01b4937d26f05820b0c713526f9c6e0afc72c406da63205f410692f301a20314387806d1c6e384472c8e8d24de392414d823104da388a937c0011bee020c0f8805b24de02e43a388390f0a1d8406980bf018a0d5c1148285053a49cc0db85811cf647e42278e71270f0f149c1c4071cc901b698c817d041a4bcc000806d1c6639546f993831c8a0d5c9c38491092a4b069608e76a70f4e0c7228229000237cc04181f101a6031402d80b90e8e20e43c2828b0cbe4e929c1c0d1018a1c3c14d9371846209b470f406d8002034c062806d0a1a378c9b8931123f2113c6f5937b878a4dce2038de8a6e30004134d36b04da3782036c06d04d237ec1369392a69f09b46c64269a63201b40be820d04d21c847134269892e07c402d808301721d1441b873d01a203143879343052e4df49b5829d04da09a46c653438e4238e2036c497263207c402d808301721d1c41c87bb0f0a1d1441b873d02fa083406980c5268647e4225844f08a24d3c1e284af24fe4dc40368d9903964c12036c08300b601b420392df1b2d4dc670184071c014d3e0be820d092e07c402d808301721d1c41c87850f764d0c8fc87211ca24d162068e4ca687020c24b870f0e42389c95f8d531c9e160497bc65f18ea0a1c220844306a20d6438d92f6a62f1c3c98b8dfea653197c63a531982fa0834979800101a21c3c07080db01c6377c6ff8e0b1c223624703937d24fe37f498bce0506ae197c2c08c7482fb05f41388dc8a5ef19dc1df83c1103d4bce0be80010e1e08441078dcd1b86372413682751b8e376c9b58dcb06ae4c0c6ee92f304ba1a0c5f752f382fa083c6e482751bb64c0c0008dc3042237341368dc726d6372c1ab92f301060afc6e280e103e2016c97b8ddd0d9e1b1c387828b19061e1431a883923f21d1c6e9849101714bde107817d1b9209d46ed93031bba00046e182111b9a09b46e3936b1b960d5c38792f70cbe19f46428dd30d6247e46ea840d1ba14c0e06980d126f54bde36786c71bba18d432f91f91ba54bce06880c50e1e0894114829b1b954bc6248849527314b2632f8e38a4bf08446ff417d84e205f2410c83f10421b128d6c22906ae1d0e14e82848cff1ac4176417d82fa37ea1ccc39327390e363878bfb072a314a0bec1f100b603840b8817d042209c471992f7071a38dc1cc8e2526d61a121ccd2c9057a02e43a28749106e20a43b9875925e10e3606980d10d361ab413e8e3484af0a74938417d82fa05c4000838d04ae379c07c934f038e49d212bc1f1071a1d0c0be817101c20344062805b0e1e0afc136827504ae0a5c33f80f926ca4d3c3ac81c7039620a43d2839906ae36449708e148cff000406880c50e1e0a5c95381f1017e016c2868df51bca0bac11486b10d5a37bc6fb848b0cbe02e48d687492602097a12bc743071a09b4363817d0002034c06886cf0cfe14346f0936b1bca095c170869b1bee4c4432f91f9235a18d433e8c448cff07c40b880e1057e09b406980d100b6020c07c9365269e1d6c3ac88111052095c3a587a505c202e41cc869b06ae06b41dd8c350cfe30da3a1c38d029a0004109817d02e207c4068805b1bc6389c9b287430eb2363c41487a526fa389415d877986ae0e621c6c31d07191d0e0008de3010605f40b880e103e20344062805b0e1e072c10f868b0ef20d5c4088e250e860a5c14e8037012d1a2e07c80831c5206ca0bec70f075605f41d0868b0642497c93a52bf81a20314387822504524ca293ac14d0002084c95f8e5124ea392c203841d1c9a394c28f85cf0b594afe2068423257e393428f8e52a4eb00046f380f90106) (ReplayFast.packedGroup 6 0x4d92394c1c7000601b406980d10d3e4e8470181cb1b324b849a5421380060004036936f254e07c402d870f0d12387c6db8213086a499415e80b90e8a20dc3b98daf0e5237649968e0a8e5336bc036936f00061a240008db7042610d493282bd1c3e4a9c0f885811b7e47e470287291ba536fe001800100da4dbc95381f11c063744394c1710e5136be000806d26de4a9c0018e1f03e2016c3448db7042610d493282bd01721d1c41c8785038e06b46d78dbf1cd936be0d681c7000201b49b792a70006387c0f8805b0d1236dc109843524ca0af405c874910521d643a388390f0a16046e791f91c0a07240e58dbb1b364b84938829d1b5d373e0d581f11c0637442d293169b6f01b40018e1f26de1a2400092a703e2016c1068d9706ae0aec05c8dcf0e8e20e43b08785086a06cc006828b1b6e39b474691f9072136de0018db69c3f034c0688de9259639b49d193989bd31a6c9d086af1cda12247344dcf838e01b49b780030d1208346cb82bb06ae000495381f100b602e43a388390f0a10d46e78e6d1d1a36fe70591f90392072c73b8dbf1b46197c938829d0511373e6cb8db78b021c849364435800601b406980d10d3610d49d086af1cde10947344d979c9a39548fc85811c9d1a2698385811c89000e6cb8003274e01b49b7870f253e36dc63a8689042238e472c92a10cbe393a344d29f0e1e36dc63a92c3275a4e9c1f6800100da4dbc95381f100b61b3c36382130d12499405c86830cfa4f0c6398c771d1e18ac07c86b1081a37526dbd29f2586000c0f8805b1b6e373c108925f275637326e7d2c3275a4e9c000806d26de4a9c0f8805b1b9e4dec05c4dcf9b6e37a407c8dce9b6f4b0c9d381ab1b6e08449bd8e1ea53f4a7c9618003275a4e9c000806d26de4a9c0f8805b27824f0c05c93b10d130fb436386d10a76084c3449264a7874b0c001800100da4dbc95381f101a602fc3a28747106e20e43b98761036a03e46e68dc5042237640c382210b7216fc2098dd5099e1ac46ed53c1a53e4b0c00193ad274e0004036936f254e07c402d81b11bd202e49bd93b184224e9671c82bd1cb14dee036936f0002034c062821324ca0af472285811c7e113c1e293ae9bd3000c0f887450e9220dc41487730eb237a42ce82111b63497c97981711b624c5a6f4c74910521d643a288370ee64b0c001800103e21c3c1098de91b9e4cb60b8929da53a087a6e7d2c301a603146ec85811ba6373c22752c380064eb49d3800100da4dbc95381f100b6053410692f31c72396415e80b90e8e20e43dd92a12586393a950c00301a603142278407078a392a94fc1ad03523a3e6db8211274e36dc932820d07da01b49b786c70da214ec70f8689857a372c72285130d12345a70fcdb7041a01b40e38003275a00049b792a703e2016c05c874910521d646f481cb1c024c5c2898da325c209dc70f4e019b0a4b8413b8dc69bd307c402d939d1b8a144c9d24db7838e000c9d693a7000201b49b792a703e2016c71c8e591bfe0af40e481cb017236d46ca874725c249c441c8e17053a1cac3c2932c8007000c6cb4daf800201b49b792a7050a0a241138e230cbe4a826cbd3a70002034c06293b526f6113a001cdaf000637a4000806d26de4a9c9d681f100b64e9c9cf80b90e8e20e43c28761017e0344065871706ae101c0d9800d01f20a1414e8413082210347418e7f1baa397c13382eb041e19342eb8d9701ee36f26cbc4fb032215f2001c00100da4dbc95393ad03e2016c9d3939f01721d1c41c87850ec202fc06281c70006365c6d58df906ae101c0dc800d01ee0a146db829d00a602926fccdfd039236ca6cbc003038e37a4000806d26de4a9c9d681f100b64e9c9cf80b90e8e20e43c28761017e03146d783571d1e06e494f800d1b2e0a1414e80a5081a367a6d7cde900da36b69b78257881a3902001c1c7000201b49b792a7275a07c402d93a7273e02e43a388390f0a06b4747929f1b5a000c01d8daf1c2a363412b82849b5b37a438b8dad0b72175c1078df9278206ac000806d26de4a9c9d681f100b64e9c9cf80b90e9220a43ac81c9276236a426c8e009bf337a438b8dad0bae083c2dc806d26de000495393a7273e4eb40f8805b01721d1c41c8785035a1d244148e8f253e06ac0e38759277637e42888e01278310347034e019bd20004036936f254e4eb40f8805b274e4e7c05c874910521d643a288370ee607340b89365044610349938e851c82356432b865d063d36b6036936f00024a9c9d3939f275a07c402d80b90e8e20e43c281ad0e9220a4747929f0356071c3ac8e01041e16b42848df9276237146d693bf82da054a9d8c1c9262e36a26fcc00100da4dbc95381f127764c5c6c48dfd276237e29ddcdcb1b0a371c9d8d2710e87089c3a1531780b605c40a9529f839637f46fc8227053e0a12700d3a7275a0004036936f254e07c402d939f017237a40d68e8f0356071c3a388390f0a1cac1c480d30196031438b86d1042638040e481cb276203fc6cb9317253e4eec27f83dd089e00cc23e822524e2004c14e83bd050a38fa9ddc0ff0da60c3c0a453b19b821c846df53178da603fc0c88d97061e050294fc0d3017e031422580a71b3616046d14d9780ae013c2038d969c0301b49b793a70712034c0628e111bfa382c20393171c020f142274e8f9d1e)))) (q (q (ReplayFast.packedGroup 6 0x9470f4435886a0aec6e7858103fe020c02d81b11ce6038c24480b90e9220a43be868b0d3e18142068e67274238b4190822904bd373e036806500021c5c6e7808f094a112c2278e1f81ae38061e280e90901373e2c08e731c021a7c2068e672742186c6e74e018b021a2e73984a9081a399a21ac581086a36a43459306886b1c3c71f808d267a10d2001c0031c3e0b5c7008e549c3f00043878e0107523952001c2cb000536be01280d68007000c036c49f1489000e00187171c3e023c252844b089e0f1424080911b5e0b5c036840d1b2d36be70f808f094a112c38b844f078a12040128dae9c3f000c2c08dbe9c031c3c1ab8e45011a4cf4168829b26e238ca6e7ce7904ea38b26d7c0011b5d36fe000870f1c9e0b5c1d44daf81d2035a18fc2711c59000e2c0870f06ae000c344808d267a0b4414d8231063e36a63878743811a0b4414d8031094a113a18fc31f1c59000e1ab849307da1604041805b0d1612bc24f87291c7e37f4022808f0896038401b845125be0adc001869a8e53127c36786c7011a4cf4168869b0d3e1aac318468b8b021c5c387868b011e1294225844f00620f142408091081a0114168829a8d171c3c71f808d267a0b4421ac29b1c5a08c418fc26d1c3905f634d93a10d5e39a20b8ce8d0a263772036ce551ca236542c0817c808b39146c88e410b0249fc71f40038d5e3902000c06f00da000406980d1000601146f591f927424ed2022c04500060004036936f254e07c406980d100b61c3c21a8211041e1cbc3948171063e47e434587430ec220e43a380b91b624c8c1ab8c751b521a1c7084743836a06dc07c83571b991a2e06880d300da000c108872f00024dbc95381f100b6197434580b882e31ca421a820f04220114001800100da4dbc95381f101a6016c3878daf0e8636d48fc8db1264603e41ab8c7503721a1c3b18e11105205c43ac938d26c936d67388e030e9e122c0e592ec8e87071c6d7872901a2034c0368003086a0844397820f008a00049b792a703e202fc02d80b90e8e20e43b087850f7636fc3a191f91b6a03e40dc835724ea37fa6dacdcd1ba60c8c22147439c9a0d5c3a14daf8e520344069806d000610d4108872f041e4dbc32e8dae8e530344069806d086a4e84394831e886b0114001800100da4dbc95381f101a6034438784351b6a1cbc1069265057a37f46e592bd02e2373c0da876110721dd494e4dcf80da4dbc6da843501a2034c001872f24ca0af46fe81c71b9d36d621a806d0006387c022800126de4a9c0f8805b01721d1c41c87610f7636d410692651c0206d400780f91ba2372c8fc92709c030004036936f254e07c402d80b90e8e20e43dd80451c523a3c8fc8e01001e03e4938c4431ba5380674791f91c520004036936f254e07c402d80b90e9220a43ac874710721eec0228e011b8a38140bb844302a614249384e01a3f2071c000806d26de4a9c0f8805b01721d2441487590e8e20e43dd80450396380498b850924e2110c6cd92e104ee3872938c0d301960ee41fb4e8f838e000c70181cb1b324b8413b8e1a9c53071c036936f1bfa373e0e58d9125c209dc70a4db58e8e20e43dd87850ec24a9c0f88db5036e06d40078db706ae393472c91f90886393a6dac1f1017e03140e38db71b7e373c7268dff23f207240e58e4f1b6a365432f804f088211440534dcf8e1e0d5c3a18c7523f20e4639083909b7f384472c927306ae0a740dc800d050936de71c8d5ba72a3912109c3570cbe16042c1832305120a2c21f8d5b0e3a0e1c9dc41b19bb216046e940b79d1a16049364045800601b40f880d301a2084c108820f008a1cbc0d88787063e47e49d0932306ae36c46d480b69b6337742488dd29b53016c9d5431f841e0844001800100da4dbc95381f100b6380c6e8831f01f205c47144787a6de38f49d0865c8e5f1cbc15d82bd1c9a4e8472c472fa6de38e471e93a1273d06c60228213041e0844001800100da4dbc95381f101a6034402d80b90e8e20e43b08785063e47e49d0868b036206cc00680f905164aa46ee41b184260114345874910521d643a288370ee608442ce81f103620d5c6d8468b8e9220a43ac8745106e1dcc108806d26de38e43458dfc863f374471e8e4d01f24da2022c213041e0c7c3948045016f4bc4708404580da4dbc001865d016e06ac0d681c700024a9c0f880d3017e032c02d81c903960114245849125da374c6dd8d9b1cce4b849388e1d053a00ec11382850f0e20a4397875900264c5c1dc850907ed01160e580b7035606b4387926d24e6369c242843908620a741598e8518c20a2471180450f0e355e414872e8cbb4c1c2488e48863f084c108806d26de1ca418f8657a73e4e9218fc2130422083c39481ad038e000c000806d26de4a9c0f880bf018a016c05c87450e8e1d2441b883910521dcc3b087850f761d646d7874323f20c7c708925f1c0a0c8c32f843f0512114404a829d0156362218fc1ab035a071c107821100060004036936f254e07c402d81cd0392072c6d48171262e4d9428484d90b5a16e41118db71b7e195c32e865f1c9e355c18f4dbfa64e49d26dbcd5d1cb249b499386610cb20c7a6d4cda91b0a4b849dd4743838e380c0e481cb1b72366497092710e86386a6d7c00100da4dbc95381f100b602e43a488290eb237f46e58171271e) (ReplayFast.packedGroup 6 0x5f2978c70f125224940008483267a4bc471b832117dd4cf636786c705961a6c34f8e8f25414a761f6848d090e1d3c739806d859601b2116c2c3057607f400180830002016c05c87470e9220e441487610f0a1eec3ac822d253a08ac73392c5094e374c2db80f90a12147c0a981791ce94a7611682c30576020c0fe805b01721d244148759000600046a785b70a124cb47378e31253a011473392c51ba54cb60008d4f0b6e142402d8e7125e2147c07c815302f23a22737c2c702fa4e8434d86ad084a39ba94ec0030002353c2db850905860aec04181fd00b602e43a488290eb21d1c41c878506ae38c4114828b086e011494e92f0a5c74b8c6ea529d85964a72978ce71258a3772022c1fd0106011294ecd4f00b602e43a288370f8e0004387929d258639c403492c51d1e377419088d8a5871a6c35786ad04ea3a0a94ec0011a9e16cc2dc85b723b21a84211869b1d12147c7384d4f894e12ac738422d85860aec04181fd00b602e43a388390f761e143b0800300024a74115822d0b66352e208840d1cea173c739422d85860aec04181fd00b602e43a388390ec21e143dd929d0456000c24e92f084570d5c15d81fd01061c3c2c183230cbe10fc14589290512114433b800d044e08b4115829d0e3a06cc0e38387012a207c6a58d4f00a202b294ed29d058e4b0c73d806d25e3103473952c385860aec04181fd00b602e43a488290f621d1c41c87850ec2000c191840d0cb94a761f680030d9e1b1c94e8e7b09564af6165869b0d3e4a863568630a53b0b0c15d808303fa016c05c874910521ec43a388390f0a1d84001800106461034219865d0b660b2c74292978b9e1044744465d8002016c21985b70b6614241f884110c0a1a7c74285cf1d1110ce24e84ab1d090b0e00182c30946023c22780310e1e4d4c251842f252e4c1a161c00300024a7495082c3092a1d3c32e8069011a0b1474742c3a5420b0c0fe80030106000402d80b90e9220a43ac843326de095c71e92c5094e372c2db80f90a12147c0a981791c85095e9b78257252f00042d98411081a4a5a12bc49d04ad10ce95082c303fa000c219929e9c63000402d8e2b258a129c6e485b701f2142428f815302f238c26c6ce310b9e38ba219c08d0106016c05c800300021c3c162936b04260a5c14d829d004608946c68e8f0866399a747c717094e16dc2d980d70a3e03c42ed44338e8e20e43958745106e1cf4041805b1c36366401d84329b1b020c02d80b90e8e20e43958745106e1cf46c6803b04da38b46c783bd1d1d36363a388390e561d1441b873d0106016c70e8d8d077a00dc747ce8f012d4a7e161808303fa016c05c874910521ec40008e3f1c4a4af471e92c5094e4a7c6e552bd8002016c1de860f07e210342848e41255312742db52a180064a741dd529f8b6e03e4190850925e90eee724808d267a38dc13683baa53b12ac94e936f05aa4e8434f8e3d0c3a104c723529d800249d2394d29d1cce38f424287291cd14a761f6848d090e38fc3948e72a52f39042e78e42a4eb12ac2db85b324e71c5c36786c705961a6c34f86af0d5a18c4938c51f0bb5011607c832125e9000e02280031cc747e47368407081a398c8dd8e808007011400180e11c15388e3078c8284270b149be4003808a39dc000870f0006395413886851c65000e00180451d1a1244041805b03fa0b0c05c874710721d843c287bb1c464dbc722865f06ae084c145800d0365388e00180451d1a124404181fd00b60b0c05c874710721e147198e231c8a197c1ab82290515388e02280031d1a124404181fd00b60b0c05c808d0e8e20e43958745106e1cf4022808300b61c3c162937d052e0a6c6d1829d044a00dc219ce23012e10cc747c1ab002536fe06182ec808b000c6df80451d1e023c06a844f078a0b246cb84071c953a3e04780d5089e0f148fc8721270639c2022cdbf0002011407080e31c3f36bc703404580064b2c04181ff008a387c6e782bd00b602e43a288370ee636fc0008daf1d1e47e4000870f0b42103472683a50756380c0c382229b5f023c6d74e8f80021c3c72cc3a91ca1387e0018dbf0e4247e4738808f000210347428daf893203c4344cdaf089d0116000870f0d1201149b78e390d0b0b4c1d440459b5a0b146d680030d12373c6df808f0e1e011414d82311c3e0b043424e1f811e1c3c14d8031089a11441188297053a4b2c0ff808300b602e43a288370e7a388c9be8e1e9c5319f434092d9035a2be26e7d2651cb136b61388e248d131a24162800327291a266df80451b9e4dbc3448dad23764eba022c08f00021c3c06c80db01c6011414d802301ae12649be8d9e9b9f000c1c4926f1b7e4b2c0ff808300b602e43a288370e7a1c846e74e23806e026a70fd34f1b1d373e04780830e1e392414b829b053a00c4118844d1c46114494b803b0136369a6dfc5811b7e373c2c08003086936fe001858100021c3c6df4dcf8592393a6dfc4350d170ea472744358e4239ea001c2cb00da0b2c0018e81086a1a7c001840d1cda4e8430d8e3304ea3a2a21ac0031d0212a42068e6c80070b2c03680010e2e36fc001808f0d15000e6df869b000610d42c080010e2e1c3c7278e73074a373c2eb8e05123b16fc48e4dcfa4d6483a6dfc4350b0212946df443580da000438b8435011e1294345c44b089e)) (q (ReplayFast.packedGroup 6 0xd5c1148c75036e06e41428c730e3e03f407d83870ce2183440f47ad85961a6c35792c31c5d0ade00282b724de1eb472f849b124b3a043908e848f5b1b3c36383ed0c6a4b640fe808300b602e43a488290efa035406480030e1e1eb43078c7306ae0e543908e45259e097a3d6c1fd0106016c05c874710721e143b080030e1e3a346ae8e850776126421a8357045231d40db81b9050a1964330871f01fa03ec9cd42b781aa07f400280030106000402d84a5093e12a47398e811c5e39a41de82bf01721d1c3a4883910521d843d8800f259a0fc46ea803d8a1200f2007c6050c161a5c3568e82800b003c0028483090e122c24282b724d90016002800f0106000402d89250b6e0adc284926f081a1eb2492c4a7268900160078001000a121c245848524ea49b2002c00f095e000438b80050b6e16cc93a926f24e2249270fc08d058a035a492c0010b6e14242068e2b008a374429189249bf3023c2254005801e129c255926f000a10347154005810607f402d80b90e8e20e43dd87850e8a20dc39e84a3094e035406480030e1e10346a78e671bf2110421e865f000a387a007c00f04e2389a71ac489090a4b02007c00f1c6a4c5a9a5c2c51cb138d6165869b0d5a09c42128e349cb31c3c0468297050f0b8c06b400f881a000c041805b019203542418e591caa354c72681ff23f212a4727926f1b9e02e43a28747106e20e439e87610f0a1eec98c8005001e00441df83c1037206d41bd934b1c720d6432f828708821c6c9db534b8e1e084c14b8d95053a115c04d5319888610f471c84570426365272cc40d00b6000c72c931784e24b628d6c74710721e143b081fd010649b41dd832323594b6671987211c6d46b63a388390f761d840fe848301860324001808324da0eec21e835708a2114c22b81b71cca369c0e38053014d397e73687211ce139660fe848301aa0324041870f094a12a47338e2b057e02e43a28747106e20e439e87610f0a1eec6fc843d000a0c8c70fce3d04260a5c6cc829d013537e615f80c30192020c228845308ae396c6cc821300a638f48d680a89b1338941098d8e886312bc38b85d700061c3c7468e11077616fc98c40919b2a084c71c403d819e059c0fe80d50192020c387802d01e603fc14d81b9036a0d5c6fc40038002000c01e809101b2038406d80e31bfe362416480891c0e127496c40919cbe000438782c7075239640488e5f08620b1c0be8001000616cc0d5803d2646387a982c77304454bc607c93169cbf397c939c0010e61397e9398679012200f47268e5f23f24c8a939c003000239642d985b7007a49cc6e74431800210c438782c7075200f472c8091086239bc6e7848b1c3f1cbc70f4431800200f42188dcf09161cc472fd26f1c3f024400180011cb216dc284803d0106016c3d6ce4d258a147c6e68e5301f207ec0bc868b81724ab40a944318006396415bc4af000216cc2db871724e208b2048c3ed0006000472c85b30b6e00f4041805b0e1e02440d582c7081a0adc6e7874f08620af46cf80b90d16197c3d64d9f8e1e07cc1d48dfe8f5b0ef416380670a12000402d87170e8e1d2441c88290f761ec421f83f108a2101c3028263003600a40188db501e2176c72f856107d510c69b7870f075238e215bc2c7034f1a6c35786ad08263a0a048c3ed1cb200f400180830002016c1168dcf092a103415b8d8d0f6220a43a480b903e602447028dff0592387a048c03d07da39641168dcf092a020c000840d056e016c0018d8d0f6220a43a480b9034e06bc0f987ad106e1cf40d187170e1e10bc6cf8431012200dc04c843703d62aea6c6c0010b6636341dc83bd1a964bb6047844e856f0adc15e82c124de3894717808d01e24b6693580d69b1b125400085b70a1216cc02d83f10822183c6c652bd8d421a0495e4e5980020354387803d0006129c72c83a91c99396600080d50e1e00f4001849d081a396295ec70f25b2321294ec3210cbe2fba714c49d094e39a26dac067269d367e1f686cf0d8e1c3c11686351c0a38446fd865f1c4510c66fe82131b110b0e6cf82131c8108b636786c7257900f6037803c84571d843c287bb045500f6001800105860d5c11684a30b6600f421881ab011e000c251844f000216cc012933d011e128c22591f9085e068c38b86cf0d8e1c3c936863509164bb47348091098636d40f58e29157910c601e8003000208b425185b3092a10c40d5808f0946113c0128001267939862e78411080e3982218c08f0006128c9c3844e807b000c000822d094616cc047844f078a0b0c15d81fd0106016c05c874910521d64218803d1c6206ae047844f078a009422582c71b5e035c07491d2807b08b404780030946113c1e291f9000216cc1dc85b70a120b0c15d808303fa016c05c8745106e10c472d803d0e8e20e4395873d045201140098dd10356148c9828925884639aa218c40d0822101c73085cf1cbd08b6161835703fa000c041800100b608b424185b70a124a742188e6700d24b1428f8dd31cea03e40bc81530eb61d6440888290f121d8c0d989251c0a072c6cd8089058e3a3a630c2d5274124966e98483057600043878e2d04520c8414588d90d0e4cf473d443180060b0c116929d0002120c2d983570e1e1244242843108723184492892925e24d2c74284c5269f0b1c06b534b85aa) (q (ReplayFast.packedGroup 6 0x12a40d58221034e05e415f800e84af036c07182c2801f021c24182cb0006016c05c874910521ec42068def036e003c93b92cd1ba9088600180010e1e37ac0be8e3c8357000c000870f1bc605f471241a7800600043878ded1c7e05f696381c482f308041028dd924ee37ca07ece3f26d63872037ce271b9e1b3c36386351c9a183c696400380de000a07dc399071900161ab832117d1000e0018001000a019c9b782c701f6120c07e81a70f0e05f496581ab1b9e12440bc80f101ae1a1c4d041aba596000c000870f08620d5c30689191d1d069e07e8483058e0fb4246849302f236bc110874e82f33a0473981ab0b6503f624184870916121471a926d0b6631840d58e6681f7001416380011336001416380010e1e0ea407d83bf000a0b1c9b780670006020c000805b01fa05f439780b90e9220a43ac82b702f2095c0d342b79ca2373c0788daf0eaa035a12bc70f056d069e9a18e4881fb38a407e81a704ae1c8421842579ca2126c72641a781fa3a1424d8e7081fb127c2548e6881f7001416380010e1e0ea41df8005058e4dbc00180830002016c07d81a70cae02e43a38749107220a43dd87b101fa0eec6c685b30356095c6a583bd088619721ddc005058e0efc07d81a700ce000c000870f07760ade1ab89190e42035c0788e8481f70efc002936f0106016c07d81b70cae02e43a388390f760efc0db800526de000c04189971b1a12742518433088639ca0dbc4ab093e3a0207dc3bf000a0b1c9b780030106000402d82b70cae02e43a388390f7603ec07ece391ca2373c6d784431c9d03ee041805b01721d1c41c87850ec20efc001870f07760d5c63a8407037206dc390871f1cca003407e80fb1aba3a148dd8285086a0e1c3388661103d0eee39083ba8cab196c32a881e856f020c38784a5093e39cc7288d59056e39021dfc005058e00044cd8005058e000438783a9077d0f062df8994877f0f0400282c700ce000c041800100b6103439780b90e9220a43ac83bf1cde05e46e78e551c9a47e474787558eaa393a0bcc2c726de019c00180010e1e10c42db85b3265a06ac0bc835718ea246432f8e8f1ccd05e6284805b1c7a14ac28f8dcb1c8603e40bc815288631c3c7368e451d1a47e41ab93291ced0efe041805b07820014163840d0e5e02e43a388390f764dbc001870f1b3210c46a98e391b9e39348fc83bf1c9d36661e08e6f0009363600180831d1a391473184431ced10c62ce87210861255622b89548783001416380010e1e0ea41e04d55a69a088a221c3bd08851eb669385a31a2d11563878c710b4631b21e0c40d078207f414184a71c990f06206800526de1eb432b80030106016c38780b90e8e20e43dd8d551aa638e47268dcf23f2129c7278e55077f197c98c8c7508820efc1e0835906a21c6c22a881e9aab00149b787ad0cae020c02d80b9081a12bc001870f235a1c84522835718ea197c33e868318ee31cc35986231cda128c7334a459c8a129c71e499b83fa367a4cbd36f04ae39123d6c00526de000c041805b0e1e12ac25284a9050610347268d551c7a39b473382b786ae0aec63a80b90cb2198438f874710721d843c281b70372003407e80fb27360a12141c1fd03fe39520bac4af0e2e16fc2eb8174831337fc15d8dfc82eb1c3c6388d2705060e5c71c400580021c3c3968003000200140ba8e5101e20624241822126460adc9c84189800a05d472880f10006020c000805b031239546ff849d03e608842db926f056e142405c8e4d0e924b144148dcd0eb24bc20c4c00502ea39440788d531c4e000c041800100b61c3c0ff8189044249bc6e780b90e8e20e43c287bb056e393403491f91c9e1d5406b82c51c7208a497b4755811a4b244d042b79b9e389c36786c70e1e0fb43078635132e266c6968c7301ae19f41628d2f1c720b6c1408b5084430b2c5224189800a05d47288e2700061b3c363849b093e393431a8dcf0c1e34b433e8d2f0d62104c72b4175800a000c00081fd0312120c11085b70b6649d42dc82b70c1a47e4962851f1b620e640ba92f906421a1c61a417580d64cb4744875502ea384441b93048c1b120c00085b30e9e39a48dd85cf1cb6107473542b7890600042d983ed092a1d3c74291bb1cc1088611092cb1d1a125424893991cbd0886241822d05961a6c8fc86af1d02123c739418983fa0014041800100b60adc306927524de02e43a488290f621d643d68d8d1c620adc002860d03fa020c02d8001000649d493780b90e9220a43d887590f5a36343a288370ee616cc2dc85b70a121674035804525c6173c0c492c51b8a375c1cc82228313380c7358189044209b40e381cb1c364b846cc47ad800216cc74292972659183600186cf0d8e1c3c06480d5093a129c25584a3086638a47178e730c6a183c6968c730cbe0e3c33e929f195a34bc191c2e1052d0ade00282b70f5a4b640fe808300b6001415b87ad24de02e4001870f0c1a0fb48fc83231c3e0d5c1c88c749c3f01a400087211d0239140788e1e864707f4041805b01721d1c41c87bb0f0a1d84001870f1d0a0eec93680f106ae08a4191843d123206dc1428451012a071c14e80ab1b4d1836937800300021b3c363870f0c6a397c306860f132e34b463983570e4219f4722934b1a5d18363a388390f0a1d840fe800301061c3c7468d5d0776) (ReplayFast.packedGroup 6 0x1f672480011ade03b49a18e45148a12747208401081238ec721804d032601f20aac06d1c820b2c0008d6f01da379471f806501c61c5c6fe80e5007a49d406b85d71c8a16041e040e381c60aec15c8e2681c7183471c403d89524b44255848300da4a9c05c803d076e0554071931b1bcd038e24184a925a202e43a388390f0a1d8425580c300da0b2c17682e70d5a0a7407183571ca239342058e5682ab120c25492d101721d24414877d01860b2c0aa8de31bd608a412f860b05860bb20aac48309524b4405c874910521df43a388390f0a1d8425492d10956030c16582ed05ce1ab414e80e306ae389c7268e570452182c12f40e3850a003411481b91c5a1604719403d8e9620443f6874710721d842418e391c7e37947208e451bfa16042df803d0b4d00ee255822c800349cc000400f877e3772001c57f103d0006001850d00021c3c007803b1bce373c04581c5005e038c32f8e4f23f2113c7268499081a3942071c03b04ae0b1471c403b801e000438b803b01c64dbc16382690442069c257808f0896113c7008db481c700ec00180010e1e05c4071808f23f2113c6f5802f0389038e0b8800f24de00ec001850d0002016c38780e3011649dc0e28269004200bc0798101058a0c7c2db8509072e0e3432f8e2d1cce374c6dd8229064205b41c88154871b49dc71f8dcb04020e321cbc05b1bba392471b8e7104020c84114865d07231d6c408877f04be18141fc431f858a000c0bc831f072e0e36387808b0002071408080f324ee000c286805b010e124432f8e251b66372c0b6832102a21d6c408874b017203846fe431f800605e4387808b0002071408080f324ee016c7248e8d0cba0214965875b10221d2c1c680b882e300ec0018001063e00ec00081710b6e16cc1f6800f0006143436386d101c649dc1348537058a173c1dd8391081a352c32f8e408723000498992770006143402d8ddd1c9238dc7088321271105c601d8003000205c418fc08f089e00bc1e2924b26e505c600783ed24de00ec001850d00021d3c18f8269058a356c042839102e110ce3908e7682e31c3c0458001038a03cc93b800302f237740b88e3706424bd41c6c0e11c210c7e0018df70e4237ca134c7170e1e0c7a0d3c003276500ee01d81a701aa033c007936f04421c3c064800107190886001850d000237bc6fb8daf2621069e01d81a701aa0324001850d00021c3c24e8433094637bc73981c50cbe00b414d8e40834f003c01d80d50002069c6d78924834f000c0bc800f24de0354064850d00021c3c0719277038a00b407981010536069c0708d5b1c22197c70240e3800614346fb8de304d24c4201dc0cf0192003c00180010e1e1034110817901c64dbc9cf838d00750e5e39092c081c7000c206822102f2003c93780e28443035406780c9000614340008d4f1d1e128c110865f1ccd038e071848301aa0324000805b0e1e00ec93b81c5005a03cc080829b034e10bc8fc93071c5637446dc8085064205b495541a78906000c286805b034e021405c874910521d6432e865f1c5a374c1cb8dba8cbb016c6ee8dc1072e38da0d3c48301aa032402d806b034e38946e58087064202e495692fe8077038c24180d50192000c286805b0e1e37ac6fb91f9262237b49b58213052e021c6f08d87053a02e401d845725ba026a1dfc65f1b950e5e19092fc835739243078e24801f000c00087170e1e0b2c03681ab00da0b2c00180010e2e1c3c1cb83bf072e003c03680030732103432e82cb0d36000c000806718c236d49078deb05c6070232ec2cb072e1a6c0078001045a01a490780fa87331c5c0458089011e361c23e89551bd90e5e007806d0776000c00086c70e1e1b440648483094a12ac2548179073210346f781b71ce649dc0e280871baa14ec079851318da0e5c32e4399800612ac0bc84a90906033c064806d07760b2c000805b0e1e08846f58085057649dc0e280b91ba203cc08087491b7220a40b6875902a20e641908e2a8cbb0e5497a460d857e3892161c6ad1be9003e03682cb0006000438b870f001e06ae6f38e5101164a240e2802102020b0c2549344801f01b41dd82cb0006000438b870f001e06ac1dfcdef063f022c94481c500420404161c2c301ad06ae03683bb001e000c00087170e1e10340d58c611bd6022c94481c51b6a040416141ab859601b41dd800f0d361ab400181ab0116378c13a8df4835701b41dd800f045a47e4034840d05961a6c0d582bb010a000c000805b267a05e471a80b90e8a20dc3e3831f0d5a1a8403683bb0cf2000c286843723b2109474585bf1c1d0eee07080e31c0d003e00184ab02f212a424180cf019206ac15d808500da000402d870f01721d244148759001e0e642068def036e49dc0e28dd501e6040428993bf1b790e6600180010e1e37ac1c6c1c5005a4caa007c1ab010a0aec00184ab02f2120c02d80b90e8e20e439584a9094a0324036838d081a38bc0078e72871b0214001850d0002016c3878deb1c56399c0e28229087603cc0808013007236e215bc321272d06ae03682cb0006000438b870f03564dbc7208de501164a240e28101056e36d4161c0e903dd0ade0018de5011612a4206822084af000c000870f1bce38e40bec08b02f906ae1658001035608b434d80691cb236b20d5c2570596000c06484a50956))))) (q (q (q (ReplayFast.packedGroup 6 0x24c7168e7b25d600ec069822d1cf606ae10784328127000c069822d0d8e1b3c31a92d1010602fc06880cb018a1c5c38781ab050a0c7c13f936b04260a5c14d81eb053a0894191834d1c5637246fd8d891c260ef407c81cb008203740098093012d0d36000832124b2358a191c001064649646b64323a4b200046ba8d5f1ace183c0e58aa4863f49640024285800249646c041ab8006034c11680bf0196083c92c80448077374c1908bed18860d5c1c7867d1c7e2ffc1918c44800b00046b783570355000e000870f00060234162829b0036008c00291cf1ac900163878003011a0b1414d80230036000400291cf1ae1001604180050e1e000c04682c50536008c14b829d04264dac0fe8285056e00ec161c0ed02e100ee000803b1aed0ade078849b01ad00ee0008d81092235b402f803a850b1c3c001808d058a0a6c011936b04260a5c14e8005010607f414280ed01350a163a792d1000235dc01d81b7008909a63878a97071e2a620dbc0f1093a035a022c0011b0200f63908d7c800b1c3c001808d058a0a6c10980010e2e1b1c368806d08fa011425584a9000a37cc6f58de71bda35946f18def1b0e00f422b8dc30a760c842898c08800b000c02284a909561c5c109806d08fa1c3c04682c5053609fc00086c70da200146b88e4f1ca2024472a8e4d007a115c2c08dcd0a76144c66540458e1e0234162829b0046396434d4005810600140368003011a0b143878297053a084c9b5827f25a21ca4022822d01861c3c04682c5053605c6011809b803601da049cd570e810116000803b1aed00f601680230d8e1b440af8167032614c201dc0011ada35e46b48d5f057e010422b80df001f4de404d40038d9e1b1c3878003000a4ecc0fe81fb0506393c7138e391b9e3734962865f0c6a3934037860f035e320a002c00f1bce08040bc80051b85003e0fe81fb05063734002d2c50075000e9538001007a000c9d98171000a003c6b88e4f1c4e373c6e680ed0cbe0c740224075800235c41f680691b2e01dc024804725ae36ac5754045800235c4034870f17de30d40d68aa725ae01da007c0e30e1e0d5c0078e2d1ba639ec02f822901f20c845f787210d0639dc12f84a70b6e1e0428487ef0eba0562007c0e307da0d5c0d580ed001e0c6412b400f86ae1c3c46a88d917d22fbc21c8581001e197c21d80f91c6e3a346a782290b6e142402281590eb61d6440888290e661e243b18013050a06cc01a8093053a071c0528da6800b05c400186c7007a1b3c31a80051c9e389c7268dcf1b9a183c32f92ee800b1b1c00186cf0c6a05c49d9803d0e1e0d5c0028e2d1ba639ec975832117d900160b8800327660d5c01e8005035601d424e81b680eb03b403186c70e1e1b442d985b70a6e15a403a8049008e4b5c1db8dab04432a5c1c98aac836f0d5c0d5870f044206dc5f442218d8e1b3c31a822104af0c6c6e442218e1e0c846e88ddd001e388a0dbc0c3019e1c5c3878bef086e2f8c945847c835700043878d6d1ac64a746c04005a4ba00120b8c003276600f407180011ade38e471f8e251b96392403180ed064212440b893bd094e16dc28480451bfa03749458d9082e339246a886cf0d8e1c3c71e863503562fb46198c4300fb0d541a785830e3a1952001c03d00021c5c165806d00fa14346f38ded1aca378c6f28dc31bde018c0768321000612a406b808902e20e62001cde31b860c8428686610cb23534363870f0da200ec6f5853b1be6144c5f38c250e3e0d341a9800280fb01b401e871700fa06dc03483ed095208842d992710b6d088603682cb0e2e001407680d7011211f41108e4f1b2e39444aa8d9484431c3c1ab88d9123224a448881b1086e0c8471641b78d8e038c95386d1007614ec0db8e4f1c4e393472a8dcd0a26160418e8c24836f00ec116806d06ae1b44363853b09064b4438b85d7044206c40db80f91c5a399c73b81a7056d08863878be908aa38cc1908dd8836f120c3878581036238cc70581b701f20c840728beb01721d1c3a4883910521d843ac81b3042e0542002c0010e1e35b46b18d71238a001203ec06d0596000438b8d6f1c7238fc7128dcb00c603b4190807d0952035c04488fd11da05c623e843711c501f66e586c70da200ec71e853b1c8a144c2c08c24807b01f401e8171276507160e58da682e305c4032925a82e3000436786c70e1e35b46b88d771b020d5c32f8c75238a4b1431a8e231ae900f603682cb00ca038c000871702e214346f68d651bde377c07680e5007a08b406b92c501120e642eb8df308fa10dc2df895882e30b2c03e8171045a1a7c962861b038a38cc10dc2731d1507160368717258a175c1f682cb00ca000438781c5238a365c2c080ed06ae39cc702891d01ad07160368717258a175c1658065000207141ab8d711ca237fc07685bf132a035a0e2c06d05960194000870f123231c422a80d70a4e03b46bd85bb1af105c6036807d01c612ac254803d02da069c0b88e0b01ca06da0d3ce7301ca38120b8c35702aa1c5c2eb86c70e1e1b442c08c7108aa14c40c98a35043612ec703416d9ca203946ff41558002359c0728d7880fb38fc0aa8e490922389402f80011ade038c9538dfd00fa05b405c80dd1b22011c076806500ed05b672484911c4a017c3a488290f6236dc96285b71c7a14241de81ab07e1) (ReplayFast.packedGroup 6 0x3cc006924b04be034c3d9403d8346143493b808b00021c3c6b68d771ace358c15f81f7064201bc6c0865f1ade0b1414d802d2496082c01e406f810e017c000870f059601b46bc8155090a02e43a488290efa01bc12f822504520a6c6b7406f8596000430286970d3e1ab42548d7f0c1635d2001c06f00064dbc9d981ab1bd601b40ba8def081637d20bac2c70c3a4e0207ec48509223a12037c00300ce000436786c7058e01bc0ba81b91ae207140dc8e4f00064dbc71c81751b9e197c0008d7101da37fc033928b01f9071610d81c50d6218ac131801b238106e60dc80011aee026c001421b893a03b438b8077002e0074023804d1d1e46e423f85ab099506e6001936f254e01bc0ba809b0371071607682c7076e0bb20dcc1fd26de195c163806700021b3c3878d811ade359c248865f06ae24a463a8923045620e43a387af101e02e406c815501ba06dc6af820f1ac606e46ba81c50d421ac43478605238617ea0e2c00126de35bc1ab865f058e1c3c64492bd0c461b3c17582b30bf906e62488001077a06e435086b10d1e181c6bf41b98e1e248c0008c890d020fc428791c70b9e35ea0bac003058e01bc255869b0d5a06ac0368075013703b4048c06701364caa03ac0011af235d42058d7e80df000c9b792a700ce0004141806f1ae2393c71c8dff1caa03b424785810122373c32b865f133a01d472684430f7620e43a380b901ba4a2c6ca40919caa123c0008d7101da37fc9b7806700da06ac728816d1c9a05d42df8061077a02e43a3874b107220443dd87ed087a169c22985130a16392c6e68e53009a064c039406f80064dbc0378e771c7e0d5c21a80011aee03b473b8e0500ce1c5c363870f0da201b40d585d71ce616fc63885a518de14c429d819300e6012402392d71b562ada037c00326de02441db81b91c1639141ab83b100dd06e69ca83570e4201bc1d88e1083134a5414440918506000c163936f254e1b1c387806d012203b40d581c5043606241db82e705da0a74356870704ae06e40728dfd1c160d5c2c08c79068e314a12bc70f1c0e3a04720858106ae0ec462941b981721d1c41c87850ec206e4745840b1cd906e62c081b91c7a102c72341b986ae4d8c00681b883130aec0c48e451c8216040ba421b858e120c2468de8838b1c5c2eb870f00c238f47368e691c060d5c2df891a835712a46304091800235bc1ab8090816f0b4434f407d8b06207a037c70f18a631642c080458cbe3a3201dc63b241100165f0833718b5000e3878003018a03440f880051bce37b46f1808700be0afc01d93b31bee4dac1098297053612446f08d87053a006c0208045001e03746ef40458002359422b91c11bdd00ee9c982731bc5001600180d1018a000438780051ae200ec05b8e38807700140228dcf0006389c72780011ae200ec1f680bf0196197c0378dcd00fa497c94587171b2a07ac0e581a7863a2a9a07ece511c9e1c5c6ca847d03d6115c07dc1cb159901f66e68d97063a30d2037c0bf041e01d2022c00500064c0c72b82731c4d001600180d1018a0004387806f24de00146bb8e2d008a374c190807d1c7e02de161829a80fb38b402f8e7b010607c436786c70e1e0d5c1148bef0d0e19f43418bf117da097c31687810d621fbc0d39334808b01bc0028e7b0356000a002c06f24de000c06880c50e2e1c3c022800526d6084c14d81eb0586020c0008d6d1ac636046b38d691abe017c19084910082072c06e8aa725be10dc5504005808a01bc002807d0127011c8e8407d8e2e1c3c0f5807d06ae024c32f9327076e3162049c70f1c6e38446d38ddd0642072c54b407d8e1e39246a88e251b22372c6fe832103962a8454b807d154d0116037803b07da000c05f80d1018a1c3c1078045251e02dc00d80470536024a05bc0bf019601da049c70f1ab60d5c04984310e422ad40e28e1081271c3c2c080b71c16368c32f81cb157501be01d8083000607c406980d100da4c0c34f860500de38b473c805f057e024c6e980f9064203ec1ab822904be1e043be87ef105238143ae87670f4a05440d982150ef103ee13780fc812739cc06980cb082e108472e8e750786149c1fb406f8006034c068869b260601b406287170e1e086c049936b04260a5c23e82e103d601bc12b83211bb609bc6e3406f81f601bc0d682688127086c001806d010602fc065800101c6024c1428357063e4a2c6b6431f863208a402f80d101a61a7c302806d03e21c5c387806f17de2fa412f847908721e0402987ef0e9a02e48e88154850b02fc0658001251635ba049c7170e1e11f40f5828506ae01bc18f83211c5e37ec0498d8e863f1c3c6e28dd501263612142ce411bfa38946c88dcb08ae072c1908a9a8437000c1078285043638ca142c581076e03ea10dc20f2606086a049c1cb08ae2aba048c7170bae000438791c51afa35e46b385bf18e101be3878bef17d210dc5f1403b8106000c0f880d325a208b43a7926f0076393c7138dcf1c9a4afc1de860f00de373407c80930cbe38e4048936b1c2e0104009872b10721d1c3d780b9259a03749ce409380de37343638e2701a608b46e78e4d0c1e1b3c31a92ee80df389c069822d1b9e393430786c70d9e18d438b814d25e637fc2c0806f0cbe38e40488213039607ac574403b8d8e000c069822d0d9e18d406880c50e1e)) (q (ReplayFast.packedGroup 6 0x25e10f8775012d1fee02980a68ff337e497683c523a500f601f805d01ba1fe401e8e190e791fe60e980968fef164c0f747ef9f96183c7df4699893e1a623f6c207020e06f23f4c10d05f206f23efc0ed0fb701348e647d38bd600ca3e4c15f02ce148c0d047c785d6035426647c58be61b6a3e1c0ed00f51efe3df8489092645723dfd177090e457a312c02f0206041403786250c4e1b6a3ddc5970e310f3e2cc80a8879b0f3c1e686da8f730f241f547b789360dca3d9c2c905cd1ec636487068f5f12a41b9467f81e219fa3d6c48b1f951eae10683a88f53019410680d68f4f083c0af47a5802e47323d1c01725311e5e16582e68f2b0b2c35682ea8f1f0b9c06a84ca8f1b1ac4267478983ca1c623c3c5950e311e161ce80d68f030b2410881b68c3b084430e477f8286052c081830e8efb03fc0b3477980b20faa3bad2e90ee91d863b0835a8e830f0c0fe461d85ae478208ec097023a18743a04771894e07f23b7c5950a011d9e0a991f100251d8e24d84ca8ec31e6441d475f87860faa3aec60d25251d6e01680190eb516c625485b08eb704249524759841a1d5607f815e8ea703ac23a80a887930f241e386da8e9f4b94391474d87fa1d2e22a85c28e93135c1ec84ea801f0204007474781ba4b7a3a2c05723ad1cfe02492988e67167439f472f8c6e47da395c70f23f91ca68c6918a807b07d401e42b780d20ada38fc00123891c7621191f48367020c0d940978102025a21fc087087d0fc603083f084bf017c12f415980ba05620a9c05d02a5055e02e815682a301740a84441810e110204cc08101310c2e370830a89df1b7c27744f38dbe13ca278c6df09e113b636f84ec8517021414544eb8dbe13aa079c06501e51c5641888228d8b20c43ff468f90621f6a343c8310f6d1976418879687f720fc1fd4657907e1efa32ac83f0f19187641487528c1b20dc71045a7906e1ee22c1c7ab0f5115fe3d587a28a171eac3ca448d8f561dc222ac7f90fed113e3fc87e8889b1fe43ef444b8ff21f4a224c7f90f89110e3fc876e887b206c404443b9036200221cc81b0f8510d642588028867212c3fd44318f4e1f221ffc8470e290ff6422871487f720f438a43f990861c521fbc8270d890f0641286c480271ccc00943bf81f2017494d43bd80ce4caa1ddc6fb24890e66046920c872f01a48dc40ad811202b2054c0890151098603382608723023c224438d811e1132132c06704c9098e033826284cf019c133429b811a0a6a149c08d05250a560468294852f023414b4299811a0a621b6c70f06d90dce03483f882bf01940af416580ca05920b3c06502cd01ee031807a814f022405340a581120292055c0890155058e032816282c301940b0436f8e1e0dca1b5c70f06dd0d56387836a86a7022c8cd41bf811606fa0dec08b0379070e04581c2869b01a41fd432380d20ff20fec06907ed0116217804482f307f40bc431f80024bea161c3cb23d50aee0339194851300046c04285800235f2141c0011af509a60008d7884af00046bb422b800235d2114c0011ae508960008d6e843700046b64213800235a20e0c0011acd06e60008d62836b00046b041b18002357a0d5c0011ac9069e0008d7081c700046bf40b990361e3a03bc077039607247b240779f2a073c7f94075808e018c92b4073804200bc1fc406f80d20ffa022c003270a000c934926b05921c3c1d4804524f60314039801b010e07c4106821126d6084c14e8077000201d46b14045808a01bc05c800305921c3c1d4820d186a038c0b6c0011ac60c746b640b9808a143400182c90e1e0ea4106821100021c5c36391c5036216047058e3302e60c745158bef035a2a9c0f4812f032a2dd43848341189501be022850d00060b2438783a90422083438b86c70da207ac03780b915d636ac0d592b5032a14d42ea87ac8173000c38783a9042208340d885811c6606ac0d3406f8002471405c404580060b2438783a9018a07c4106806f008a038e023926b24d201da022c00305921c3c1d480451bc64ecc1399392808b1c5c00181eb008a0b2438783a9018a07c4106806f0422034c1d0926901c6197c932806d0d36175c170816d156a0a0453e416d8d8e1b446d581ab256a05b40ca85348357382c0e58da282db11541408b4f0b462d32022c00305921c3c1d48211041a1c5c21b81b10b02382c71980451b460c7403681cb08fa2a6a037c0011ac635b418e806e81e7012494640e39c4a09ac95b8e14817300046b3850d0e2e07ac6af81cb15d501d60008d651ace47146b48d5f01f201040e580dd012e06d439e88370ebd01be0008d6d1ade0ae432f806f1b0100f607a816b02a1000e01e936f00ce000c0d183b7038214344a3932b056a01d400d924e80eb00f49b780011aee35bc03a865f1b0101160228e4480eb06ac036817500e901ce3879352807b000c01e8e4f000235c410d80ed00c637fc71381a3266649dc363808b0e2e1c3c36880730172084c162829b005a492c0e1820b03de39541db81951ca61c242ea8535063a463c2de8c40817300046b8821b00c603b40398169010e37fc0d1933303ea389c93b81b90a1a038c71c865f1b9e0b2c0368e5102da121405c874910521d643be831d01e6054201ec003007a474410dc04901161c5c3878e08838b012c8e841b980ba017c6e440f380be) (q (ReplayFast.packedGroup 6 0x36be197894e9b5b1ce42764dab83a607247c14da78e2a213a6d1c0c90176133a491c9231081367e66584ea9b333f7c0e98f7a9b2f07240e58f5e9b2b073c7cc4d8f858e36126c6c05301513626338868307f621343d647618ce20a043b0423d847a08fc36d4d87a32615242cf87e30fe617126c2c22f04c51a2e07c868a9b0341f422c907a909321242dd85c1216d21268ab85bf2169200607482af01511eb637687248f0712a41914293858a0ab4118829286b30d64410473d909220aa2d3c45708a63d82220c6a5087f1cdc419428b8f9e201a04cc0991f9a12447e241af884610648294099890a1eb2008c055028d001e248865f057a037c22b80990e7a1e0c2d3843f0882001c0088801035e0a2a6bfc45507f935f604682cf01ad35ee08683a28d1701743454d798186030434d417181aa030c0b882629aef081c08381669aeb147c6b9c4a706452116250884482af07d495881569ae319941c4827f06a935be22788530fce10f433e86630d721c8a177c0e901510ba617780c105d12abe2cc8aae9ac335841db4d6d8766271a6b4d19d0e45359e25c92089acb15cc3864d63896e48225f8c58f17e135863c085da9abf49844d64d5d863640ea6adc4d50a7e13b262cc25d0d02447a4d6c4d51359271e29f85a3264a270e2e289bd88aa214a4d6c53f264a13b44ccc7cf109d26562c985d4930f1b34188496f8b1e1c620a5c58f09fd05160a580190289250e33e8724923f0934187483f820206fa230c83f08c123d62fd83d709d521d636a85fa907f266441f89c70106021c43a894311ea26b44a3844f10a6247c4b78563130e256e9309324923f168429e80870106251c3f187f30b861f9434787cf107e271c26b84eb123e261c37d84b9107a270a48fc53d123d23d641f89c7133221d44a18083010e159c2b6898712de1bbc2d28803089e214c930872690eb14f441f89c70106021c4ad89ad0ae6159c2b68875130e25bc37784d50b4a200c3f2868f0a2e053c47a495b8a7a20fc4e38083010e16844a387e50fc61f3c34787f30b8a170c10e88750ae215ac4b7898709ae480448fc6ef08021452449c37518b121161e5837288c3247c0888083010e02044de89ad132a21144b785950b2e256c44989990966251c3f387eb08721234230871303b53566368871897e3176c2ea8781076d26f65f88995932a1c644de86d109fe25ba630c6c70e312fc62c7884512dd2f8e3658708932b26544de83e312dd26f64cc8083010e3184401499587ae0204043895b123e26545f184630f7a10d427e883f138e021c04287190d8e26f4385866717e12f8e41f89c70ce631b44e1499592b60f5c043808112de26545f18462932b020c04387bd0fc226526abc46b0991354e1fc87370d51354607580a89a9f014c2378d4d878a0faa636c64f0e19247e48f896f0106021c63689949a971b5c3004ccb88960ff2636c91f12de318641f89c718da0f5c63087e7087a021c0428667137931b63f287cf107e332c4e34845907e271c63689ad108a16443f2895b0f9e0f646654c6d8106021c6368994999748044c38c6f8df61c22636c9990fc61fcc3f287cf0aa220fc4e384d70b4213ac2e183d7097231864e1864f0bf61b24385491f8106021c0408999123e16542c7895b135a12cc4a387e708722f8c230491f923e14025f8c64f1385247e365883f0e12271a48ec5a10b89229e17c8370908716942c646678cda199a41fc8a7123e20b43f1891d135a21145f8895b0e32020c043884313320f8c41f4c59871e0d7a5f8c91f105a1f8c48e89ad108a195c453808701022f8c23183d710861c625f7c24d0625210e04180870da214144214be38cde26f2566c2f906252abe05181ee955b093418a49959006266248fc6e5123e26b42ad8994948b136c281491f8dca247c4cac6470e0525561fc843d0cd10f1e36a85fd0bf601641e383ea923f229c29e85570a9a25bc4c3858f1237136c28048c587c61802453c1110106021c040891d135a26644538713118a076c44988fd123e246c3d0844f1006255247ec70f11db164c38c48c58ed21e644538713010602144cc80870fc2162c3618361123e1c3c48e89ad108a1c62453c99511fa229c4768893070a0dec4628911123d23b64ca891d135a164c47688c506ee247c51ac70f0e3126564cc81110dba020c043808110760ff43f084431006076c4ca896e91fb0e1c1c188fd112525564aa896e8ccf19f4333491b810602141af8389071e246a4d0c44307f9267621a87bc93371f342d189978fe6170a48ec55b123926564aa8892923b24744cc49598bda00ca4aac13d026223141a18874923b020c04385a10b12113c3f188530fe624742e249478b421622494c083010e200c26b89258fca248e3e784ec923b1b9439383890762246e1db894292330b3c1d24911849a47ba47ec8c511db04bc1a4887491c712dc46cc67308c11f4e2f687d291ab10d441d428785b60a1a425c0b90f3d211e08d81da908b020c043858f1087266441fc80312dd20f6327870690731e643b4483790760bd43cc836090634c74381482988721f9a413c2f906a9209617a8360904708c414a481b810602041c0821903b1204638184eb0c6e203e1eb85fa9013127426380d69007135c2c54801810e124430647ff8032094a3bac08903d50f06309843b0781) (ReplayFast.packedGroup 6 0x1c0a802c6d91fe71b3429d4fed881e106c7964fdf9fbe451c213914a9fbf107420f916e9faf101c209841122b13f56208840d082645fa7e9c59107d53f367a084031e6d3ee6067806700c600949768f9b808a095a7a2cf4508b23a827ccd0b1081a42ca7b9cf73084610948b74f73a2ca109c8b44eaf880a3cc2755c5e90bf93a3e36a86c90a6d1d1e32885e90c0118ce04187468c5f18cc364862e9cf3165448d4e7783ea419a4c5c98b20de073c7c9498b83a607247bf49858dca1c8a4b9c0a309011a2e0fd868a9203032c01091b3037d23ce43c8ead1d22072c755487990f23a5c0e78ed490f3074c0e48e948f1b01a403280631da2102c7634183830639dc3c688f30ae221e432789010f1923ce3c688f312031c1c73c8f9891e7193c32589010222060c73b878d10f215ac479898512d612e44b949859cee14f43c689850972262a479ce770f1a193c0c188790ad6106447949c189aa48c24c5c98113561354918921309dd26164d889c11316135491892131ab524060328063032e060c3c6864f10f123ce3c680cf019601a403184010b6a3cfa470ceb108023aba0c1ce770f1a01a40328e8f11c2103420c818302ee3f5c27d904c91c3019c03280631f3639dc74785631ee61e3403480631f7212cc25c89851f9a2404470864d0b2a23cc1f7822b0e313f360a78fcc930b262c32689849f9b39dc2b180cf0196019403185b51d9d3ee619a88ee9d1f3dcc3c68e8f02d21e34033806500c60094010801504363ee420c818302ee3f54819814323660faa7dcc06700c601947cdcec102e63b927ccc06900c63e3c8b984251e7d3dce3c680630e0e39e47b98f8f881a102c7aa4f7380d201940318f3f02ee41627b7c6fb0e0d3a1608c84f290f321bc25c88789cef3a143c6806900c639dc7a8840d22d93d7e26a84ea9d0b1e3473b8e8500d2018c13884091e7d3a3e325864f10c612e4480825d13813a2e37d8e7a9d0b01a403380630812108c7834e838aa215044c04e7b80d2019426d8536930b239c12e89849cf3033c06586fb0b69218e477825d1355143e034806500c63d44767850f1e7d1e36431806900ce01940318e770a661e347a88ecf1e1e3cfc18e850f11cd1e364318e770e1a033c05e806704e21e3488a4e77819e032c63785b49ceb05ec75e486390e6218a739c1731d51397675e816f1d5939560c3818302ee3f4a0acc25f25060562439c0cf019616ca431ce5500c60a1443180cf017a21cc3c384ca90e7019403188729cab218c0b485770df61c1c06780bd1caa3972439d06102ee3d2a431c87310c614f4739856b10de1bb42e187f1233a1c8c340864f10f139ce43188730196033c2da864f0c0a033c06680bd00d2019c267869d222a459c307918490e7218c739864b10e539ce43180cf019602f403380630ad616d432784cf1e9609c488a4e558c9e133a431ce5510c539be6b487f09cab15ac2b8853d243e39bc72a88f29cdf487c06580cf0ad616d429e80cd00ce01947388e6f074e381c73a86f507de39ca73ac393128139be06580cf0ad616d4738853d0e0e1be473783b69ce7032c06785b500ce26044c285c30fe24674391860f0c0e4472737c3891ce60fbc73789809ce739bc4d54e7180d2019c0329059063a4422737c6e31cdb39ac39348638a7a21bc42e8863076e0e24736486390ba21bc29e8863072639b691d8e6b8e96214a734c2ad05cd399e91a84ea9ccb0b841294e63849a39866a5830e90b3398419a832910b1398642e833f115d397603280631cba397e76581731dd539760c381772049396e2038f109cb301a403386411caf0fbc8854e5591de239c72888e49ca717a43184e5189aa48c42e187d70fe1393e02680789c9b47b41b94d858c463612725c0c301821a7a724c1f707624a42723d24304c1390e1e986da9c83040c00d82fb0281131626285d69c7b1fa41894e3b887a1f9a71cc06500c60662373c6e70e0538de2c985d69c6319b42d08e310d7e1aec71ac6631c6749f43914e318b4219b46b78e269c5f1b943814e2d870e38b26a6c5fd0bf601646a64e2d8cee0254715c3f908721192714c2fd02560c4a713c5a10b09389633d85df0cc5388e044808d049a0ad2710c5710e11387e36c830e9c3b0c6c8624e1b8fae145a70cd04b0632410270bc1170a89385637a85df103d384e36f82f7072a371a708c6f51c1f09741e04e0b896a1a8a704ce091ee6114c7b74e0988ae11648284e07a08e0c748794e0580520982701cd7f0b8938062b38c6e9bbb16446ee4dffa33a1c926fec3f7089613aa6fdc59908f937d633c87249be71b5c18748a98cde22a26f7c095086e3e6a6f4c58f0ac2246a6f3cfe903963d6a6f0c6dd1b8d377e1ff848d03b537760478089098611f26edc0c7018a023c1d480029bb310dc2c24dd78aaa374e26b84ec8a8b13542a284ec9b5f1bdc0a78545022e145c90984ec91bf371446f8027018a057c0b38daf1ba53756327870a9b5f48f46d74dd3804e03140af8167247a242a6e8c3f90e6e1a8a6e6c43d0f3d206640c83f89b9323543324dc786f21d8246fcdc5066e237a6cccd971b31237e1a388de9b8b031406383a9076d370e80281cf1f71365e6cb8fed039e3e3a6cccd9920d536f60e283149b77133c23e4db98b42161a6dbc0890116164c0f54db39216253c6d8c32711a5)))) (q (q (ReplayFast.packedGroup 6 0x405c9788af902364ba280bd1e125d134b66998aeb1a5a046c25c8681244e405c68b923d02894bde5e78bdb17622f1c5ea85a125b24ce497852f38c96487a978c6ed0d021c8a977cbab25d72ecc6fb8baca5d3154427652e5a5b238ec33552e381e20bb296fc381171d4b7637c862aa55b0fbc8ba51e195fe046c687518596e228445dc8a8d175a2f0c2d28daea1832b4c6fb8ada995f34146578ad4a17719f43418d3aa16b053c91150618cfa1a0c6854fbd8b42168c6764caf870a2352652c3d1005e1bec0af853a95c319f43418bd68e531a042d084b9230900f614691f904fe10bc22882e123ea030c0698483097e129451a859108e211b435982ad0c6e193c01e86010c921b5436b86c90e3a15d45d4872915c246246838cf91a0233bc34185a50a9a02d2570cae10aa2156c92e4ae1994a08646578e2f105a1f8c402866b15d2464c5704caf95fa47845724ca5a16a42ec20090c08e531ca46528cbb1956328c7de8cb4994b32bc717882d0fc620143358cad23263292657ccbd23c232a25d4c339196e32fc64e9219195d00f631b86a124ea4b5c30086490daa1b5c36486190e3a15d401e8bad175e47845d4403d807a2f0c5dc8bd3179a15047dec5a5255900f614e855125620e241c98fbd06da06fc00c8101020e473401e840720c11c7638e81bf074e0db296cc4d71c4d4b5e5c78b8b17222e6490cc4d71c4e154c90c8e2ea59f13ac28a84010b853ef689a915721fe3ef485a914f040a0afc02f80dd259b16fc25e52cb8aa215045dc52c980660c04963c4e30db51c7629d853102b615f21cbc3970e394b1626b921ba436200a961c33716e14b06713921ba43613aa92ecd0d23c233da8c4c33d1a56348469e85410b4a1a0c8c4524f86020db48f881070a7647f26efc3011586493c1d3836d24ba068c6ef52bf868e2f4a958c55125622f048f08bd8a5631b943819255105a1a0c3f18bbb23262f12956c6830169377e6ef88470ed21f84401833d1a694a969528d40a54f0c9c60f52a58b4234d294bc6cd06d9361e5e38bcf17ba361c5de51f5a5da47ae1e283d320270ab430044e9833213a48f4901323ea27ac4f391e1266d296e0cb91eb02de27945308a59252e296a8fec19723f9404e2749012a3fb15ec394816f147627848fe8a40a53f486431f529d8fc21fc294dca89175a2ed45d492978432361a94ac33717c13e167c2819ea5270d245085273a4e619aa948c3ef0c2119ae2ef86830cd5194e3298722a51f08c4300528d88961ba441a8702a5170c9c61e528990a21c92941c3e7049e180292ed25d193949d65ca834717b949ce38a8806a4e31b7436f8bb4a4db1a043d64ab786ee0e1455b415780ba055a935c53d0e1549a651e83ef1485497e10c8d7ea4bb0cf4688525b86ee0e1455d525987f620b4717525795260dec5c2524f868232fa46ac6670cda2352561c38506fa2b0a922c5df1425490e19b8a02a44b0cdc554520d95220e045ca51fd8236404a8fbc237059a0a6a8fac11b04323fda8f8c101029147ae0bd8a610a9229628f4c55502dd31ee3418c7aa3c31a0c91251c7872a4c548ddd3510e492ac61bb83851561404e7fb90130b7e40627ebcb83262a2dd241bc377106d377e19e8b0090931b7c1c2811b1bbd1706168869a8b77199c54944e98a7a3f5c2dd85c1109213a47fc4fd79fae45442de90b2a04b0cdc5ba501597060dec5484fdf97be46ec5ee4fd789d240542de8ff48f93083c3e44eaf8dda4092480cfb91201189625486248e5f12bc39741d786f6075a718c4131d5d38967eb8fde9bef19f47184d6f8cda35ba6d7c4d51b5d37b6078938a908713644214733829a1cca439cde910e525ce2cc89728d0b08343424deb8cda38926f2c3932475378e00091e89b53020c0438ded23f237ac0428de526de378c6d48df70d9e1b1c8e351d78e1e070c017928701a64bb41048002a39f0ddc8e7518f8416043a30cc619231d3a2e2b18e8a915319dc4544ddb8e1e376a8e9c6bf0b15473e04180851049471e307863508c1471604389892326267a8e1c083010e134c2c58992a377235433351b98d961c2a8d6c2c704cd424636b8630a0eb0be41b64f8582ca1df40d04eb5895608442d94ea980aa0522751c385070e2c426e1cdc3212136567c28d9520e900f67768ea31d9a00f475a416f9caa3b340b78eb4830b163c280417b9caa05ec0c28ea8a33f03c42ec472f881a41aa1cbc3970e5d3f5607682ec9ee70dc4156872a8e3b0e5c7a6871d1ea50e5e7ea8f72801f037c245800e853f17c401940b58dca467c39140b187860e5a04bc0b50162072c14f8041012d466e1b883a8821f043c1d15195894616ca34bc20d074d1a5634a80d50d2d463e36486cf0daa490c132518d80a602928c5c07b00f2030c00e81fca2df0df4179881e879f02f400a83cf0149452e2cc81eea24f1654282511f88023d2a88ac4d709d535fe6bf85c8a1e711a438c50c58ba21c6285bc2530c0141ee06e80969f0b074c0e48f8490e7019403488730a6541ae8358419083e45a2835d145084a452a830d061084610748a25061a28e10648b2505985820ae4893491b8b2e246a7e9c025002a163c7e950538bf6412e36a8504a08f3b9c77584011dd140ee2008eca9d5f102c7575033887e1a8a39ac5e90bf512f639a84bca04b1a0430847398e72) (q (ReplayFast.packedGroup 6 0x2e1455f86e50e2a0bcc54b434f8c221d0c13f842f0dce05e492b8af50c6e174c5448a870b7619f46fb880b151a113c8d18803069e373a2e9c71304fe10bc1bd8b7d0cce19f46fb880503a22e0440a853d0b22174c25786a28dcf2dfc1bd8a8a8c23496c80a41b5807a1d0c8fb91f904fe10bc0da86e102f21b9c3c98af509a623543708adb157a135c17a895515f632bc9128b0289a71b8446a8637152618440d688250f3a1e7c3d0882f087a113c401858b1a26134c26c8e2f0cd633d429e8d0b0dfa14c2308cc8d18d2046c4928c7f0c2217a431a8ad58d8e468a308c6370c212a4e31b8caf0c2206b4412879f0f4210f422788030cd6342a308cc69190a135c08d86108f271d0c8fc827f085e2bd43c98a930dc22352549c3411a6d1e4e31b86e1195e23543708c7719fa34bc3c982f512aa34a426984d5170a3462373c03d036a05e43a191f723f210bc5498ad515fe2bd456c8b010dce468c36386cf0c6a1942373c6e50dcd2b6656c8caf15f21a0480b8ae3247a051499b89ed25d21564579856720392b560bc86e10e8647dc8fc827f085e2b540d688250f42113c401858b0b12343c26984d90b4233cc6818b8526460cb460f4b858ace1bec2984ad59912319c08d8ad51916249463e859123461b1c3678635257a37041448145032a175256accaf19061a049748c7d0b22468c26286cf05124a0c8e64a93836a0ca461a49558bbe1bb493946118bbe1bb434186110cd51ad690e8802836b00f413f842f02f206d45be8bab15122ec45d981ad0cda0b4616886b50d6e19a471d858a85a320ec4aa87e123a506d601e817923ee47e413f842f0dbe2b547ef931915262f2498992eb036a16442f4860104620a6c1688c610c692a4e36f93191fbe2e0c5e392fb035a164411fc50d0e3106d626b86df07ae06d45498b85152906d626b86df036a08fc5c2c66d10821f3c2ab84ea847f135c5c281ad0aae486a0dac6df170e2f7c0d6866d235e200a0bcc2c523ee47e4228829d0536006c0168031047e08c40a492ed0c02030c06984bf094a11b423791cd05c21c641d281b504d20a24968926f034e06c40bc803f001d2bd657a829b01aa4bb41e993a895ab1b7c8fb91f904fe10bc56a8fd726322f2497586f90c96394a975c6df11aa2f5c5c2866b035a202c2278802979323545e44fd78c9e2bd46a1c2c505352bd611f82310bf92b565c18bc715222b540d687eb0afe3f5a56acb83178e2a440d688028c730a6c277c03125d900f613f842f0e1e00f42778d430c72468c576838515aa2b62576cbab25d62ec231cc70f15da2bd41a08638a5cb135c2a992d9060e1f9231cc70f15ea4c148d18638a5bf2a3c1c08b9290234b7c54546398e22199c3728807105e1f3c31c85e925ca135c2ab8810a5cb2f0c2a992278c8638ba31cc667100e20bc31c8df725122f3231ccbc3178a154c31c4af595ea0e1458092e523462bda57acbdd244e468c5e94aed8e1e4c1c988838515da135c2ab83070fca4b648d18af4a623468c988530797be0e145814d43807a13bc387827f085e4c1c3708d43263a4c8c46a8cfb2682468c681532391aa344298ecd13065a30826a1d307007a13bc1a08d428dcf4cfc57946398c721b9a6a1c6e10e1e09fc2178d4311aa34d458084d702364c8c27687cb0fc24b6498e53238aa24c768d18d40a6371b5436485309a871c3c2178d371606046c97491a31a854a2637686830cd6418421e83892511418626b85df0dda19ac403880b0e2a113c178906110054c1e01e84ef04fe10bc9389307176223545d95319952623545485307885e09fc01e84ef24e23f7c387930723464c4a98bc6430e054c4e46a931197a22f242a985a125b2135c3f287e3105e1f3c3f98e2f09d6105c2e15307885e09fc9388fdf0e1e4c168d192faa60720bc31b8e2ea5ff081c08381bea5fb0e4c5ba52fb8dca2f1c5ed92f9a67e2f3a7efcbdf17ba19b47ef52178bbe485a0e8c4d7100e202c3e7844f03a14bde1998b70a5df2a541c08b98a183129434d4ad5a1822b52183c7cf060e13b2972cdf715dd249696c84d70aa624920e8c80303a213b2913cdf7179541860d1836c995f192c2f492dc8e6b192c39a4af1999613c2394c53d18dd13be387871908da16448fa84a50932030c01e91f904fe10bc979872909de1b845788caf1c671b847198df711aa0e145694e33a0c2342c67e86ed0cd616847194af1a5e609fc57886371d712bc6370922721764b9433388d5100e202c21e8385089e21445788ae710061eb42ef86ed09ae068c1c4871505e20db2972d0bb1a5234ec57a84d70bbe1bb4335811b0c23201c3e786c509e213b42018610a44f1e4c33686670cfa489a3c9c79315f64b94576479382361e4c974d2d909ae1f943e792e88f27046c1c28d2f0aa2177c37686830cd6201c3c987cf0d8a13b430986c304d60c2a956c5df12a913be13f8eb90c6e13bc9774eb98f6217ea277c6df15c23ae45e68bd1151a2f0c2ef866b0cda235426b8807101620143e786c5089e2054757858b0d4610240e8840109dd3ae65708eb90cda199c913c805102a478625c86a29d732f249728bd68e534bdc6968d0f1a0633ec3948d089a5b34b469c8af31a4e34fc340811b1d7248f468e90178b4a4ab275cc14500f629c40388eb89a5b34b42d092d909ae1f9422787cf10a6) (ReplayFast.packedGroup 6 0x38bc4168805192219bc19e8ab31959324619e8c9098ef47e42178d9f1bf20e3425283d3078a2bec6a6863725ae377c5e58bd3174e31dc2d083d922b5377e95f8553243238bc5ce8bc5105a19bc5814dc189ae320a6cfc1b50049361e1ec8c82924b0cb458f4653865a2c721fbc4d70dca1b7c96c85a1124a361c227830510a6194c1fb4d878dbe4b6497291ae8e3b0e241788354807b47e4217803d0e3a2214976838d097e129457d8aff09d2367c08d83411b0d367e5e38bdd179e2f542a8929f25b1361e69a92e91a812c2e2618df88e3b071c012846c88e309fc585403d807a0e1408d81c70dbe47e42178471004a13a41a08885146a4bb423484a515f62bfc38e8671107610d45598d3125d234f238ecb5d25d22d52238c38d110a071c236cdf903a30b841c6802f01a603548f58d86807b1c3c0e88471038e009438e87191d4611a4236864f15fe1cd49ba803c8e3b1c3c0e88471038e00946cf86df23f210bc41d8435110a28d49768469094a2bfc38e4d9f8ce22c44442864f0e324bb423484a50d651c7657d8ab317b111c61c68e03038e37e41c6802f094a034c06a86df23f210bc6cf8df9094a12642388aff25dd11c66fc838d110a12948fc842f107611c421a8dc088e30e3401780311bf2129424c80d301aa10bc6c3827f08e22bfc38e8bd89617068c178837083a3071c0e88e33004a10bc6ef83871615377e0e88e33038e009472186df108220bc4428a3525da11a42528ddf0d65390e21786711617221451a92ed0b2211a42528b0b161a1acc3f28553260538ce1c68e0385c22212585cb0b25b22c326c3c1bf1b0d07460e381d1004a20426facab3178a4b645e64811910a2ad497641d1885e47e40e38df901aa034c252838d005e367c6fa881115f64b7c559855703a137d61c683c507a61b7c420882f0bf6377e31b8dd58aae38ba6e0cab315f62e826cfc1bf0dbe19bc5ce8afb17424a2413f8d87874e0daa464c7cf119213ca6bfc5a30e4534de2ef8683252134be57f9375243e1a7a4acc6030bfa0f9c4ac4d2d865a306a581c80515652bf633883f9160618dc324925915f9344e10e8d7e889b1154226844b0dde13542d192ce9a171b5c3954cf58ad6323637d870a9913193c7b74c858df63752641c6df1b3d31fe21a8ab298ef1a0c5ec4c698d062f32633c4af179319e43594bb380a202b25c2c32d180d2c661968b1896ff1b343834b7d89aa13b2583c3d11c852c0e21e8ab295ff193c3594afb8c9219349ae862e95eb09043264ab9865a2c5a442c031003a221255ac0d501860b9a559c5df0d06198a52dc6710cde2c1a4b6c6371bea1aca464c53d0e1907761ff8095091a0772461c44908c522161e983c5216d21261f5860090730c9c62048378d062e4a3c9c6c90bf51c762f486490bfa17ec12783c523da0e42326c5e90c9217f2308c64d25b911c633792ac851b332c27941798b46380a01ec4a50d3d009601e842f23f20b8451a859108e211a423682b5049e1c7401280d3041a4bb401783d107a6052414685fb0c6e192432786ad02f1009601e82e1146a1644234846d08e20ad4127871d048e00940478287088a1844019471da3f210bc1aa836b0db21b5c18091f10bf606fc31b86490c9e1ab4103828d02f307140bc833923f905e60cb857502f22ad496b9185256247a41c98a028c2300bc97680d5074d134e1978b78851b0a34104820d1fe60dc2146c35506d61b34103853a82f32eac94d8b8a807b00f40bc81b50c722a4c1d18da9236505e601e828d0c724a1c6d491a3051a2bd40bc874323f200f430891f704fe10bc461871d106e134c3c948378dc2020c44b88850cda20da308c08301021844464889512e2249c4238839239d1c761c2837711090a3614684e98b2228d2146c28d08d228d2146c28d23f200f457f8a3486a7046c494428d885e00f41a98367146a230c14690c108da11c455c91f904fe1c7457d896d06ce09fc21784e908c217a480944e98dc2020c04084e88e3b230c370808301024bcc2308a5b0e3a13a6274866d0cf621247e888910b42223a52dc8c31a5a25c24b6c97512da37dc4b448c3917e23244618df711991c76719896c89d341844d14353956647c455c836706d247e4146803d010209fc21782e1146a11b48fa80d3094a06fc1a986b3020e0ab4324864f0c02473423086c90e3a15d4581924f1bbe13a452d896c89d315d42749188960722fc9388ab5251222da57fc083010211c42368f7f1f0610047be4afb935e267c44a8971139e046c4924ab9817e2ae257cc82d0fc6464a571c59514692ad655a8b9495b71bbc2d292e695b34bb424c84809587034c1d344d18b8a13443814abd9586483255cc1bf01862ade01792ec956b2f3c54882191b0d2ace00c801d037e2ac606992ec86c348741b046e781a6057a01ec03d0b32028c373863915260e8c0f54a93805a00bc14d80d525d918e606880d30c712a2619c8cbe950f1f8c4cb4825805e00740a3479d8986175a1a7c4b90c8a1a8a012c025069d1c4627080328dcf06d401e45d38de20e4c39245bba5ee2e421a7c0cf25d906d62cc8a34807b47e413f842f007a47dc3a181b50c220d3c558838506ee2ad42dd85dd0bbe2ae46578635157e1b1c97291a3156d16ee26b8377070a1c4c3888669100e202c227858525b2169455b8ab3234a))) (q (ReplayFast.packedGroup 6 0x2c6460c832d19fd2c6692b8b8507062c645a54b858dc22e14688927319912e163708b85065a49cc60f5257a4ae19dc3378b48a4af331c3388b349a5b34b46834a5b94b6495c5875289910a2e6c5d58bb1175a10dc2d084b315da2c249899288a64712cc2a885c2a63b135c2c3531999c24b4469591a11a810a46648801b00620a441f58b02a627068c3249302a623135c8d05307803600c41f553058d76320a981d2d90e5617f27f9cff30cde19c459b4db989ae36e297dd2fb0cde19c459c52fb99ba19dc5ac52f787b23352977c3df0c014bae2ac92bca5d30cdc1a38b66a5cb47e42984d0f8aa23102684cd091a1d4b7e196855324054b6636b85ed19214b5e2ad8c98a5a334ac26b8d06a59f13c468352bfa57e2f4c2a88bb4a57f156c2ab8baca407155c60d417b8652480a0b7c17b02dd4af653a855114c14aee6a08d211a7a0fbc3419170a4bb15d4683925d1a2136ee044808f017603246dd52ad89aa320a94fc08b003e493a94ed29f0aa2156c94e44e5805a13948f4529fa55a155c94f52b183d235dc0cd52ad99de153468352a783fa18ba94fc5411a414a762a38cf6a53716845e3528f8bbe19ec33246eb8dd61ba45b652898b864a742c452878aba151c506527d8b4616845db527589661a8a269c4d3173149ce21b83f8a4df0b1407482eaa4b7190c5ed52578cee2e8a927c36d06d6023490c5225811602341b5521d8abe1534532521b818616ba90cc2ff060200ca0f6c08b011207b2906c33f06522872373d1f91bf21b9c29d52038672301256ccad908fd47f6162829496630df459851f59862303441d87e12341456e33e86f122b547ae1a18a2a9a2f0cb468b51e98e1e0bfc2f686daa3a710dc6fb51ab8ae21c32633c59718cd469631b921ea313167c54391929c87390c33786710cda2cfa8c2c05d2575456e7358722a2ab0fb46574d138aba344a3a5c5470e9540ce8198e2e8f5b177c3418d710f5942de85b866f0ce22d0285bcb650cee33aa830c64b23b5405e338866d1649405609881eea0271a049044ff396a619dc66a4e338b463282685d2610e4931fe1938c308d7319f421b91ab0d72198c13f83890d7e0dac0d191a09753324c2e98c0c96c317ec6858602907320e4196833d17f912a625481fc8cd316846fb8b3f17522d821fcc83b0fc20fe421e85a1128e389c0d186bf0d7619a4973827f18fd345e1a18a2698cf15c463346b98cfa198c35c872494db345c91e8a6c9a1333ec7198d089fbf168c9204e439c8633a433b8b629faf0f141c64d698dda1a042d18d689c8719cc33a8b3c9c6716849784e038a2a37d634787e49b3f0e0c92c4ce7a2a2459c2038f4a994b16849734c678262141a538cc3d065629c2598c383166107461c99324804b00940e888858b2e28d20e8cc671bf207444424c9d87062a0a64dc5a11bbd20e641c8cba992f013c07480a4910b319c442838c99230dc41b682cf0529323e25985c290631b744184c7f87120daa633cae300492cb608881da951b15bc5f848118bd219242fd471d8dfa1b6a236c8070d8a184a012c02508da2044546871d1a212a36236802506822ec2408c02508da2ec417092a7193911b6236871d1b3e2a34236c025085e11b451a8e3305c216446338b09068233fc5a58d0710223432581cb0305292c265d58b09175a2ebc408c67110212be660e8c19183620462d08af288db0094217881108da325c64c85a115f2367c6338b2d193619c45794af9a3f210bc6fc8c8f094a19bc57d8af3193511b6408802515f211b42178c67067a33fc6838d0d0b42367c57986711695319e8fc85e90c922bec2fd84a507be4bb2236d1f9085e37e41c684a5110a2bec236833d19fe341c6648d0d0b422ea63378af29617480c7174af995f22046236881095f300945d58bad23f210bc2d08b0b1b3e221458492ed0ce2129457c4b0ba3f210bc6fc8b9b094a19bc57ccafb175e2bce559927d1bbd2bae7b9860089d3164c2744a8b89aa346a274c1bf06e10fde1e883f6807b2be43814025807a009438e43f7994a15ac298403d89d20fdc01e842f15162214976838d097e12940da86b315e62bac580863724312c0e2f6928e95fb17742fd4ae78e46319c2e14a8b87ee10bc6cf8df90932129435982e10c6e2ea493a43f787ee2b9c38ec88525da0e3425f8a8a88e3135c36f85df0d061bb45598471100e213438a871d0e492bde1ec84b304ba43f2573c3f7004b28d40128a8d9bf21264545c4a515fd00962cc802494ff1f8421a8df487ef0fdc274c46d110a13a41c6446d946a164c2c8846c94fb126458543f7807a1b7c2178b03110a4bb41c684bf094a28d435985990c6e2a2c1fb8a8315ee0e0c2a88afc87ef1b7c53e83f714fe0e0c2ab8afc94fb1b7c5738a7d0aa60e0c57e4a8b95162a5490c8a8c88e3177c26b86df0fc62014410880308e219aa63bc8531bbd2c0e17086df23f210bc63b8b03192232ec1be8d9f1bf23384252866f15f620ec63f8d3c99231b7c8fc842f1b3e37e41c68499094a0f1457d8c9109ae4b642d0844f10a6377c65e8ce706fa46c26efc6830dda1c8a648cd3119b21a0c1ec84b322a92c0e64891f9085e367c6fc838d094a0f4c57d8d4d0c6e377c33785571c5e0cf44168b031969377e19e8c92992347e4217855307ee367c6fc838d094a0f4c57d8d4d0c6e) (q (ReplayFast.packedGroup 6 0x68c21e919d0fc21c6c35c8bd0856f0adc5b48b9d17362e8c2d08551069e2e9425c915a869f16845d18b9b0e36487c0d18ba1069e36e215bca5b056e13ac5d88437243e2c22275c551132d0ade5d583d9096615447b78bb724fa48d490041b3a472044e383870d0df615da03ec113110a0c0c15b81b3070601f45a98b4907f3168417fc3d90966154491a911480fb06cc08988850606004c17f82b707061c4c03e8b430b4210dc579921f168d01f638984eb07061c4c3708b1d0de20bcc03e8f6f169901f62a883d909aa11342d18dfd00fa214c2f241b382262214181801305fe0adc0d981b507f21b8432d925719f620ec1fd85a109661f843f993610b8633cc29e8c8c8cb7196c6dc83d90aa21f943e791148cb71b847f992f70aa221041fe88c9089a046453645dd8dde168c57341b3910a0c0c00981b505fe06cc44283030026044c33782ff056e068c90f85dd0cb610dc1948af88cb70ca460c45dd8dc219bc1fd87f310761f8498893230dc219bc41d8435233a168c38386cd0df61eb468a4113910a0c0c00982ff056e06d40898cc71822335459e86f10706196c721871b0346177232dc5a10dc24b9c41d83890fc236e40d192970ef1179e2d192f08227487c0da811307f3068c0d9cb7f14e1044e37081b302260e0c59a8b1707f22cda0d9c6e11fe6495c0d9867107f336e426b86f105e6485c59d41138dc220ec21a83f916fe044a1fcc6e107f117763708cd5198e30446dc84d70aa20bcc37887e50e2a1f3c2ee88f485ff004c15b864f036a192c31b888505fe0e0c32d85e68cd3115440e465b9c8618dc32d866909d60ca458e4669968610dc334465b89662d4c5b18b2316be168437890128bcf1b8459a8b3d162e2cfc59b8b3b09ae0bcc2ef867b1c210bfe44281b50c9e192c31b8e430dc20fec40a884d05fe179c32d84b716b1196e3708b570aa2196a5abd27319f9196e25986e107f61fcc2e1865b07b237041948c368cb7168467e45e78dc20fec4268d090966354c2f38d3285ff0bfc32d8b5696b319f43514b5799ae326c67242ff99c60bfc6744b318966344a538d2d91661235633e85d287f30ff422783fb109a0fe42d08db9086e377c6624779970a2d8232dc67d23c10d3e2278c7685ff1a041a742b780260adc38d81b525f6221432d8b590ef20e0c59c8b45163e0bcc5a786e1086e0bfc90f8b568ef3004c15b81b50e36196c5ac92fb0dc20fec1fe883b109a113c21a87790cfa235435c86e107f6213461886f10e4a1c1c1c4929691ab221400982b7036a1c6c32d8b590ef219f437092fb07f621346618c0d0de22d94392838906d6334413f8a710b0223523bcc6e1002606d497d883b086a0adc38d865b16b2487c3bc4b59a5f61b845ac8d3f07060fec42687070d9a1be41b68d39071249b232dc013056e1c6c0da92fb0c6e192c32d838316722d645ad8b57163e42ec12e84b50dda177c3518613086710cc409465b8026192c31b82b70e3606d497d86e107f620ec40a84350cb642ec3528779a5f61de232dd2fb19ba196c69f4b318e56324498385fe8ef334a466f8d3b086e2aca38dc64f16fe4c0a32dc637096a354a308c6810d490ade3708013110a068c0dd865b036a4bec38d8779056e0e0c59c8b4f163e10dc17982ff25e62d5a15bc1a30dc20fec4268a7118621bc415b8d290cfa342a15bc08b1a1619e43418aff1a4a0b742f482b70c2129c637083fd089e21043e784d7234247d42c382f30b4a38546668cdb0df648f4325926b19a51de63708b4507060fec1fe883b109a113c21a87788e371b846818d2716b2135c1c183fd089e161c2d28d1d247a29c232dc1a30dc2004c4428b31036a4bec1fd83fd107621342278435196e1de4598865b18fe32aa32dc6e107fa113c1fd884d09ae200c8d0858723ea324c5d4871b0cb5334e26b91a109da0464527477999f2330c8d084370d721afc26c8ab31a0a198c6778d010cf217a430888110c9a0fcc3bc4cb7a51632da5c2c3d724d6370232dc65b22dd2d9633e86f10e450a4614883708e731ba439c920096330f649004ab98232375a089cb370226334a543c23123f911c62f485fe85ff135c238827f12a9044e6c486830bbe35c2009c1b50026296c44292bf0ca60bfc5d38bb517962f7426b811285ff004c0da88850ca64afc17f8a87066e2dba543ca5b136a265e26b83d9096601f488a84370f9a4a6c4cb49b5866e2da217fc013036a221495f888517562e6c5d8843715da4a24584864d05fe204402c8252924b16845438e268ca72dc419b8bd2802706d400944eb89ae10dc2a8807d87b212cc03e411387b212cc21b807d89d6117c21c87d08027221458c801300fa0e0c0898b5516ca2d04183c4d7086e15441ec92c082270e0c329811309ae154c2d083070ecb1fd4647411387062ae203ec113216e01f41948c3880fb1b8441d919d07fa113c6dc807d0bcf15441ec8dc080fb1b846758c1507f21bc42d082f300fa179632d87228227044c19681b3836619dc3378b22836730443388b168227154c370864724b1004e4428b19038e4bec0098383124a2d72009c6e106960ff4224844b089e2e146208ce1137226d49688d2b1a824c6417983d90de246c440f843708c64b3c0ff85e70bca00fc08981b30eca004a5c2d2df0dc20ff4225832d181a1d246184b199a5a) (ReplayFast.packedGroup 6 0x20440498d27034e20dc47686d3069e452c1348229149210541414a49845209a471b8d75045710041154837834e349c04988370a7a2e6c524855720252e6e2c985db034204b48a54837834e1d4c41b86010d9e23b241bc7531022069c2c98d2700a2094c8a580310bda17ec31b85d70bb6167441b8a490ad22d4c05491e708f12d4e05f8b9a906f0d1c41b4b5196a61a0c5a8515b8dc249c28a5c4c31aa1069e0d38d270ea602240bd8e6100a238ec7dc83cf0e3144ae16b869ea233129c1b9468b8a261a2a85dc53d0a664a72643d295066e30045fa8bfd162a321c14084b3225534961bc9314834f00c4693801d0ea617ac30082530bf620440d382ef19da0d1c6928d2c834f0e8400e863705de069c88c90bb1665446688c914a9a4b4cbc36991b2834f024c1a38d25034e46ca8a5c0b5066e321a88cc33721d32fec2d08bfc9a4f1d4c87488ed0d9e349a874c7531cc6337a5b2c4051e792a2e5b28a8b19fd349e159860099bf028c64d4837816a0d0441b4c9b8b76349c66f83411935349e1a38d2715120ce45d383071795438694d85a10d062f1268ac1e503411d4e68a864d0c920acc3a990e09c7746d470d8e3a9bfb34946fe50e1a6ea4db285dd0bb193d43461e18e1aa177301462d8e13197d41463e48196a09b156c90e501386820d1c5c54fbd993e0e3c6354ec5818202fc1d24e6f8ce2320a71dc127062138ce8b98f8f230534560498d1500a603a4054846f05ce0b1c7cd91b29be737cc2fe4e278bfa1b5c2f585ed0626049c0194e1b85f60bf4019475380a61d4a708cb5d0aa22d2a294c20f033d1476294851d0db5335e66b8d069bff2d742d08b549a2b0acc68a4dfb893a132a6b8ced10a263d0269fc2d504c534560518fd700a6028c69f8093011237ec68a83e11ae223b47dc82891bfe29241a08347106d37fe09e8d629ae334546fd8597012635c46ff813d149216ec2ad82830e3135c62cb84fb1ae137fe2cb8d709bfb316c1ca8c0494cb3ef45324d07a5d64af42ae8d069bf734542cb81311ae31c64001935f03d1345616d80530146024c1f5803104c63e6c38c81e51a29359e1c783750e4e4d441af4d639c520c4c17d8032990f30043418bfe906f20dc5ca4c7b98f631f241ccc8b0d06321a2ddc8390b7534fe35685fd0d9e17ac3dd83ea9a7713642d292309937326c65d4d279a4e327a69cc0a31bf534ce09783149a3b0e3c1ba91bb06bd2f9e1c7839317cd33e66878c2299db33b464f8551197533b62ab92d6993734746764a6b941e16945064a6599de169467c4a6394c629ac2d28a648bcb15442f24a4999360ce419f8a489a5b34b41978345145d34b660283351491313e627839517ed349e19c8bb49a4b0e4c1c78bf298c731ac63c8c6305fe320268eccb30b4232ea68cc0bf1a01345618a817a9a2719744274d098206041436d4b9d8dca2e72682c64b0df218c2681c59908fd34061d181e699fb167c17f4cfb866e236a679c10103d533b664a8cb305fe327a674c5a119cb33fc2698cd88b7716ec5e944d38966134a66fcb91171e2e241fc8b8a91b312d446c417b99ba05ea269c3d90aa2453a0bdc17b09a533761a092e88f0b19cc6b1439b87361e12666c67d2411331e6668559198d336e8ef87f9088a479a66bc5570abe27e252fc5570abe297a52cc5570abe296266ac5570a9a33b2669c6370e19334637e862c999b33dc2a78a60998f15045344cc59046209a661d0511d8a103482647a78a6e1e9c2984cb7886e45ea655c70f11da004a64dcb99068a2862649c0c1017e0e9a544ca8917b93236366870898ff4344870865f21d131de1e1834c8d1312943444c69886e333a4b6c6e5105a21344b6870297570b241d344418cfa11047174ba98cf64a425d2c0c3241d1ae635c883a8e471bbc3618722973b1bbc3788c2e933713644cd4b9b818616da5c2c5730e112d9626b84d919ed2d8e2cb850096c30e4c59a46e783c21b9a5afc6fd0db60a7e2f7829e96b70f7428246c3a662145a2c3c6c30b0d2d669178a1496af386c4154b4d880a14525a4c5a11b724ce491d42a584fe0a925a3c7d71055266e37b814f1336161a414c82908bd2cfe6ff8812967b0e2459a4b3b8ac61c2a59ac6ef09b2169499d8726814302848a54689811e1a224e1c9c30e4d2c8e73785c4961316842d18d1895f31bbc3788b6c95e704c42b8850094c716842d18a6295db16847194ae786724832570c55d0b8529fe2ef86f50cf629c612e861294db0cd4503499b9bea145a4cbc8030cc738ec33148f5886e117a272c03109c9221616a8e468f5b034c2654779866e2872334c6690b8517760b585c485231fcc42685dc83c3128c6fc407d893237e2009c1b500fa004c17c88850e1e1c6414881e1062106ce1d892e680fb01f444281b30c6e192c32781b51c8613243bc88f50f5a2e7c5e78bc317a210dc63484b514fe204c35148f597362eac5d8843715d91eb63d688c9a5362e8c17f8bc68f5b390c34a87ad173a2f145b784b315c209748d691188f5b2b842d084eb17422e943768d668ef31c3c17c830f06221cac38dc1e10e311c568d7931c8d731f842c3465b8a82156453245e58a8e157452c434f8272094418942b78aa2266c90041b380fa22140da81b314b60adc5cf8bad17860f641a7853d191a4b2a1a7cbcf086e445496287d10f96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16744aa4d038146340a579c59715e534563878d269a0301749554cf9809608ca674c2df05b2035a672c05723fe050a670c5670e15335e2e78708996f1f3458c4c9b80ae0faa643c2fd06212bf62b785d4908308642e2481fa6fe1aca182c8410f9e13b4641830507ae2bf440f473d8e7a38ba640c2b505b20a6a63fc5a1247531f606880d30d351dd6045877498f70224047847e96cb38947998b651ea531e606280c7074e4a7a073c0e7015131d62f58c7387c217ea638c6030bfa17ac1f54ba589ae13c250dc38f14352e6e24c84ca82bb2e6c67c401182ba00445d2824d23de0c3c17d82da98d30e340014c658bda091c2fe4c6380ae051a5a7c5ed146d1de605e80cf099513ce27083d485b70ad416d829a802313cc008815d174a1de45a78d2c98bf094471d4779868e00445d284f302ba2d3c1a4877898bb1b4c38c4ba5802205ea5aec3e109ba14125aac6fd258d2d46045808d06e11d260478748969f04bc0f74b4584220db25a1c38f06b92d0624e85b4967302ec06382e6966f17ac9514af7817a03341734a33858a0a5a4b6ccd1254d1eb638c935503d51eae05f87ac8f1f01642fd44f38b32164c2cb801102ba13cc3d58a3314be2bdc2be8251052607143c78d2d12da2044324876107d525b63c7879712d92bde997812f05fa340252fc0d126cd28ce008859909e61eac2c9878f0c9a1e5c1878d3305f60a64696896d868e321a3d9cec50f651e3e078878e8f57165c00885930b32326a3cbce4b0f2d13ce2c9801280230574008859309e500460ae80110b2e13ca008c15d002213ce2798718846308c414c44f383d607bc98683b689a70cd40f2c33f16f100461708af70b32079400884d31a0e335c2ab84f306f21b741208a5f24ae1af614091a889e7156c63244d3802214f457b81e5076e071416e87ab033d00460ae8af7002207941288b3700f20edc16e859905ca0e242be8dc524c60ea406580d3042238ec2658df90bd613cc4b6857d0c9217e426986bd066a310235eca3319d23a1c35e44f38bd613cc4b6c5fb0ec30f0c1cb44f38c6e19242fc86ad1c5e20ac8ce923f09e616847f9876112da0de46ba4a61840e041c0af44d38afa29d453084d314ad2cde997812f05fa2cda0d3c2090745004657b859903ca1ffc59c8011025a094c01885ed07d620442fd8637076e0e240d34b3983ca1ffc57b815d166f079c1d18b2984120eda3ffc02d0ffd2bde17080129563346c6348d2294931f844a34a339a6233fc66c8af7187125b65a184d3166d07960ae81e5146a1c64367860110933ee40f581ef0116349c080930d00ae000c3a4c3c5006513ce97d8749149107962cc82e10c9a07948f784eb1cc20c3c18a83b71a6637cc1eb85f30db21b34088813907120b74358857d0c6e1ab442483a907860844106853b217613cc97d8a490e924aea279c4f31682497451986df0d7913ce717896d10561f348ce84f314ca48fa3a4c6dd1c5e496441687cd06f22d1459c8749169d292662f8c7118f632dc63e4a3398f234d467f8e1318711d8662e8c7518e612cc341918089d70e342f583c50c0107962cc815d05c219341db8389002613ac31b81e5146513ae8ad81a7257e13ac1a08ab089d70d0435e855119fd069e8ad81a725f613ac6a08c8116ba1d845e944eba4aa496463d8a4916a9069e8ad8b29216e2d0435e81a709d52ca671792551056467491f85a121c23fcc6cf8b50956338446a08c810ec34b446708d3d1a560a0417a876094930e0c1bb8b2889d72ed45d384eb1795079632685990bfa180c2f591ff05ba0fac0f2869e946f006c0188848946716642fe86030d6617ac8ff80f109960fac0f2c0d300ae34020d3cc791a6a0ddc524415381ea054a0aec089034e057451981e50b2623b463186d31f720144126932f229638dc8e585790b5616a49074a338b2e04f438c86d10da614141a7831307c6093417741e5956205740d3809303ca09241268051174a1c6436981c105324cbc112857d0506341c66b8a5f0502062c51b855314652e960448599079e02a405f8ba483cb05740f28c638e321b4c18741e583ca0c52558c15d05f228d40f2831082bb069c0ae82e11955255624787be8ec310dc4aa415d82ba1d840d385970e321b3c3008053118a45ba3b0c1a702ba165c38c809301d24ddc112808500a21a840e082e104a602a4018822f1a4e114410d8f9b0356017c15c927f25da378c0f9826902aa120c966415d834e024c558864d1a9e164c2cc81e503c60b841db838901d20b746c680a90c02180c00d801d0dae18dc35886ad05320e340ae8d150ec24afc1a08d068ec3456c8b98c7f19ca1af685b8b410b42318c1bc92e70d7a1bb43b08d4498ff35048098c7ea2e74954717882b233a48fc1a090e12525353e558864d0e321b3c3008d4f012646b47cd4ab1834e0144558859922dd2ac60d38051156245be07482e101512ac60d3871900a2024c0518253006208bc1db873115623e6a0aec5750afa065c0ae919a9bff0b3c14d4b5586f22c325a0cb4116aa2d2c6ff82fea0272d741218bd29aeb1b944184d27806200b41d1928501a61d4e976800287a30f441c841a78ea6069c2cb817b027a141466fc6d90621292617a8760834f069c3878a4905f21e241884b9b8ab6480a524c1a70e1e23b466f8caa906f078c38c41a78ea6) (ReplayFast.packedGroup 6 0x400c4538148803f25ec4d484d71376168406480c50b661b7c00f8931137e06b444e835106b2258a1a8c08f011a46c421b835122510d662cc855106b126fe047808d0116422c850865f21390d66047808908fa31ec25783d71ccd007e4bd86df1376032406285b31352168426b83591392032406380c5003e02ec046808b06e21b3436b8e050c590d66046808b0dda177c3418ddf214244bc4268359137e2082303c36f0056009c00b8029234a39321c5c36f019200ac31b838b19c207f21c5c38b1bba258c30388ad011a274404780891b6e227404a89a9086e3ec41408931114e275c2c78a3493af234c44e808f0112009c00b897b0292046c7b2460787160b84303894e937f0bc41b889308c571b3436b862a88cb025423248f78c6e104c835460b9bce3f6a304cf8b20ca073c7f4436f84fa0dba303ce231e290e7e0e78f8c871719144eb436f8c6e0dbc1c58029244a0ef4304438b9b8a032406380c5003e02ec59c8e231c0a394c37c8db286df0dbc1cf8f130192031c34f860711ee32ba1b7c60b0c6e3c4c046808b137e0e2c5bf836e937f031c4df860b8c6e3c4c046808b1b8a182c1b849bf818a0e9a490c98b1d0d182e30386cd1241182606380c5011a022c791919a8717253c48580c700522724131838b1262229c6d8438ba1220e2c3058f028c0f031c064869f0052098c303860891ef23dc30389bea12302340458f1724063b6a303c60b0c0d0e7e06380c51b8a0e7a791c6cd21211e8e05d87a28aab15544bd4f158672234a789c0bb0f49248638389c88c0f031c064869f018e00a4131808f1e1202347c88f130c0e26fa47bc8df018e00a413180c9011a1a7c7918f151f22182c47b839512413e46780865f1e253c5678a865f1e553c8e063802904c6023c7918ec91e123e4419088f6914f023404588a6a4070d5c79046099e8618247834caf811a3c5c0478f391e86197c4e88caf137d412e2ca83e3209623128fac2b523cf03a405351e18bda091c46251df870e0fea8e5c093032d46ee5018a21023627728d7c341258546a623a87faa343024c0d04a718dea29c28c1c63505a6391a8c0c28f06e1436677d841121b145ee02780aca2f30bec1875173849a3aaa8b7c4b50d5113fe2ca83e309fd2d161058b44975318ec5d4514b80b601740308ec6a22307ec0f98ebca1cb439486f848b21b14396243849521c943862d08984a1771ba42cf92048d87135437793250b4614fc36140e78b2606fa023c04701cd1d4e3a983c5000541b66f4858f0ac2418e02b84fe9ebf3d7c26a9214a07b0e5417b835a9bb313646ec4e5989563962815c6df0dc2282a809c5970a093dde0e981c91eed315e62b839517fd3fce16982609fd7126c1914fe78dbe0fea7f1c56d0e153e467c891030c0e44427c8c60b0c12458a7becf7d039e07247c84f7d9efa074c8364e879d0e3d8a741ce831eb93f767b48fe703963fda7bccfe103963fba743cff103963f8a741cfdd03963faa739c02f02cd39c633a8d529c0b381406b4e5985ae1a6a0c5c173030e062c7664e4b842216da1ccc23d073138ee8eb81aa9c2703c42664e11817e034c2664dad85ee0d726d3c17f1caa39ca6cfc3e10065355604280831ef105460fa8d5502a1363618c902a9a830c746a04d4f81de01ea5c8c32f06522e42166c5e90c9617f211bc237059a0982250c0ff256a057a0a3c049028d01be25083cb00dd0cf607f8162866708340b2432d865a2fd419e8b68865b0ccc1968b88936f04dc18a49ad9c3600cc09183109357369c393498f8db21b3429a49818d9a0c3a4bec59509010c1626a8304919f10ec42848bd8cfa1b941db83890e76250a43dd1e725c91d5e02c87488ea3123c244849722f1047e3ab8751023d21be12e861686871f343da418390de060c4d8898e8307218c2d1834310f605a40c1857a90f70d0c06780cb0b6a218c43d897d0306241c37781110a7a018c73888bd12ee13ec4c08e6d081a100479a48bd930226b243dc87b00ca018c0cb487b90c621ec4db8182917309c488d450f80ca018c0cf434392fa060c28788b9131e01940318343033e21aa287c97d0306033c06585b510c60194031850f117a233c0cf887a919f152c0bb9062917b0d04377818310c6019c46788bd0a92136488d8d4f115d23be431894b03061bec2d18936918306b49b045118a220d04460451190c623bc45c80cf019616d42d189ab10c623bc45c85a3019e032c2da88c10a92019c03185111b1a3c3a288c6e300ca018c4578d4f0a223b3c6c6c413115e260439e4d4f930248fc18e86c2918323bc43188c1119e22e42d181829a830c6c8774d3f880e454a4bec97d10c526de2d1886a918323bc46049ab80d2019c03189aa918323044d8c863030625f62d185a112f926ae79f827122112606033806512d70c6c18c903c91df1bec43788cf11830ca4483486f86820cdc45748639a7e26dc034806711de0cd4194886f118248f44c089b10d9a1be491489ab10c625ac1f78e591d061c1488349b19a7e26dc41e89b09a7b1354682cdad0e0526c64d88d410bd201a40338d04936326c406780cd0d3926c64d88d3d1a8326dc69fc33711dd34f60348caf030601a4033806500c626ac34088631e26410488681770a2621bc91e89809a57412c3004d2794fa1fe268dc6291a7d338637d8ce092ab)) (q (ReplayFast.packedGroup 6 0x41b46ee922d25320a0c4b74ddd87f62f1c4c285cf0b9a2a4441f8a35170606b46f88718930b0fec2e68dcd17ba15342af8557177a28545d8922f047f2f1c5488a35170606b411f43fb87f614f46e68bdd0aae20a45d843fb9b9a2f741fd86b30c6e38bc415919d0b3a48fc1c4898487f737345ee859d0cf20fec2ed853d1bb3191c05a43fb895619e46e685930b220fec2db8211130b0edc54443fb9b9a2f7436e859d118e232c2d58985109a483c1438abd14b60fea6e6d22118da173c6e64dd78c8209748854dcd8c9e2bfc255881e8c3318648b24db58b42170a220c66d08812a265448db3868235261a38b949a8f36cc6a386831a9136ce33e86811a8926ae24f89aa8c27177c341861285570e1c04a91a7055533be2f8829a94bb19dc8ef4a59967e1a8a32dc54d14b117962f2865b14ba153c6774db1810a4c2a6d3c7ff1d51365629b80ff0f4d361e340926d119e184a53fc63d14fd361618786cd10793236646830e9b0715b43864d018f9a07246e94a3781ca3402518ca37146129b61978a6c8b0f151c2cf874c86bb21343cd87e30b0e0d721e2c4a30789358e03490d0851b1b7c1464d299e62115c7974d1b9c12413a0fec3cd03f9006e00d802d0285341e016803112b24c1a657d2ed08f51c460f5804f03d1041608287108ccb19946e6835a98f717ec2f58ad898f31f4c126860080ef0dec03b4c57809e029a5f6c3cd06990f2612683c916ff352c1894b2397ce2fe2568c5a1164528de139865894631964138826b1dfd26662a988308bff1f4c2ff43d387a60e324b5cef10b7e3d52498ce1b0625242e2ff86d706250f961f2912680970154025819c878b0f1497648298b1e176a38ac6731b0d188e5848d288c43188481481771ddd18860c381731d9d185e1f7861688db2acc2ef846c8c3321fc20c8f3c8b0b10dc6b78588831b19bc21b88291bb1062e0c5818c88df136c27f43c987c20fa427e8d62864319b494742c59aee0db213dc281225909be125813f0625098636f8714812311bc7eb400d8b0a0e4c1ca8a3080170244748896b01223a449ae8f5b001600340788f6704f60ef47b582390c420f22005c6230016098403382c71c09097e162825e82b30b14734400b8c46002c11b935d0569002e0ac80d51ed60bac0488e910c323d7400581718c92363a0acc3210123024448580c302b2242c0488f6b04de05c47ae490b81223dac00f826101da242a048c93101223d9a498c99912623d8a4ccc0ed133126fe2668591099d26ee00c91cc8c473d7430cc26b04e23d6c0e28e908793360c20c8f610792103421284231ec63dac7b486190c46146c1a648a9858a26ea048c0f1239a02444548f5c812303c4048490b9b6a3d74137c26f038a3d6a130c2611eba26fc4858e909437007494c49d781a602fc35884cf234638424dfc26112d526ee1568dec93571abc267423d847a0a6a4d0c62304c509860688261003602fc8e68e9100160c847b58e9101a236147b184070bf23d82190c27d1d21097e15682ea840308340b34159a39a012c0268470801b363c005c2771eb50026100805d0642002496a92f52602003412f40098012002c0ac48a9809622a24ccd2b7239a3d6c00e899904d63d724ccc62302e20dca4bdc06301da035a4b5c2711eb924c620087df1ec1242e0e288a984d63d6a43fc87f1e6610348a7487f8802101c7a4471d9a0e155c2af855b14b9198e62b8393071e2fb228dc5250a361b6a0c6c18d1dda05dc813418d831a39d22d3c5a720111166331900f08b23d9a331c45d08a63d9211dc23b146d198602b81488cb31964867827d1de9196613b82791e21181e4b58e068b5f0dc410483548b0b286c50e41bd821a06f22aac54f0ab22b421c5c99922290dbe72a8da71cb90d662e5871886a310342008f36865715cc2b585ac84eb3d2c209916683db173c386401f8c8e007a0ebc4db0e39050609e859703d902366ca8fdc811716541f18c7a80ef26840eb4027914e371200fc6071352181c013889d003e0e2c03b8931011a37144dd887f0112022c4a7877506ea079c2cb8599022225ec4b186df1bae112c1fe8e231151023630388d30c0e007c19f887e80ef21fc45388d30656242a013c60713a2181c00f887f071626ec10b807706de02240468029011610dc4b1835120d2197c83b8027114e24c414088ad056a4c2476a8d1b04ea419a013c1c710fe009c00b808b11a6050408a8fd886a321fc4dd8217018a071c03b80c9004e005c2c081ad1262229c4698141022a3fe42d7851f1cf215547fb4077838e023c0448027002e022c83881ad00ee24c44538140803f181c1a88963003e26a41c589bb06de032404780890056022c1ac81fd096648bc44e89d1086e426c7e281cb217d0d6605d876286a30e2c06480c50b66007c2ca836f019200ac8f981fd09b6159429a8a3511bd0a8621b866f0cc6161200fc607071618dc4e889bb12f61b7c06480c7018a023c044802b002e023404589a90b66168426b801f0d360d644b191b1086e44a484e8fc906a20a8449888ad05c231e21acc97b09ae168436f808f01160d6444e89bf0cc224c40d6837b213a196438a4661913a25ec36f808f004e005c046808b114e0dac1b888d30292242c1c482f102361bc44d58661202126fe44e8089004e005c046808b21163ecc0d681cf1262) (q (ReplayFast.packedGroup 6 0x1bbc92440b580022ef411f8bcf0b46179c2868bda80030a140008bdd0bce2f6c5e386e5047e4be2000ca5908562a4405a85990a12179c5ed823f179e0eec5d8800107ae1c6439a8bd50d2a2f1c37686810b420b547464001847e2f3c2f38bdb0972166417f87b5085a000438c42ff8f9a379a05ac2ff0b3a2b8405a42ff97461a1c5ee823f179e179c5ed84b7178e168426482ff22fa158c5d84687847e2f3c2f38bdb096e1a1c41a84552536170a343c5e7105d10ae5e3823f179e16842f38bdb047e2f3c2158bdd0dca4922215c5e717b62b6c11f8bcf247a296450a873d0fea12e4343842a95b7179c56d923d17ba1b9411f8bcf17b64c5c415919d21c22f1a56dca1515b62b863788b7495b708fc5e7821715a22f1a52cc5e70c8a2f6a417d22717b51cf611f8bcf142a085c2f38bdb097217222f3c82f17ba193c2f38f6f1779179e4178bdd0c9e2dd4378873d0cf208fc5e785e715221d2c2d18d7f10a611542269241176246ac50a482f978e08fc5e785a10ab61cf433c8dd88e7b1cf4408864d0c9217a4359935d0c5e3344058473d96ea2f5412e902517ba193c57f91ad0c821c1c37d8bbd1fd6395a2f3c5e7047e4a6c5e745e78bce2ef46f6882e8bcf1d2c1db83890bce2f74323873c8bcf0b841db823f00260e243a5823f179e1bbc9928e6d0bce12bc465d21f103e21be069872c905f32245ee4285847e2f3c2ad855d050a2f72409c68114b11d2e11f8547179d02d611f80b50d4f14242d645e78c6e213c4178e2f0d4d143611f8bcf0972143442985e725e62f52286c23f0e962f3a05ac23f179e2ef4409850d142a33d45ee855b0a1a285440982d5177a48f45ee886f0c8e2f2405a486fa47a2f7411f8bcf095e191c585450d90262ef47b7850c90270b5481286a78c9e2f7216ac2d51779150e339927485ab0b545ee8bdb047e49245e742d5a47a0b521dac23f179e18dc3258bd509724bc434092070d4d0b565ed823f179e285416a8bd525e2214c22a84b915c10b5637d864b05aa147c8ed42d58bd2192c72992dd05aa0ed2286c34917b90a1691e8a14847f2dd42a18bdd102608fc2a18bdd170a142428688cb1522150c5ee82850b3a28546d7814f1762163c2b69223261e393c283423f95b6150c5ee82850b3a08fc5ed86e30df61be45ba8bbd17aa4bc4340884f0d8a0fbc4374adb8a862f7411f8bdb15b61be431d8bd495b7150c5ee863719c22ef44658a91050a16743858fe30ae62ec450a8daf16e9232e4658bd50a862f7437c828519ae150c5ee85930bb615cc52dca15130b0cd45ba48cb8b26150c5ee82850b3a08fc5ed92f1109e1a3c46584af0bb614f42b68567176227045de48cb847e2f6c142859d25e2214439b86810c7a1a9a463c6df1245204e7008bbc8efb15b4280450d8a1a164c142820f1aee1df40f4450d8a1a37c4142820f0a862f742ce823f17b605942b9906119a62f54340873b25e1150e70287010a8614f44098a888a871c0454482850a862ef42d585a90dca1b742ce88c711961ae4548850d1be2231c46583b7071233a49738387161d1ae62c98d608a871ae45d885431b66204e142859d047e496c930873c8d7335242b788c711962fc22c1cb570e0513160d686b887f7164c2ed43b589561a6a142c2851c0e2f72142ca5b0a7a15b42b38bb1177a13542628b95050a0ed41fd8ba307b2320c4768abc87f72e545de85910e320ed636f870f26ae2e0c5e3838f15b50a162628b9514b6159c5de856d17620fec50a8985047e2f6c38986750ce62c3c5d18591146a2e0c1c7828523662a4410a81170a8a1f542c183b4850b1b3c9418bc70b4a0a148de8e80898b296c2b38bbd0a7a0fec50a8985047e2f6c4098ddd0cea19cc6f88b0f17461b3c38b84c525062f1c94c85a50509204e11f8bdb0c8a1bbc40b88130d0e46742158d0a9bbb08fc5ed8a5b0c8a159c5de856d176214f41fd8a15130a38443da87cd16322e8c2c884c500f63772708c42b0d4537c611f8bdb0ce61c642c88ba2885719e43408bd500e245542154a5b87f6285411f89951522296c7038bdd0baa163c5d88145022e15646f8864b2035381e1fd8e058692285252dc23f19a638121fdc3fb14b62ef42b485d49c0b496c5ee4a5b96ea296c1978b9494b71bbc1fd823f17b6175429e857317ba4c5c415919d0dde0edc1c48a5b0e4d316638986a887f72dd42c88ba30b1e2ec41fd8bc7047e2f6c19b8bdd247a41845de8bd50d2a46b42d28c589be32f6c5ea86950d0240724c2c4af130a2e8c2c885d694b716945e34985847e12d45ed43fb8a7a08fc5ed85730ad22f745de8643251a2c6211fc3fb047e28542b98c6c8a33159c642423f868a2e544c28bdd047e2e8c3278ce1177a2dd457c854f029e487c6c18bd517620fbc26a8b19242614621fdca5b17b908fe1fd84c30b2238dc11f4a5b9b6626166f8858f0b2616445d88ba3178e155c1ec84d7130a320c1708a5a9be337b411f498595220e1c4c28b0e9bdb1c040084afd8b1e2bf24c2c7011309379e88a8bc68a1b2a44387850d170606b45e34ddd978e169414287188f3b16443ce43fb9b9a0fec4c2c2e115110fee1fd84c3174626145d884af1b9a2c3c1ec8bdd0dba38b40088a90930b0fec2618985042201f4001896e930b26141fd84c10b6d26164c283fb0b9e131c2d58de909b6) (ReplayFast.packedGroup 6 0x9dc138850fa192445c88284070bf243f2032c18313a6008443184b9017a033c267806700ca018c7658f0b039b0c74483402199ae060c28889d30c8a143c44c80cf019602f401080e70b1e3f4c2c889bf12ee258436f84b507b219cc6a990b3039a4252288c1830a1e226420980bd002a335c2c78fd30b2226944bb8961014e144417088aa8a230f6436f8063070e19dc04a8e2d1b82108c74d450f8b26335a0c1c85d0a22060c2b4850e83070cdc4738183066e018c0328197022222bc37488e50c8e34f2288c18310c60cdc323815d0a22168447445119c5e20ac8ce841324c248fa0c1c18312ca2174288833711cd14462b2851110e525964b2885c83073ee44b7885d0a1201940318183026e065a67dd1ef19f31cb41db48b991723d4242ec33710b9335e7dc871890bb241c1a4885c99a7101c85c47939f72193c38c87071fa61e4a57bc5730a1d25962b7850e9283166c38c472787121c9a283c13d0a0d237e3388e148a2304dc2884885827a337c809441388262212457c5570a9a2592209c3470826221419789068827033420980bd0c9e0bb2209c0cd01960e9c034806700ca22bc4a088df15ee104c6a0904295ef019c03280631e060c74761494180d2019c032806312820c6c18c8ec1082640d2457c88500ce018c19c8a31115e093457b4885910a033405e82ec967705cc773494b863638624a0c06700ca24de18d8319207d237e033806511b72cec87a488599f60334065806900ce01944a588851c0224dc46f86f9074e250446d83ef11df350482183192069237e41e894a910b252c477883c8d4719b433d86a286a30d447a68d3f22d1067609b8315033a0edc9148565133218c2397c137155918c60e281968c5743b41388f1a859f1b5c36686d30db218c4442862a833b04dc18a922b1c720b3c05d88df256e0672167c137062a48a436c850300b20bf46698d9e847b0b3c11e43518e5e0d447a04cd385f648a2668c3e30b2a414a283c5970a0d331e3398e0a8c171c3c8f492c889eb342427a82328c1318243054c6798ce073c0e58ff498cf002c0e48f968c1318240e981c91ee92fc693e8b471785122e2458497092245da5f6cb530bb12f7604080871f012f6e041918497ab2bbc2d28ae4979f021404080871f612f262c785068a0b466428243f781060fda5e3cbc7065e0cdc6544bc7985e0d1c5fc4bbd868e2fda03bc37b00ed00161c0837b0009047601f811c9763382468d8f7108ba4172243c487091612148b14ba39a260c920a8c0f902a12e5697180d515e52e0e75486610c012dd61eb873488ef11dc3fd4b5b9ae23d525accb5903e607ec8104b599cee407a1b2d1111daa07d475d41bd84120d940de4b5798760fbc6134b478b4a2ee25a1c31d1c3914de29b91dc96770c7482441218242079a598c20d076e297a587c20d02bd047607b81cf02392c2e2c381e695e703c42674ae1810a02047d7447d81c2036c7c9442988fa03a4214462d8416128c55b924a88f31b3436b862c885311f48c6847886871504900834308512b6e339883a957b13fc36a88c48e4f1bb42d0872695230ca45fb4923924615742ac8bac924728442a88a0a8b7b158c237407789ae06b413089230b7a01da544c2d70749296e3368000829300bc00e81488a6f446474743d1888e0f4429b422184420e3c52d4a6da3fe198252dc3951531296626d814a942b3f9c3f986df07b212cc2a8828d0b92271e0e98e2a8a23144473d423d8d9a1b4c36c823c9357156c5b8499982120802086c10d0385261626c85a50a2923261ca923a90ff1ba426c859f0e062d1c28a48499872211e1948bca9083049409a8032905f489490847b58cea1a92309c6ed0c2511362a0844c8efb0ca4536474b8dde35fa1a8c40b06a11cfe38788488e7b163c3be468b81e226aa343c2af24dd196e0ca873e894316545ad418f831e128230cc0811aa9179e26d906c8b0f081c93c450d81d646a2216c06319f10fde249868a87970f2c1fb442b870a211a1dac37516850bfe32d8cc68467015411942d58b22176a169c2091af90a16142887f082210242018f30850b0a14169841d082a3cea169d14508463cb2142c619228d099e36486d70d9e2fb211fc2d304cd02d69828998800302d40008a88816b00045ca80b5157a4d5c11f8bcf23662e8c3dd8bc707f22ec20e8c5a31cd902d605a8bb1047e2f3c14288c8816b074411f828509920b545de8bcf17462f6c25b8673016a0bfc73e8587178d0b5614281d1016a158c11f8bcf17462f6c25b867300022e542648e7d24be2cc45ac8a9083a307441dd8bbc83a30b540e88a9085ff15c452d41d1816a08fc5e7800103a22e5216ac64f130a28542b891b915e50a4637d8b3a850b0b540008b9505fe2f6c142864f016a08fc5e783b519ea2ec45de842b07ae48043e682908857193c75c42ff85fe0b521dac3e318cd0bfe11f8bcf23661b1c5e385a1076a1c1a16ac001172a0a1416a923d17790b5617f8bdb00022e5411f8bcf1522086405a82d50c962f5425c85c91ad21fc216ac001172a08fc5e7821905aa1c1a17fc001172a08fc5e78a910432193c52d8cf5177a1c1c3278001172a08fc5e782d58d9217ec97e83e3138e2ec2142c345142907465ba85a303a226f442040b58e961ca45de40018bce2f6c05a8bdd047e2f3c0008bbd0b46)))) (q (q (ReplayFast.packedGroup 6 0xcdc703870106fa04c4589826f02f50df64c2872f06fa2d9c1c28a9897bb2f746ee4985930a379a589c013162512860458137094133161ca926c920312dc33986a88a0b412c1f191e1049e1412474ce23049a2404099812311d20f7c6f84901849a0c4c48086d725dd24061268e230626240436b928296ff374c88a811107ae2dfa3fbc24d079102a62b48960808f15a42c9812f0fee07a402381990b0e2b3402880a90182324c6624a718bbe1a0c5384e1b849a15a409791ef06c1386647286509c2b0e840014b5d8cde20c21e4c30f0dae0bf417d860107be0f9c019426f8792388c126826f17de2d741f488629c2304bc0f781e91aee472a705cb370a22202203bc67d00ed38262c981310ade4ac2556c12f15590f961f28310894312841884e07866e0d241a38a1c854b47bc41382410549381622e84bc9be3218c18747478e8e180a6a1c57d0f4d2656442814107c2321a09dcd430569006e00d82f923de48dc6488251132904a609d81290fa50df61c0837d15091a8e25c86a2869f388c2fe86d7069d37b63378c1290e719c43378b16869f0d3c4394bdd87020dd454b498587020dfc53d426f9c5223a430086d704dd0f9636c83e48a6f17a429b48e78dde261243fc54910fd08ee01488e6845f08bc11d473f8a9242ea0c1c5930305154e38b873e86c7020c5ee423d86c608f205ac553016911b6341846c80130afc0044399a4f60e621e5c6fb07950f2671183c891d3388c47440678de6019a643c86b02712cae02b877e95770cf4643816295032a041c3837915752a06595837b1501246e09e891a83af17a40eb44f5827a13d45b14de795320e1c58a4ddd97c20dec54c4d3d8dfa1b5c6ee8862925b1b5c36686d907aa430431a45f18be234f2453c8a705f248dc095892c9bbb0fcc31a44a18db212841f2c2fb135a0f944314dd9866e3762679c59319e61fda00dc249003537661a08b769b8304dc6f44db384221cb2177c2b305dd131626c85a50989367e1db8d8d9f0a08340cf4d7f842e17226bec1a101fe067a6b8c2ad104d0e7e7418f77073e419a6b4c211076d358607284bc9aab2cc41db82110a7504e618783150272218a6a8c211041a14ca589cd5106fe0dd45894d5197c20de458a439d81a20a541ce401b85f6006a1cec39d104d35265a985d69a830f8417d89ac881f103c79048f791ee38c479684171e750bd61c182f49a7f218c69ec9ad062134a663e83a89a3715a435c4d138ce2231a058c6b3016218ba35fc3790502320c35f8dc89a170f8c2fd4d078bd617ea67dc3b70baa1e042ed4ce981a2335e05f82ea99a3131c26087a898f33f3c84f81cb21852a261048a8898bf17ec27b871898b34c24727860290eb0f8c43a84fe9013180c1ef8808975301540d0484198ea0f8c66885fb0bda21025afc56508dd14de2f58536918f0e1408d88c69687136c29d4af78336067c02491c0905315bc4144a8d817e486a52cc5cd0d6526b609f89ac93a717443594501a0c614024e6c21101ad271608081c29363053436142ab8cee0aaa4d6c12b0065269627088e4932b04040a145438cfa150a1aec37b072a31fc2d081ad06b925962c7896492ef158452c49658ac217524b0c4c305a91c462c983b705c21cb410882091c6e1e740f587111aa1256682885d69263028c2cc81ea8d7336dc35c899486c3164c3fb81e90126161c0cc42f585ea0a0421b84d9035a0d842c5492d89b62392034c069120f3d14229845d1d3d171e2cf85c689eb04f466f401b80360c4a00ac01509e9141600a85048c1700543054233802a08ca420c01510810b4e00a82d28d73005435c43c9802a0f222ffc0150bfd240600a893091d3005463c48e7802a341a082c01502090a7e00a829e91cb00545af48af802a4aca3abc0150ead1f4e00a87d2915700546744899802a26b2439c0151c4d1d2600a874890d7005462f439b802a0e6a431c0151c35217600a921890b300549274809802a25623c9c01515190a1e00a82868f1b0054404461d802a18723c0c0150f0106de00a81b68ef300549074643802a478a288c0152369143e00a91b681af005406b4033802a00ca209c01523310f3e40287fc815703a405541cd8e6e31620c1c5730bb5033605182b48197044491b40bd87ba491a03bd3170c8610fc66340699a523a6a00ac0cb0826005467d8182802b005403b8069017a38040e640bd80d201dc00a80bd02263a2c0e640bd8306093400a80cd017a193c17541cd91ce0cd44354069839a142403441cd802a1e4c0c180cd017a0934175418380ee2162067c40721f901de00a8af7247a01a64d8801480cf177c5d440658d5210fc3814063968636348164023849a37ca010c5f90509005666b802110c6060c209806700c60054011806505c222ac03487790d6216542cc84731202269451885fb12ee226412986d7139a3dcc36f83110ce224b4088807680d301a403380cf039a09dc138827d0832103487c90c70bf2442a0e6c02110c6060c66b80cf096625842cc88991202104c03282e1079e019c03181cd1db23a640e58ee4839b060c06780650a1e07343c6450f830619244e2825d120d033e032818300d2019c03180cf1e163cec1398f4d0d5a2bec7a7860f1389033e034806704ee09c413e850e80cb00844318183019e02f40348067099e274c25c864500ca) (q (ReplayFast.packedGroup 6 0xefe38c85cb01f303e407dcddd01f503e6719895501f10d9635790c50c5e0b0c7cd40db81b615d207ccdc101f10ae62348b9a81b70edc06d8209107d03ee1398f0708163c2a07ccf111e363bc47528ed116b60ae406e831d02ad036e16f8097243e0b741db82e123f60c34091872b233621bc8958aff1b8a382c3d540979656025a052c0db1e19025e07d830f05fa37c404b819e813309c41358efc812f03ec18a830f05fa1b4c16f87191be204cc17282e1014a47bc51982fb077a1ac43568dc5113228dc35083ab0aea0edc2e5815110de349c30c816901320f0c07c809704ee348207dc0fb06220bf470d83b682e31b6c2f5823281f7048c51b8df101f605461db819f0ff215d207dca3705be1ab4358817105c217e471582c31f361c6497082dd10461a841d5809881b743fc20c911281332f3c23d8169033e15d42dc85cb000e017c13883651c5e01a404c8e971de63bac24580df09790266717836500be2f3c04c831d1d923b2c767848f1ac102665e7815115360264245875103964282003c47b16b2001c06d88f71dca3a6476c806901f5036e23d8bbd077e036c111877b0862360419b81cb16022b745678aef07b210dc87d415180be0d94717815111f23af476a8eeb01be2f6a0a8c3651d2e3a547498ea101ca2f6a003c0071dca3a647608ed901ba0542003cb59177a001c1dfd0a50832429a003c0db006e088c3bb877b255e10c46c083bf039640c481c9041000e40da6c0d07d20fe36048ec4e2b85be17e4186812302e24b8435886ad146e05a41428575076e06441fb87f9a3ae0824073871887ef2c242dc914b05c20b7441183ab0e5618646e28e2b06ca2cec717904711f2120c3bc821107ee1fe424548f981ba23e2717c2b905823c72715c271161128de32782de81f309ac1388ed71dee3afc77d8ee321ca0d9407c82b9063a28da714c86f0645335666a8f0c9abb357418e8319208935766ae90f09bcf07146f34b09819e2c22713c6d70bf9387e6ee8f10898b0dec2624e1d890237e270dc2010c611d861f584c90ec138661a68b6499ab43fc203910685bf0b7c1718cd49657071470c42df85be2cac70cc3151c2304cc8e84b2b838a0b7a30fc31502660c3c17d91ef0c3d025e04b8ef485bf2cac16f4da38992368c7054e099ea245f420c91569657093459583b69be308041db4b2b8592335c8fd82eb061a02fc5954ded96a6467a595cb2b19ad2a1e1568a869bcf4d1c18a461f8e8e0f7c6e2889883fb187c1e691ed03f921ae0cf8b311f0918ae315886a8eaf09243ab486b90d609cc47b4ddd84fa3706138910b081a445a315c27d04e218ac890865f221d34a613891209a3f20fc7b942df861e47bc36982df01692c2668f8f0a85af0b5c694409796123b647808e99012e3b92690d0c7081a432268fcf0508023c1a66bc311133326640cb4cd5803602d21fbcea71da63b847a78f431eae037c1fb4bdd84e2033e0678419081a43e2067c0cf22092ef67d284191f4100e601c803700152cee74d8ea108023a72584ce991e16037c5844b2b907e466a584cec11db23c1c1fb8f0e91ef3e44784422381c2088a1a8c8f706a105de0bb8a7519852ab659d8cc294eb1064203905490e7015c02c831490d73d1c78d865f1eb10ed625c83b48f8f38947e643e581e21f1a115c269045608a21eec4fb07ba0f92418c8310aba151c534483194ea153c69046a9a61e4c2418a466981aa030c17545f1a6ba0ef41878e410629138658484e08bdf1b5c2f785f088ef0a045a542df9cc6093447482df0e3211dc98391ef1901188e2b98c8d038a367a270cd1f0b4a188a1e4c63523064d7470f43b58cd21aa21bece5923050d86187831100aa47521a1ce6309f609ba171ce63049a0a365958314816b0edc39682c919ad02a625a83d90685011e19b8047068e3002053c67d0d063112023c337014e381c3238cdd008e02a44748985202e02d2054c047066e029c3238b130152261405acd7506fa0cdc2ab8bbc81530cdc0538b13008e33741be86dd049a398c8f78315061e0f5c5ee811105e220ec3cc83b50aae0a32023ccdd014e02d470382e30ad21c0470d812f008e02846db83c910d60d8401784e1166e1c3c17c8e18814f1c0470380b505c600441be83370c8e029c054898510e62ef42ab8d74814f381c66e870100220df412688e9169e47bc18a8133014d0b8e19b82e319aa2ab44c28de70c8e20c266ac671068e2c52418c7011bb90b8e66e8de7155a0df419b8e070c8e1b7412688e91cc60c548f783d7260e04440998bdd014e2c4c1fe8831089633545d2854d182d029e17180a705b52ab666e80b51c0e164c708437d816a0cdc70386470e022ab41be8cdd09421cbc6e088730dca3776418854d178d2c4e3368dec955b48bc70443b597ee2a745f28c19035a0ed22ddc08b2096231409281350fa502d605a83371c0e1c0466e84a102ba0d1c70380b519ba23a419b85bb0c8e2c54196c6711ae902d619b80b5068e2ff205ac32d155a0d1c19b864717ea2fdc1ec8bf517ee19bc05a4aad866e381c66e85bb8b7626144888bdc8b772ab4589432d866e381c3238ddd065a1cbc4ca922b10e616ec2ad8aa3181a2c7c6188beb086e06b414082d09bcf1ba43808bc68b77377419b8e070c8e0cb439788731ae90cb638085bb065a19bc2ad8d749bbb) (ReplayFast.packedGroup 6 0x278a034c8f300d2278a2d3c8731ac5166e1db812b027e0b8416e82e5004e035c598819d0be2025c26d83bf015608446fc859b0b4e263c0c5853511ca47cc1e180a50bca09c403445e5943e0974528459b812e169c6a843bf85ca1c643d58097076e1cb491b83bf033a166a1dfc7ab0eaa179427c857c814b0efc05245e58ec637ec29945b19762287c19b8a568b4f13e438c41f5a3f21c5c36386d10b9e49fc29d8a6103d506ae0f981f5035649dc0dc450792361c7414144fd9af6079a27ad1f90f4e00bc43d44a98dce00bc1c6449397de0934713448b89f63392244c2c71c8d11661e185b106e61acc334442181ee4a0220fc5ab0b521de220dc4a911e50f9637a825d07c905061cb875f01630504058842708361084798441396ca38947f687c682c3104c0b08407083244e2209d1331e3e1034898423d849217a40a940db81b608f412e89ea87cb10dc236423d81b608f41f2825d0dba0aac52843e594ee097406d422d924223cc2038f7d001608b40e58fe082a72d544d28032823f1eac8df40f581ea047c0a943dd8926122479d437d91c23aca17fc4590b4e401a116cfef080e3fc20fec6fd06fa14ea0a0c0b10282107420a8f4c82833cdc2119152813b1b3469e83f31d6a2d0a04bc0971b7a027204bc09d012e04bc98740cda3de0ea204ec09703fa08b417f81410aee13f404e824d036a02d204ec3b7059236dc09c91ef006237fc0669321013a0baa0a0c14107ba221217fc09709fa0bfc2c983b70592104c12683e51a920baa209c30f0da623b217fc097045a07f44ca857683fb025c20f81fd191a1c2435c8abb0d9a0c4409e85e526ba47940c58a63117106be82f81af1d9907f627e809703fa0bfc2cc86b907be36ec64342ff83fa025c27a82ff09fa1ae4439876085ff07f427e80970d720bfc2cc85f907be36ec09c42ff83fa21cc04b84fd09ea0fac1e1841f0bf21ae4264848b05fe09ec20982771e910bfe04b81fd09ea47fc20f8163031507f60fe80970a0e107c17f84fd0d72009c643802f1b4602c20fec0971cc6009c64385ef050a141c1fd929d003a00bc018828309fa19440fe85ff85f202d22f7c0970d72025c283929d050613f48d984c8883f04bc0d0441789362bca058c0b1083e105c20c8f52883f3d2420f917e89fb025c11684fd0c9e265438381130af71b1c47644fd8022025a116c12f045913de3278010873b0be4648839d107d12a6304826d073d11a6485813f0bfd058679084011e49025e04b819d0d520582209c4a914e612d45274161812e0584209830f0b1e3172209c027012e17bc0b080970b1e104c6ac814a8827104c0b08469012d0b7e6618a7505bd11a69ae807d0b1e1c641148269008a100418f4413812e0584311858f146a02d20b0c09702c20c3c8f783151b8a35040b08e608587411c1618aac87ab47bc05a42c382e60b7a0b0c097033a0f542bd848b0506058402c871904920f8427e8d3f246e37120b0c161012e06741ea857b09ed05861ea85f9058619243588097033a15ec234812b091616b4142832301a605840c58a631c110f561618c6d012e0f5438386cd0d920c4427d85fa87ab193c161c413012e0f54161865109ee31dc43a84c9072d13de234813f0492341c31343d588260b0c31180970e121b34188813f0e1a1b243348af3064609242fc83d48827025c1248251082613dc1f08a351b8a34fa209c2c3012e188c334832315e6104c1a84627804e34fa209c251049219a42fa83d5a5c2189469f841307aa25f46fc42c38c46025c31282c30bdf016412483e11a7d0b0e04b86230c4a17bc16185fa8c4b02ec06382ea8587189404b862325c211a409f862707ca0924186812b0c5e0a141618f9b03f918be12482c713420a12313c595248e137456c4625812e0674979857a8c47025c126830f05f647bc640830f062a04fc36b88c523cd12a625984b914a9122e826883088d3337c28144319e0e100c78243bf877e3c2c20e90fc877f108c20a8f0486cb3d54138911c865b16944f442dfa0763b1a0a8cf35223e3cfa058d159229e10947994097812e02c40a8427b9dfa438c20690da847b27fc12e89f282a30a3473040b1812e4c2405840db945e28ac4ee89f3070e0cb2058c0b1012e0b7c55d82e106de0edc91b831125c208f40de86cd01b61c1c2bc82ff011a27bc4f689df13b2191c13d40db81620c4436682f105be48dc1db81bd07124b8404b8abb06de0b8435880db02a236cc2ec41518c9e15e206dc5770bca1c2404689ef13da277c6f089d881630b7c04b805505c20edc0a1802f0036036c058926302a21c344b082ff19ca204470c41518af201f446540b185be025c02a830d028600bc06d8577022602c41a683970dfe0542058c2df076e025c02a8143005e036c93185770bca0a0c40880b10c4a1a2c1cb40db8d6217e432786490af20d3414240979656025c6f980db045b335c1db40db85be0b8406d886a82a31c3494e82830e322d9423987b881b70b7c97083b705c247ec06d8623024606441b281510c3208b43c1809726ba01f40b483510eae3e6c1df436585be036c04b935d0d6601f626190c500fa3e6a116c2df012e036c9ae830d06ca1acc11682c30952189c7cd83cc845b0b7c97083b705c247ec06d86230246064404b935d06ca1acc0a886190d2205a41a8822d0eae))) (q (ReplayFast.packedGroup 6 0x94404b802d05c2009c07a8143020200bc67280cd26ba0edc05580d30b560dcc299807d22564d741db83f701b705dc161400785c2025c016802701ea0334287825126ba09041db80ab0d4238042dc83ab0d9a1b5c17c830d037a218c1cc872d10de0dbc2d58d55131e111c2d383f30a7a17442fd912b0c6e036c00340cd86c22cc417e815e8133025c016807305c2009c07a83b705ba47bc18a830f019a21bc36c86cd166216ac4c785690efe007432682de80e702641268073246e02d2039c099004e00b404b830d00aa19a41db82c905d603c407a91a30a1e08f403985690246067c8cf852d02e101ce672807281eb15842c78cfa80e73804328897706a201cc0a14099805a0f54187809705b20edc4b782e31cc6388c2b485a71aa20332034c71700061d4c70e402d805a1b4c1878311012e03e407a8ddb0d8e1b4401c91f90132128c03440f9805a1b4c188830f00aa1c3c04b935d1f3603e41dd82ff156e050a07cc02d0da60c3c9708311012e03d46ed87170d8e1b4401c84a909ea47e42be84fb090212fc03440f5805a1b4c187824d005a02c638780b48073095c9ae8044805b00b41cf8097005a1bec38383bb247a00e42fc828c807300b404b923d07760b8c013850f0df61c1c73085f50bfe1b6a016c0f5005a00e401380b1108a03e418a831125c2169c082847a81f302c407a82e1007200b464b80f901f604163588b370f6d03ee422847b0bf2116207cc02d004e0c3c36b85a70c0102c607a82e1004e00b4058809707ea1de459880f9062a0c4408683b681f303d41708027005a025c37e80b10072325c082809707e60fd437e8027061e1b6436b85a7091232bc358868b12d903d6016803901ea105c07c884501f60f0c1b9824d0cd103ee970847a81f31944013830f0dae169c2fd40f5804e00b404b83f3053e00b4058809701ea1bf408240f5861e169c3a3402d804e03ec04b802d246e0c4436c86cd05fe01a61708d550ef100b605880fb0072009c01682e101f204ac3648069024603d43588e0a81eb048c170809701f2015497091ad05ba142412488991c160f7c35684f3088a2c0c1ce8779076e271459882110c3205a407a4069861a025c2be83b71aa21de4034872c825702c407d802705c2025c07c8105861a143c0b886db024603fc2be853681f3025c8f78315061e1b6436682fd1a8602641db8d5501f103ee013802d0ca200e408280fb062104160588027005a041432880391c160934091857d072e19a45794105804e00b43288039061e03ee17e8e0a81f321bc2d9402d812e1bf405880fb020a0c44187805526ba03e401682352542055a082c0970dfa0b3c36b83b70d5a0f2207dc097016200e407d81050622015412480f8820b00e405880fb012e0bf41288511059e17e49ae8157059624b207dc0970dfa0c3c36c82fd0c3e350a07cc6fd061a041447281230afa3652058c78700710276137827704e2432201cc039012e0eec4a040998b6214ea01cc039012e02648d6809d062a48dc1888dc505260bf407c85a7049a19a429c8e43108a194426480b10a7a147c3158a8101f6191c3208d4481f70d946ba92a481f30a4c97091ad049a19a410f87570a72194426480fb1bba18ac7a68f471e823a947ac8f1108ae183c671409d813200e4328809d0992025c0958055061a03e409f8123045a18943e9851b028108b604b82451c9a0f34292852f033d04fe0a182e3005e19a41b940f9a5c20c3402a91ad027e048c124824d0c4a1f4c28786db043e1d5c8fe8bcf02d2194426483970a3a148407c421f8ca213241a8413f899215f46728284825719440954099813a00e404b86fd01320c5418886d905fa0bec2f2813f059e068404b8527032d04fe18a83110db2025c37e82fd05f617940b492e126ba1814264850907560c0c2fc8251049a189469e88990c361e541dc80bf01b21fa40cb87c9045a2f74823837d02a22cec0fc821f07ba00fc3bb928125a603dc1f88eda813300e404b85e9013201541868249049a18940a94099812e1bf418786d9091247bc04e8039013204cc09f83f31b8a218a09fc0970072027437e830f0db2122404c85e9027e18d2137cefb04d63c2a0fec673076904fe18786d90bd207f41db4099899215f438e8ce501320292095c30f14620bec1de409d80720274328812b062a48dc1888dc505fa0efa095c039013a194409f812b004618943e9826f061a3504234426f8ca2008c312830f18e6144204ec19d0be200e41a18311062a025c0ce826f04a2189404e83b68687025c01c813f114e0d0c18681d686870c3c17d809706860fcc6e289ac86870c3c36b812b012e1bf40ce85f109b61e9c31a8343059619a434d45e5812e15f43d383f304a2009c01941fd8dfa39640fe85b1832214c204ec86305fa2c3c04e459b87e60b3a1dfcc750a2100e601c839f9912025a17fc86f076d0b7e170877906e6355214fc31506220bf428841578dfa0a7c31a410d842218c42be898e807300e44a040f596120b7c138831d208e05447178b3b01ba0f740ab403985ba00e406983b70e5a033417c923700d3034c68f4039833a17c404b84db09ce0efc17282e1004e0b74284830301ae07c4598859b062a48dc18886cd0dae3554223810d0b4e291429e824105c202ac1b785fb102218dc2d880690072036c07a839f05fe) (q (ReplayFast.packedGroup 6 0xf62a4803c8bbb13542a087148b5f0e1c2d745458a7e168c26a874b0e46213442987cd08aa17742a2471d8c8a45ba30dc61b0f0514de29b860082e705cc0dc42ed81a202fc1764555842a1552373c0d51b7d1b662a780f48da735cc7f585d883eb07d4164882689fb4c3c03a807b159a0c4c05f84fc87232c1c1c846d180f603bc2ed4235846a06fc648439f97de09346a5428d86460d340618a1a82770e1409d410d95ba0a34086839f1f5d1afe55a83228d5f2b746648fbd16960e7c15587b31b251a762a9871884eb09d4490840118ce1a74839469f8972394234ecc671b563f920a8c15119cd04ee2d0813a8d373194019824f101105460a8840d0d2310648a4468d8b4248d46e9468b923a48cc6e9463187b24ab2317c5a30bdd189e3768d8680ef0f8c03b46238b46187e25c857c84c7297c55a85b6845f08bc131461d8a82231a308c8e70c134cc497844178c76105a2a1d2db0a8517fe588867517bd17c634186710e9d17be3778ddf119e34da2f2c243055516ee33b8a14816302c471945b18b760192287c14d033512c62a885a3089a143c72888530fb21a3c25d84b10e964c943e687f50d1a356c2e2811b1c9116be33a88188b4f168c2be458384ce31dc2fd457d8b8626f4978403b8d0200ea2b0c5990f59157e25a809c8a8745ec0d04539876e0b9430e43ad9d4632720bcc53f02f20eb46b640fb81f6184a297c1ad179514b6583838c8a5320543084525967e1ed20e8c4b903a1147628e86a28a431a046e841b38aa21bb41f785a31ebd05e637785a3036605e228ec43300cd144625982b68a1f154426a85a32461141e2c88cfa825304c48d0812889eb024c95b80ef090112fe36c850089530344069869e894720946318ad8814304b4050448986020db223bc4b91afd04ee2d18ade8183030409d446d88aa0ecc2e44469868226d21a4c3410692490a1a7c24d069d11662848b9c817b137405e4445a3f2000c108873088831b7c35f41fb83f62f6a0e8c6ef03a110fe376846c884b177c150c4d90541105e3408cc68183013c06043f598ee3f5c256417382e60702094c597202901961778cdd082e0cdc03282ef025210941fa441785de337419b8701025205741fac34105de1c04032801102520cdc3238b77082e0002094c3370e02019400883f705de191c2c983b70d7223b451a93850e5a14f42758dd903d208441fa8129032a1c7a212c9ab232248bc2ad8d16825304a422091ea87eb22f461a42ff87ea0bfa20bc41716d10fde58983f71891101e34190e0825322f400040778b2e18040948d2a80cb0bbc03b833700ca0d045b54065880e019220bd1af0dca1c0c21f8542880f011c19b82ef06822da4542840705c22c12203c2ef068200041c385570cde191c6ba43f78cda19cc608406585de37641a0864705de01dc19b8b690ce62dac25a85570dca01921fac6750ce62c5a1f4c38506ee2a5a1e7c385070629ea03bc047079e0b841778077079e1c04264874707d247d411b833706822ddc5b484b50fbe02721e7c07705de0f3c1f8c341066e26aa1e7c34105de0f3c1eac33716090f3e1778647079e0cdc54283871ae90f3e33b89b480ef01dc02382ef066e0d241a088b316ee280c16e8afd105215bc57b820f0f190f361218dee80ef011c03b86a110522bf424e84cd01761e4a03bc07705de0d042af924280ef0bbc1a08001079a1b9403b43cd86820d2450443c98582003a060d1f518ae030414d43bf85920bb21dcc55722290e9e2a58fde873f332404a8b4a873b153439c439987b23d7a1cbc6e90b05031e05d80c705d90df67038d2c8247048c099803286e7325465f843719650bbe003804680a301441774361865e311a1a1c2f71c1d0bfe592867718250bee6f583cf14fd0b7e1328d8f22f10b661f78dd6858728941978a3e81330264562837b18b508b633a822c853f1dac70b428d99ee0fbc68642759efa3de4005409987020dd455f402d805a0264599426f992208d441f4099805a026211ecf990832334a11ac0d1052a16ba116c37f1031087e41181f586aa16bc1d341bd81aa098a0bbc4ab0b6d05c665f8381160104fe3c18feb0d65009e0b8813f004d05c68988f1f082244d20abc5291f0905062b68be3029504fe20e84031e4104f606a8ac2825734443418d0c821b344423b8c6a820b1b3499740fb919e49b207cc0c101861a7207acb23072a2f9c62840cd819a10242118f42819b3d3c208916a816309d42128f8f1e7d02661c08a82812f3cac89b8419227d01f62b98c8c80e7313c1c7839317c900b61c3837f1589009e79384072275006e3768812800f379c003809700361ae41db8569004e1b4c398830f0b564d7471b81f51f35009e00388ed0037001c04b801b0da64cbc188830f027a009c7b7864f049a02c400d40278afa141a00dc007012e009c1268e631c46143c69991ef062a0c3c09c83c30d9a006a013c007012e009c6448010804f009c0038c870bd6007401780970a1e265405a923905f2269436d86fb0afa19446d18e0b0281006e1db87590a76084467c4007800e1b4c187824d000e1b4c18786c70da2025c01c91f9076e3554398400780e6009c17282dd005a025c1db80070ad2067c66887a90b521762003c02d00e61c6404c8251012e0b8401380f5076e468c003823d00fa006c396407d8622) (ReplayFast.packedGroup 6 0x2fdc54c86df022e085c0ee8023055f2b9c5b341dd953226140ee8b1485070d1405a41e586fa02c4141837c816b0c7c05a81e5143e0a0e3d88d0a83cb02d4386853d00c2289c1488a230b4612cc647859b0fe24674515867d1bbe28b49108a28816b0c7c058c11300c307941418061145e33843868d830e0e1be4511853d14421b243718a2907de203c7af85a5144901860f280b5050601844f787070d9217ec1eb86f913d633844f383ef0dc6360c4f2870d0a7a0cb47af406183ca0abc1ab8ce11b061c1c37c806114a2293452586df09aa02c44fb838714a6362418b88de816302c41ab406186ae164403042af855e0d5e0f2831f86fa001c14442af855e02c638386c90d8e1be43868ce103ca008c2fe93090e32160c2e885cb01620ca453542af850607941578a0119c21c346c187070df227ec29e89f90dc627fc1f783d91ebe16944fe42af870e0abc120867703ca0ca418f8ce10e1a360c38384fb0a7a26043188a0a863f0a0c0f2837d000e2862157c09508a20aac05a80ab1b4a362c139827d26ba4c246b542838e020df40038701051207960f28ce105060a361a484d285070794670800706f9079619a828d05060d240f24283800e0a0a146c283016a001c19a828d067e2a12146cd830506001c19a8293243e02d40a2833f16e62db432083ef00e240341468eb68527045c08a8b6a850702d41be870d1b061c1c37c853d066a0d145fc8bf715322ffc70b83ef0f961f5c4738bfa846319045ff414796da16945b740b5816a08c41be40b5828e164c1db86b91b6e0b2405a8e370422035c4bd80e903de33cc72580070a3e0a0c1a8428986920a2450c40b5876e0b246db814701e20e6c06b8711016a082449884cc85130ca451741478b26051c06983b704d31cc438c4147828e1304373414784620df41db8e371b661c3c1fd8e370b521eec2bc407580ea051a118c57b0e0d00f637486470e7e00f4257842f2415061e336867d206505d60c381750361061e0c381b1869228620c3c5910c9e01820bac64f0e0e1c3436486fb1a1615da050c6490c9a17a4050803882c70fbc572415982ea06c4878815904d60714869410183624d1c0808230824f23a412691f4820306c40ba934702b209a40808187025e049c1be800d031631bc0b1418784420a247868277030e432c00692e1033e3e9c3f681cb21010a26135831904e22f8477e82931e320d5c76e87ed0316067c50e4269a68e05d40d88159076208c685482711dd9056687882711e4d04060ba882723de48dc83a810102b20ab405f8231037d05d664983a102ea08a610d91ee844f2aa43408aa4843705640fa4175992605ec0ba821398de473403d801900920706100819a82eb0b2434b819f02e906c60d8817b03734d748bc83bc836341848d6417583162b9c3a9415582aa05d460d415582aa32620d5c43722c103f62ef868301f905d60038329175905561978c1a81fb19c414082f70cc9038e53c8d11022e2c0205dc3671bfd02860e285fc81231b345c24077861a3aa2036c64f15fe12ac697406198c21c1a02ec5411381010636780410bfa17ec3ef80e3007210bc233831f081609a2020c05d055a1c3c02e91f700d21b3c228829d0c020f7c3ef8e3b0426086c02f82af03623e6c02084670e86378c134828903fe0f2202ec6cf0e1e0a7403082b50c02024423a87df00063e6c11282570426055403683890d0a05d411380fd1b9e06e432f82bd00ba36c2036c1ab0381018603492e10bf21c5c034845108fe1204036842f25720a240d8831f045238ec1128061092a010c15e8633038101a60518077155e24c408081b5236615840d386cf0aa6034406980690cfe17ea047c4b9231101de03b808f126202ec2fc89731a06126405044a38e1e18e492540a1965222aa03bc4bf011e16640518077155e24c408084a301421f4c34e8600897f023c3fb44a3955e24c408080a30b32128a05dc4cf011f023c05d80c91b6e0b8425f44cf966e1a6c5578101126112fe2678d38892702f42ca836d097e216202bc24d18e2124c02b860286c31d5c1b08cbc8ebf19b437885a11999077633b81dc8eaf001c5ec8329188d0e2e1c58c7e8e9f19b466644fb944613ec197800714791d2e070875c83eb0be40fa47499556046c61141cf839e230a344ccff07b2336201fc037007e3ada31ac54f2461166e2d18e6b0e9513ee1948335141910161a08b6c875b0ca419b8bc085af12744e6428389f6318a0d7c28d18ee0d347f5802f02c606ba115c93711b5054e1d68ea31529011600e803102a601141de8f9b003a00bc018842f23f21d2418f82290456101435880e2808b00c41de801d02a61b3c363802f0062086c16b82891f3601148fc8749063e18d4114822b04e6183c20180f10932133c07182830ca215cc2b3816302e605b451442d78e1e0b5c63e8d7900060b2c34441538e1e024c8e680c301de499c034402b8056166c0a941798dbe05e2332c3950cc90b3e339874e843f494c1678007043d0efe64983be84f709ec86c842308123be23a9ca03065e281a3a8c66f15651ce6620832917a5093e5d383291829091e127824700651cb6126817a8e5709cc13e8f028a8b2dc45b58b6d0a8a280a38fc1c50fbe18020a3c1ef03d604040a3429780260a5a38acd3104ba30e22a4c7af0f6e1aca118ccab0461))))) (q (q (q (ReplayFast.packedGroup 6 0x1b436b856f00b21ee42f4856904ce0222050c30302f502260148021218a0d4202cc089003201643018055076e00a42b480210402065a044c0290ae60164301825102f5016636788ed005215cc2f4806d00b201941b080530bd615bc64d856904ce0f4c2f68021032e4bfc132841b16022bbc56781630c8206aa014c029002a00742ea858f004201b4044860319360682044c02900422ea2026c78f0bf900a603680150baa163c2c98021005217ec386804d05de01b400a85d50b1e00842c98c71005217ec0268057000e0fac1e1930703420c3413783a11bfa0e9c080404d94da0682014c0150baa01b42c78c71004217ac2f485f70a92104a010c01500da1f0c01081c50bfa180c36786d70d92013457e87b88043071435887df002a1f0c2ec8195062a15a40368829169e38dc324864f00ca0d8404986010dae099c0bd82e101da26ec8fe8235021a070c127827507b22f540b19148802f320c357401580da0784044821100060d640148dcd0112004405082e10c9212a4107820b01a200546b98017004201b40f0859d0d6205bc1b085db018a0df42c7822f07de42f48b5910d22e2426482d8555090e039412d825d03f5022600a80290c9235cc6e68017004216740368b5302ee4aa40b7836106fa02242e583ef22d645c406684150fb64532044c01501420b842db80d500da078451a83a5011100a600a80170052373405080d305c204ac064881e825701b40f0821100064722064d17302f5031665f8cb31952109464a40a18142005413140a1802a008405080c50c9e0edc932821125520a546d940c58142005400b80290d66083c2e78af700c1028600b85388113000c38c402996a64aa43214015802e107c03681e1002e00a400a85a90a32022440f86370f2e05bc1b082e5014102263588088814314640bd408981121b3c8e44089898e01b40f085fd256e00e48e440158dfa20442f4864d0c9201b405080891bd231d400a408980b217a41f59307005500a62d485ab050d005e03681e1018a146400b80291c4605ea014c06d03c2031428c8b39002f00441708089002e00a4003825300ca26a44b189d111a622741e688ac818b032406285b68043008406280c90b6e008403681e10cf204ac32480a1036d04ae28c8017005201b40958065008e062e0038e648257272434189d0804319e4036816f0676062c0f682dd0d6618dc3248361004216ac2d4828702560b9618183c9055504ae33c816f0676062c0f6817a804319e416e86b30c9235cc0b7833b031607b41b0806d0b3a1bb41be87190b9605ec1b083ef0bb600842c7812b00ba15047af87d90d121f345bf42c7858e08ba16ec67902de0cec8e441ed8c9e06de52c8718831719e40c5864f03da2bfa0c5c41f0cf205bc19d88ed05c20b74003806d05ca06dc2e785cd0d62083c51a8af718b2062c52b8a01147229a44f78a7914320bd453742e5883e19e4003816f0d6619241b083c5067623b417082dd00da0fec14a820b06590a56359864905ca0b8416e80070e32163c2e586ff09ca0a5421391cd0e3e006436b84e8884f367c1414021838a00821fdc3fb10710cee33c806d03c21c3c22280030f02084457f935915f61de41b080111072001c17085a907f60f120b7c06d03c201940b781c5007105be03680650e0205bc126833a82df011c16e806d00ca07140b786b3036e173c107819f00c105be0368065000e23b417282dd038a109c6b480650b96163c6d387ff01ae16a4380816702dd109e03680650d62001c3ff88ed038a0d244148da712b1103e1948c4a87f742dc37086831a6a348c2628b00878b1a0c000437d86fa348a036c79d098601b4008879d098616441fd87190d9e010430083c50851102e3a48b7887f71e7426192e119b50fd602f84bc879342dc197825d197e0dcc21f43bd89d612b41fa82670c010336066917086fb177c3768ccf156219bc3418e3485130df4003828385060a220ccc32f055505be0b7819905110e9e1d38427082244f21d3c40f1e510d5e79f848f1e710cee170817a865b0844417431f9bbe233c30942af8e0e05ea155c283145e2de41578b27063e1c3c17c91ef246e48ac99782410222308c55586df000e30141558c151872468c6208d0f04321a2a18fc2af164e2fcc1bc831f06220c3c09b824118461b7c62586710d790c7e00382f117e60abc5938dfd07420cb4250831f18450cb61578b27182a0cb46118995136e2aac1208bb3012a364c155432d855e2c9c178831f8dbe371c62542af8e5e0a364748e63049a47bc18a8d33260e0302141c16906fa001c14640b581620ca405a41dda4da233c03340b5816a01840588335142102d60588061016a0cbc0038a40816b0cd4058c061016a02c40ee821d868a2ff20f2c34517ed02c605881dd800e077438386c90d8e01840898c5f0e19077614680b4816307740588b370b32079414182ae83cb1dd464340b1816a02c41a28bf4816302d40f2821d055e07744ca80b083cb07741be80b503ca0c7c19d80b1052226545b640b181620df218fc37d00c22fe4148811283cb077405a854b0b4617143f987cd16320d145fb8995055d077605a834506fa077414881e5016a2fd454c8bf9042e0e9c2a585a30dde12cc3f987f50cae1a3c5738b6700462c5433b8a5d08ca1adc5a68e0c83bb079405a828317ea) (ReplayFast.packedGroup 6 0x4a1a026c4b3069228643278291141a4bcc2cd83c51425011e02387291431011e2ad8043801e284201dd2f3142500a62b6802900764184509403b941a1bbc42d8043017a13fc55e84df048e29ac4f886750075010e50686ef141219cc535803a8053216c37d84db0b7a25dc67085e714120f842f986370c96182c3398a13140a006c1ca8a02804312d433986ed007600847008a6a804328442d08a0e802f10cc53f4015881e0002007c00f008e005400380010682003a00ac01700da003c31b8015005200840218387070a337417083d4808711a43728b5c802b005c00a853d0d621762014c2ef001d008602680170c92193c31b806d002200845638ad715a619bc21b843f04ba2a72010c0170c9e0044036800f0c9218dc00a8021089620d46ea402180420f6456585570c7e20cc21d8a7115350086014802107722b22014c3b915d1008601085570c7e20cc21d8a711541008621b8051133a1d42007c04d002e1924327801500da0d84008800f16022b3c56e8aef00520f643a8880710161f3c2248050801f005c3278011009a01b43248361001e0fb431b8021002a015c02c8d351a220fbc1ec86df1a46010c03b80650156332c5d291150a7a104429992ff10f1019600b864f002201b431b8649009a0d8402b805900ee010c68886df07b234d426b806515e101de0b88385000e0002021c043002e193c026806d0c6e19241b0805700b234441ec8d3509ae312c38990b708b6019427887cb0faa467424681db0b0237941708cbe8087005c327806d0c6e1924026836100ae01640078c4b04ba34441ec8d3509ae00440108043216e019427887cb0fc2162c0d68c8b12220ca40004065802e193c03686370c9201341b0805700b2003c1f78d231a22004400a811101c6046c2b480010bb20e7c12693070a1a2b3416d40438dbe0f6426b8065174a445408d804300021124003817107f901963e887cb08721f84231845f0b16072c20691ad1dc90166337805919fe0f94611405987b219bc0328715187210fc02c8373000e211a032c66f0d06177c21b8751132e01940e7880a80cb10dc5d2828b0ea1015e00b864f0c920d8431b806d19d6015c1818007192a0aac02cc68314e2233c2e94057809a01b400b864f19921b7c66c84d70c920d8467586830bbe1bb431b8ba7182a097417983c080a319bc47a9115095e14f42ec40438812100c22f400f802e193c1448015002e003c35885d900da1924021864f0ad20d341918031003a035406183bd03161cb41734043802e193c00a86ab0c3617642b48288801f005c00a806d001e120c6fc80590d561efc4aa848522cd003e00b86ad00ae05a402680170c92005403680770bae0b1c007806501120144021915f22ce3f5c3484089a20a440c20c8fd721f1014604480510bf23f5c13690d680a3014485c841921610226160905922c62a1c275405181c2016c2dc808908324574275838d1bf22a1c028802f01a63f0457080e70eba072c84b40898b72450c275838d1bf22a1c028802f01a63eec57080e70eba072c8494065801e01b402680170c9201dc1638021002a1a842dc8ee91e7e3d0c79c8f3b1e0e010c2758fd701ca017c1608a8700a23cb474e8ae11c09003e036804d002e192403b82c7002a38dc01086a10b72021c0078ee91e7e3d0c79d8f070086039402f82c1097a115c2298e9d1e5a03a43fd400f80da005c026864900ee0b1c0108015001e054488485f904da4372007c01700ee01b40268649058e193c007808900ae00542ec856900ca0d82044d10d22d609b420c90df0bf24532032c64f1562169403240778d62005a032c6831a69003e00b86b1001d016602c848f092e458a02cd15f092245d2021c1f903fe0814101906f215e408c08381a711fa4bfa007c00f002e01b403285f90c921ab45438d8f00864164882841921f1010e00b806d00ca17e4007823d002a01640fc804280b3452420c91668087005c007806d00ca17e411e800f00da0194028847d00b6010c5438bcf002a005c35680590c1a1dcc02b81690b72088c1d5804680b3121c4aa91668087003c02d801700da01942fc805702d201343248021002a16e453e838d1bf2175c71b8a8700a2363c018802f003a035406180d309062b840c582e701ce09340a4802512420e940b0823d019e0afc0fb874a801f005c03680650bf2192401080151dd23cfc79681f900b229f41c68df91e761ab454380511b1e00c400e80d501863d0c78b8e9d1e0e062c17382bd0086117402f829d001d01660108ee9002a3cfc0fc801700da01942fc8f2d0c921a842dc8f3906ae021c35886ad150e01446c78f3b1e863c5c74e89071e0e037c15e83f480af005c3278288809b005c32780150b1e17542b7828880730f64742402996022bbc21b8ace802f018401c80290d8e005c4e98718802f00a42b7806d0ae615a401c86c90bfa17ec02683eb00ee011c54583c307ae090429e80590d2600440bd8057005a42dc10f80ad002d016601c80290ad215cc37f403980da00a42b780590bfa17ec02683eb007201de00382e124a500e602c85fb00da00a42b791ff1a9a17f41e385690ae6008401c80030db6004403b819702f601b42fd91ff00ae2cc40b3403980b217ec03680290ade01341f58d4d0bfa0f1c2b485730042004401c86db0e8a266202cc0290d9e)) (q (ReplayFast.packedGroup 6 0x18dc38481b7103106f61c183cf0d722c7a0dbc6a10cea0bfc6308591163d048638480ab0652011c1f786810d421b8438686370d921b2c3008241036e04840de88190cda0fdc27f8c1e837b011c0b787090d9a0e140de81c30712077461e86b9154d070e1568354837b0ddc1f486b9009906de34087d10faa10ec39b850b1d5e1b0418587130d49006e19486e1008e1c3431b8c6f067e13ec0de8c27097206dc3899261003506f638486c918de07040ab81c50c0106de637870d008e02ac31b87090d9612e42908673181213fc60b8c250aa21a320bac7c30a0604d48e841218a822df2064ccd50862107420890f880630d3419180310379011e8308047019206dc3869061008e193c0ba8c6f20c2011c09084b90e1a418402387090c6e1b8c2d1874f0652310a0dbc3291875062e26484730e31032638480c90d8e25ba09dcc6f02750326064804720c21c34327817586523112064c04720c20324339818b15aa1c22064c6b9008e418463780c906523072064c0c902430ca461440c989aa0ca430e8aa4808f001c0db812120c22ebc2c787090d961cf45b9817518de03243688047005106de0ba870d0c6e418400380770b4606dc5d0864f17ae151c0fe41b7800e41840908baf0e121b2c27f4175824241846378c29177633c40ce833514cd04868308c6f0242001c5dd4121800e02ac0908c6f20c205d40db813b8382055c637813a83831c243648c6f0bb2367c3ef92b90c0106de5478b73005236bc2d28bc482eb02ac35c81219abe01da08ac19b034235dc0db408d9aee0232055c1150e121b34088831102420ca4055413b876e37b4109412198de0edc6cf80ed0425045663681210386045408d8c6f153e135408c89dd20c2089c088819b029a150439185a51541045609081750276070c08887090d921b348308c6f153a04540e08a211aee068460b809307de262c1db8c7715d638a2090c175027631b463786b90242305c610816f02a9048635c811118da04840ba81c318de046451181cf144d05d609d81c318da04448308c1d023604645528121145104ee0e186e118da044438486cb20c231bc5b1873d0ede140c1eb813b18522a946078c45187630cc1c28673096e271c2e3413b8e121b2c088876f0e7a2d8c0e186e118da1b8c3868c6f0276309c6188c3f181a05dc55181750b4a1a04167413b8dc204ec6168aa91826138461b838509b246c4624413b8c6e04ec0b78c0882771a043708673096e148409d9208838731b438486cd02220c4438686370dc61b2c8308c6f16e62ddc34081c30e7a1dbc03b8b6917e21e120e1c7090d9a04441888c6f16d6070c08b81c1005235dc38486cd062231bc5b68541034206de049808c82431c243668c6f076e36340cd81b7059203b46bb820d0032048417589311002466a0e7c119022205bc51683b7071226c40cd41c38e121b3418890610e1a31bc5b58b6d150a2dcc26a86b900ee168c29f864f16ee1a04391850f0a89070638486cd02220c4414981c1033600a20e0c7090d9a044418882930236066c51041b783820eda0d8c6d9001906ae0ab9251179204d48e041a78bf20c520ccc199066a0d146014199945a0cbc523418d83ca28820c5c329181d05de19f8a2682eb0e041c28bfd033a01da0b8c54703a105be2a3862282c707840124161880a30ba0a4c4f7069d03d62ae855902a9009e07a80268257001c0144113901e3d7a086c339033103f61ec851081cf0dfc06740e581fe37c2045c63b0d45015e045805681c7022c42040df9bb22f7a068c08111f1033e33a82a6819b38042b985db0baa055c8e08af70032083c0b340c98b1e20a457e85012382055a062c37901f9030e30087df1b3d02f63958f2904e243d2044c2d9194501de036807717a20b8404440778002194c05e81550dbe2dc45e184d7018618dc3258077179a1ff42ef867b0dea09741a188051042013419082f104fe0d541c48626818702246328b710d4219149798bcd04ca19ec12e8695224102f604480bd173e01043c340bd978619b425a843701860f5c47a80bd0f821b14148807796e2192c03b40c396e21cd417d8bcc817b2f0c5dc8b47031902b658485f91c3d02ae19a8028811302248d792f317a502260448bd1179a18f40558001161a2dc453f86c5102e1ed2055c08917a219f4000408996e246bc5e98335244228445e6923d17720fbc32791ad0b06375a03bca7f179901b65c88bfd06722dc2027c04f0926479a033c3291899019695b91ee80b31b9c70940578b2a1412026c057009a315202bc32f17d501360038b8106522faa023c33d2169010e5738345066a2d9a01dc67d0b3500a6141802180420eec01484af0042010c50b84b91422163c2b685da805328340108043142e00a49798a1114264a1c2d34021850600ec0238a090086008450b40478506011c5058a0d09aa40ac979804c80a3182469d404d941a284c0218a170dde00040ee80670bbe1ff441083171405011e0d880471c02248a023c1b10002011c2cc806913e228d4502828106f2010c50b867d0cda282c815844107ae372439a9244808f010c50b80010cfa19b40d88a0b2056276c0238a110972280c3788a0f0b421a3456881d50e99011e0218a17000219f42c8856719c2192c34a8e890e31010e0218283001e193c089404382ea2824021804d008e) (q (ReplayFast.packedGroup 6 0x24e41c78914808f1fbc15d8fa28007000c02381b71b521eec04f80a30106021c042864f0292058c84382b118e106de0018da90f76028c0a281c1036e254c49e891712d20dd436f883b0cde267a0dbc083010e251c2d0844f10a606dc48688c911b906de0418087128e1fac2bf80851126243c1fc8912828b020c0438085127e264c02681550d6a224a023c1c30146020c0438085008e264c4d781bd0cce16940db880a808f021c02381448387020c04389b31292268c4a385a1089e214c6f289028383020c0428799038224f4449891683831f840418087128d011e04180870102238c02387bd1492267a0dec08312ae26bc4d98585132506de227898310060eec0aa41af836e06bc4a441b7810e020447180470f7a1f848e241af8106268c4818b611319043e2c384470df6401429d839101a6043a0c5c087010a24fc4d789b30cce10f442888d511e10546043895f028b25746fb89528007078c001871881b7404c26e838c80eb01d400188ec81af3ea47e8860f1f85023e31c8a930745000e0438081010a1c3c6d480031b22035c6cd40039b52345438780a3011e02ec14d800301aa37e2047cda924ee021c0428dcb1c7e1ccc3168e4480eb021c040808511da36a498f8d911c7e49fc3168e368087243419788d68073010c047801b0ae615b400380390b2601d4043808511da1c3c6d4822504ae035e54984a28073010c047801b000e15cc29e80d7007200a44408117125222fa01cc11b0036159c2b9853d234600e406d411ba3ae36a201cc03910ae0d4c43640398106020408c89290072223c3ea848d0855036e04180811112219c4a8829f0855035e021808f003615cc2b68007003221a2047c0430106021c4d380d7089e023c2c5858912f213642ce89651321035e021800f13aa273c04380851016199a047c083010e113c40189a6808705140478043125e036c0438083134e035c4bc8803089e214c038887d121231fc1c4811b11a248e417c882720ea48dc11b92ff107e2d14303411b810e020c0a2808f134e035c4bc880301b6010c497811b05c2273c6b789d482370204041808710061fac246842b0026226a021c0870106051404789a701ae25e440187eb0afe473c02140db828a023c2d089a681af0514047807110fa067446883291211023e00380d702a2036c04780190652217a047c01b0a7a020c0438029116e158c45d84d90b3e4d843f2868f0c6a1184910808f1199036e00d853d0106021c0428803258a1f9c1eb843d01b60004335873508c1036e043808310061fac2bf87e50f9e006c29e92c512522ae408d91cf10c2215c0da80da82a3035c00c886c81af035c00d857112d248f44bf844d10a6256a06bc01b0ae248f40b4853d0106021c04081510fd612342bf818b239e06bc0db8967258a10ac06b81b5111906de0418b3d076d062e0a887e50d1e22ec0c588b6835f05443f2868f122624540c5c59f00ba05ce979846082a3020c04388032326259a0a2c9b91326006c29e800711e201dc0a289830ac648f40aa8871023224a20a2c6f1003614f4041808709b21694421899b0fca21c43e7868f0ae214540aa83ef24022dd423040d781ae48f406dc3d910cd035e1ec895080e3001c00c4047810e020404288e3133a199a021c00711a100660b487c30086011c19a833f11660edc00c81690506010c02383b70eb205cc3c4807101e2010c023816905060cd405886b102e6006c4eb83b705920cfc45982d7075218840da81470ace1322038c071076e05a43ac8173066a0cfc00d8e5f01ae01dc2b3856d1c6e33cc412877118c6036a06bc4b323662da200cc2c902d20dbc530820d03d2079c0af859901d2006408480d710020dc44374047866a0cfc0b482830086006c542814506de01c40a885630ace011c03b82171d59054619983b6828b05a41418043003605440a2404382d2010a0a8c56302d20cf498784f902e61c620a7c70f1c2904ee72d9100824314bc5c34033806621748c040c394b6037a055c5eb09e5029e2ae8476808f46ec1498a9d02322a12018c4e30a6a04243e2401b8e1a193c003801b008e1c3431b8c6f00622db405385ef0001029e00d8c6f028d00c600d8031008e1c3438486e324c21a0431b8725109e1b1453880008063001c05380310036011c055906118de2ddc014814f07de153c0d79057067a402a053c0070036000401880470e1a18dc317813b00ed00c600d8c6f000e2efa00dc329003631b44828c6f185a04840239061006207041db859d0f020b546098c371892177c05382a0806300c400d8c6d184231bc61680ab1abe30fa018cc6d0186006c38486cb20c231bc0a585ad09c2491c0ba84c902a200c4052817704e23d420bbc177083a10547a54177a2a2108c79a412198da006c194833f1459030e386864f00360c0c02380ab0e121b1c830870d18de0ca461685f918ee1f7c06186b9024225bc0a281b6818731bc8308c77008e30b41f787090d8e30fc0c5854704f609dc79e401b865231bc38480ab008e006c061906118ee05dc38686c70bf2393c4b786b9060605140db833f144506de1f78eb104ee3fea0bbc0c3008e06dc0b78176836f31bc0238a23184e157430f85a11849030e00d870d0bf21c243648c6f0185048663781c10fbe055a00dc04706521b8400d816f024206f402386810e1a) (ReplayFast.packedGroup 6 0xe044c981d9042a21c42b881db0222000c08d807f010e015c42185892386260c2ce876f0a061bec1488531006214d422383c325fe00cc1b14057801200940218039127e020c040838103b6044491b80770dc2014c0aa844f07fa015c4ab866f135d014e4c98039127e0e0404180870102139c40181450fd6123421581db019601da012c043004a202c22480030236003c02989a3008e468c4a94053801e010c00980251016113c0298805102a20342bf8435001200e404180871006162c35b80af0b1e15b451a9061011e01d420b8460815f24d44ba83810cda20ea012c0130106021c042802500a6199c3358461001e41844d1856d100625d2029c083010e267c40188430b1225c44c4859d12c900963f5857f0fc2000c08d8039010602140078025128a272c1c08893124e28d48d1858f12ba25c436f8ada804b004c04380850049010e0048003010e021444880430fce10f444a8667001e225a021c0130006223c04180871006210c44583bb1119002600180390086221c44780091105010e01c8083010e02bc1c08385127a22d44a387e7087a25140098087010a19ac02184608067014c01940af815e020c04380b310361da43f08947117e0c9c47540b38072020c0438081116a24f437089470fd6113c24683fd085624d44a28003023600e43378787126502be01c8083010e0204057893d128e1fac24681db022248dc46e835d121902be041808710361da43f08947065e23aa051d23d1271027e1978882811f020c042892b1126252203ac0750006046c01c8933234624fa03ac087010a199c406857f0006046c0418893009a468c4874047810e020446c4043849a0b32012c66b02e5004e01c8012800700e40018013821a2532001c03900ea000a004c3930106021c4a3933918fd000e00180130012000c04180870102053c1d08025008e235c1c98042808f000c00480250742053c041808701020e3c021d08f106e3eda012c083010e2284486893f11ba0de498a87a1089e002e4a3893c8013000c04180090b3a002c450890d11ba0de498a93511191002e004859d0106021c04280431126359c3d086bb0de2113c2c688ea801302140478009001624341d088d707264492005c0850012023c00583a111ba0e54892400b80120214047838f07424492004c0030012027c4524009801201342d089168013002c00484610006020c040808506f20d7c3cf80b9004a011c4d7867115ea0aa2012c08f001211840058081010a48841d08fad1aae42b42df91228013002c01280a30012077c0478085074242b4800817f247a217c19788648147023c040808500160e847d6400b801601be1c983951219002e46e838f11ad0026001800b0012020c04285a30dda245468e893880171814037808f004a028c1d08721010a42b400591230b7e1a0c4d740a381020214570860f1f3e1c849a48fac811f023c012c003004a0a5c14c80d509dd002e24c800a813f1684451404781060204042809e804b020c042908b004a011a04fc93f009a22944d988931096039a023c0850106423439083a12109009604180852116129433c86190006020c0429069001216fc844800b88d603ac265400981060204042893f009a229468e88930dda1e7c23080b92442039c4d940038146000c02383630102021c0428fb1001600247db8ec505a5002604380470102000c0048fcb004a06da004c0690146002c001804706c6161c012808701023f245448fb7013e1bec1dd80090a76138c1d187ab1f2a3f142df814480131424043808106c6161c7b880851f6202dc05780b3010e0204302862900123e8a04fc0030102021c023800b06c62a247db80a30b0e3dc40128fc9013e144c7df87410e6a1e0a051c00b0006011c0408087010a3ec406a836301a605f2023c0250016000c02380a30c3202040428d9115123eb48d98085010218642c38f6d1f663644223810f15c2144c04f40a380061864005935b0102000c0428fb5004a0702023c00b0e86011c48c808f004a000c04180811f0e3e243908f7a808f002c31c40258006020c04091e5004a02fc069820b041e0d8c49881e703d6111c7bf85ad07a2196c15c8e95081a3e0a012c00b000646548f280870102366c1b18d7b231e1b6c2d98081010e02147d880d50956129c677804708c1002e0da80030102021c01280851f620a3c1b180bb1f6e06ec00580a30b3a035c2d981bd093a05447e284b712920e4c48140d78b5a0cac64240a3804a021c04080031f9202147d8828f06c602ec7db816b03023e52012c00b247207841c68df9004a034c1e5818b035e0542005c163001604f46fc400b8006058c0f084470102028c005870f1fae0e346fc80db01a612941e581e703860da429686f908c20aec06b8a6314ca046491b8bf0838702040428fb503833ecc3908fac82c7000c04080a30016020c04380851f620d8c1b38fb702d607bc7ca859703023f242d6816310ca21b4433886910ee0ebc33782608303020c0438081010a1c847e5849f1f8a16fc49f8957132626bc1d7866f05a105ae0018081010e0d8c0428fb106ce3edc0dd807f050e07020b1c087010205ac0c08f710a463f1a051c0a302c507060408087010a3ec42e085b31f9606de3908fc882c71c3c001871b06c5028e38780031bf20e3409e871b03d641d42cb8824813f)))) (q (q (ReplayFast.packedGroup 6 0xd4037856f0ad200cc26c808f066e1bac5b5800f1bb23414043839d022211a41eb85910e8e13d40cb814d028e0e5a047c03500de15a401980150c6e0aac37b800f0072023c2d2874f0001023e0078039095e12d45d385910bae28d41db821110de16da01ec73f007a023a037c53d002a01dc31b806f066e025437286490e062dcc415919d006a101c00040958c6e14f46ec84b9030e0002037c01500ee00d431b82ab00de00e4048c4b901171d7c000406f806a0aac00a80770c6e19241b0825d0b420c7c00040158a7a00d4037856b0aca15a48ad80750e7200541948c23002e313432284b901062c9c04283f918290216611806908161a32041c3831ce1005e1708b2709ae00446258d1315550056037856b0a7a15942b48075006a2ed426b80170c8219141b080df10220044170801507ae054c7378b10802f00d4037856b0aca15a429e807501022cdc5da84d711a60aac00b82e11622020c1eb8011002a054c73740839022180c2fd83611b1e15243ff86d50d9e1b2412e8dd7085a04ea00bc2ab0e72037c04183d70bf600542f48361002e022a041c4b9006a00243e687f31b6902065da8739049e0c1c0004075a35e0cdc1a0864716d60eac01a85a102d21b9438184d1105a20d43e687e308aa44546e9931d0b860f6c0e480f703e612ec940406f8a7a00d4037803309b201d4041808506821bac32380910ade003c0408b6b01be015c68285cb073a0444043839707ae11a40a691cb18f502460198575235e038c39f808f896611a2042c08300ea01bc01982ab0dc214f422c80850ade003c6118081189a015c2e58a3517e60ddc182866d1895021e58c84b50bba07343e84085806a136429e8c410aea038c60a84b3124a10dc6254083806a01bc01984d90a7a0ca419b80830aea1ce4071824f0966249421b8000810701d42b7808100ae172c1db821104d102061db823f24c63fcc11d847080eb01bc03a407fa35e310203ac0330b4a00d2037c0350ae60cac037805717e20ca4038c5a10b4a309a02bc07104e609ac02b90ea80e3447413c827d219a0714787406fa43e46b201ac03500ce0ca419a8337025601bc424801b247a4bcc2b98bb7178a01dc320862f000101be003803480cf01bc61c8067006a01d40388a2480eb4bcc619801b186e48f42b98c2502de30c2037c06f0069019e01a8067187201be1a0800716dd019e9108c330c9e003c38380b1235630c436486fb183217ec61283d70365014e00184b0806b00d45fd833916de0d1c086806f0586014c37c922120c2192c8b98b851c4230dc2b58b1d1862306433a81791849014e01a8bfb06722dbc1a3810d00de0b0c0298075049a363c58e807f186e193c007870d19ea30c419580670c82015a03fc03517f60dfc19c8b6f0dda18f434086750a4a14a41c4838f0caa0a945f44075806a2fec19c8b6f068e043403782c323de2fa41c78d85186e18f4376926d0d0221442928737163a105c4748c0a806b000c03782c3065e0ca419b8cb312762e3c378807523de34cc6298ac105ee0e541bd807f19621914979805304ba33143138681109a213c42885e30bc200943cd865d0d8a1cdc0d281a906b60c9430b87b504fe1d9c5978035024d01fe197807506522e3c4c0807e80eb0cbc03a807f06522e3c12682e880ff0cdc197883d196501d61978329171e0cdc65986cd0df61be46508d8f00a6247c1f782e90c9e04fc6eb406f868a0cd45fd406795da168c1978c2480af07141b24053995a0cbc619404d862604e43f44047838a1d1a021cbf306522e1a01cc06701bd00ce1d68160804b1bc48e340138506001c696400b974e2a5404a8b1080132ed488a8bca800700241a38002801300240038003066e000c1a088b08013000c19b88dc8007020c043808100720024001803311420e1c012886500262524007893f042e07643b487e10015004e0298111006600e40218935004a21940018013009a1e442248455014e011c49f89330ada0f8c5e44053806600e4001800911420e1c041808103b61db405c80330072000c00488a1070e020404282a70ce22512026c0390066000c00488a1070e020404280ce808700cc01c8003001222841c3808301020094432811703b61da404387e1008500960128033007222d419488dc804b00cc01c88dd001222840418087004a1da43f087991a4a243491589350087200c49e4025800600e4004803311420e1c0418081008624fc59680250025010e01c803300262374001800911420e1c0418081010a076c0889237121a01bc81e857f10aa4c940514033801200cc197889e8067000c1c08081010a00cc02182a70ce20cbc47d40338066090c12080030026086410a832f11e222c403e885e8067000c1c08081010a0a8c02182150065010e001879108860e04041808103b100ce00183810102021415187910886206c019832f11e2003c481403380060e04040808505461e44221881b0f164674009832f076223c442f926d170a1be423040038072000c04f88868063167c8c984d90de60fbc2a38e02804b024418840098012004c01c8083010e010c012893f1326014c0aa80310ed21f8442189830df623c41988e2110e100c600480250086014c0aa8993007224fc0098083006201341c78b350776260a018c009004a010c0298155002600e449f80830102) (q (ReplayFast.packedGroup 6 0x303425c804f07ae398c174404f809e0adc60440498d421c0401886450072132400584b50ce60f64027805100921c746138cb7102901465fe82b717f1013e2b58cf50202069c8a7404b80161c04018864516ce01b45b584b90aa200e45b48049920219cc40a881d08da3f9a005c70100621914979800700362dcc00c853d005248f40058b6d16d60fbc01c80a916d1011e7108137130d010e2a88a20807708745134039807212842b885bd00ee2db4830816f16e500e691e92f300722db460b8c29000e23a436f868117f208b458d4039807205540b78c1c807300e45b98c3b11d212e42268b21103a465a01cc6df007201dc00388e90d022ff41168b1e807312e4728859f00cd00c601880390606002401d83290c9e02c201dd2f300660cfc194803b145a00e400d853d1452187c01ec5a100cd00ee01c8303001100e6019832906722b9c01c8cf517f200ec601922117fe08c43178c0080772fe437785a30c8a12e43a78c0080730ca419c8ae70c9e192c6018bff02de48f45fc4033867200cc194830300da38045fc80350b4a2b9c5c286f917fe1b2c2b9870d0c9e300c978884f10a21a3c39b805d082e2a4427f8bf480670ca419f8303006a00245138329067e006c2b98e0114461694030853d0c9e4bcc5168051145100c619480a1067e28bc1818016802b18f428e400b8ae2006a004c035002a006c00b8329066e00240198031176a002c03b859f089a214c930923a8017005400d80090066005c194833700622ed42a0803500162a5437b84d9022a04446e987cb0fae169428b814d033e01246f691cc8063002400a803b006a005400d8017066e0ca40058009006601dc2cf854700362a540188093007202340cd4039812604d409291cd017e2a340df8c788063006c54a81571b1a3e140cf81a1040e427c63c804f0241002e00b80150036002419b83290d72002c0948bb4801700cc03b8547006a00c40058ba6806333f403b4009802a006c00b8329066e00d40048a95245e1ae403b92bf0102002e034801101be17fc2d086450769002600a800b08de002c00a801b002e0cdc19488d30a0e005400d801706524afc03b800b038e00d4004803900360ca495f8077066e2ed437885a106ba2e1c018838918fe2d244e18d01109900e697f8537009647c40cd4031838e0dac1b682370dae0c0430085fb1d5207149bb8dc311520c64052400986520cdc5da803507ae0f9c1ef80090f961f841ae838b1b722e1c1c481a310b1002e00a803d002e0cdc00a801b049e0ca403b84b3006a071c37885a100622c44005854302a619dc01c8d9d023e368201cd261194900c6259832905c2037c322808a802f005400d80310066010c01c80470556005c0ae846f245e3054555805305c22c9a029c6e10bc9005e0238015003600d40188033008601fc01c82ab05c2014c5af80171845014e00d82ab164e0e0c3708035182a12cc33b85a10e99011e01c8015003600c401980430dba0d041f886e50c8e1c0c416807505c211bc9178b0508d229745424039802a006c0188033008601fc01c834107e2376432388b30972011c26d846f0b6213248bf8e7f0ca217e40eb86fd148a05d4081828507e608ca023c04300720fc403a4039806a005400d80310066010c03f82ab00721b8432284b901062c9c0238b5f02ba0212023cc1523a6312a021c015003600c4019803d9a36006c007803d0b5616a402181a1033e35f4295804701e213345af86611d521d1a023c8290cc20a12021c3b7059203b43d2897a807b003c68d801b12ca17542ec8af7233e056c4df849b26362e0c0d09251008d00c600a801b006a142402180310d7200f4555811500a617640728af680a700c400a80430a121ae400d8035007a2aac08a815700922d4c8e6403d8d72136428483410dd6191c4598a85022a0444682879316d500c600a801b006a01fc01883410c8e21fc39f803d08020e745b54031806a005400d807f0b3e010c15586a70062014c7a8827704e2439c9ae911a80a703bc8e692b70092439c18490188063167c00d917d097212cc6268c1500a63d4404980310136015a018c59f0a1219241b083ef006245b42178c7708f5014e13e8271230e446c32491ac8087006c021854d0a8e1ce2021c509003615342a08c2300772bf40d58828802b010c2b98015247a18dc29e80350c9e00ec194807700a62efc5f892f30c3e2eea029c32925e613642cf86f700a62f5c25c85c30fea1a3c28b831b02e1014e37b859f09b209741f792310fba10ec30a85df000100ee00a80430c9e4bcc2b98571247a14f401a803b16d601dc5b68b7716e6167c34f403ba5e648f40b4803500762d5c6138c3f187601c4308403ba5e600ec6168c2900e2187a01dd2f30b3e136402984b90b861fd434792310076310a029cc21188a23fc0294043802a14f401a806f06520d04043807f011e00cc2ba84d90b3e027c6268649012a0d84021923115c61a3c3b28c14813f12e401d8c4a812b167c26c864900220d8455592311bea2302047c53d0aca0ca41a08c230dc218dc1fc8c15011e00e425c8083010a2c9a047cc2309ae19240088361081613b43e5919d0e4e0eda043c03500de0ca41a0856f184615a401980150c6e003c01c8b9d0b4a021c60a8591146a023c2eb84af0e9e312a047cd6919f101be00a86370a7a) (ReplayFast.packedGroup 6 0x622016c5b9215616fc8f2911c805702d46b2800700ed009e00f8007001a09f41c4800f0016005c06f86f10002030c4a1867d0e75008e0f8820920f6072c841401f801e0bb45d5800d00d6196400782e9055a0bb4063827d00160cdc19a832f002e08ac05e8023005a007c0144023973207d46fe401f801a01ac05e800b04fa08ac00786e705da0ba40638659066a0cbc00b8cf51aca00b45c685b500ee168c88e400d80160cd41978017003e0074006802902f633d46b28b8d00ee168c2d6911c801b007400f8f110016008c006801d003e3c440058337031e29846bb923719ea0e846fe90f4801b007400f8f1100160cdc19a9083004e063c85592371ffe0e840e490f5001a37f41108193020a1c2a013c01d003e3c44005802384560e8464980648043002c19a8017001200a200fc00f002e007c010802b0042001c0058337001e0cbc3228cc08043003c005832f002e0084019802104f2002c01191ef074203b403180f30629008e010800f00160cbc9848cf51aca4adc3228a8d194e32e42d18056803f002c32c8023017a0c6c76080270042007c007800b066a0cbc00b82e905da00b4019c645172d00b61568245049607d40068cf51ce62262013c023017a1964007800b066e0cbc00b802705d22e646b88dfc804f001c00780170055008e00780170046009c015c64501bd009e00b800b065e0cdc32c8023000e00445cc4023801e0efc010c00f002e487c00386410c8a2f5a008c0510741003e0058337065e005c00e8021001e2e64910864f19ea2e4c8d68b8d0b060b62007c021001e1cbc1268e63029223a498391ef01820c52007c00b066e00741978023001e253c65d80211666004431b84f70c922b14016836104ba009c12882490bea17e46c7802b0e1e0be491b922b1132327c67685bb020232542ba81950a3602b487980aa8057002c1978337158a316c1ae8034804f002c19b832f23de009a008c00b065e008c19b801d1666004475591ef06c2009e65f80c518b50046005832f00460cdc00e8b33129e008412480270056363c0088123246e0e846fe8031838a02f2008c00f197617ac63a8b370bf6327c64a801107ae1b7c2598e2d158900ae12482510bd22264022802a804f0924128800b065e008c19b801d129e003c65d8021178e226463a8b37193e03f464a402380420074007800b065e48843278cf5235a008c01d86bf15da022465a4021803a003c0058337066a0cbc009877d148248843278707235a008c37d8a3d0b462ad452f8165175616d4303401d80160cd400b812b0033001c0044017868200c2005c00b0b72005c019801d1c022db400c8021170a1be45b983ef15f2051c01385910b1e2da45b585410731009e00585b9002e00cc00e8019019a008200ec3030072009c058801d009247bc2fc801d009247bc91b8055000e002c70080270086012c058804d028200f40a187050bea3422026c01d000e002c70080270086012c476401d804e002c7008007012601ec3d18e4f00f24c3c984918b1a9e02fc00e84fd009a09d44ee834515310126003800b1c02009c02180490096013c8d1830f062a1b5c30088ed0915013e005824d001e001c174404b829e011401a85a51bc5012600383a10016380401380430e121b2c37c803d0296061463b81010a9e06c451483ef235a013a01ec00b0e121b340038e01004e010c01e818c804f002c7008007170a15cc02386f9004e30a460e854100a6198c0ac40278016012c5c286cd0ae63594700800700920fb41f780530742009c2fc830e80a7012c00391ef00a60146649821a8093002c0258b850df215cc700800700920b7c0288d8d00a72e1436685731c020db46bb819e80a3002c7008bf9170a1be41d08be7009e31dc7f58783012e1a0c615404f9e4209c487740498016012c5c286f905be0122025c07d257215cc7008c8d17da4ada024c00b170a1be436685731c02001c0248d7318ee3fac1888035020216940bb4049801615cc6b2804904ee09c486385f90191012600580470ae638040038f3d1e0e15041358ef9009237b410d4049874201cc790403d8a820404188403ba442193c38691ad0656015a005c03b002e002c01e80b10c9e0662021c4fb068a2fe201ec035002e002c01e8c3f2442193c3838cf5235a47940388056807b005c979803b0016010c601803d006a005c0238c2107f2304c4748b2506fe1b7c2d08c450dda17c46244043806a168400b92210c9e1c1c8d691e500ad00f601d80170e0200c4005806d16ee48845b986ed003200843278cf50e1a0abc5b6853d0ae21b242d183ef02262daa01dc0170e0200c400380190012008200bc2890076001c00b400b801600f40038017051100f6005803b814205ec01cc2ef0555002e3808031001600e401d8571008e41840368b7302de0eec5b6403b801602c401d864b007a0d142ae8bff21d2187a01ec00b007602c43258039145205bc1dd84fa8073002c01c80b10076192c25c8043009228a401e857c8093002c01c803b008612e4058864b068a2ffc874857c808703d40214039807214f402485510a8231bc6134049807214f40aa854718de305a01cc00b0d42012c38080310c8a00e4264804902aa2fdc60384b9120219cc40e83b508aa168c2e48c17076615ac73e8d5280931a8438080310c8a00e4264800b0092))) (q (ReplayFast.packedGroup 5 0x15ac2b88573025e46cc5c58b8d00ee03f45c44015801a002c00e8011065e005c00a8131025e04b40ca8b8b238235740c1855100ed0056001800d00160074008864b0126003c19780170336079c2b5857300364adc6998b97171a2e4c03b80150001006e546860700362e342d18076803702fc99792391af500460058337002605ec0978d33265e48e40cb82fd0126346495b400d8036001c008800f001a0bb40af400d8022003c176816700460644637800c804b011c146400d800600340078650801b006c003801b0022008c012800d061d0096005832f066e004c0978ac50266253c00782f918b6026417681671a7a19e401a81ad0049008e00d8315001b0934006401f80160cdc009819d001e1cbc174401b80461b340a68003001e002c1978017003e1bec162801a8047002c19a80170052002400b800b00060cdc1978b990c960066005832f002e0cd4014802300ee003c5cb833717322e4c0b7923d171900460a6800b066e0cd41978017021203fc00c83130052056c0158027005a2e645bd8b8d170a38841ca801100ed00b607f801902120c4c01040278016005c001800f065e009a015c1070911009e00d801e80472e1400fc3b702f5006607f810702160424017814d000600641b68311003e17d436d804118d1007e0058335002e00a4007832f003600240bd401b8dc61c1437c801b172e2e4c5bd825d198a0bdc1ca8ba2803303fc3ad400d801e0ba2001c00f0016000c139826b0632003400f8031001e000c139800b001a0c7413882c905d233a4334862505d625ec06c80e901e23b44752802300321d52011c00304e209cc778800b066a0cbc00b8eb7007e074c0118edf03e61082011c00304e609c47a68ef100160c74768825900be0cd41978d77020e29843e481a106ca25ac29381f907ba034200fca3121aa0b24926400d8016000c18e831904d609cc0078337066a005c14e800d1462435481782c9031e3f5418a80290326006c00f80930569007e7fe90a30d0e3e7406e81d3023a2a5483c8367161500360058003063a0c6412e8335065e005c00e800d005205ec5c98cf51aca476c5c680770ae200463618b8a801b0074008801d0016000c18c8273001e0cdc11580bd031e4c247ea831103260b2c366914108f21c2c6a3400380060edc00f4003803e0034035865904fa003c0058335065e005c16490ab004e1c1c015802d222e03c4175829d00060acc7d580370045000e001800d04fa003c03582c9003e009c90f86590e0e005c015802d222e1a6469480f104be43b415e82eb053a16e437d86cd2156038402d8cf9168222bc1a58b5107364474315848303f2) (q (ReplayFast.packedGroup 4 0x9945c9823906aa00045bd839501f5001600b800f00160cbc5cb8645006a0cdc5cc833500521be45c2809100ed000e0058335002e001401480090005001600380038006001464982290741000e005832f002e00345c9825d001e2e5c0028389000618dc07d8000801b005c005832f066e2e643258002800b0074001800f00160cdc1978011002a004c0bd8cc1001a001417488e9049a325402c855e800b002c1978337158a05ec0078cc1003e327c36f80130126065491b8dfd18b600146cc8d971b5a006c2bf8e6307fe19d4599400d803a002c19b801502f6004c006819b1c22067a00ac00f003a0034001800b065e005c00a80190ae2011c0cd819f172e04d48e6864b172603e412e8681129643da00cc01d001a000c005832f002e192c0118b8b00321c1437d8d5d0a822e32011c015001e007401282e880371f6c2fc80bf1c790056008801d000618dc007800b066a0cbc3be819913c2192c5218681002a28ec36f85af05c627d200ac00b065e0cd400e80030c96290c0078199002a29040b783bb14790056001864b003a00340058335065e38042b686d324d223ba008c00d00160074008877d0d5205b4005877d0d5223b400782e90332002c3be8335065e29045ca84b9049a0272008c00d00160074008832f002e00540b6819f032e) (ReplayFast.packedGroup 0 0x40dc800280030084005832f002e003c5cb8003046e09543228005047e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38261 : (runProg 6 (evenMask 217) (s38261,get4 s38261 0) p38261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h80 h84 h88 h91 h94 h100 h109 h114 h117 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38261 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,Z7109,(R u1 Z5 1)⟩,⟨(R u7 Z722 7),Z4782,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1819 36),(R (R Z5439 u91 91) u117 117),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z6320 u80 80),(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4059,Z7328,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z4933 u117 117),Z1032,Z1032⟩,⟨(R Z1976 u118 118),Z5570,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u63 Z2830 63),Z6680,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4358 u91 91),Z7610,(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5052 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u122 122),Z5769,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3071,Z6806,Z3071,Z3071⟩⟩,⟨⟨Z559,Z4594,Z7845,Z559⟩,⟨(R u62 Z1516 62),Z5333,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2310,Z6028,Z2310,Z2310⟩,⟨Z3505,Z6926,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R Z7189 u80 80),(R u65 Z25 65)⟩,⟨Z780,(R Z4803 u91 91),Z780,Z780⟩,⟨(R u36 Z1835 36),(R Z5470 u91 91),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2648,Z6396,Z2648,Z2648⟩⟩,⟨⟨Z291,Z4203,Z7396,Z291⟩,⟨Z1084,(R (R Z4958 u91 91) u109 109),Z1084,Z1084⟩,⟨(R u71 Z2016 71),(R Z5617 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,Z6726,Z2878,Z2878⟩⟩,⟨⟨Z467,Z4404,Z7632,Z467⟩,⟨Z1358,(R Z5217 u91 91),Z1358,Z1358⟩,⟨Z2221,Z5800,Z2221,Z2221⟩,⟨(R u63 Z3231 63),Z6849,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z4636 u109 109) u117 117),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5368,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u63 Z2404 63),Z6089,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3595,Z6963,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,Z7226,(R u1 Z41 1)⟩,⟨Z864,Z4831,Z864,Z864⟩,⟨Z1895,(R Z5492 u91 91),Z1895,Z1895⟩,⟨(R u36 (R u20 Z2676 20) 36),Z6476,(R u36 (R u20 Z2676 20) 36),(R u36 (R u20 Z2676 20) 36)⟩⟩,⟨⟨(R u71 Z321 71),Z4286,(R Z7479 u80 80),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z4983 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,Z5650,Z2064,Z2064⟩,⟨(R u57 Z2946 57),Z6751,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z487,Z4450,Z7796,Z487⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5266,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u36 Z2244 36),(R Z5848 u117 117),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3375,Z6867,Z3375,Z3375⟩⟩,⟨⟨(R Z649 u109 109),Z4698,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1678 1),Z5388,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2472,Z6168,Z2472,Z2472⟩,⟨Z3674,Z7017,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3995,Z7284,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),Z4866,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1948 u46 46),(R Z5538 u117 117),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2738,Z6616,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z339 7),(R Z4326 u91 91),Z7553,(R u7 Z339 7)⟩,⟨(R u88 Z1223 88),Z5024,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u121 Z2123 121),Z5736,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6778,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z541,Z4546,Z7821,Z541⟩,⟨(R Z1472 u61 61),Z5304,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2269,Z5960,Z2269,Z2269⟩,⟨Z3443,Z6893,Z3443,Z3443⟩⟩,⟨⟨Z685,Z4738,Z685,Z685⟩,⟨(R u114 Z1746 114),(R Z5418 u91 91),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u57 Z2521 57),Z6240,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3733,Z7060,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,Z7147,(R u1 Z12 1)⟩,⟨(R u71 Z745 71),Z4788,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1823 36),(R Z5455 u91 91),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2620,(R Z6336 u80 80),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4079,Z7338,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,Z4942,Z1047,Z1047⟩,⟨(R u7 Z1986 7),(R Z5581 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2840 63),Z6700,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4363 u91 91),Z7615,(R u65 Z427 65)⟩,⟨(R u28 Z1302 28),Z5198,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2189,(R Z5779 u117 117),Z2189,Z2189⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6812,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z564,(R Z4607 u117 117),Z7850,Z564⟩,⟨Z1553,Z5341,Z1553,Z1553⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6044 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3522,Z6931,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R Z7199 u80 80),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z4808 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1839 36),(R Z5476 u91 91),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2658,Z6420,Z2658,Z2658⟩⟩,⟨⟨Z296,(R Z4240 u117 117),(R Z7419 u80 80),Z296⟩,⟨Z1101,(R Z4963 u91 91),Z1101,Z1101⟩,⟨(R u71 Z2022 71),Z5623,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2904 u24 24) u64 64),Z6731,(R (R Z2904 u24 24) u64 64),(R (R Z2904 u24 24) u64 64)⟩⟩,⟨⟨Z473,(R Z4408 u117 117),Z7675,Z473⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5228,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2225,(R Z5820 u109 109),Z2225,Z2225⟩,⟨Z3318,Z6854,Z3318,Z3318⟩⟩,⟨⟨Z605,(R Z4644 u109 109),Z605,Z605⟩,⟨(R (R Z1605 u91 91) u127 127),Z5373,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2432,Z6104,Z2432,Z2432⟩,⟨Z3619,Z6968,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,Z7263,(R u65 Z63 65)⟩,⟨(R u114 Z899 114),Z4836,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1920 u117 117),(R (R Z5503 u91 91) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u114 Z2693 114),Z6492,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4299 u117 117),Z7496,(R u71 Z326 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5004 u109 109),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R Z2077 u100 100),Z5715,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2955 121),Z6758,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z491,Z4459,Z7800,Z491⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z5273 u117 117),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2248,(R Z5869 u117 117),Z2248,Z2248⟩,⟨Z3385,Z6874,Z3385,Z3385⟩⟩,⟨⟨Z653,Z4704,Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z5394 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6184,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3696,Z7024,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4011,(R Z7295 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z969 u91 91),Z4874,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1952,Z5548,Z1952,Z1952⟩,⟨(R Z2744 u61 61),Z6636,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z4338 u91 91) u109 109),Z7563,(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5031 u109 109),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2151,(R Z5747 u117 117),Z2151,Z2151⟩,⟨(R u57 Z3021 57),(R Z6786 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z546,(R Z4559 u109 109),Z7825,Z546⟩,⟨Z1490,(R Z5316 u91 91),Z1490,Z1490⟩,⟨Z2275,Z5976,Z2275,Z2275⟩,⟨Z3451,Z6897,Z3451,Z3451⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4743 u109 109),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u114 Z1758 114),(R (R Z5423 u91 91) u109 109),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6264,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3739,(R Z7068 u80 80),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,Z7160,(R u1 Z17 1)⟩,⟨(R u71 Z751 71),Z4792,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1827 36),(R (R Z5460 u91 91) u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2634,(R Z6348 u80 80),Z2634,Z2634⟩⟩,⟨⟨Z247,Z4095,Z7366,Z247⟩,⟨Z1060,(R Z4948 u117 117),Z1060,Z1060⟩,⟨(R u7 Z1993 7),(R Z5600 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2857,Z6713,Z2857,Z2857⟩⟩,⟨⟨Z440,Z4380,Z7622,Z440⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5206,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2204,(R Z5784 u117 117),Z2204,Z2204⟩,⟨(R u62 Z3190 62),Z6816,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z576,Z4615,Z576,Z576⟩,⟨Z1558,Z5345,Z1558,Z1558⟩,⟨(R u126 Z2388 126),Z6056,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3533,(R Z6938 u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,Z7215,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4813,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,(R (R Z5481 u91 91) u109 109),Z1873,Z1873⟩,⟨Z2663,Z6436,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z305 7),(R Z4255 u91 91),(R Z7461 u80 80),(R u7 Z305 7)⟩,⟨Z1108,Z4969,Z1108,Z1108⟩,⟨(R u36 Z2035 36),(R Z5629 u109 109),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u88 Z2923 88),Z6741,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨Z479,Z4416,Z7769,Z479⟩,⟨(R u28 Z1400 28),Z5240,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2236,(R Z5830 u109 109),Z2236,Z2236⟩,⟨Z3322,Z6858,Z3322,Z3322⟩⟩,⟨⟨Z618,Z4662,Z618,Z618⟩,⟨(R u28 Z1612 28),(R Z5378 u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6120,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3645,Z6976,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,Z7267,(R u65 Z67 65)⟩,⟨(R u114 Z910 114),Z4854,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1924,Z5512,Z1924,Z1924⟩,⟨(R (R Z2717 u84 84) u100 100),Z6584,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z330 71),Z4307,Z7508,(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z5012,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u100 100),(R Z5725 u109 109),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2959 121),Z6762,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z514,Z4519,Z7809,Z514⟩,⟨Z1455,(R Z5287 u109 109),Z1455,Z1455⟩,⟨(R u36 Z2253 36),Z5906,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3413,Z6878,Z3413,Z3413⟩⟩,⟨⟨Z658,(R Z4716 u117 117),Z658,Z658⟩,⟨(R u65 Z1703 65),Z5400,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2491,Z6208,Z2491,Z2491⟩,⟨Z3712,Z7035,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z4023,(R Z7301 u80 80),(R u36 (R u20 Z161 20) 36)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z4885 u117 117),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1959,(R Z5559 u109 109),Z1959,Z1959⟩,⟨(R u62 Z2781 62),Z6652,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4343 u91 91),Z7601,(R u88 (R u71 Z370 71) 88)⟩,⟨Z1235,Z5037,Z1235,Z1235⟩,⟨(R Z2161 u46 46),Z5756,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6791 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z551,(R Z4575 u117 117),Z7829,Z551⟩,⟨(R Z1498 u94 94),(R Z5320 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2284,Z5996,Z2284,Z2284⟩,⟨Z3458,Z6911,Z3458,Z3458⟩⟩,⟨⟨Z705,Z4768,Z705,Z705⟩,⟨Z1791,(R Z5428 u91 91),Z1791,Z1791⟩,⟨(R u121 Z2548 121),Z6280,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3758,(R Z7075 u80 80),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,Z7167,(R u65 Z21 65)⟩,⟨Z774,Z4797,Z774,Z774⟩,⟨(R u36 Z1831 36),(R (R Z5465 u91 91) u109 109),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2643,Z6372,Z2643,Z2643⟩⟩,⟨⟨Z269,Z4114,Z7382,Z269⟩,⟨(R Z1074 u117 117),(R Z4953 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2007 71),Z5610,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2874 u117 117),Z6718,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z456,(R Z4392 u109 109),Z7626,Z456⟩,⟨(R u28 Z1346 28),(R Z5212 u91 91),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2213,(R Z5793 u109 109),Z2213,Z2213⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6825,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨(R Z594 u80 80),(R Z4631 u109 109),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1574,Z5350,Z1574,Z1574⟩,⟨(R u126 Z2394 126),Z6076,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3589,(R Z6942 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,Z7222,(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z4824,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,(R (R Z5486 u91 91) u109 109),Z1885,Z1885⟩,⟨Z2671,Z6460,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z317 7),Z4278,(R Z7469 u80 80),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z4974,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2047 36),Z5635,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2939 57),Z6747,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z483,Z4435,Z7777,Z483⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5261,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2240,(R Z5843 u117 117),Z2240,Z2240⟩,⟨Z3337,Z6863,Z3337,Z3337⟩⟩,⟨⟨Z625,Z4667,Z625,Z625⟩,⟨Z1659,Z5383,Z1659,Z1659⟩,⟨Z2454,Z6144,Z2454,Z2454⟩,⟨Z3661,Z7005,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3986,Z7275,(R u65 Z71 65)⟩,⟨(R u20 Z922 20),Z4859,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1931,(R Z5517 u117 117),Z1931,Z1931⟩,⟨Z2729,Z6600,Z2729,Z2729⟩⟩,⟨⟨Z334,(R Z4316 u91 91),Z7547,Z334⟩,⟨(R u88 Z1210 88),(R Z5017 u117 117),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u57 Z2095 57),(R Z5730 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6766,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,Z4528,Z7813,Z519⟩,⟨Z1464,(R Z5294 u117 117),Z1464,Z1464⟩,⟨(R u36 Z2257 36),Z5934,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3425,Z6883,Z3425,Z3425⟩⟩,⟨⟨(R Z676 u46 46),Z4734,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u36 Z1723 36),Z5410,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6224,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3718,(R Z7053 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4038,Z7318,(R (R Z191 u84 84) u100 100)⟩,⟨(R u28 (R u20 Z985 20) 28),(R Z4899 u117 117),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R Z1971 u118 118),(R Z5564 u109 109),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2825,Z6668,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4354 u91 91) u117 117),Z7605,(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R Z5047 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2175,(R Z5761 u109 109),Z2175,Z2175⟩,⟨(R u121 Z3046 121),Z6799,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z555,Z4583,Z7836,Z555⟩,⟨(R u62 Z1509 62),(R Z5325 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2292 u100 100),Z6012,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3472,Z6920,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),Z4774,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1814 u100 100),(R Z5434 u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u114 Z2602 114),(R Z6296 u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3763,(R Z7079 u80 80),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,Z7115,(R u1 Z6 1)⟩,⟨(R u7 Z723 7),(R Z4784 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1820 36),(R Z5440 u91 91),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6324 u80 80),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4063 u91 91),Z7330,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,Z4935,Z1038,Z1038⟩,⟨Z1977,(R Z5577 u117 117),Z1977,Z1977⟩,⟨(R u63 Z2836 63),Z6684,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4359 u91 91),Z7612,(R u65 Z421 65)⟩,⟨Z1288,Z5054,Z1288,Z1288⟩,⟨(R Z2186 u122 122),(R Z5770 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3092 u64 64),Z6809,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u28 Z560 28),Z4595,Z7846,(R u28 Z560 28)⟩,⟨(R u62 Z1518 62),(R Z5336 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2313,Z6032,Z2313,Z2313⟩,⟨Z3517,Z6927,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R Z7195 u80 80),(R u65 Z26 65)⟩,⟨Z783,(R Z4804 u91 91),Z783,Z783⟩,⟨(R u36 Z1836 36),(R Z5471 u91 91),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2649,Z6400,Z2649,Z2649⟩⟩,⟨⟨Z293,(R Z4223 u109 109),(R Z7409 u80 80),Z293⟩,⟨(R Z1097 u24 24),(R Z4959 u91 91),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u71 Z2018 71),Z5618,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2899 u64 64),Z6727,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z469,(R Z4405 u117 117),Z7655,Z469⟩,⟨Z1360,(R (R Z5218 u91 91) u117 117),Z1360,Z1360⟩,⟨Z2222,(R Z5812 u117 117),Z2222,Z2222⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6850,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R Z4639 u109 109),Z599,Z599⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5369 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u63 Z2407 63),Z6092,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3596,Z6965,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,Z7258,(R u1 Z42 1)⟩,⟨(R u20 Z875 20),Z4833,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1897,(R (R Z5499 u91 91) u117 117),Z1897,Z1897⟩,⟨(R u36 Z2683 36),Z6480,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z322 71),Z4287,(R Z7483 u80 80),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z4987 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,Z5710,Z2070,Z2070⟩,⟨(R u57 Z2947 57),Z6755,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z488,Z4451,Z7797,Z488⟩,⟨(R u28 Z1410 28),(R Z5269 u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2245,Z5850,Z2245,Z2245⟩,⟨Z3376,Z6868,Z3376,Z3376⟩⟩,⟨⟨(R Z650 u109 109),Z4699,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1689 65),(R Z5390 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6172,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3675,Z7019,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3998,Z7287,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),(R Z4868 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1949 u46 46),Z5540,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2740 u61 61),Z6620,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4328 u91 91),Z7557,(R u7 Z341 7)⟩,⟨(R u88 Z1224 88),(R Z5025 u117 117),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u121 Z2125 121),(R Z5743 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,(R Z6779 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z543 u91 91),Z4548,Z7822,(R Z543 u91 91)⟩,⟨Z1484,(R Z5307 u117 117),Z1484,Z1484⟩,⟨Z2271,Z5964,Z2271,Z2271⟩,⟨Z3445,Z6894,Z3445,Z3445⟩⟩,⟨⟨Z687,Z4740,Z687,Z687⟩,⟨(R u114 Z1755 114),(R Z5420 u91 91),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u57 Z2522 57),Z6244,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3735,Z7061,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3808,Z7154,(R u1 Z13 1)⟩,⟨(R u71 Z746 71),Z4789,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1824 36),(R (R Z5456 u91 91) u109 109),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2623,(R Z6340 u80 80),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4083,Z7340,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z4944 u109 109),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R Z5582 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2842 63),Z6704,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4364 u91 91),Z7616,(R u65 Z428 65)⟩,⟨Z1313,(R Z5200 u109 109),Z1313,Z1313⟩,⟨Z2194,Z5780,Z2194,Z2194⟩,⟨(R (R Z3121 u92 92) u122 122),Z6813,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u28 Z565 28),Z4610,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1554,Z5342,Z1554,Z1554⟩,⟨(R (R Z2320 u46 46) u61 61),Z6045,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3527,(R Z6932 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,Z7202,(R u65 Z30 65)⟩,⟨(R u1 Z828 1),(R (R Z4809 u91 91) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1843 36),(R (R Z5477 u91 91) u117 117),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2660,Z6424,Z2660,Z2660⟩⟩,⟨⟨Z297,Z4246,(R Z7421 u80 80),Z297⟩,⟨(R Z1102 u24 24),(R Z4964 u91 91),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u71 Z2023 71),(R Z5625 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2910,Z6732,Z2910,Z2910⟩⟩,⟨⟨Z476,Z4411,Z7681,Z476⟩,⟨(R u28 Z1397 28),(R Z5231 u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2233,(R Z5821 u109 109),Z2233,Z2233⟩,⟨Z3319,Z6855,Z3319,Z3319⟩⟩,⟨⟨Z606,Z4654,Z606,Z606⟩,⟨Z1606,(R Z5374 u109 109),Z1606,Z1606⟩,⟨Z2434,Z6108,Z2434,Z2434⟩,⟨Z3620,Z6969,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z7264,(R u65 Z64 65)⟩,⟨Z907,Z4849,Z907,Z907⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5504 u91 91) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u114 Z2694 114),Z6572,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4300 u117 117),Z7497,(R u71 Z327 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z5007,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R Z2078 u100 100),(R Z5717 u109 109),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2956 121),Z6759,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z492,Z4462,Z7801,Z492⟩,⟨Z1447,Z5275,Z1447,Z1447⟩,⟨Z2249,Z5878,Z2249,Z2249⟩,⟨Z3386,Z6875,Z3386,Z3386⟩⟩,⟨⟨Z654,(R Z4711 u117 117),Z654,Z654⟩,⟨(R u65 Z1698 65),(R Z5395 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,Z6188,Z2481,Z2481⟩,⟨Z3707,Z7026,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,Z4014,(R Z7298 u80 80),Z141⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z4876 u109 109),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1954,Z5549,Z1954,Z1954⟩,⟨(R Z2745 u61 61),Z6640,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4339 u91 91) u109 109),Z7564,(R u71 Z364 71)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5032 u109 109) u117 117),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2157 u46 46),(R Z5748 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3022 57),(R Z6788 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z547,Z4562,Z7826,Z547⟩,⟨(R Z1495 u94 94),(R Z5317 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2278,Z5977,Z2278,Z2278⟩,⟨Z3454,Z6899,Z3454,Z3454⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4746,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1760 u100 100),(R Z5424 u91 91),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6268,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3741,(R Z7069 u80 80),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,Z7163,(R u1 Z18 1)⟩,⟨(R Z754 u80 80),Z4794,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1828 36),(R Z5461 u91 91),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2635,Z6352,Z2635,Z2635⟩⟩,⟨⟨Z259,Z4103,Z7370,Z259⟩,⟨Z1070,Z4949,Z1070,Z1070⟩,⟨(R u7 Z1995 7),Z5601,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2858,Z6714,Z2858,Z2858⟩⟩,⟨⟨Z450,Z4383,Z7623,Z450⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5208 u91 91),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2207,Z5786,Z2207,Z2207⟩,⟨(R u62 Z3192 62),Z6817,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z581,(R Z4623 u109 109),Z581,Z581⟩,⟨(R u63 Z1560 63),Z5347,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2390 126),Z6065,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3566,(R Z6939 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,Z7219,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z4816,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R (R Z5483 u91 91) u109 109),Z1876,Z1876⟩,⟨Z2664,Z6440,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z310 7),(R Z4256 u91 91),(R Z7463 u80 80),(R u7 Z310 7)⟩,⟨(R u88 Z1114 88),Z4970,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u36 Z2041 36),(R Z5630 u109 109),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6743,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z480,Z4427,Z7771,Z480⟩,⟨(R u28 Z1401 28),Z5245,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2237,(R (R Z5832 u109 109) u117 117),Z2237,Z2237⟩,⟨Z3323,Z6859,Z3323,Z3323⟩⟩,⟨⟨Z620,Z4663,Z620,Z620⟩,⟨(R u28 Z1618 28),Z5379,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6124,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3647,Z6979,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,Z7268,(R u65 Z68 65)⟩,⟨(R Z911 u84 84),(R Z4855 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1925,(R Z5513 u109 109),Z1925,Z1925⟩,⟨Z2720,Z6588,Z2720,Z2720⟩⟩,⟨⟨(R u71 Z331 71),Z4308,Z7535,(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5013 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z5727 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6763,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z515,(R Z4523 u109 109),Z7810,Z515⟩,⟨Z1458,(R (R Z5288 u109 109) u117 117),Z1458,Z1458⟩,⟨Z2254,Z5918,Z2254,Z2254⟩,⟨Z3415,Z6879,Z3415,Z3415⟩⟩,⟨⟨Z663,Z4722,Z663,Z663⟩,⟨(R u65 Z1704 65),Z5401,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u128 128),Z6212,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3713,(R Z7038 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4030,(R Z7302 u80 80),(R Z188 u84 84)⟩,⟨(R u28 (R u20 Z979 20) 28),Z4886,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1961,(R Z5561 u109 109),Z1961,Z1961⟩,⟨(R u62 Z2786 62),Z6656,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z387,(R Z4350 u91 91),Z7602,Z387⟩,⟨(R u57 Z1239 57),(R Z5038 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2162 u46 46),(R Z5757 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3032 57),(R Z6792 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u28 Z552 28),Z4578,Z7830,(R u28 Z552 28)⟩,⟨Z1499,(R Z5322 u91 91),Z1499,Z1499⟩,⟨Z2287,Z6000,Z2287,Z2287⟩,⟨Z3469,Z6912,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),(R Z4769 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1805,(R Z5429 u91 91),Z1805,Z1805⟩,⟨(R u114 Z2589 114),Z6284,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3759,(R Z7076 u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z7168,(R u65 Z22 65)⟩,⟨Z776,(R Z4799 u91 91),Z776,Z776⟩,⟨(R u36 Z1832 36),(R Z5466 u91 91),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2645,Z6376,Z2645,Z2645⟩⟩,⟨⟨Z270,Z4115,Z7383,Z270⟩,⟨(R Z1075 u117 117),(R Z4955 u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2010 71),Z5612,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6723,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z459,Z4393,Z7627,Z459⟩,⟨(R u28 Z1347 28),(R Z5213 u91 91),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2217,(R Z5794 u109 109),Z2217,Z2217⟩,⟨(R u63 Z3228 63),Z6827,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4632 u109 109),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1581,Z5363,Z1581,Z1581⟩,⟨(R Z2396 u109 109),Z6080,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3591,Z6953,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,Z7223,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z4828,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R Z5489 u91 91),Z1888,Z1888⟩,⟨(R u36 Z2672 36),Z6464,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z318 71),Z4279,(R Z7470 u80 80),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z4975 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2048 36),Z5636,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z2940 57),Z6748,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,(R Z4437 u109 109),Z7778,Z484⟩,⟨(R u28 Z1406 28),Z5263,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2241,Z5844,Z2241,Z2241⟩,⟨Z3341,Z6864,Z3341,Z3341⟩⟩,⟨⟨Z628,Z4668,Z628,Z628⟩,⟨(R u1 Z1666 1),Z5385,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z6148,Z2459,Z2459⟩,⟨Z3663,Z7009,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3988,Z7277,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z924 20),(R Z4860 u109 109),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1934,Z5519,Z1934,Z1934⟩,⟨Z2731,Z6604,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z335 7),(R Z4318 u91 91),Z7548,(R u7 Z335 7)⟩,⟨(R u88 Z1212 88),Z5018,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u121 Z2112 121),Z5733,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6772,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z523,Z4535,Z7816,Z523⟩,⟨(R Z1469 u61 61),Z5295,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u36 Z2259 36),Z5942,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3427,Z6887,Z3427,Z3427⟩⟩,⟨⟨(R Z677 u46 46),Z4735,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u36 Z1727 36),(R Z5412 u117 117),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6228,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3719,Z7054,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4042,Z7324,(R (R Z192 u84 84) u100 100)⟩,⟨(R u20 Z986 20),(R Z4922 u91 91),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1973 u118 118),Z5567,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2826,Z6672,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4355 u91 91) u117 117),Z7606,(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),Z5048,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R (R Z5764 u109 109) u117 117),Z2177,Z2177⟩,⟨(R u121 Z3047 121),Z6801,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u28 Z556 28),Z4584,Z7839,(R u28 Z556 28)⟩,⟨(R u62 Z1510 62),Z5327,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2293 u100 100),Z6016,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3475,Z6923,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z716 7),Z4775,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u100 100),(R (R Z5435 u91 91) u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),(R Z6300 u80 80),(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3784,Z7088,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,Z7141,(R u1 Z7 1)⟩,⟨(R u7 Z725 7),Z4785,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1821 36),(R Z5441 u91 91),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2613,(R Z6328 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4067,Z7334,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z4937 u91 91),Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z5578,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2837,Z6688,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z422 65),(R Z4360 u91 91),Z7613,(R u65 Z422 65)⟩,⟨(R u28 Z1291 28),(R Z5193 u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2187 u122 122),Z5771,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3105,Z6810,Z3105,Z3105⟩⟩,⟨⟨(R u28 Z562 28),Z4602,Z7847,(R u28 Z562 28)⟩,⟨(R u62 Z1519 62),Z5337,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6036,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,Z6928,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3839,(R Z7197 u80 80),(R u65 Z27 65)⟩,⟨Z811,(R (R Z4805 u91 91) u109 109),Z811,Z811⟩,⟨(R u36 Z1837 36),(R (R Z5473 u91 91) u109 109),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2651,Z6404,Z2651,Z2651⟩⟩,⟨⟨Z294,Z4227,(R Z7415 u80 80),Z294⟩,⟨(R Z1098 u24 24),(R Z4961 u91 91),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u71 Z2019 71),Z5620,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2900 u24 24) u64 64),Z6729,(R (R Z2900 u24 24) u64 64),(R (R Z2900 u24 24) u64 64)⟩⟩,⟨⟨Z470,(R Z4406 u117 117),Z7657,Z470⟩,⟨Z1367,(R Z5219 u91 91),Z1367,Z1367⟩,⟨Z2223,(R Z5818 u109 109),Z2223,Z2223⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6851,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z602,(R Z4642 u109 109),Z602,Z602⟩,⟨(R Z1603 u127 127),Z5370,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2413 63),Z6093,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3609,Z6966,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,Z7261,(R u1 Z45 1)⟩,⟨Z895,(R Z4834 u117 117),Z895,Z895⟩,⟨Z1898,(R Z5500 u91 91),Z1898,Z1898⟩,⟨(R u36 (R u20 Z2685 20) 36),Z6484,(R u36 (R u20 Z2685 20) 36),(R u36 (R u20 Z2685 20) 36)⟩⟩,⟨⟨(R u71 Z324 71),Z4295,Z7492,(R u71 Z324 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z4989,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2071,Z5712,Z2071,Z2071⟩,⟨(R (R u57 Z2948 57) u61 61),Z6756,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z489,(R Z4455 u117 117),Z7798,Z489⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5270,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2246,(R Z5864 u117 117),Z2246,Z2246⟩,⟨Z3382,Z6869,Z3382,Z3382⟩⟩,⟨⟨(R Z651 u109 109),Z4702,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1692 65),(R Z5392 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6176 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3677,Z7022,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3999,(R Z7293 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z4869,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1950 u46 46),Z5544,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2741 u61 61),Z6628,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4330 u91 91),Z7560,(R u7 Z343 7)⟩,⟨(R u88 Z1228 88),Z5027,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2131 u109 109),Z5744,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6780 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z544 u91 91),Z4554,Z7823,(R Z544 u91 91)⟩,⟨Z1485,(R Z5308 u117 117),Z1485,Z1485⟩,⟨Z2272,Z5968,Z2272,Z2272⟩,⟨Z3446,Z6895,Z3446,Z3446⟩⟩,⟨⟨Z696,Z4741,Z696,Z696⟩,⟨Z1756,(R Z5421 u91 91),Z1756,Z1756⟩,⟨(R u57 Z2524 57),Z6248,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3737,Z7063,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3809,Z7156,(R u1 Z15 1)⟩,⟨(R u71 Z748 71),Z4790,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1825 36),(R Z5457 u91 91),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2629,(R Z6341 u80 80),Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4087,Z7342,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,Z4945,Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z5584,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2843 63),Z6708,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4371,Z7617,(R u65 Z430 65)⟩,⟨Z1322,Z5201,Z1322,Z1322⟩,⟨Z2196,Z5781,Z2196,Z2196⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6814,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z566 28),Z4611,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1555,Z5343,Z1555,Z1555⟩,⟨(R Z2321 u61 61),Z6048,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3528,(R Z6933 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,Z7206,(R u65 Z31 65)⟩,⟨(R u1 Z830 1),(R Z4810 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1844 36),(R Z5478 u91 91),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2661,Z6428,Z2661,Z2661⟩⟩,⟨⟨Z298,Z4248,(R Z7425 u80 80),Z298⟩,⟨(R u88 Z1103 88),Z4966,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2024,(R Z5627 u109 109),Z2024,Z2024⟩,⟨(R u88 Z2911 88),(R Z6733 u80 80),(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨Z477,Z4414,Z7683,Z477⟩,⟨(R u28 Z1398 28),Z5237,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2234,(R (R Z5828 u109 109) u117 117),Z2234,Z2234⟩,⟨Z3320,Z6856,Z3320,Z3320⟩⟩,⟨⟨Z609,Z4655,Z609,Z609⟩,⟨(R u28 Z1607 28),Z5375,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6112 u80 80),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3642,Z6973,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,Z7265,(R u65 Z65 65)⟩,⟨(R u114 Z908 114),Z4850,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5506 u91 91),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2697,Z6576,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z328 71),Z4303,Z7498,(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5008 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u100 100),Z5718,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2957 121),Z6760,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4463,Z7802,Z493⟩,⟨Z1449,(R Z5277 u109 109),Z1449,Z1449⟩,⟨(R u36 Z2250 36),Z5890,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3388,Z6876,Z3388,Z3388⟩⟩,⟨⟨Z655,(R Z4714 u117 117),Z655,Z655⟩,⟨(R u65 Z1700 65),Z5398,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,Z6200,Z2482,Z2482⟩,⟨Z3708,Z7030,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),(R Z4019 u109 109),(R Z7299 u80 80),(R u36 (R u20 Z157 20) 36)⟩,⟨(R u20 Z973 20),(R (R Z4879 u109 109) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1955,(R Z5551 u109 109),Z1955,Z1955⟩,⟨(R u62 Z2774 62),Z6644,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z4340 u91 91) u109 109),Z7576,(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5033 u109 109),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2159 u46 46),(R Z5753 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6789 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z548,Z4563,Z7827,Z548⟩,⟨(R Z1496 u94 94),(R Z5318 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2280,Z5980,Z2280,Z2280⟩,⟨Z3455,Z6905,Z3455,Z3455⟩⟩,⟨⟨(R Z703 u94 94),(R Z4747 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,(R Z5426 u91 91),Z1765,Z1765⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6272,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3754,(R Z7073 u80 80),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,Z7164,(R u65 Z19 65)⟩,⟨Z770,(R Z4795 u117 117),Z770,Z770⟩,⟨(R u36 Z1829 36),(R Z5462 u91 91),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2637,Z6356,Z2637,Z2637⟩⟩,⟨⟨Z267,(R Z4107 u117 117),Z7372,Z267⟩,⟨(R Z1072 u117 117),Z4950,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),Z5606,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6715,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z452,Z4387,Z7624,Z452⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5209 u91 91),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2210,(R Z5791 u109 109),Z2210,Z2210⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6820,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z587,(R Z4624 u109 109),Z587,Z587⟩,⟨(R u63 Z1566 63),(R Z5348 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2391 126),Z6068,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3570,(R Z6940 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3863,Z7220,Z35⟩,⟨(R u65 Z847 65),(R Z4818 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1877,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1877,Z1877⟩,⟨Z2665,Z6444,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z314 7),Z4263,(R Z7464 u80 80),(R u7 Z314 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4971 u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u36 Z2042 36),Z5633,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2935 57),Z6744,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z481,Z4431,Z7772,Z481⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5258,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2238,(R (R Z5833 u109 109) u117 117),Z2238,Z2238⟩,⟨Z3328,Z6860,Z3328,Z3328⟩⟩,⟨⟨Z621,Z4665,Z621,Z621⟩,⟨(R (R Z1630 u24 24) u64 64),Z5380,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R Z2452 u127 127),Z6136,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3653,Z6981,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,Z7273,(R u65 Z69 65)⟩,⟨Z917,Z4856,Z917,Z917⟩,⟨Z1927,Z5514,Z1927,Z1927⟩,⟨Z2722,Z6592,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z332 71),(R Z4313 u91 91),Z7537,(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5014,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),(R (R Z5728 u109 109) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R Z6764 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z517,(R Z4524 u109 109),Z7811,Z517⟩,⟨Z1459,(R Z5290 u109 109),Z1459,Z1459⟩,⟨Z2255,Z5926,Z2255,Z2255⟩,⟨Z3422,Z6881,Z3422,Z3422⟩⟩,⟨⟨Z664,Z4723,Z664,Z664⟩,⟨Z1706,(R Z5408 u117 117),Z1706,Z1706⟩,⟨(R (R Z2503 u80 80) u128 128),Z6216,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3715,Z7040,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4031,(R Z7303 u80 80),(R Z189 u100 100)⟩,⟨(R u20 Z980 20),Z4887,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1963,(R (R Z5562 u109 109) u117 117),Z1963,Z1963⟩,⟨(R u62 Z2787 62),Z6660,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4351 u91 91),Z7603,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5039,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z5758,Z2171,Z2171⟩,⟨(R u57 Z3033 57),Z6793,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z553,Z4579,Z7831,Z553⟩,⟨(R u62 Z1504 62),(R (R Z5323 u91 91) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2289 u100 100),Z6004,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3470,Z6918,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),Z4771,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1808,(R Z5432 u91 91),Z1808,Z1808⟩,⟨(R u114 Z2590 114),Z6288,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3760,(R Z7077 u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,Z7169,(R u65 Z23 65)⟩,⟨Z777,(R Z4800 u91 91),Z777,Z777⟩,⟨(R u36 Z1833 36),(R Z5468 u91 91),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2646,Z6380,Z2646,Z2646⟩⟩,⟨⟨Z288,Z4116,Z7385,Z288⟩,⟨Z1076,(R Z4956 u91 91),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z5613 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2876 u127 127),Z6724,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z461,Z4396,Z7630,Z461⟩,⟨(R u28 Z1349 28),(R (R Z5214 u91 91) u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2219,(R Z5798 u117 117),Z2219,Z2219⟩,⟨(R u63 Z3229 63),Z6828,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4633 u109 109) u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1582,(R Z5365 u109 109),Z1582,Z1582⟩,⟨Z2401,Z6081,Z2401,Z2401⟩,⟨Z3593,Z6957,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,Z7224,(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z4829,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R (R Z5490 u91 91) u117 117),Z1893,Z1893⟩,⟨(R u20 Z2673 20),Z6468,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4282 u109 109),(R Z7473 u80 80),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z4976,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,Z5645,Z2054,Z2054⟩,⟨(R u57 Z2941 57),(R Z6749 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z485,(R Z4439 u109 109),Z7780,Z485⟩,⟨(R u28 Z1407 28),(R Z5264 u117 117),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2242,Z5845,Z2242,Z2242⟩,⟨Z3372,Z6865,Z3372,Z3372⟩⟩,⟨⟨Z646,(R Z4695 u117 117),Z646,Z646⟩,⟨(R u1 Z1672 1),(R Z5386 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z6152,Z2461,Z2461⟩,⟨Z3671,Z7012,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3990 u91 91),Z7278,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z926 20),Z4861,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1937,(R Z5534 u109 109),Z1937,Z1937⟩,⟨Z2732,Z6608,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z336 7),(R Z4319 u91 91),Z7549,(R u7 Z336 7)⟩,⟨(R u88 Z1217 88),Z5019,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u121 Z2117 121),(R Z5734 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6775,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z526,(R Z4539 u117 117),Z7818,Z526⟩,⟨(R Z1470 u61 61),Z5296,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u36 Z2260 36),Z5950,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3428,Z6888,Z3428,Z3428⟩⟩,⟨⟨(R Z678 u46 46),(R Z4736 u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1743,(R Z5413 u117 117),Z1743,Z1743⟩,⟨Z2507,Z6232,Z2507,Z2507⟩,⟨Z3721,Z7055,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z4043,Z7326,(R (R Z193 u84 84) u100 100)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z4929 u109 109),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R Z1974 u118 118),(R Z5568 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u63 Z2827 63),Z6673,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4356 u91 91) u117 117),Z7607,(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),Z5049,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,(R Z5765 u109 109),Z2180,Z2180⟩,⟨(R u121 Z3058 121),Z6802,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z557,(R Z4590 u109 109),Z7843,Z557⟩,⟨(R u62 Z1513 62),Z5330,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2294 u100 100),Z6020,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3501,Z6924,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),(R Z4776 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1816 u100 100),(R Z5436 u91 91),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),(R Z6304 u80 80),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3786,Z7093,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3805,Z7146,(R u1 Z11 1)⟩,⟨(R u71 Z742 71),Z4786,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1822 36),(R Z5454 u91 91),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2619,(R Z6332 u80 80),Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4071,Z7337,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z4938,Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z5579,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2839 63),Z6689,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4362 u91 91),Z7614,(R u65 Z424 65)⟩,⟨(R u28 Z1300 28),Z5197,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2188 u122 122),Z5772,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6811,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z563 28),Z4603,Z7849,(R u28 Z563 28)⟩,⟨(R u62 Z1520 62),Z5338,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6040,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,Z6929,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,(R Z7198 u80 80),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z4806 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1838 36),(R Z5474 u91 91),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2656,Z6416,Z2656,Z2656⟩⟩,⟨⟨Z295,Z4235,(R Z7418 u80 80),Z295⟩,⟨(R Z1100 u24 24),(R (R Z4962 u91 91) u117 117),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u71 Z2021 71),Z5622,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2903 u24 24) u64 64),Z6730,(R (R Z2903 u24 24) u64 64),(R (R Z2903 u24 24) u64 64)⟩⟩,⟨⟨Z472,(R Z4407 u117 117),Z7672,Z472⟩,⟨(R u28 Z1395 28),(R Z5220 u91 91),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2224,(R (R Z5819 u109 109) u117 117),Z2224,Z2224⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6852,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z603,(R Z4643 u109 109),Z603,Z603⟩,⟨(R (R Z1604 u91 91) u127 127),Z5371,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2423,Z6100,Z2423,Z2423⟩,⟨Z3613,Z6967,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,Z7262,(R u65 Z62 65)⟩,⟨(R u114 Z897 114),Z4835,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1919 u109 109),(R Z5501 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u36 (R u20 Z2686 20) 36),Z6488,(R u36 (R u20 Z2686 20) 36),(R u36 (R u20 Z2686 20) 36)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4298 u117 117),Z7494,(R u71 Z325 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5002,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2076,(R Z5713 u117 117),Z2076,Z2076⟩,⟨(R u121 Z2954 121),Z6757,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z490,(R Z4456 u117 117),Z7799,Z490⟩,⟨(R u28 (R u20 Z1412 20) 28),Z5272,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R u36 Z2247 36),Z5866,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3384,Z6872,Z3384,Z3384⟩⟩,⟨⟨Z652,Z4703,Z652,Z652⟩,⟨(R u65 Z1694 65),(R (R Z5393 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6180,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3689,Z7023,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4007,(R Z7294 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),Z4871,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1951,(R Z5547 u117 117),Z1951,Z1951⟩,⟨(R Z2743 u61 61),Z6632,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4334 u91 91),Z7561,(R u71 Z361 71)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5029 u109 109),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2136,Z5745,Z2136,Z2136⟩,⟨(R u57 Z3020 57),(R Z6785 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4555,Z7824,(R Z545 u91 91)⟩,⟨Z1487,(R Z5314 u91 91),Z1487,Z1487⟩,⟨Z2274,(R Z5972 u80 80),Z2274,Z2274⟩,⟨Z3447,Z6896,Z3447,Z3447⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4742,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u114 Z1757 114),(R Z5422 u91 91),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u57 Z2525 57),Z6260,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3738,Z7064,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3820,Z7158,(R u1 Z16 1)⟩,⟨(R u71 Z749 71),(R Z4791 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1826 36),(R Z5459 u91 91),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2632,(R Z6344 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4091 u109 109),Z7364,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,Z4947,Z1054,Z1054⟩,⟨(R u7 Z1992 7),Z5598,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z6712,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z431 65),Z4379,Z7621,(R u65 Z431 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5204 u117 117),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2198,(R Z5783 u117 117),Z2198,Z2198⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6815,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z574,Z4614,Z574,Z574⟩,⟨(R u63 Z1557 63),(R Z5344 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2386 126),Z6052,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,(R Z6937 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,Z7213,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z4811 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5479 u91 91),Z1871,Z1871⟩,⟨Z2662,Z6432,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z302 7),(R Z4254 u91 91),(R Z7454 u80 80),(R u7 Z302 7)⟩,⟨(R u88 Z1105 88),Z4968,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2030,(R (R Z5628 u109 109) u117 117),Z2030,Z2030⟩,⟨(R u88 Z2914 88),Z6740,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨Z478,Z4415,Z7686,Z478⟩,⟨(R u28 (R u20 Z1399 20) 28),(R Z5239 u109 109),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2235,(R Z5829 u109 109),Z2235,Z2235⟩,⟨Z3321,Z6857,Z3321,Z3321⟩⟩,⟨⟨Z615,(R Z4659 u117 117),Z615,Z615⟩,⟨Z1609,Z5377,Z1609,Z1609⟩,⟨(R Z2449 u109 109),Z6116,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3644,Z6975,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,Z7266,(R u65 Z66 65)⟩,⟨(R u114 Z909 114),Z4852,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5511,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u114 Z2703 114),Z6580,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u71 Z329 71),Z4306,Z7499,(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z5010,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u100 100),Z5723,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2958 121),Z6761,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z503,Z4464,Z7808,Z503⟩,⟨Z1450,(R Z5285 u109 109),Z1450,Z1450⟩,⟨(R u36 Z2251 36),Z5898,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3390,Z6877,Z3390,Z3390⟩⟩,⟨⟨Z657,(R Z4715 u117 117),Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z5399 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2485,Z6204,Z2485,Z2485⟩,⟨Z3710,Z7031,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z4022,(R Z7300 u80 80),(R u36 (R u20 Z160 20) 36)⟩,⟨(R u20 Z974 20),(R Z4881 u109 109),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1957,Z5552,Z1957,Z1957⟩,⟨(R u62 Z2780 62),Z6648,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4342 u91 91),Z7598,(R u71 Z367 71)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5034 u109 109),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2160,Z5754,Z2160,Z2160⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6790 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u28 Z549 28),Z4571,Z7828,(R u28 Z549 28)⟩,⟨(R Z1497 u94 94),(R (R Z5319 u91 91) u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2281,Z5984,Z2281,Z2281⟩,⟨Z3456,Z6909,Z3456,Z3456⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4749,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u36 Z1773 36),(R (R Z5427 u91 91) u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2547 121),Z6276,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3756,(R Z7074 u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,Z7166,(R u65 Z20 65)⟩,⟨Z771,Z4796,Z771,Z771⟩,⟨(R u36 Z1830 36),(R Z5464 u91 91),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2638,Z6368,Z2638,Z2638⟩⟩,⟨⟨Z268,Z4111,Z7378,Z268⟩,⟨(R Z1073 u117 117),(R Z4952 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1997 7),(R Z5609 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6716 u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z453,(R Z4391 u109 109),Z7625,Z453⟩,⟨(R u28 Z1342 28),(R Z5211 u91 91),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2212,(R (R Z5792 u109 109) u117 117),Z2212,Z2212⟩,⟨(R u126 Z3198 126),Z6822,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4630 u109 109),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u63 Z1568 63),Z5349,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u126 Z2393 126),Z6072,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3575,(R Z6941 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z7221,(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4819,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R (R Z5485 u91 91) u109 109),Z1879,Z1879⟩,⟨Z2666,Z6448,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z316 7),Z4275,(R Z7465 u80 80),(R u7 Z316 7)⟩,⟨Z1129,Z4972,Z1129,Z1129⟩,⟨Z2044,(R Z5634 u117 117),Z2044,Z2044⟩,⟨(R u57 Z2936 57),Z6746,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z482,Z4434,Z7775,Z482⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z5260 u109 109),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2239,(R Z5835 u109 109),Z2239,Z2239⟩,⟨Z3335,Z6861,Z3335,Z3335⟩⟩,⟨⟨Z623,Z4666,Z623,Z623⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5382 u109 109),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6140,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3654,Z7003,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3975,Z7274,(R u65 Z70 65)⟩,⟨(R u20 Z919 20),Z4857,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1928,Z5516,Z1928,Z1928⟩,⟨Z2723,Z6596,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z333 71),(R Z4315 u91 91),Z7546,(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z5016,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),(R Z5729 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z6765,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z518,Z4527,Z7812,Z518⟩,⟨Z1461,Z5293,Z1461,Z1461⟩,⟨(R u36 Z2256 36),Z5930,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3424,Z6882,Z3424,Z3424⟩⟩,⟨⟨(R Z675 u46 46),Z4724,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1712,Z5409,Z1712,Z1712⟩,⟨(R (R Z2504 u80 80) u128 128),Z6220,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3716,Z7046,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4035 u117 117),(R Z7306 u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨(R u28 (R u20 Z984 20) 28),Z4896,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1968,(R Z5563 u109 109),Z1968,Z1968⟩,⟨(R u62 Z2792 62),Z6664,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4352 u91 91),Z7604,(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5040,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2173,Z5759,Z2173,Z2173⟩,⟨(R u57 Z3034 57),Z6794,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u28 Z554 28),Z4582,Z7834,(R u28 Z554 28)⟩,⟨(R u62 Z1507 62),(R Z5324 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2290 u100 100),Z6008,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3471,Z6919,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),Z4773,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1813 u100 100),(R Z5433 u91 91),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u114 Z2596 114),Z6292,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3762,(R Z7078 u80 80),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,Z7175,(R u65 Z24 65)⟩,⟨Z779,(R Z4802 u91 91),Z779,Z779⟩,⟨(R u36 Z1834 36),(R (R Z5469 u91 91) u117 117),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2647,Z6392,Z2647,Z2647⟩⟩,⟨⟨Z290,(R Z4195 u91 91),Z7392,Z290⟩,⟨Z1082,(R Z4957 u91 91),Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z5615,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6725,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z464,Z4403,Z7631,Z464⟩,⟨Z1353,(R Z5215 u91 91),Z1353,Z1353⟩,⟨Z2220,Z5799,Z2220,Z2220⟩,⟨(R u63 Z3230 63),Z6848,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R Z4635 u109 109) u117 117),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R Z1600 u91 91),Z5366,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2402,Z6084,Z2402,Z2402⟩,⟨Z3594,Z6959,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,Z7225,(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R Z4830 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R Z5491 u91 91),Z1894,Z1894⟩,⟨(R u36 Z2674 36),Z6472,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4283 u109 109),(R Z7474 u80 80),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z4977,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,(R Z5648 u117 117),Z2059,Z2059⟩,⟨(R u57 Z2945 57),Z6750,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z486,Z4443,Z7790,Z486⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5265,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2243,(R Z5847 u117 117),Z2243,Z2243⟩,⟨Z3373,Z6866,Z3373,Z3373⟩⟩,⟨⟨(R Z647 u109 109),(R Z4696 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1677 1),Z5387,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2463,Z6160,Z2463,Z2463⟩,⟨Z3672,Z7016,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3991 u91 91),Z7283,(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R Z4864 u117 117),Z943,Z943⟩,⟨(R Z1945 u46 46),Z5535,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2735,Z6612,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),(R Z4320 u91 91),Z7551,(R u7 Z338 7)⟩,⟨(R u88 Z1222 88),(R Z5021 u109 109),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u121 Z2119 121),Z5735,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6777,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z540 u91 91),Z4543,Z7820,(R Z540 u91 91)⟩,⟨(R Z1471 u61 61),(R Z5303 u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u36 Z2262 36),Z5956,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3441,Z6892,Z3441,Z3441⟩⟩,⟨⟨Z683,Z4737,Z683,Z683⟩,⟨(R u114 Z1744 114),Z5415,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u57 Z2518 57),(R Z6236 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3722,Z7059,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z194,Z4044,Z7327,Z194⟩,⟨Z1023,Z4930,Z1023,Z1023⟩,⟨(R Z1975 u118 118),Z5569,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2828,Z6676,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z415 65),(R Z4357 u91 91),Z7608,(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5051 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u122 122),(R Z5766 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6804,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4591 u109 109),Z7844,(R u28 Z558 28)⟩,⟨(R u62 Z1515 62),(R Z5332 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2306,Z6024,Z2306,Z2306⟩,⟨Z3503,Z6925,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),Z4779,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,(R Z5438 u91 91),Z1817,Z1817⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6316 u80 80),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3787,Z7105,Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38261 ok38261)
