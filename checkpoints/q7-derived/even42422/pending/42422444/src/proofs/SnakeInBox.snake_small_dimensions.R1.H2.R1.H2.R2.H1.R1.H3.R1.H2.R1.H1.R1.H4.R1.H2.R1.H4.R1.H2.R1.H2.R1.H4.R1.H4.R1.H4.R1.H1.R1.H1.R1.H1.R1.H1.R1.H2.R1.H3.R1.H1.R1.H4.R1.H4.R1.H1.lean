import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s29213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539301) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 126456722931776) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504854511622) (lf 828752500516749320) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15638257893) (lf 7305703377987562766374) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155085) (lf 15436177510) (lf 1155085) (lf 1155085)) (node (lf 90673421184014633310388236) (lf 1035913684658733084) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449862223) (lf 7305631306099873546252) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 972886383511928902) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 1116992772475125814) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 8486367067296275890234) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 8191048005539336503318) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260681)) (node (node (lf 103914386186389) (lf 1117012562409111563) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823350956091) (lf 126452293746774) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564909264) (lf 7674755346455666966554) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3391803))) (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 123159932829786) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118761216065672) (lf 8560036922513145774088) (lf 118761216065672) (lf 118761216065672)) (node (lf 130857051963562) (lf 7969885243834116915238) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 6346382602072256233604) (lf 85767678558219) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 8412634126500250615852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223437) (lf 7010528436916257636364) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 8781695118660283990078) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1116994971498381370) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 8412724206189379584058) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321741) (lf 828759098526138390) (lf 6510321741) (lf 6510321741)) (lf 3195157)) (node (node (lf 6375596059) (lf 1117018059967332363) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299327662) (lf 9150621013826612281444) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1859747) (lf 909828290536620064) (lf 1859747) (lf 1859747)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 3288653861) (lf 7084324429206577840156) (lf 3288653861) (lf 3288653861)) (node (lf 14698537163) (lf 1044936277747367944) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 936849888971980842) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695889) (lf 918828887084204043) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 1035922480751755308) (lf 12819243183) (lf 12819243183)) (node (lf 1728707) (lf 909804095509397516) (lf 1728707) (lf 1728707)) (lf 1153058409375531192)) (node (node (lf 100066162565254) (lf 105562176995392) (lf 100066162565254) (lf 100066162565254)) (node (lf 12886417590) (lf 9150566950839874437184) (lf 12886417590) (lf 12886417590)) (node (lf 105785658228184424664121374) (lf 8781695096670051434518) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522845)) (node (node (lf 35736342732817) (lf 102266124582956) (lf 35736342732817) (lf 35736342732817)) (node (lf 141300197744817) (lf 122058139721822) (lf 141300197744817) (lf 141300197744817)) (node (lf 56631493189671) (lf 6494019616045590200356) (lf 56631493189671) (lf 56631493189671)) (lf 3539277))) (node (node (node (lf 1122439) (lf 12482723851) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 8265006121918684200988) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 5903633720499123699724) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385143260479568) (lf 8781541988576371720240) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 2214731785) (lf 864791188308672523) (lf 2214731785) (lf 2214731785)) (node (lf 532529) (lf 1026920777310191670) (lf 532529) (lf 532529)) (node (lf 103367511432038939215151174) (lf 7674521155976508391444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249018081)) (node (node (lf 8043492070650799079562) (lf 123154362794070) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911211163) (lf 9150611993433217990732) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 7453250302382673575962) (lf 53332287299617) (lf 53332287299617)) (lf 3375405)) (node (node (lf 1008911880453079196) (lf 136351656640566) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5033746499) (lf 6125012661583527231496) (lf 5033746499) (lf 5033746499)) (node (lf 8781695141208057757862) (lf 999900283352629284) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473755)))) (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (node (lf 303139) (lf 119860458373196) (lf 303139) (lf 303139)) (node (lf 1035941177349128326) (lf 7969732104954111623176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960227) (lf 8781442903887011250214) (lf 16040960227) (lf 16040960227))) (node (node (lf 80999653353768227677749252) (lf 1106046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 819749698637578284) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 6493992581253686394892) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 999910180299456586) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 918836583665713163) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 8265060181606887161914) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 7010483406417541988374) (lf 122610245066955) (lf 122610245066955)) (lf 3244301)) (node (node (lf 720662262378037388) (lf 119856096591962) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216705591) (lf 9150593986731289870426) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214162190496) (lf 8191327230915257237530) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3522875))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 14630764634) (lf 1368103) (lf 1368103)) (node (lf 127557846040712) (lf 828759097586614280) (lf 127557846040712) (lf 127557846040712)) (node (lf 892973) (lf 8191264187117543702566) (lf 892973) (lf 892973))) (node (node (lf 139275) (lf 1008892084880637963) (lf 139275) (lf 139275)) (node (lf 1433647) (lf 94566456410156) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 8191120057635816423436) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161192) (lf 8191327255104513048646) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10537312403) (lf 918839882200645639) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 1035930177333149754) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034775) (lf 855785094336987158) (lf 53332690034775) (lf 53332690034775)) (lf 3227927)) (node (node (lf 10805829787) (lf 125353654730852) (lf 10805829787) (lf 10805829787)) (node (lf 860289795624386718) (lf 936823497538797576) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134550210374361710628) (lf 8191264183819008819232) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 7046832167) (lf 8412490002516081475612) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921925) (lf 7453376393276635529224) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 101166881472560) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302663) (lf 1008900880973791243) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 8412553067204515938358) (lf 16040452267) (lf 16040452267)) (node (lf 14564352149) (lf 8191246158425383026700) (lf 14564352149) (lf 14564352149)) (lf 1007725)) (node (node (lf 85231410240267290920763402) (lf 981896878281670732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136352328261814) (lf 1026926276613275712) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926708908190) (lf 7010483408616565243930) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277089)) (node (node (lf 10625612834976808796176) (lf 119858310889516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115288670369) (lf 7453115184498247565320) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777123) (lf 828759099465662500) (lf 131407277777123) (lf 131407277777123)) (lf 3244369))) (node (node (node (lf 1122313) (lf 13691314252) (lf 1122313) (lf 1122313)) (node (lf 12550774955) (lf 8412634117704157593628) (lf 12550774955) (lf 12550774955)) (node (lf 129756131049612) (lf 7674521151578461880332) (lf 129756131049612) (lf 129756131049612)) (node (lf 1007735) (lf 8560289146082511536176) (lf 1007735) (lf 1007735))) (node (node (lf 5436088337) (lf 981884780365135879) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 8412697182392592056374) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769431) (lf 7453250299084138692628) (lf 66526963769431) (lf 66526963769431)) (lf 3162371)) (node (node (lf 18143888236565) (lf 125353654517846) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844155546) (lf 1026940568519524438) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12986944728738332016672) (lf 7305703371390492999706) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3506477)) (node (node (lf 2885984291) (lf 12482953274) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 7453178234893030866952) (lf 15235342531) (lf 15235342531)) (node (lf 1908841) (lf 8191246171619522560036) (lf 1908841) (lf 1908841)) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 6778363941) (lf 136353133035596) (lf 6778363941) (lf 6778363941)) (node (lf 15638143175) (lf 6272640657369000624136) (lf 15638143175) (lf 15638143175)) (node (lf 16040878283) (lf 909828290939273254) (lf 16040878283) (lf 16040878283))) (node (node (lf 86321394720901) (lf 819740897712504843) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390243469) (lf 7527136367765052981292) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 7305658327697637818380) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 1044949475108126800) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 981886982677020730) (lf 10403094675) (lf 10403094675)) (node (lf 20669825044) (lf 981886979388653626) (lf 20669825044) (lf 20669825044)) (node (lf 122060489244874) (lf 8191093041535610290198) (lf 122060489244874) (lf 122060489244874)) (lf 3162383)) (node (node (lf 846764701413179532) (lf 1035951068926492768) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691405495) (lf 1026940570264436826) (lf 106115691405495) (lf 106115691405495)) (node (lf 6913024035) (lf 8191093047033168429088) (lf 6913024035) (lf 6913024035)) (lf 3408193))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 15033417824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 7969786148149640167432) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1941733) (lf 8191327237512327004198) (lf 1941733) (lf 1941733))) (node (node (lf 253963) (lf 1116978477548142603) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 9150566939844758159404) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 8191147079233580695564) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185305) (lf 8191327257303536304202) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 47832446984211) (lf 981890277923356679) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505322663) (lf 8486421113790339317824) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701903) (lf 999900282413105174) (lf 69825498701903) (lf 69825498701903)) (lf 3195163)) (node (node (lf 10671579287) (lf 136347898544139) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028256) (lf 101165405528090) (lf 175926223028256) (lf 175926223028256)) (node (lf 1062977070778040484) (lf 6272640672762163413028) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3162443))) (node (node (node (lf 11074117765) (lf 10470088732) (lf 11074117765) (lf 11074117765)) (node (lf 7046733833) (lf 8412535038512355262492) (lf 7046733833) (lf 7046733833)) (node (lf 51132727140421) (lf 7969930263337716285448) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449976937) (lf 972878686393663536) (lf 7449976937) (lf 7449976937))) (node (node (lf 1695903) (lf 1116987273641295883) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 864791189785149494) (lf 1450033) (lf 1450033)) (node (lf 1720468) (lf 8191264172823892541452) (lf 1720468) (lf 1720468)) (lf 2105533)) (node (node (lf 102815008792731) (lf 1026932874555457612) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 1026932871938097228) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610177917086) (lf 828753601236353050) (lf 122610177917086) (lf 122610177917086)) (lf 3408169)) (node (node (lf 106113677910173) (lf 102266795671606) (lf 106113677910173) (lf 106113677910173)) (node (lf 7121298999747529801888) (lf 6051207670890045292552) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108608413863) (lf 7674638258362913259556) (lf 128108608413863) (lf 128108608413863)) (lf 3408215))) (node (node (node (lf 106507) (lf 14630838362) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 8265123215508996046876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 6272586616372495335436) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 972881985465417790) (lf 1007667) (lf 1007667))) (node (node (lf 10805715085) (lf 1008906378532012043) (lf 10805715085) (lf 10805715085)) (node (lf 105564995944592) (lf 8486529194683838267446) (lf 105564995944592) (lf 105564995944592)) (node (lf 1843417) (lf 8191327227616722354196) (lf 1843417) (lf 1843417)) (lf 3350935)) (node (node (lf 51129505521685) (lf 9060728918) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685107373) (lf 1026943867054456918) (lf 12685107373) (lf 12685107373)) (node (lf 123710025179297) (lf 855785094605422618) (lf 123710025179297) (lf 123710025179297)) (lf 3424565)) (node (node (lf 3422904355) (lf 126456320278586) (lf 3422904355) (lf 3422904355)) (node (lf 1459221259950268482) (lf 6051252706886319079432) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 8121032807) (lf 8191327236412815376420) (lf 8121032807) (lf 8121032807)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 15301640278) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335753) (lf 7305658325498614562824) (lf 14564335753) (lf 14564335753)) (node (lf 130857723248842) (lf 1044936279760633894) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 95118293049477) (lf 864776894657298443) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 8486367059599694495788) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 8560036924712169029644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798647) (lf 1071975470918910040) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 1026922978950807610) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 8412697184591615311930) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 7305658333195195957270) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293455)) (node (node (lf 4228128799) (lf 123154363039840) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 9150612004428334268512) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789603) (lf 828755800662294560) (lf 15369789603) (lf 15369789603)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 136354877866086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 891813890416492552) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 8781695105466144456742) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 819749693805658123) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 1008900882987483180) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1044936278015803404) (lf 6107619411) (lf 6107619411)) (lf 1153058410315186392)) (node (node (lf 84023517546408279781031942) (lf 1008911876090232843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 105561572687936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 8191246163922941165590) (lf 69825364451407) (lf 69825364451407)) (lf 3375389)) (node (node (lf 14966579351) (lf 119857237147676) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389105) (lf 101166479269930) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 7674593222366639472676) (lf 61029942616135) (lf 61029942616135)) (lf 3375437))) (node (node (node (lf 73735) (lf 11543863340) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 8264979100320919928860) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 8191327221019652587528) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449944113) (lf 7305766433879904206896) (lf 7449944113) (lf 7449944113))) (node (node (lf 1140957193) (lf 837769595309211702) (lf 1140957193) (lf 1140957193)) (node (lf 401455) (lf 9150449851752004452406) (lf 401455) (lf 401455)) (node (lf 52232775720983) (lf 8560289126291302236172) (lf 52232775720983) (lf 52232775720983)) (lf 14093884496544902529118)) (node (node (lf 120409073885339) (lf 112158642372619) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104749883086422042) (lf 9150566957436944203852) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690018337) (lf 8191102050933888303130) (lf 53332690018337) (lf 53332690018337)) (lf 3195179)) (node (node (lf 123708011454621) (lf 119858981978166) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602263833815416992) (lf 7674521149379438624776) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805726941383) (lf 855785095276511268) (lf 135805726941383) (lf 135805726941383)) (lf 3342681))) (node (node (node (lf 1155211) (lf 15301927012) (lf 1155211) (lf 1155211)) (node (lf 59926403964941) (lf 8412724189696705167388) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 7453178237092054122508) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 118759604551748) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 1026920779927552054) (lf 11879456905) (lf 11879456905)) (node (lf 417811) (lf 1116992771602710582) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 6272586621870053474326) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 10478164980977407000588) (lf 1008926172627337306) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12684992669) (lf 1035953265466703958) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441489) (lf 7674701303260138422298) (lf 141302345441489) (lf 141302345441489)) (lf 3408183)) (node (node (lf 15235063971) (lf 12885606464) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 7674566185375712411656) (lf 1630279) (lf 1630279)) (node (lf 860261) (lf 828755801064947750) (lf 860261) (lf 860261)) (lf 3375461))))) (node (node (node (node (node (lf 90117) (lf 3359079) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 136352327729216) (lf 15235113123) (lf 15235113123)) (node (lf 13893165251) (lf 7010501413119470108680) (lf 13893165251) (lf 13893165251)) (node (lf 16712016103) (lf 7674638259462424887334) (lf 16712016103) (lf 16712016103))) (node (node (lf 42334217707533) (lf 16644104312) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532859376786292748) (lf 7527091331768779194412) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644900102929465414) (lf 7453205258689818394636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1728691) (lf 999907981276201030) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 100064618856502) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 9150449853951027707962) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357895706) (lf 8559982887014198624278) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326217)) (node (node (lf 88521223348365) (lf 1117012563684425818) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956087) (lf 136347898544214) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976446263456) (lf 8191291202118238208026) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3440955))) (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 125358956118106) (lf 125355399856260) (lf 125355399856260)) (node (lf 127557309087880) (lf 8781397851398063046664) (lf 127557309087880) (lf 127557309087880)) (node (lf 1941613) (lf 8191246172719034187814) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 85771235803164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 9150503889449974857772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448785) (lf 7305676342096147333132) (lf 5436448785) (lf 5436448785)) (node (lf 136356019617974) (lf 936857579513495620) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1220629) (lf 102263642112058) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 8486511182484352008250) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321693) (lf 7010555464011580047382) (lf 6510321693) (lf 6510321693)) (lf 3227925)) (node (node (lf 4228112407) (lf 1117018061242564708) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327646) (lf 1035953267077333092) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876069) (lf 972878685319921696) (lf 1876069) (lf 1876069)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 2617548809) (lf 7527046286976412385308) (lf 2617548809) (lf 2617548809)) (node (lf 14698504387) (lf 1071957875511640072) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 999900283755282474) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302667) (lf 94567328825388) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 1116987274044571692) (lf 16040468655) (lf 16040468655)) (node (lf 1728659) (lf 999876089398984716) (lf 1728659) (lf 1728659)) (lf 1040507)) (node (node (lf 819742003734659206) (lf 105561572507659) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 8486511185782886891584) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 6125039693076896153626) (lf 123710025195727) (lf 123710025195727)) (lf 3178785)) (node (node (lf 53328528777233) (lf 105564659515436) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115557171377) (lf 5682227753418909384712) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 828755800930730020) (lf 61029808136231) (lf 61029808136231)) (lf 3457359))) (node (node (node (lf 1237127) (lf 12483387450) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 8412580074508629049372) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 6272568601973985820684) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260479536) (lf 8191264192615101841456) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 3288473609) (lf 918834388870463542) (lf 3288473609) (lf 3288473609)) (node (lf 401425) (lf 1116992771199778870) (lf 401425) (lf 401425)) (node (lf 103367511432038939215151126) (lf 8191029990041315360788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249018049)) (node (node (lf 8043618172539944263818) (lf 123151745466379) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 102816351084699) (lf 1026932873683042380) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517712) (lf 7674611231267590848538) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391789)) (node (node (lf 8265006124671624773776) (lf 12214845494) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6644359235) (lf 6272586614173472079880) (lf 6644359235) (lf 6644359235)) (node (lf 9076843046387410583718) (lf 1044936279626416164) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (node (lf 3020202019) (lf 123158993305676) (lf 3020202019) (lf 3020202019)) (node (lf 14564335815) (lf 8191093033839028895752) (lf 14564335815) (lf 14564335815)) (node (lf 16040960203) (lf 855785095410728998) (lf 16040960203) (lf 16040960203))) (node (node (lf 81000833945388945089052676) (lf 1032203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 7527109346167288709164) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 7453223273088327909388) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 1071967774337515594) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422740499) (lf 102263641784378) (lf 3422740499) (lf 3422740499)) (node (lf 20669939748) (lf 8412634134196832010298) (lf 20669939748) (lf 20669939748)) (node (lf 122610245066907) (lf 6125057705276382412822) (lf 122610245066907) (lf 122610245066907)) (lf 3260685)) (node (node (lf 846764701413228692) (lf 1026943869403299936) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 69823216705567) (lf 1008926171754922074) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 8781650062872800903194) (lf 1859683) (lf 1859683)) (lf 3309887))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 3691307043) (lf 125359358771296) (lf 3691307043) (lf 3691307043)) (node (lf 1663051) (lf 7010555456314998652936) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 7969930279830390702118) (lf 7315693645) (lf 7315693645))) (node (node (lf 253969) (lf 1026906483658555399) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 8265123224305089069100) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 8560054939110678544396) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161176) (lf 8560289158177139441734) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10537312389) (lf 918839882200645643) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841255) (lf 1116994970625966138) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701915) (lf 891813891356016662) (lf 69825498701915) (lf 69825498701915)) (lf 3277079)) (node (node (lf 10805829783) (lf 1117019160754192486) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 909804098797781004) (lf 1581121) (lf 1581121)) (node (lf 13134568226422339960868) (lf 8191291205416773091360) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 1105931) (lf 10000343173) (lf 10000343173)) (node (lf 7046750217) (lf 774704906270769180) (lf 7046750217) (lf 7046750217)) (node (lf 59928820162635) (lf 7674737322161552801800) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911055) (lf 891813893100847152) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433735) (lf 1026915279751708683) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 8486340043499488362550) (lf 12819226791) (lf 12819226791)) (node (lf 1769682) (lf 8560181039900245147660) (lf 1769682) (lf 1769682)) (lf 893021)) (node (node (lf 85232590831888008332066826) (lf 1008918473160097803) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16644571321) (lf 1035933475868033088) (lf 16644571321) (lf 16644571321)) (node (lf 123160269373598) (lf 6493992588950267789338) (lf 123160269373598) (lf 123160269373598)) (lf 3326241)) (node (node (lf 10625756950164884652048) (lf 123156845821996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197695665) (lf 8190984947447971807240) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726957799) (lf 7010555471708161441828) (lf 135805726957799) (lf 135805726957799)) (lf 3260753))) (node (node (node (lf 1188959098322862084) (lf 1106006) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745452195) (lf 9150503880653881835548) (lf 11745452195) (lf 11745452195)) (node (lf 129756332400780) (lf 8191029985643268849676) (lf 129756332400780) (lf 129756332400780)) (node (lf 974947) (lf 8781650074967428808752) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 981884780365135883) (lf 5436219409) (lf 5436219409)) (node (lf 105564995961004) (lf 9150566945342316298294) (lf 105564995961004) (lf 105564995961004)) (node (lf 1549304248956297302) (lf 828759098391920660) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3195139)) (node (node (lf 18143888236557) (lf 126452897726550) (lf 18143888236557) (lf 18143888236557)) (node (lf 846779546229620890) (lf 1035947767908483158) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944727638820388896) (lf 7453277323980437848090) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522861)) (node (node (lf 2886000675) (lf 119859250413626) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 7674539163777948139528) (lf 14161633475) (lf 14161633475)) (node (lf 7047274597) (lf 8560181053094384680996) (lf 7047274597) (lf 7047274597)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 827429) (lf 13691240524) (lf 827429) (lf 827429)) (node (lf 14564253833) (lf 6494001586253917896712) (lf 14564253833) (lf 14564253833)) (node (lf 16040878251) (lf 936849888703545382) (lf 16040878251) (lf 16040878251))) (node (node (lf 95118293082253) (lf 819740903416971292) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 864785692227010604) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 7453232280287582666764) (lf 14966972615) (lf 14966972615)) (node (lf 8523800663) (lf 1071971072872398928) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 1008908580172857402) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1026922976333447226) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 8560027923010472411158) (lf 122060489244826) (lf 122060489244826)) (lf 3211535)) (node (node (lf 1302559) (lf 1117015860944044039) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 1035947769519194202) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504023779) (lf 6494001599448057430048) (lf 15504023779) (lf 15504023779)) (lf 3440961))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 126459138850916) (lf 100617059360931) (lf 100617059360931)) (node (lf 12175256455500754599946) (lf 8560081958509419560968) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941709) (lf 8560262118987189125158) (lf 1941709) (lf 1941709))) (node (node (lf 385035) (lf 1116978478823964700) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 981879285223211052) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 891813890684928012) (lf 15101206673) (lf 15101206673)) (node (lf 141303956185273) (lf 8560289163674697580624) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10256632915856606773254) (lf 981890277923356683) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 918839885556187200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701855) (lf 1071957876451164182) (lf 69825498701855) (lf 69825498701855)) (lf 3244315)) (node (node (lf 12819095707) (lf 94568469331996) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047604256) (lf 909811795379175450) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 129757741858980) (lf 6494001601647080685604) (lf 129757741858980) (lf 129757741858980)) (lf 3195211))) (node (node (node (lf 11074183301) (lf 10469212171) (lf 11074183301) (lf 11074183301)) (node (lf 7046832137) (lf 7527109337371195686940) (lf 7046832137) (lf 7046832137)) (node (lf 59928820162629) (lf 8191291192222633558024) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976913) (lf 999900284157935664) (lf 7449976913) (lf 7449976913))) (node (node (lf 1695919) (lf 1116987274916986924) (lf 1695919) (lf 1695919)) (node (lf 3288719405) (lf 8043645207327418089526) (lf 3288719405) (lf 3288719405)) (node (lf 1769620) (lf 8560199054298754662412) (lf 1769620) (lf 1769620)) (lf 1941693)) (node (node (lf 120407194837147) (lf 1035940073810214988) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751532957909034) (lf 112158642454604) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 747682205102555162) (lf 1843297) (lf 1843297)) (lf 3457321)) (node (node (lf 123705863954589) (lf 105565330604086) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933595545760) (lf 6124994647185017716744) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143526599) (lf 7969786163542802956324) (lf 131407143526599) (lf 131407143526599)) (lf 3424599))) (node (node (node (lf 221195) (lf 14630871130) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 8412697168098940895260) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 828747003226963980) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 999903583229689918) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 1008906381418037302) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1026920779055136822) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 5903651740395191353366) (lf 16711950553) (lf 16711950553)) (lf 3449251)) (node (node (lf 51129505521677) (lf 8456421387) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107357) (lf 1035951066443415638) (lf 12685107357) (lf 12685107357)) (node (lf 141302345490641) (lf 891813891624452122) (lf 141302345490641) (lf 141302345490641)) (lf 3473717)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (node (lf 1459208065340948484) (lf 6125039683181291503624) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 860263) (lf 8560289139485441769508) (lf 860263) (lf 860263)) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 15435874390) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638077577) (lf 7453232278088559411208) (lf 15638077577) (lf 15638077577)) (node (lf 130857723248810) (lf 1071957877524906022) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 112710479093893) (lf 918820090991050763) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 9150449846254446313516) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 8781397853597086302220) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 1044957171689521246) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1035930177937129530) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 8486484160886587736122) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321755) (lf 7969741119849947774998) (lf 6510321755) (lf 6510321755)) (lf 3326223)) (node (node (lf 6375612447) (lf 123153758814219) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 1026943868799320160) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892579) (lf 828759099197227040) (lf 1892579) (lf 1892579)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 15436071014) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980291) (lf 936849886690279432) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 7674638261661448142890) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 837764092583575563) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 8486529189186280128556) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 7305766414088694906892) (lf 5839151171) (lf 5839151171)) (lf 1153058410315186360)) (node (node (lf 819742003734659206) (lf 1026926274868150283) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 8265123235300205346880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364418639) (lf 7674755344256643710998) (lf 69825364418639) (lf 69825364418639)) (lf 3440925)) (node (node (lf 14966841503) (lf 125354795368476) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389089) (lf 909820591472197674) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616103) (lf 7969741127546529169444) (lf 61029942616103) (lf 61029942616103)) (lf 3391821))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 8412553052910864777244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947140) (lf 8560289124092278980616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449747505) (lf 7674701315354766327856) (lf 7449747505) (lf 7449747505))) (node (node (lf 2214731789) (lf 837769590141796363) (lf 2214731789) (lf 2214731789)) (node (lf 4362477613) (lf 864791192469504054) (lf 4362477613) (lf 4362477613)) (node (lf 48934106488855) (lf 8781650055176219508748) (lf 48934106488855) (lf 48934106488855)) (lf 14093884496544902529086)) (node (node (lf 120407194820755) (lf 119855827861590) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124557991190806554) (lf 8412724216084984234060) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332689952801) (lf 6494019610548032061466) (lf 53332689952801) (lf 53332689952801)) (lf 3244331)) (node (node (lf 123708011454609) (lf 123157516910646) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 8191029983444245594120) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 891813892295540772) (lf 131407143297191) (lf 131407143297191)) (lf 3359067))) (node (node (node (lf 1269899) (lf 15301959780) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 8486511165991677591580) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 8191048000041778364428) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 122058139484228) (lf 2023635) (lf 2023635))) (node (node (lf 14026940553) (lf 1035927978913873974) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 864793388808405050) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189211) (lf 828747003898052630) (lf 52233044189211) (lf 52233044189211)) (lf 3178761)) (node (node (lf 88521223397525) (lf 1026940568519524363) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 1117018059967332438) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 8191210137324945391642) (lf 123709622460577) (lf 123709622460577)) (lf 3424567)) (node (node (lf 11476983971) (lf 119859653066816) (lf 11476983971) (lf 11476983971)) (node (lf 47834057990211) (lf 6125057697579801018376) (lf 47834057990211) (lf 47834057990211)) (node (lf 8121032805) (lf 7453250308979743342630) (lf 8121032805) (lf 8121032805)) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 12885934144) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 7305649318299359805448) (lf 15503777987) (lf 15503777987)) (node (lf 16712016101) (lf 7969786164642314584102) (lf 16712016101) (lf 16712016101))) (node (node (lf 42333143932933) (lf 16643981323) (lf 42333143932933) (lf 42333143932933)) (node (lf 11068532857727317475340) (lf 8043600165833586163756) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448523) (lf 8191075021639542636556) (lf 14027448523) (lf 14027448523)) (node (lf 135255098540210) (lf 1044943977549987910) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1543675923) (lf 100064014286859) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 918836584336949306) (lf 12282388627) (lf 12282388627)) (node (lf 104576584816600607743361050) (lf 6125039690877872898070) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178765)) (node (node (lf 103914654638221) (lf 119855828156506) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823350956079) (lf 8412724223781565628506) (lf 69823350956079) (lf 69823350956079)) (node (lf 1153045214564909216) (lf 8560226083593100328986) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3473723))) (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 126458467762266) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127557845958792) (lf 7305676339897124077576) (lf 127557845958792) (lf 127557845958792)) (node (lf 893029) (lf 8560181054193896308774) (lf 893029) (lf 893029))) (node (node (lf 7527046280383705464964) (lf 981870486713761803) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 918828890439909420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632502292496) (lf 7453250294686092181516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2039929) (lf 7674755370644922777670) (lf 2039929) (lf 2039929))) (node (node (lf 1946329107) (lf 102263037575179) (lf 1946329107) (lf 1946329107)) (node (lf 105015777091735) (lf 8486529196882861523002) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241755165) (lf 8191147084731138834454) (lf 6241755165) (lf 6241755165)) (lf 3162391)) (node (node (lf 6375596055) (lf 125353386295396) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299262110) (lf 1117018060370149476) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139018789) (lf 999900283084193824) (lf 57731139018789) (lf 57731139018789)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 7046750245) (lf 8043555121041219354652) (lf 7046750245) (lf 7046750245)) (node (lf 8043708269824413548682) (lf 7305766411889671651336) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735119) (lf 1044936280029069354) (lf 8523735119) (lf 8523735119))) (node (node (lf 1433739) (lf 981879282806915083) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 837769592020877366) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 7453376395475658784780) (lf 14698569923) (lf 14698569923)) (lf 1007707)) (node (node (lf 1269787) (lf 112155958018059) (lf 1269787) (lf 1269787)) (node (lf 136352328261814) (lf 1008911878103760960) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195679) (lf 6272613645666841002010) (lf 123710025195679) (lf 123710025195679)) (lf 3211553)) (node (node (lf 53330676293661) (lf 112161729380396) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171361) (lf 6124949611188743929864) (lf 106115557171361) (lf 106115557171361)) (node (lf 108203214782563847118798886) (lf 7010528450110397169700) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178833))) (node (node (node (lf 1368199) (lf 12886007872) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 8043699236229295472668) (lf 102815948431523) (lf 102815948431523)) (node (lf 129756332400842) (lf 7010438364923710062604) (lf 129756332400842) (lf 129756332400842)) (node (lf 1657385142991847472) (lf 8191291214212866113584) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 5435957257) (lf 100064618528822) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 100064014549046) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038389123694614) (lf 6125012668180596998164) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17248821441)) (node (node (lf 8043618172539877081226) (lf 123154631229526) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844221098) (lf 9150621000632472748108) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12986944728738600517664) (lf 8191120065332397817882) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3440941)) (node (node (lf 1008911880453079184) (lf 105565599039546) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624729795) (lf 7010456377123196321800) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 1071957877390688292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539291)))) (node (node (node (node (lf 548875) (lf 3408241) (lf 548875) (lf 548875)) (node (lf 6778298403) (lf 125358016593996) (lf 6778298403) (lf 6778298403)) (node (lf 15638077639) (lf 8560027915313891016712) (lf 15638077639) (lf 15638077639)) (node (lf 16040960171) (lf 101166210383910) (lf 16040960171) (lf 16040960171))) (node (node (lf 81000834017446539126980612) (lf 1138814) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 8043618180232095678508) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 6272640659568023879692) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 972891881070067792) (lf 8121147479) (lf 8121147479))) (node (node (lf 82814444134824463330082835) (lf 102260353220619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 20669939732) (lf 8486421110491804434490) (lf 20669939732) (lf 20669939732)) (node (lf 122610245001371) (lf 6272631657866327261206) (lf 122610245001371) (lf 122610245001371)) (lf 3293453)) (node (node (lf 846764701413228684) (lf 1026943867054456843) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96111964126363120197550110) (lf 8486529214475047567450) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 6125057710773940551712) (lf 6913040483) (lf 6913040483)) (lf 3350935))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 126458870415456) (lf 6912598055) (lf 6912598055)) (node (lf 43435877294147) (lf 7305703361494888349704) (lf 43435877294147) (lf 43435877294147)) (node (lf 7315693613) (lf 8191291208715307974694) (lf 7315693613) (lf 7315693613))) (node (node (lf 385041) (lf 1026906483658555403) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 8412697176895033917484) (lf 3288719399) (lf 3288719399)) (node (lf 15101206733) (lf 8781415867995595816972) (lf 15101206733) (lf 15101206733)) (node (lf 206716307046488) (lf 8781650087062056714310) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 85771907383428) (lf 105562176667712) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015642841239) (lf 8265060184905422045248) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701911) (lf 936849887629803542) (lf 69825498701911) (lf 69825498701911)) (lf 3326231)) (node (node (lf 12819112095) (lf 126452897923174) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 101165137092630) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307766132901) (lf 8191327234213792120864) (lf 130307766132901) (lf 130307766132901)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 100064618266635) (lf 11074084997) (lf 11074084997)) (node (lf 3288637449) (lf 8043600157037493141532) (lf 3288637449) (lf 3288637449)) (node (lf 44535388921869) (lf 8191246156226359771144) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 909828291610361904) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695879) (lf 1026915282369413164) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 9150422830154240180278) (lf 16040452263) (lf 16040452263)) (node (lf 14497235092) (lf 8781541968785162420236) (lf 14497235092) (lf 14497235092)) (lf 208915397443676)) (node (node (lf 85232590957989897410068490) (lf 1008918476045942860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 1116998269160849472) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 828752501724708890) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260711)) (node (node (lf 87046201075363972919820304) (lf 125355869110316) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197695649) (lf 828743704423596040) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777095) (lf 7305703376888051138596) (lf 131407277777095) (lf 131407277777095)) (lf 3342673))) (node (node (node (lf 79174032212100) (lf 1138774) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550791339) (lf 981870486714236956) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 8781325796003048243212) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 891817192172601406) (lf 974899) (lf 974899))) (node (node (lf 82209907429036952849055752) (lf 981884783653765174) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 97318457409680) (lf 8412724203990356328502) (lf 97318457409680) (lf 97318457409680)) (node (lf 189122443157590) (lf 936849887495585812) (lf 189122443157590) (lf 189122443157590)) (lf 3227907)) (node (node (lf 15944730714125) (lf 126453166162006) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 1117012562409111638) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025179345) (lf 7674638252865355120666) (lf 123710025179345) (lf 123710025179345)) (lf 3375413)) (node (node (lf 3422871587) (lf 123157785346106) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 8191047997842755108872) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 8191291207615796346916) (lf 66527500755045) (lf 66527500755045)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 3020201989) (lf 14630469718) (lf 3020201989) (lf 3020201989)) (node (lf 15637995657) (lf 828753600028393480) (lf 15637995657) (lf 15637995657)) (node (lf 16040681643) (lf 972878685722574886) (lf 16040681643) (lf 16040681643))) (node (node (lf 112710479126669) (lf 837755296490422283) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 8043645201829859950636) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 7674593209172499939340) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 999917876880851032) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 1008908580441292858) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 102263037804602) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489179290) (lf 6494001593950499291158) (lf 122060489179290) (lf 122060489179290)) (lf 3244303)) (node (node (lf 2214846491) (lf 1117015861950873696) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405471) (lf 1117012562812010586) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876195) (lf 828753601639006240) (lf 1876195) (lf 1876195)) (lf 3473729))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 136354743648356) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 8781442887394336833544) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941677) (lf 8560289140584953397286) (lf 1941677) (lf 1941677))) (node (node (lf 647199) (lf 85770967695388) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 8412724198492798189612) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 936849886958714892) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956054201) (lf 8560289168072744091736) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10256777031044682629126) (lf 981890281211904064) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925158) (lf 981890277923536960) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451415) (lf 8191210135125922136086) (lf 69825364451415) (lf 69825364451415)) (lf 3277083)) (node (node (lf 14966579355) (lf 102265050841116) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 1044925281758674980) (lf 175926222913568) (lf 175926222913568)) (node (lf 129757943210148) (lf 828753601907441700) (lf 129757943210148) (lf 129757943210148)) (lf 3244363))) (node (node (node (lf 738671712145571973) (lf 10470121500) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1333122667527847972) (lf 837755298369716252) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 44535388872717) (lf 8560226073697495678984) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976881) (lf 1044936280431722544) (lf 7449976881) (lf 7449976881))) (node (node (lf 7600842271574581133446) (lf 94567060717612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416622125) (lf 8412580088802280210486) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106587207) (lf 8781559983183671934988) (lf 48934106587207) (lf 48934106587207)) (lf 17181802684)) (node (node (lf 102814874558611) (lf 1117004865827602443) (lf 102814874558611) (lf 102814874558611)) (node (lf 11585104751532957909018) (lf 8265123241897275113548) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690051153) (lf 7674593216869081333786) (lf 53332690051153) (lf 53332690051153)) (lf 3522857)) (node (node (lf 106113677893777) (lf 112162400469046) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595480224) (lf 6493929528659879837704) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526567) (lf 8191147092427720228900) (lf 131407143526567) (lf 131407143526567)) (lf 3178841))) (node (node (node (lf 352267) (lf 15033171979) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 8486484144393913319452) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 7010456379322219577356) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 1071961177267748926) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 1026920777309929479) (lf 14026940557) (lf 14026940557)) (node (lf 450611) (lf 9150620988537844842550) (lf 450611) (lf 450611)) (node (lf 2040025) (lf 6051225692985136201750) (lf 2040025) (lf 2040025)) (lf 3482023)) (node (node (lf 51129237020685) (lf 9329164374) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559213) (lf 1117015860944044118) (lf 12953559213) (lf 12953559213)) (node (lf 123710025113761) (lf 936849887898239002) (lf 123710025113761) (lf 123710025113761)) (lf 3522869)) (node (node (lf 11476967587) (lf 12483280954) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512599404548) (lf 6493974564656153624584) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8121032807) (lf 8781650068370359042084) (lf 8121032807) (lf 8121032807)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 94569074278532) (lf 16643981398) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638143113) (lf 7674593206973476683784) (lf 15638143113) (lf 15638143113)) (node (lf 130857723052202) (lf 936839987327434790) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 112711552835717) (lf 918820095219302428) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 864785694911365164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465229) (lf 6494019602851450667020) (lf 5436465229) (lf 5436465229)) (node (lf 16712130791) (lf 1071978769453793374) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1035930178205564986) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 9150566947541339553850) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869901) (lf 8191102048734865047574) (lf 6241869901) (lf 6241869901)) (lf 3457297)) (node (node (lf 2080595991) (lf 123154631475296) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 1035951068054077536) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007331) (lf 855785095008075808) (lf 15504007331) (lf 15504007331)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 16644030584) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698520779) (lf 972878683709308936) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 891813892698193962) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 837764098019508268) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 9150611975841031946284) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 7453340366678639755276) (lf 5839151123) (lf 5839151123)) (lf 1153058410315055288)) (node (node (lf 86871553228934) (lf 1026926277485690944) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076653868811560468630) (lf 8412697187890150195264) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364418591) (lf 8191291199919214952470) (lf 69825364418591) (lf 69825364418591)) (lf 3473693)) (node (node (lf 1318945) (lf 126454307012636) (lf 1318945) (lf 1318945)) (node (lf 141300197744825) (lf 101166881923120) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731273252903) (lf 8560036937906308562980) (lf 57731273252903) (lf 57731273252903)) (lf 3457357))) (node (node (node (lf 319495) (lf 12214951990) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 8486340029205837201436) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939109294114947084) (lf 8781650052977196253192) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315726417) (lf 999895880608284720) (lf 7315726417) (lf 7315726417))) (node (node (lf 3288473613) (lf 837769595577647158) (lf 3288473613) (lf 3288473613)) (node (lf 401453) (lf 8043699250522946633782) (lf 401453) (lf 401453)) (node (lf 47834326425623) (lf 8781695091172493295628) (lf 47834326425623) (lf 47834326425623)) (lf 14093884496544902398014)) (node (node (lf 120409073868947) (lf 119852807929867) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 9150593979034708475980) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555800657) (lf 828755800259641370) (lf 53332555800657) (lf 53332555800657)) (lf 3260715)) (node (node (lf 864779649745649808) (lf 125356540198966) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4765294659) (lf 5903651732698609958920) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 936849888569327652) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391835))) (node (node (node (lf 1400971) (lf 15436144742) (lf 1400971) (lf 1400971)) (node (lf 11068262641749675245580) (lf 9150593952646429409308) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989319) (lf 8781343810401557757964) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 909835988728627270) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 1035927979182309430) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 8043645209526441345082) (lf 3959840803) (lf 3959840803)) (node (lf 52232909840411) (lf 7010456384819777716246) (lf 52232909840411) (lf 52232909840411)) (lf 3211529)) (node (node (lf 88521223397517) (lf 1026940571136852058) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244535) (lf 125352782102614) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345441441) (lf 7674737332057157451802) (lf 141302345441441) (lf 141302345441441)) (lf 3522871)) (node (node (lf 12013854883) (lf 123158187999296) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512300269574) (lf 6272631650169745866760) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 991337) (lf 7674611237864660615206) (lf 991337) (lf 991337)) (lf 3424613))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 13690912844) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 7674584199774221926408) (lf 15503843527) (lf 15503843527)) (node (lf 136355080093924) (lf 8560081975002093977638) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42334217805837) (lf 16644137080) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786243596) (lf 8412535047308448284716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448519) (lf 6272631652368769122316) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 1071965575314260038) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 864793387331960843) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 8043699252721969889338) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825607806998102042) (lf 828750302432985110) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195149)) (node (node (lf 103914386137229) (lf 119855223881739) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956063) (lf 8486511200076538052698) (lf 69823350956063) (lf 69823350956063)) (node (lf 1153045214564843680) (lf 8781587012478017601562) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3506491))) (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 125355869642884) (lf 136354072559706) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044953874766020744) (lf 7453250292487068925960) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 893005) (lf 7674755353052736733222) (lf 893005) (lf 893005))) (node (node (lf 7527046286980976582794) (lf 981870490002604060) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 981879282807259180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448525) (lf 7969759128750899150860) (lf 14027448525) (lf 14027448525)) (node (lf 1693419988264484952) (lf 8191291226307494019142) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1243008891726479364) (lf 102263910547514) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107859607) (lf 1026922978078392378) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 8781442895090918227990) (lf 1826911) (lf 1826911)) (lf 3211543)) (node (node (lf 6375858207) (lf 125352782102539) (lf 6375858207) (lf 6375858207)) (node (lf 864796144030826654) (lf 1117019159881777254) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13134568226422340206628) (lf 7969903254934091546656) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 3288653833) (lf 8264916049926136627228) (lf 3288653833) (lf 3288653833)) (node (lf 1679437) (lf 999873890375729160) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 855785096081817648) (lf 8523735087) (lf 8523735087))) (node (node (lf 1695883) (lf 1008900883591462956) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 8043618185729653817398) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 7674737324360576057356) (lf 14698569875) (lf 14698569875)) (lf 1007675)) (node (node (lf 50031738724379) (lf 981896874993221643) (lf 50031738724379) (lf 50031738724379)) (node (lf 16644513974) (lf 8486529200181396406336) (lf 16644513974) (lf 16644513974)) (node (lf 123160269373646) (lf 828750302701420570) (lf 123160269373646) (lf 123160269373646)) (lf 3244321)) (node (node (lf 53330676293649) (lf 11543429164) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557105825) (lf 6272523563778688778248) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214755541699262988326) (lf 7453250307880231714852) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3211601))) (node (node (node (lf 1630343) (lf 12885426187) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 8265060165114212745244) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027697804) (lf 7453160222693544607756) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1657384043480219696) (lf 8781623053369664536624) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 3288604689) (lf 100064886964278) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 8265123229802647207990) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 828753600833699860) (lf 1777753) (lf 1777753)) (lf 141303889002688)) (node (node (lf 1286173) (lf 125351037157387) (lf 1286173) (lf 1286173)) (node (lf 855787295844221082) (lf 1035940072937799756) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12986944728738600452128) (lf 828759098794573850) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3457325)) (node (node (lf 1008911880453062800) (lf 112162668904506) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161600707) (lf 7305604282303086018568) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 999889283538518052) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162463)))) (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (node (lf 368677) (lf 126457528238156) (lf 368677) (lf 368677)) (node (lf 14027382921) (lf 8781388844198808289288) (lf 14027382921) (lf 14027382921)) (node (lf 15906463915) (lf 891813892429758502) (lf 15906463915) (lf 15906463915))) (node (node (lf 81000834017453136398098442) (lf 774704900767711243) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739125901) (lf 8412553061706957799468) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 828753600296828940) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 999913478834339920) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 981886979388424203) (lf 10134659219) (lf 10134659219)) (node (lf 169328146415636) (lf 918836587021303866) (lf 169328146415636) (lf 169328146415636)) (node (lf 120410684874907) (lf 6493992586751244533782) (lf 120410684874907) (lf 120410684874907)) (lf 3326221)) (node (node (lf 846763051944411276) (lf 1035951068658057312) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96114251522628260181950494) (lf 9150612001129799385178) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6778806339) (lf 6493992592248802672672) (lf 6778806339) (lf 6778806339)) (lf 3375425))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 6912663591) (lf 136354475212896) (lf 6912663591) (lf 6912663591)) (node (lf 99739700883462732043010058) (lf 7674638242969750470664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 8560226090190170095654) (lf 7315497005) (lf 7315497005))) (node (node (lf 90119) (lf 1026906486276390940) (lf 90119) (lf 90119)) (node (lf 4228259887) (lf 8486484153190006341676) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 7453277316283856453644) (lf 14027432081) (lf 14027432081)) (node (lf 136905775456441) (lf 8781695123058330501190) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 105558888153099) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 8412634137495366893632) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690001951) (lf 972878684648833046) (lf 53332690001951) (lf 53332690001951)) (lf 3162395)) (node (node (lf 14966595743) (lf 126453166358630) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028272) (lf 765696607303057434) (lf 175926223028272) (lf 175926223028272)) (node (lf 129757943210210) (lf 8560289137286418513952) (lf 129757943210210) (lf 129757943210210)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 123154362793995) (lf 10000375941) (lf 10000375941)) (node (lf 7046832165) (lf 8264961085922410414108) (lf 7046832165) (lf 7046832165)) (node (lf 42336231399437) (lf 7674755336560062316552) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 936849889374634032) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 1035922481624170540) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 837769594705231926) (lf 16040583343) (lf 16040583343)) (node (lf 14497235092) (lf 7969903243938975268876) (lf 14497235092) (lf 14497235092)) (lf 2105581)) (node (node (lf 87421711769747) (lf 1026932871938015243) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576115739) (lf 1008918473160179788) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269275294) (lf 6272640667264605274138) (lf 123160269275294) (lf 123160269275294)) (lf 3309863)) (node (node (lf 10625756967207516225552) (lf 136350985551916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197630113) (lf 5682272789415183171592) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777063) (lf 7453277329477995986980) (lf 131407277777063) (lf 131407277777063)) (lf 3359063))) (node (node (node (lf 1138699) (lf 14630469639) (lf 1138699) (lf 1138699)) (node (lf 12550758563) (lf 1026906483659030556) (lf 12550758563) (lf 12550758563)) (node (lf 5436465227) (lf 6125012663782550487052) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 936853188446388286) (lf 1007715) (lf 1007715))) (node (node (lf 9731940489) (lf 1008906381149601846) (lf 9731940489) (lf 9731940489)) (node (lf 105564995960976) (lf 8486511180285328752694) (lf 105564995960976) (lf 105564995960976)) (node (lf 189124053770326) (lf 8191246162823429537812) (lf 189124053770326) (lf 189124053770326)) (lf 3318163)) (node (node (lf 18143888187405) (lf 136348502523990) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559227) (lf 119855223881814) (lf 12953559227) (lf 12953559227)) (node (lf 141302345490649) (lf 8781442897289941483546) (lf 141302345490649) (lf 141302345490649)) (lf 3391797)) (node (node (lf 6644097059) (lf 125356808634426) (lf 6644097059) (lf 6644097059)) (node (lf 1017928978064261315) (lf 8781343808202534502408) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 7047274597) (lf 8560226089090658467876) (lf 7047274597) (lf 7047274597)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 6778363941) (lf 15033172054) (lf 6778363941) (lf 6778363941)) (node (lf 15638143185) (lf 7010510420318724866056) (lf 15638143185) (lf 15638143185)) (node (lf 15235375275) (lf 999900283486847014) (lf 15235375275) (lf 15235375275))) (node (node (lf 112711552868493) (lf 837755301926486044) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 8412580083304722071596) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 8191102043237306908684) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 1044953873154637912) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 1026922976333217803) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 8265123232001670463546) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410617757850) (lf 828753600967917590) (lf 120410617757850) (lf 120410617757850)) (lf 3260687)) (node (node (lf 2214846487) (lf 1117015860944044043) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 8486529217773582450784) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789635) (lf 7674593220167616217120) (lf 15369789635) (lf 15369789635)) (lf 3506497))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 15301853284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893214411) (lf 855785093397463048) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 8781650069469870669862) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 85770362912779) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 9150593961442522431532) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 999900281742016524) (lf 1728595) (lf 1728595)) (node (lf 136904835801273) (lf 8781695136252470034526) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777044239291965446) (lf 1008911878707740736) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925142) (lf 1026926274868330560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909938719) (lf 7674737329858134196246) (lf 52232909938719) (lf 52232909938719)) (lf 3293467)) (node (node (lf 12819095703) (lf 10469687324) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421881) (lf 101166210834470) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892455) (lf 7305658340891777351716) (lf 1892455) (lf 1892455)) (lf 3342667))) (node (node (node (lf 1105927) (lf 11543085067) (lf 1105927) (lf 1105927)) (node (lf 1333122667527831560) (lf 8043618171436002656284) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 51132727140365) (lf 8781587002582412951560) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449944145) (lf 1071957878195994672) (lf 7449944145) (lf 7449944145))) (node (node (lf 1187857) (lf 94566456066059) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 8486367065097252634678) (lf 4362477615) (lf 4362477615)) (node (lf 52232775721031) (lf 8191291194421656813580) (lf 52232775721031) (lf 52232775721031)) (lf 69826438225983)) (node (node (lf 120407060603027) (lf 1117004867103031372) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751532957843482) (lf 8412697194487219961932) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690018385) (lf 7969741122048971030554) (lf 53332690018385) (lf 53332690018385)) (lf 3162411)) (node (node (lf 123705863938193) (lf 12214517814) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933327044768) (lf 828744803935240200) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 127008828350631) (lf 8560081973902582349860) (lf 127008828350631) (lf 127008828350631)) (lf 3277145))) (node (node (node (lf 614411) (lf 15033524320) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 9150566931048665137180) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 7305604284502109274124) (lf 5302214727) (lf 5302214727)) (node (lf 13651140118577370775602) (lf 108863999754308) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10805715081) (lf 1026920777309929483) (lf 10805715081) (lf 10805715081)) (node (lf 483379) (lf 1035927978309894198) (lf 483379) (lf 483379)) (node (lf 16711950553) (lf 6125012669280108625942) (lf 16711950553) (lf 16711950553)) (lf 3547567)) (node (node (lf 10478164982626875817996) (lf 1008926169741606923) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953559197) (lf 123153758814294) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490593) (lf 999900282681540634) (lf 141302345490593) (lf 141302345490593)) (lf 3359031)) (node (node (lf 12013838499) (lf 112163071557696) (lf 12013838499) (lf 12013838499)) (node (lf 1459221259950268420) (lf 828750301493461000) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 8121032805) (lf 8781695104366632828964) (lf 8121032805) (lf 8121032805)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 125355869642914) (lf 1032278) (lf 125355869642914) (lf 125355869642914)) (node (lf 127557846040774) (lf 7969741112153366380552) (lf 127557846040774) (lf 127557846040774)) (node (lf 129757540335786) (lf 999890383050145830) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 112711552966797) (lf 85770967367708) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 8043699245025388494892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223439) (lf 828755799320117260) (lf 6510223439) (lf 6510223439)) (node (lf 16712130743) (lf 1071984267011932264) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 1116994970222805003) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 981886981804605498) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 8560036930209727168534) (lf 6241869853) (lf 6241869853)) (lf 3424531)) (node (node (lf 4228112411) (lf 1035953267949748324) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 1117015861346893920) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859779) (lf 891813892027105312) (lf 1859779) (lf 1859779)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 6862963500321660567580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198019) (lf 999900281473581064) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 909828291207708714) (lf 8523735143) (lf 8523735143))) (node (node (lf 1433745) (lf 864785690750451723) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 1026915281496997932) (lf 11879702695) (lf 11879702695)) (node (lf 1794259) (lf 8191210129628363997196) (lf 1794259) (lf 1794259)) (lf 1121531562716496056)) (node (node (lf 100065692762246) (lf 1035933476740448320) (lf 100065692762246) (lf 100065692762246)) (node (lf 136902151184567) (lf 8486484164185122619456) (lf 136902151184567) (lf 136902151184567)) (node (lf 105784551419033653416149022) (lf 8191327228716233981974) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490077)) (node (node (lf 35736342749213) (lf 136349911810076) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691323553) (lf 118759604838488) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365639) (lf 8781397866791225835556) (lf 61029808365639) (lf 61029808365639)) (lf 3490125))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (node (lf 10994520702000933650442) (lf 8043645193033766928412) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100344827939109294114897932) (lf 8781695088973470040072) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047094321) (lf 8191246178216592326704) (lf 7047094321) (lf 7047094321))) (node (node (lf 5435957261) (lf 864791193073483830) (lf 5435957261) (lf 5435957261)) (node (lf 4362477613) (lf 8412634131997808754742) (lf 4362477613) (lf 4362477613)) (node (lf 52232641372183) (lf 5682272796012252938260) (lf 52232641372183) (lf 52232641372183)) (lf 14093884496544365527102)) (node (node (lf 6862900449933387776138) (lf 119856096297046) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 8486529206778466173004) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555735073) (lf 7010528444612839030810) (lf 53332555735073) (lf 53332555735073)) (lf 3309867)) (node (node (lf 1008894837821505680) (lf 126456051843126) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033730115) (lf 6051225685288554807304) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 972878685588357156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440987))) (node (node (node (lf 1663115) (lf 15435874315) (lf 1663115) (lf 1663115)) (node (lf 11068532859376786292772) (lf 1026906485403975708) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 6272613637970259607564) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 936857586492899398) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 1116992771199516683) (lf 14027071633) (lf 14027071633)) (node (lf 3959840787) (lf 8412580091001303466042) (lf 3959840787) (lf 3959840787)) (node (lf 104576584825608357357961290) (lf 7674539171474529533974) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227913)) (node (node (lf 86322065875085) (lf 1117012562409111559) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244527) (lf 1117019159478976598) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345375905) (lf 8191246166121964421146) (lf 141302345375905) (lf 141302345375905)) (lf 3359035)) (node (node (lf 15235080355) (lf 125357211287616) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 6493992579054663139336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835916005) (lf 828759099599880230) (lf 136904835916005) (lf 136904835916005)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p29213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c403c80a30142077c0ee863b0532152a0a6c07302994086027812ca03f06bc2b881de8813019c2044735835e15420a6c14d0e6a097a3f5c5710f1706bc2a7475d9e0e153a39ac75d0e690f5e3f5878a87a30f5c36883d08f6f1e343db472f90561cba113c2270461407607982eea03706ac06a4f19817a03042a847598eb2097a38bc04d1e3102de38b80b68e9b0124030874ca033040424480d49f3f3e7c0465017875a07227c7c7a50df51ece41687b28f5301f415e80d48e2b02dc7c781348e2302dc38887151056206c37d87a900d6001c1fe501581e6019415f80d49f5f067c0398faea027030406982eca02312242a84faf82120c547d7500f806e0232806c0c105dd402e02c83fe8e371c6c05b500980b204d2803c0bd019e0bb2802c6ff0f91400e38880b6a003014c0964fff80b200f40354f81816e3e040e747298e521cca7c2c013016e3e14375475f8fd61d7a7fec10f1ff504fe031813e9ff7018c0dc813c9feb018c0878ff48f43206c3d04ff983ea0a8a7fbc0631feb06ac09e47af8f1a1eba7cfcf9f016d3fce028828d1fe307d410e47138e2602da7c3c351016e3e1c0a44fef81e60ba27f6c05901b202240358feb8dfe1c227f4c51b097214a42804fe78a522e6a7bac0651ee93f960d982c107493f6e0678fda84b701d412d4fe385b60ed27f0c381075d3f7e14f82a501e63f4a3c0c8330f013f7639487468ebb20243ae4fdb817a0bba7b4c06100963da278bc06100963c5a7ecc0f31f993f5e07e82ee9fab1f343c6870e8e1b1d7c3f5870c9fa70afc1774fa580f203cc1488fa49fa320843c94fcf8aa6151a7e6c29105d93f2e3548fc98d9a207c41988309f8f1dcc3a9c8130ea53f1605e80c900d93f0e031810f027d3dd615f8f748fe31fc42b24fc18d121aa27dfc8410fbb20cc3ee4fbd8bfe16c27ddc2e1075d208641188208e331c6405b4f4f85ee0c323bfcf4f0efd1b76349852d0db93ee617b830a9f6f17b476d4f8b81e23e2a41ec83f107a3d6a7dac48b01a93e760778f9c9eef02f40618f769ef7018c0db8f7a9f5b0bdc7d64fb384ba1d6605b8f850eb11d5e41587569f631d1c37fc81b0dfd050603181409f5f016c05b8f8f02713eb61858f4106a93eae41f877e9f530c2c7d3cf590d511c1e41687068df31be436e474f8cee1d3c3fc4fa580a202827d1c82d0eb13e860ca816b016e022c7cfc71110561c127cec07900920282378c7af016e1bc438d4f9b8e2a02da7ccc0b707fe1c547cbc81b0f513e560c181dc9f2704247c6406d809601b27c8c07f090a03527c6cf8d016d1ca640d87289f1f1ca440d87149f1b1c5c78181329f1701e40c18f768e4b20ac3924f79816e3de437d4f8990121cd2398c82d0e611e9641587a49f0f1cc47c2c82d0e253e0e3a181ca9f033de43a1416380f6058a3a6c0ef00d904ee087813a8e571cac404874c9eff1c9441586fa9efb20b4390474f907e205a377c6ef0e9d3dee192813a844f1d3c05b86ef0e31087e10f801b044d059603d811702c93de641587109eef013c0504f7583e608da7b9c065059607cc11c4f71908a204633186f58dea20427b7cec90d4d3db600e803104393dae36d86f9907a1be4417c82f0d993da607b806c9ecf126c2324f6580f60592765c4930aa10e8e3448eca87430e8c06783a08efb03441d246f78dee1df27a0cf410efd3d8e0fe81ff0d093d8627a8f5f8c061ae27aec09508d53d6e3448f449e6f3cdc3bf4f59903e1dbe419876e9eaf12fc26546f390421bcc3c983ae9eab0b441d74f47897e13322b3c6cd0ace3d1c4184f538d3e1b8c19f86bc9ea33bec0194f4f8df21e3a7a6c6950db93d2e3c78777907e1dda7a4c0d30a9d3d1e41987ee9e8b1b0c36e47718ee20ec437987929e8720f47a0c83f0ed93cfe1868efd8d9a3bf43b84819903219da3edc7db107e1ce279ec05304413cee3f187f70f0d3ce641f87da9e6f20fc40e4f3583b21622799c6770fbe208c40c47cf907e1f3a798c8230ee13cbe16382709e5b18dc2324f2b89e61b8435c4f298c663c9e21e84649e4b1b0c36c8661107a20fc4054f238d4e3c862b187f19042208c3f84f1f8d2a0e0c18b4f1d83ee07d41b54f1b89263bda78cc0611e2f03e40364f15822604b2775c3e51dd52d962f585f716c93c4e37086c09e2304b401682229e1f0dc41b54f0d817a03042a44f0b892606e42a44f0986ea1b52783c0c101a2077a782c7ab1e0720243954f01818e03340194eff8d9a1ff477ec82310693bee0fb81f90d093be603386b90d3a1022677c49701a9338e6788ce309b633ba77bc1af0a913bd634e86be9de703dc3f3c06100d9079e41587e683c3079c05e81e09de313dc3604eef894a1e9441587c49ddb0b0c3274eeb80fe1234222457f8afe1b52774c5730da9152e37286d48a8f152c06885469dcf06bc2ba84890a993b9636683af106220cc3c84ee386f21b52770c3770da93b7e27f86cd0fb620fc4174edd83f609c276dc6a90b4e3b6640f87fb90661fea76bc27f1dab1b343b38813106d3b4e31d86d49da31a0c33d81b103660cda767c51b0a013b3625584b301a93b2e35486db1d932074763c83f10793b1608f81609d871a3c3554ec18982130c0194ebf8c520b7c3334ebd83f60b1411f4ebb8a361b1429484b909fd116e313852108b53ae616f862904fd) (ReplayFast.packedGroup 6 0x1a24882c5fd0d51440e17a83830631440687b90ff8f063cc47a750fd84d23c3a87dc09708cd43e62ca8618a1ef01cc03a90be87a707641e950f5887a1442879c7ef0ac543c60ac8512a1df195c36c50ed8a56140a875c67506b143a634486aaa1cf0b1c1d250e58f3e1f1a871c4a10c4e1172870c12b09a1437e2cc8597006542de29190b6a1bb12fc28850db82b2436625f8512a1af075c0e980d4a1ab0b7c14150d386e21b52868c7c10ed60a12867c5f70d4d4336134861aa1971b3433486aaa193083c14250c7905e0bdc7d58358a18b0dbc36a50c39f921a9a860c26906c91f863de87e0a17f0bdc1ac50b980ee01c485c50bd84220a1285dcfc90d5542e6250845ca16f01cc03890b5838a05da859cfe90fbe2084355435b85f60e241ad50b180f203c406a50af8032087282ec6d308c935ee0e4905d011134d602982229a0334040ce8d349a03340467e81a51af534060d1819f034e340269ac1a1033e34d2856c16f011142ae2cd8618a15300f41ff8f8f9f1e01aa853c049014542960d8811702bd428e31d8468a143142c762509f8182166c821509d811241740e5470d856607ac386505781be010c22a808c9f2b18c482b416382be058c08f8510852f03f414b8f94a13706dc09e502b8b4240aa84cc4f90a91425e244854ea12b00bc08981150812174e2e985d90d09424e27c8550878f12fc28b42979f160a5c1e34f8789ee0d2a1f4c3e907ce1a1214acf8b03060a5c14a475980ea0ad47c3457f80ea0ad41a88758852b0a542bf83c703c1424684883c7879e0f1c36a5091830a15fc17782f101a6027c25a5037852e40da847cef30356006409e508d82020bba845c16b0391422623987b0a10f018c0db80d4a10b00b409643c387861b52841c03708aa4206035907f9fd6022a83ec1b9028541ee319861ea0f300643f350778b2a16ba836c3a5074e0dcc836507585860ba2839c2c305d9406e031901aa0e30d4415a872f0eae41c4007825ea0e30d440cf8148a0df0e9c836c30106d541ae16082ee872b0e5406a5019858206ec80c5069837633ba833c64f20cb166c30f50638ac21292830c3dd07f9417e31a82a4a06306dc0319030a0bb1c1c3a2505b892e410a82cc493081133be1678ceea0af165430f50558b36178a829cfb103953fb613b8fec86a70bdc1a9505188aa022a827ccc50b7a334a826c30b0ede1e441d7504b8b9a1022395c72b0461412605f80bd07490a6614d82990da90ef61de86d4a06718cc8194fdd8ab213640e58fdd02693e0e3d88f82a08f3c7410e504582ce04b2821c2cf0c9d3eb67d681ca8e5304d4394814aa0830d340a4503f9df6089281ec04d0fcd40ee1ee83fea073121c204503788c6029281ac635053d0a860d681dc853b0a84369829ca06708740fc861ea047189438f500f859e0e92805c6330da93eb67d687468e431c840355009836e0502801c63505453fb602081e90e1b0224386825c9f5f1c247d6c723024d3e863668f9f8f320ec27a6c1a10f613c4616783a69d9f012c3f3483f8f861fd42b1483b821e3f1409e48398f7e1f0a41bc10f02790cee027818320450cce199867d067520d60388f9e8df31b0c37c483381b63e82418c0e5094920b615c8fae905701c47f643a38d860e8a411c0531e21206e0cb9008903311c4805481780e2403a409c6c71f5920263618f4c80d7016403545078d8a141a281c6c50a0513fe36284fe829301cc0a4408d80e2023212ec07504b9052e039814a87ff017c1ff408980e20222218c07708610ff602f83fc8803017c200423180ba08c209cc05b027104d602d8134826f016c09b413380b604ca217c077085d022e038808a811f01c4047445b8942116a12fc07504bd10ce03b84328db31b0c36c43538d8e0d4a282c6c50a0914063628500900f1b14767435b8d8e0d6a1acc6c706b10d5e363835686ab1b1c1aa46db8d861b6a36fc6c30dbd01b6031806c900b208c40c410d904604323fec82310091f4e41187d28ef7208c3bd47f790461ff238fc8330e3d1eee41987ba8ec720cc3b140139036004a391c81b0e451ec641590028dd320ac374479b90561ec23ccc79b0f311e263cd87888eeb1e6c3ba476b8f361daa3aac79b0ea91d063cd87408feb1fdc3fa47e38fee1f8a3dfc7f70f7d1cfe3fb873e8907204c24140ed902603b2401c813100d1ef640987bc8fff204c3ff4677907e19da3ecc83f10051e363c687d88f9b1e343e647a38f1a1e8a3f4c8090fd11f5e40487d68e9320243a446eb905a1baa3cfc82d0f3d1b3641d86cc8f8720e4366471f90621b3238ec8370d991bb641a86cc8cef205c33b44838f86120a086c71f021903b638e80ec80271bb400946eb8dd6004a374c6e9002540b60ca902c9fd31b147f446dd8d861b727b0c69d1ec13cbe03e8f2e9e2b014c78a444580fe1112052c079014908de0328236847f019411f423b80ca08ea11cc065047108f6032823c84e301f41384edd80fa3b720a1c0630285028e03c80a2814301e405040a780f2029a09ec06302793b1603d8ec482c301ec0b0415f80f6057a75ec0651d7940c61678fb48e431bf44168721024d40be31b86d48277018c09d502d80e6041c0b48148a057167c01950298ee61d9e4098766a04f118c2bf502381e201e405180a103ba408c31d8375053d40960d58140a047)) (q (ReplayFast.packedGroup 6 0x88a13bcf310615053613b88a3124221b446e868f231622cc1bd9105112e1a3c45e8db100fa01ec40f881d0eee1c7c362867117722eb45d88317056607ac0ce8109029922ce13b886d11ba22f48c580c5017200a44714897918624544a688970a3e22ca471c2dd046e0bb4469cd211bfe0c5472348c38a3622ce8c88910914709dc46e886d0dc6215444986bb0c06247403f807d1f2a246445e80c50172005c01482ed04420b74108822f1b650efe3e784e284ef21b41df86e504ee2174449c0c7018a01fc03e86790d3a465a42ec4f30d7909de1df894d04ee21b446988b310ba01fc03c8633095a119a42ec07900f6255c04391911306051c63948598c0216ba1dfc86d10ba224c42c8377018e030c03c807d00f646440c688c30a9232dc6bb8e4306a209d473983bf1ca52166449885d10da464445180c7018601ec4af854910b1224e8c8885d12be2594295897490bb21742938893113b01fc03d851490bb227442e48afa0e60f6244ec86d018e031406183a90a9e223673983891119224e44989790a5a2622449c5290a6a267243dc3e11f0921660a38d7690ab03142b2c029046d09e68a7856484ef21b442c885510f609e4449919111da051c03f8079002e01f403d8d5d18e6021c13b88e32066353213cd18b10da216442a887b113a3434062807900fa00a403d851f028e0bec3638d5d18e633ec13c86cd0f120d5418a82371aa122768c888a7115e252434786c700fe01f4319889d0a3a1c7c40f86a90bee25a2457d191114e01fc03c88af0a3a11a444e48af92920bec34786c70d9a1c7c3ba881f1f720c3486786ab0d52081c09188af09ce17a4266867f0b6123ce256858891cf3b1c36d487b929a23cc347837700fe01e403e807b031e048c7a7877510523e5443d485590b2239c42a50cf842e3ee24a4c07f00fa433a42ac94910a9433e31689699f2a22ba4a4d1910d8e01e403d8377031e048c439851b22fe01fc03c86230c5e11a44a448e790b21b1c291896922fa20bc8c88f3911da051c7f488e692d3216429186c712d218b438f881f0d9a1e2417d9191219e0d540a38ec309d2257a867d19110b2148c36389690c5a1c7c40f868f2332051c8675199a322216429186c712d218b438f881f0d1e4664867c95f09d2433a8ccc38910b2148c36389690c5a20bc79c8fe912e9465e327862092d31a3c29186c700fe01f4314871f103e1aac2748f9512d146563ba88290d55464e03c807d05460a7431c9184a31f13c426551898ffe1dca43dc6a90bee21ea6e2c2f5061925361bb807900f625326d8c07f00fa18b46abcf95123134368c888729a073cc47dc4cf587120e8a672c68f0d1623f266fcefd1f712f96833861c9787207c3b78fb890db21b41a349519f9244124a6c1d90319252603f807d0c5a2542436c6e310da0ddc8c681d917860ddc8c681d90dc601e403d91910daa063c091862305ea0c343ba8f3112921b144a686cc97bb371468683151b61253628e851b0c6625324a4c623122225e436386ed0a4218cc4a44bcf8bf2169a5e1c8dd11e60bdc5e1830d0eea1b1c8c886d511da188c8c74bc380f201ec091818e90db031401482372316337c42a885d2322009c00b812d01721f9c061886310e6051c4368bcf17862f945ee84f303be46225e7c0b9002e1f9c014807b19ee2f3c11782430496220467a8d030bfe088a5f2c0b9002e1f9c06380c300f62f0c5ee8d5709b215446ac4bdd862a090c4094bc380f201ec5f08bc3062a05bc5f283bb17b9337e42a9191004e005c09680c5005208dc8c5885d10c60bec03d8873061a051c3b68cdf19ca3eac18a8354a32301fc03d83c6a31f146c366518d80f201ec0c6518b8186009c0a145c98b921a128c4c07900f6350c672816f18dd2046408871ca30f031405c82eea30b005c014822292a33e544a851838d8e1c7a8c0c6270f8545f603f807d0c5a45f28bfc2f71e7d3fae01b806b1fd6205a8becf9511f145ee37a871ca2f30b140fd82389eff3dfc0995177857e45ca8bac20104061a128b9c1f3047145c688a8379014545be2a7916d817a12d2758c101096936a603b84790f61369e6d48eb10ab6369a6d4c5570ac236a28b5c0f3051602928b4c1b306c2057a8b3c6910db545960d680d4a2c703f48b0c1af01a90a2615e828922bf07d41384ed98c4a44da41ec83d103916ae2fb85ab1db21aa28aec2df1dc9456e33191598dea20927c7cf8f07f9455e7df8500a2a71b848a951558f1a1c0a8a9c3410d79454627e842e829306740848148a29f1fd43e1514d808a049a8a5c07d058e03528a4ceeb228f18cc30d446388c612d28a2c11d1ec91c5602d871484b709d40f5825a812f0b9c1ba863b012e0a8a8a1c47f0b720ffa8a0c1b1022e050a797c3611e5d44fe1bd825906c90bc607980a485d70bc405f82eaa27b3cc43c9513b87220c041b25139813e064280cc3d92032162289bc58d0b4d44d631f8e1aa26717143ec87f8a2631fd4423512f8dc61b52896c11102bd44ae312882ea25319fc2d7512784d231c2892c4f31e8d448e24b864ea243128441c845ca23f03d425a511d8c721b5288dc379223318d436a51178e3a1bd4333511581ea0292889c2f50eea0c2a888c4f10999141e29a8506a21f12fc268435787020d5a886c07100ea4352885c6270dd944263728580a20f) (ReplayFast.packedGroup 6 0x48843b4873f116e05e490fc12309a1482631a92290a4e4844311807300ee489c886921f0e3a20bc3de8f392172140c90d92091189487e31886230d8a1b1c5d788c502b2487a913c5270c4601cc03b87610ed61d9c79c86cd244e140c3618baf130e2ece0ac8924975f01cc03b80751766183c5d752298c4618d4318922f0ece250c912c6c30e391f063e087bd0ed64892911d2110d9e188c03b80712452488c915522f80e201d445f90bd127548b636186c5130d48ae22e849b243148a690d8623242242e4911c7bd0f821dac91152218d864882912c6352449489e363871ca44b188c38e86c70c62487a911c6230e3a1b0c31a8631244301c403a88d7217a269a90fc07100ea245c85e88baa437188c03880750c6a18c4464898d042e0a143b287611e623ce490d921d89a2048c188521b80e601dc25b84bf0a0a25da90cc4f10b01485e41086a8a42b07642c3521383e608da908c63124210a0e76a8282a4234844319894ea423484c31a9210a427188c03a8071042e0a143b28f310ed60c2c33886cca42318cc460520f86020cd25e7c213179d4836367920b899619ec35e520989e23d5a903c4cb0cf61ae2902c5ef042218b489b5203857e08f27c7c02d0032088a388c711000600347c75201863e08ea8ffc1f3047547f62228f94a3f71a042f145b18b2a18c42d851f98d060ce28fbc0f5014d47d635085930bb947ce07c82ee901f203c3314bb9823e2ee2677c06101de33ba853c0ef214d47c60fa8220a25b06d48964f6f8d123dbc36c51ef87be112421751ed87520e9c1b7836a8a1f047c2878f64a3af05ec76251a5a34a091c8eb51eb891e14342a64f7b822e3dea8f4c6330b3e10ec30c51e784d20a7a899c58d1db218fc89950e587e6439425251e58c563b6a8edc79b0861453e0b791da9d931b6476486aa8ad7453c2b551e38a1a05822bcc5790da935ee0b780db1af547864b58882a3bf19ec341833ca3bb069426f8134a3b709ec04451d9830a1b528ebc2431b9947560b780db0115474e33d84cc9f5f00fc06d8faea3a316bc19dc67f09a10a5e14b8f8b051e0cea8e7c7a70f6610c28e6d05f07870f2c1e151cb8eea0c428e4c68d0d55471e3548f590619471626f8960a38720f47e051c182b20c041b35195a32a3d3a0f6c1ef03da19da619c7ab1f2e3c0c7cd800b026930866198c20906701cc41945e58ede0c422f0c5e50cf217826a1c1971a853ebe0b78faea37f1a2436c51bd887a18628ddc63b013e11aa7adc3811eb546e6033806500c619ec33f86830bce0cf447d51b786e60e928dac3e1085d46ce3b7830aa363084c7dc4faf9f5e022a8d7c03d00d60fd43cf86fca35b146c37c496b89ea25aa451c69f067e228a8d5d11d044525ae4b5849b00ce0184210504d85ea41328d4c2e10769469e26d8d0aa1530f7485451a59b6e093470051a385c2237a618c241048630c28d0ced9233f46241854eb587ba0fca72fc3dd2339349603280150046088c43c82131b7525ae75684f500ca0054011886b18b225ac718824b04863ad46f88605044525ae27a886b00c6397c69e896b1a49467637e879f07e5349662c806300ca34740658247211a34924b5c06500c6397c68e84f512d61b8c19f8eb723371a747af507391de08bc4c74eb7a0e6216a72fc86b12d6019c03284db1c46397c371833f10b608bc7b0887c9cbf019c43584db1d4e13d462c806500ce388c0658247211a397a62cc06700c6018462c8bdb09b631324b5c4f51d5a018c03380651d2a3a3c7418d311c2e136c75b869d0d3e25ac11788e49d6f3a540338e8300c634c426d80cb0d7a1b8c496908d05c2394a756c0cd0192153a755ceb71d5616ec7564eb78b7a170c75b51999d06170c74e518b8c7e1b628bec383101244ee1d791398f322122619c2411865433e1bc9138a0e708bc43e506584922ffa82fc0cb01760bba81cc24704863722819c06700ca164c2f14f09848e392a6d8c67f0d0608126abc37106cd35360d8813c8f6b1e843da4d0d81a203040f24cfb8c9633962cd85dc81bb0ac406e8f9a9773142c7b24bb186e61b5209cc19d021204e25d6c3ed0d0926762868eea9323014c2d9498986f206340c881111ec925b609e833c92d30dbc1b347db86de44ea0bbc7db02ed259634586a692bf1b947844957884a40e4214494989ea132a48ac673061d244634486a69203203433348fd8da623e60c6818b009e0292476c43d08d121662c9885891c7146c29584fe88b7148441c845a91bb0de431d809f0545225e1c183b0911b01fc03e9064829b0534449886d029a1b8c27a86bc8b170b44331414d80fe01f40a68f950c0d053646e8ce5111a05341ba88970d52207c3fd807f00f201f47ca86350c3e267c152858b0c4a081c2d34897911a03140148237029a0dd4436807f00fa230c7ca88970c4a23e244bc89700fe01e403e8f950c6a23e415182a505a2081c3318ed9101f1fdc407489780fe01f431e889691bb22340628029046e21b44d58901118708bc70c48978c6a1872446c5fd118617a444b886d018e031406185f3135623f43718ef112da0ea44d7854f132214b444648c380fe01f4461869d0bfa17e47ca89a2918717f443685e9114605342fc89a30c7222f62c985ae91671a74451c6e30d75225e0a6837500f201f482f807f00fa355c00b80290b46))) (q (q (ReplayFast.packedGroup 6 0x13a450c519fa33e169a4e3c4e9138d4d2699e8fe8907b1a2441e43bf877e20729a3c2df1d7e157c1da521d9e624872859c4e9216528562748a14a68b14ac51348e79faa1292405c5010ed91fa6473880a8a7f02dc3f4853ea6871a4c25c853522ae3d125c5cae707062e2a9a0c09b03214cfe3fb8ed8a543085c950533d828a062a2b5c4a10ad54cee3c88fe29e8743e47a19288a67314ac2968a14a48f085c923828485070b7c1415337a65e0eba99ad13d06194cce2478548a4bb129c92e533182b20f1a1f4c3e908114cbe37a8794a1671a34859532d823604fa995c0ff03ca034425a4f6788563d9a879c51b21e613fa946d28d0d994ca616e8662a64f0b7c40845019e721402992c52d23154c8e1918364a6434c1428b531f85be198a98ec71f10821b6296ed2dd22b2259279fc2f51e7d3c8679086aaa197432c3ba830b0ce219b485d531b8ce20c2a98cc63725794c5e16e827ea62b0b6c1d75313891210d4232531180f6007c981530fa5fa0d92984c51b26114c36344868f0d162bda985c13d06654c267f4852921e54c1e09484d0a60b123c2a7530386ce0da403e92fca60301ec03e8368a5ff02e406181e523194bf6183830900651176290845ca5f7404c1ea52f98a42146c50450cb9052432a97bc3ef00654bd628e8a0aa5e71284290883ea5e314a48798eba9f27016c7c952ef8bfe1afa976c52d09d244c48df52eb8c7e3c92974c4b70cea497a973c2f306154b9689d86da92db0e44180896ca5c7083c18552e18a6a46fa96fd15b1f814b7631f85f10cc14b6e31b8858a5b318dc5d84f6f8a5a13a47b7525fa4be1342923d2470ec94b5e1079288a5ab1c7c3c883b4a5a7085c2fb92d18d124b3e7e091b39db6207c33991b2a33f19b48cf52cd809e0282922c12309ce462692286aca26f462489b52cb897213fa935c52b24d54b26290851b16ad4b1e1c186dca58b3cc448a52c39d762e0a960cb8f0a362e6295fc04f01e602825bac5350a562dd253ed2bf1712147c53e52bf8a36148c53b52bd813611aa95dc17f09a14ae633a88e296b72d6c28e8b8496df1a243468b6ea56f1a2c3468b8094c3297c28d8a60a56b1a041b252b38fe21aaa958c30107360d925aecb5d14d6148453e4b5d8a4a148c5ae52afa55e14842918a68a55f2d6c2928a78a55b2e6c2908b62a557071444b52a9897e4a9e02984d0a54b0e0c77252a386021a7c34252a19e624a22379c6f30d5124467908910a53f0c041b6504d8706413294ec213209949de93b86a6a5331dd494c529b8a6a2dc294cc66d061542d60e290b4a0df05848378368a52f14b436c52958fb220727dbc58d0d163eda7aac37b1ea94a4e8c48310a5230c04947c6a106714a363cc8fe2a517083c188528985ea0c2a5d6c3eb1759472e8e586cca227444c366528786de0c041c88366a50b0144051528385ea4a0a926c1c51f4142d61c1924c87671d043cc81c506e23c3c1b2814506f642d41d9808105a20a8a7accf590d4d4a0e103830aa503084c89b4f9f9f3e2122837c16120dd49fe180839d06c949f63448691174149ee787927986ca06cc0b04eff9dfe169a93bc81f0fba3aea93ac1c5145549ce75d8a22a4e34914355526f8d2614d437c5131a262158a936c0d1074d49ae2968b68a4d30dd48975267822204b2932c2c724c706cc1d250f38fba43ca930c145217d497e091830ca4bb12bc06a525b8dc21b5292cc69507061b6a92bc123028a063a7a0cf4106a545fe363917e9e6f0e047e08f3706a549567a78f591f81494e2f8918b246748cc42149658be22592928cf430db5493e0d8811702c149363b88dc4a4571b0c91548bd8bfe22f28c5c6912315492e76c8663249309042e252479e620c42922c5e5103d2dce29a8b72a4870074111524183520f5291fc5f71db52c8e76c8b22a47b0b9c153523b819e079291cd0bf1e823ee241ec83d0d5548de30185dea46b086c2d9523390423f02918c63f22cd48be0d480d4a4571c7c40f8fc0a45316f47b752278be218fc7b752238702204a910c6c30e3e207c488521b8c4a1b32908c2bd05dd431e36390c6a4131b0c34490ba9f933f2435651a18bd6468284ec0db21393f760cd8fdc8eb3067c3ac457f833e15fa899c5eb2265453e073914e81bb01c406e48c38bea230a900c0e1039545be244916ea12b125484a4bcf8c4a2f3a677c07919dd479e31a91e688c703d4231505181be4142856c03f2159141e25c8506a1db146c87650b98c4e42e2841c0df210547be01b882aa3d707f490051d788de47ba8eac1b523d545c60da91e2a21b00fc8ea4d4d822e353276cc5eb1db143e61c18808a1a303d48b8503781ea40da40bc0d9102d3bc63708ef0a14318c487c4bb9836a2ee276ec1b521412eee1628edc9767146c2908946975f056428a4bab8a261a0c1b547c1892e1da616480d488bb12842b140a7a446475c362845d2446475c5d786c70d8618d43b49211088e1b4c367807700e201d42868bb317762eac88680a70f8203c4079836107a9117631886350c4601c403a88c512f6085c868845ca3af188c41c910da446117603b80710c46484422e849b2172486c31a86cf00e601d4278858909a6132c0d78f8b097e475c63c860f18e11da631192290c6a1da4366876b221a215a3b4c623241218d4318807300e21b0c5d781b52142) (ReplayFast.packedGroup 6 0x17f4968899882631ff44ca85fd0b5604c431e867d0d4223bc4cc8cf5074614f4489837b118e25861b890c0926f16ac033806520a91ff62d5806700c60054011896b0e22180c4c582230bf2084c68991c51bd51c462c9806700ca4d9a2d5c131019a032c32741318e2204c44ca85ab131e17cc4b589990b56263c31f806700c61ff44c586051a82471475747fd933216ac4c786910c7e1784918837b0ffa41cc10991328ffb0194031833f066517862c686251082210c42287fb0ffa1bd492545ab80ce019430185e082631c44098898f13321a2c882881d1d8e207c3b7863f24620dec29e88c70b563d3c7dc8123040e084c4c5884f8c720cec2d945ab918e244c1b7858f845609a495a453d8bfa0b7431492de826317f406680cb019202ec0338065002a008c2f08601131618944cc8fc10d12207476387770b36179c4b0854f0d4223bc49b92df02621b5c1c4891304560bb411088c704223752098c99900ca019c2f08601131618942fe86891f82207476387770b3625842f386a100ae23bc49b92df0c8a191c41286f50cce207c3b7884f019602ec03180611e8a14f461a891304560bb49c281311c0108ae31a90cc826308ac31285fd0486039476d85ab0e2619cc2c7803d063204c43754c3591de032c064806700c20d3417d83a9062e0c6426f8c4504863ee249bc8ef1332032c064806700c20b7446386350c3609a41d4891305f60e2418b8f450632091c26f8c448e23032c05d893705de0b84388899900ca019c2f08603132a17a47e0881d1d8e348c2cd88ef0d42179a388c93705c202ec06582ef131e17cc704822d1cb226543459105104a207437a8ec71332019c0318061231618fc9188e611a4e30d433281a309be11f43884e5985c2019c031896b133218fc73091c51a4d38264c7893705c202ec06582ef00ca382431f89989a470c4c49b80cb0192019c031896113320e9c1c190f91cb2137c69151338d2244ca8a7c03f229d428e04f90a2a42b1b9490a53d18c7648d29e7c6370b6533be0dd8ceea3cf0dc48f348ed8c6623b2856c0db215942e629090b8963f1b0c58f4f8d80b63e32848c0f5212130ce02d8c32a79b01347a842e785ce0b9406a53cb8a3a1bb29e4c2c322c54cd699a939aa78f14ac404523d812648f29e2c07900fe11a29e1c07b00fe145a988c37300f601f406180c520da4c429e0c0ef0149165e2cb85aea77f1cc437e53bd870227429ddc1bb07494ee625f84c31ec94ede87381ad036606325a6c1a91ec92cae5958b4c831306b40c453b58066055498153b38a5a20fa9d8c2f7274d4e661079398a5e3146c9784b1f8d8a1b1c58f4dd98dae37629d7c07b00fa0daa9d6c6d103214eae1c093148a9b15348ea93a983760d9a9d3c38106a94e9684b8514a74702e406282e89d5b055c75642bd857a0b0c30d5051808641429d0c1b31ec942be01690aea73f041409a43eb87d6111284dc33921360cd25bacb7516da14b45c447718ee20c2a9cecc3d1ca2091c70a4e6b859608e2090c14f031606ac0904e379cd638dc1238c5ca2071a548814b2b96560df457c539b87020ec29ccd315227a3ee29cbce71272b3a5436b8e98a727054c2894ad98d424e1c3424acd959a2b629b6c20f247140e69b68c01207236d29c8c2db04f94e3e1078254a71b083c7dc538b86724e2608d8684a70f0c0c9c3537d80ca032c88b536da6fa4db29c3c3050065380670084df1a294e1661684df17a93b26166823896071a247644ad996060e2456c53839c2a377c1218c3ca703385c729937f848e30fa9bec24d048230524c2c999130a14a44b8537b988239541238e18a6f33b04019812909994dde3418334a6eb189c8634ac587020e0c562537386fa27d299cd339144214d450b537194524dbe2948a1ea6db37fc81c8c288e23039402f8710959b0e0c1c08acca6d706e419953698226045434253518d124d429b3c5ff0d3a178a358c6b11bfe092c6144bc397863f029b2cec70dbd4aee170917ca56f0d446b65233870248c288bc06301920e941995033812606324c4d0d701aa024c4c44ead898e144a2f2c5e510192eae313911692a31aa47e092b68d6309241298c148783189c4a8402586f2165431a82690c3600941e0815917560da416781bb20d90f0675680250b2a18d4134861b0c3e12441e0844507d616bc1bc86d50dce1ac42654ead878218d42ca82690c3e186c248844507d6463a408c2e110210f0601285950c6a09a430f807f0c360de404f923511ba10ec15282c304320bbc05d80fd006605540c64395a46646fa012c5950c6a09a430d861f00fe4b64756802504d2165431a861f0c3612449b283c10cfa01fc91a88dd08764bf477686012065009613485950c6a187c30d849126ca0f04341837900fe1114012839306d2054406a82e525760a8a1c9c39307293ab69b2837902b22eac1b48ead20d14b6631a895e878301fc1bc8f0f06ca05440ac839301aa009422292d9078223729b2c37901260b9c1515363842e48743b2827ea59f085c967536182b2145a9afc67b09954d767288e8d0cb63a629adc4c109954d66513851d14214d5e05f80bd074d4d5616083a6a6a70e0c1d745018a0220ba9a8c6930d2a2b8a7afc69d0dc213dc7af51578d2614d425c91570db14d3e37084f711e51d3e3a78ed8a69b12c425480d4a697)) (q (ReplayFast.packedGroup 6 0x65c4c54e0189f205826d6c2af1f0133f60cc8cfc9b13136c2764d3f87c211dc1ff4d23806e01aa68ec985039d0bee17d83549a3706d40af4d198372050267ac4f10b1133c603a807318e11c3e3d1870e99c70134111821d18bb18e42d74c5986f22c0e31a925a936f03dc0d581e4935b1b842c449a58b263ef24ccc1fb058a08da4cad213009a02fc3f3498f847a033c0a0497181f23f4a4b7c0f703c925b624683e5081125ae91882e12275256e4fc81c5136d2506161900d1dd907b631881ec926f10f428b492d859a08f2335c92d0cd6467a496d1b30d51248e2478444923718a4969490b8c6644ba472cb2107122bb246fcec10995235622185108bb7176c21248b58a4a48aa44fc461223d21463f7884121de158a427c4fd1aa121362e185bb1d09212e3198bb0907b05fc0b047cf8072041c0b480e10e6f052c9df806a8e5747ac20483e900620ca411d4721834a13649cf46ef88fa4182324c47109b641822dfc3e52292166c204456988ee0f841fe44e3889e4202101c271040618621dfc559033648021c6c11722e10d1601c8720844f03d424284610146007422241ed8b2a186a0e3cd190f2104ce10991a080af048c8874021844e071c1a281330ad221ac02b84e70262472440e8ec7103e1dbc34686a50192019c032806300420d2c1a3896d071a14b436e8b0306f618f419e91b90d02179c0f6891a871b248c4d68fb9271a084c46a89a50c722162113c1c7068a04cc2b4886b00ae139c09891c9103e1dbc34686a5019a03242a7806500420d2c1a3896d044e248c8ca8fb9271a048c103821311aa213c4d2422789ce472440e87cf1d8e1a34033806500c61b0c29686dd16060dec31e82bb0c920cf417982270b863aac62e8d3909c2105c0d184bd1d4e03944258f8c838f0d14099856910d6071c02b422780ce01940318e231a3a16fc26e8676838f15a418986a5068d015e27381312392207476380cd0192153c1df84e700ae04c434680cd0192153c03280630042071c481896d0672248c34181eda43e46520e3d1c9103a3b1c033806500c614b436e8b031d06385c1bd863d132a0ccc47d859b0bcd015e09891c9103a1a3406680c90a9e019c032806300ae0e3427188e5109a240c46f8bc1160620f46988e831c2e071c15d847f070e13744ca81ed044d138e09891c9103a3b1c1dfc88900ca14b41df86dc871b032c0328063071a445a200c59b04550e36180833882670e3406680c90a9e04c4033806500c6222436187370d122144874881d1d8e100429686dd1d5238c469f8ce31a360ae426e8995020a068c09981ed0e5508c6377823088031cdc4448851071a0334064854f09c6019c03280631d5238c469f8cf1160620f44ca847f080204140d187ab1e0604d2428c8510e6f22241c6889f0e6e25ba44fc1310a5a478239bc96b09c73d1c4ad438d871a222222dc62708b50e361c6886a877f263c70b438d9eae256c06680c90a9e47840108015208a008400a812d0d2604c427480651c62018c69f80671d5213741df8c59071a03840cb887109d21a4c41e82b909c50e36349813109d2019471880631a7e019c75484dd077e048c06480bb1b5a07940bd83ab1b120674084889f02961cdc41e83d7232a0ae41c6489f89d21a4c28d92b2868b04c41a2885f926e25aa1a2c3451106214669181308b5744e49cd4345868a15a64cc91e0873f3a042de8e14868b16ac1a28cf5026224b42968940868b33d44ad868702621aac40f878119ea149c2d5867b0a26051470481c50ad20d1444f837d18690d162d58cf50cf6149c28981451c1204c40e2856906261a9406580c9068a2144878839f10be0df470045698262149c34386ab103e1e043b7890b0a5a216c33d88b521e215a49be490b8cf6242c61a889e921719ec4b88381113f227c878890a9c131a1c35588290f3246a2700c06700c634a426f8e6c9bd7148438f45698cf643c449185131f724e340a282070426235485f89a506f218e412c91cd053d138e35588270fea20743e7881f0fba146c25c90b31d76158c271807308de3e4a0e3c8290f32209c3fa81c70ad203ac1da4cf5911216ac432883d070637ac42d49699cea170c73648d986e60d9a2d5c88919ea23644cc81310b5621ac33e887112d237ae350922710f93506215861892d3216c41e90b306f60e240a2896910bd236609885ab11b2348e274886a91b323644444d1b80ca018c71883151a7d23662d58d2313321a1c355883d103e1dbc6a088d90712217a46ccd1b11b1350606680c90a9e19ec01080151a81348e06680c90a9e19ec2d586870042005435086ab103e20743b78ec71a463506878812d09a1348e4cc8d1b2316246a68dc67b243e3d3a68cc7811869344e0a38fe898bb019c0308c4d0b86317267ac67b09ce132a61ac2f706a9266649b8130932b170c91443bf907a0c541df91c8931f018c18a8d30931703840e489859f6201aa4adc131130a14b4295895a926f2224296886a8b5704c4033806500c6220c4b5869f0d3a239427a898b0a5a24dc4d6822f0b56346a4c5c9710a563d5c4ad493780ce019429684df09b226b41178e209227032401090c50daa0ddc0af48e591ca14b448148efa2b21aa2463c06500c61a0433c83388ffb30542e18c388b57135c68c41318b5604c449b86011316084c31287fd132a) (ReplayFast.packedGroup 6 0x3e406a4bfd83320abc3d84bfb80ea0ad47cd4bdf89162f7a5f0c0bf0182193a5efc56d0a9d172e87f8c348b93172c2e44bc5a62a44f49714b398ac2155c6c84b298ab6366256bc62d0c562a921becad716520df457b4b2b95e62d241be8b26959b2b3456a838915fd2b361c1838115912b2e56b838307022b2a4f1c92126e62812490c92113c5274e5668b2a935f3b0c579493d86e224f24d5c3dd228504de0cb84db026d26a60828f8c934703647f5499f892a10224a9c715186624fe00883fc8497092c6f18e1904863102125c93f04960914600493f9b6a094460a493d9e1e06cc1b246b18d624dea490d3bd13a52466122824b181d233e08e815e9167303448c88cf1166303448c88cf17fd247658a8ae506fa2ce248ccc0d049e09441228c12916709245fd48978c5e0a12449c381237d15ae290856a803f17f400f48818c6e4f12436c4f109a51bc644b90f8803f220400f80c700561bc4204485580f201f436786d105491bc69f08f608d770dbc9d745658c6a2232193cf3b0a090ba6314915c829b148c926402785ee4cd200fc027018a02e4440801f0aca053411fc2ef232505360a6801f01720314174825104a6016403f807900de005c03e802900f6087411f8dc91b9e352c6e68c891b8208e4193832308ee0f8406c85b71a1e372c1ff819d056a1bc22b2c14d0d3e1b442f484f50d71053600f8341029908fe06280b9002e00a4174821d119d05362f4814d11261aea0a6c0c7018a01fc03e86cf17c9007e2f488a3003e21b4459814c803f007c06180c7017203142f488a30aca01f403d8c4923da1a0411f8854919f092c12982511b6521ee23b887a919b18e44af4881a7ae30923acc301275d0cae03e807b06023c3a013d3d7004d08fe33e91fa804f009c112c0b9002e1f9a013c0270656031406185e9044a08fc4d589af123a228c1d2893f0702031400b80290472088c60b8245180508fe1128027065624842f485bd0bde03140618029134626a448c88a3074a24f41c08239182d0896013832b1242031400b807d005201ec1808f0f044a08fc2de85ef119a083c11c8bfa847f005c014807d00f60c0478782250fb6031405c899f119e085c11c82e920ca2fea013c32b1242009c2de888081070e2437c4027818a031c32780c5005208fc03f8c1b08ee01e45e2807b17c201f4608805f0186308c2dc861d0c4218d43198681119e254c8f68027010e020c3ac8c16804f01ec5f080c3004e04240a18bd290ab031c062807f00fa465a195c0c5018601f403d8855065619f435091ec865717a467285e920aa2154062802906564fa406380c500fe01f42f490670d9e1aec612492782d6072a42acc250bd2249c34e885520a9249e03d807d253e17a44518bfd124e218c00b8029044601f403d838117be24f2493c0170052088c03e807b1352249c5efc21317bd2ff600b80290446300c06280b9049e0bbc6154bdf97be0d445fe4c4980fa01ec622c36f06d130962fc89a2924317a49f193a31872312449093c3018e030c2a84921818a030c03e807b0cf619fc34185e327ce01ec5f3807d184a31141b68920a7d30314061807d00f64f9e19191ec989301ec5f3807f189124861a88920a7c31b3c44653a380f2031405c801700fa00a42f493e11146088c60293a327cb0bbc14e53a3a746093c61653e1818a00a411b8c19002e4f82624c5151892260a9f1c0c5002e00a411c8c1927c309141118c04a7bf13d4269433b86764f3a9eec02f098a346e28b8d1b0a2145d63658b178bf645d252cca59162e148c52b4a598a3e146c52c4a6194c2148c28f8b3aa7b714842928a58a7b316540178269061208ac7ca8f0f0922057422253d780fa01fc7ca52358c7248d29eac26906e2479c15280f301454f4e2cc8219279d4f2617c812506194f06291871ea77f10dc23253a98922410a9c5ca2f0942284277bc50d1ded4e163478fa725114dde109820f15694dc6339830aa6cf1e943ea52d382b24a1a968c6250cd5467e316919ea59f07642c252b384d21f6a925c7a50f3948a60728ffea44f06ec2c2521f842e28d2909d33926e228c2900c63523c3166c30d51cd84262f0a8e2cfc7271d46fe3638ee4a3734da401951b3866a0ce40db938b027944b628b912d0a21467e10b866aa32b0994787432b865608da8bac2130cd545662c991498c6e16ba703c0f703bd36f624b93c8975f10f45d74c21836a4ea2606cdbd184230326decdbd048e090c6eb4dbd9b7a0934703513b8ab60732899c05901c60aac05b512f8da6063288fc0310052008c00d8373261d445e0f98d34a1df1a2431692cea19b14ac8df4f238d1a14a479150c182de00fc06d80890c5e44327d6c105032e3eb23dac3df08621ed41fa404980924f02859c051222942063038ebb1cd141ce34791048b6b18dc2da50458bd63c9631f86911e492c0633d937695af2d2c580838915ad3f4e7e98de31caa090470c4fd39fa6093c1228dfe9fa737241248db4912f44e444b4fbd8b0203fc2c24fb1a0aa193a75dc5fd1d7523be47786669f03084c1078a869d7717e42f98ba08acb159406a403b807601aa757c23d04720ca47b14eab806e0222754c10902693a9e9b4812c9ceb3bec69a4e598212052a718c64d04d6186a711c377031938868ba8270989b06cc1b081629893313427e8c489c13)))) (q (q (q (ReplayFast.packedGroup 6 0x393aa15c07505563e6a651c07500e2328a640c0e101b23202a14c26903d93e7e7cf9230a84f19f434085dea26f084c8d885ef226d5096313882ea847130c0965421899619fc9e741c7828a071aa0fc5f912253d2e13385a10409201e7a583b086ab1e043ee83550cea201a79dcf3b21d9507615e908ca53b0b8494e51c78d1e471a7accf591e9d506e2508666a8330e047e850f99bbe39441208e148b27164c87c41c7838e0ec2a0bc49108893f461d88fd11f815056313862516c5504e31286271615504631289129f7b16140d58fbca81f1934855540d881a16ba405c14710163d3a7decfbd03ba1612584c3810d8620bc37c8fab0cda4e9a529cb090a46294a6adc63f1845353e0e2939a97c7356c6a7824717c5502e1c0896aa813189450654078c2e1a1215cc2b9056a37e218ec31d074150161039222965705a49cd4acd959a2caa0a1c1190285138625c853509c14d461c4880895cb1a3c3448ae495f34d4434d8af8a8072dd45ca4927832a249a9eec629263d096e156825a8f9f06543e743bf807a0efa5efc1bb17bd32260748c88a52f1a4c94b51cd88724f72822c625208917ee2fd91cca26701d489945bf891a16fa91ec3772479500631b846aa36b11dc8da4c038892300a967c6e5259d4ffe2389060a0eb040483a501580f24052718c59d1c61348e06c8d22913f121444f46ef89ae1bba00bc02b002d38e60c18e38a37b05ec8de53cd8c6241da678c07119e105960d88164a76b01849e6454d891e1532988c373276948de34e9236a17b18b485e52478c5a491a50aca15144d005e00b9310a1c7148487147698c32187c24a8768a7fb0dbc9814f5180a63d42493c0db124d3aa60ce8ea89d5709d475553fb80b6068c38c53f980c601ec0d88ecca29706cc8a551f98cf647e29fbc4f30dc216029fac2cb04793d9e2b18f6709fd4fce7d98358a7e314b437842fb85f6051486c40838a5a020a3f8c7f123914fbe31f8660a7db13d47ab53eb817a153a3aec1af0eb91bc60e286f09847189c61153e9846a08122f0c63f0bc2462a89cc69307023f8489c8f44a03313cc26643d38dca0ddc80c83d28a03147c0a38500a2b7456c354533d82464cf29f3c593279d4f8e31f83a2a7871a2488293c310514f86314922aa7871e649a953bd8c76434a9d7c6290dd94c5e31493169dab021c2928ed5050d36fe16e8dbea747187c30c87e98592193a330c7e90cc13ece03a8fb2a72703f40f252f785c21e447f0529384de08128dbd2931db1427e1099293179d41b619b83390596352a1a8cdf906a2382a7d8c52721b13dc61708e549e973d2c18b4c418d1e3f2a5d5c52109422eaa5dcc6311881244e10985a6915f010c1f9870f0115169e38e86cd0ffe1dd49b885a68dbf3bdc2ef43d987021b721d4c2cf037646dc24b93a3075241b416781bb236e4e4c1bb849707222ee481d86e520b61a8484f8685063a0f640808cf48b933dc436f450b82564bda1d4c1bb092e153c82d93930dca0b3c0dd91b706ee02ec4898635115e0b3c0dd91b71f62125c2a881bb059e142c0ac85c9063a0ea29d1c55102b20ea27d8d05b00ce01940dd82cf092e15440ac83a90d423ec29c9c2cf037646dc24b83a502b215429c7c197039546de0c68e23236d41b60dd82cf092e41a48a5807b1c4641b29c4c4bf087a44b42684f7f8b2a3ed431b8c4111da01441468f7ea6f7173c49653738dca43129b3c47d0ab2135c1fe936709d94d8e77584211857121422243bf98560efa9b0c1070689454623c9150a2db03448b65337831a013c0c5533580a601440c7487b80ee21ea93dc37104d24f64012927aa62b18d49345205822205828dec1110352058271cc0f11bef013c0514ad1958a2b426c9c62d26c5363e5ba8b9e8a8b15149c94d8d8c6646f25fac03104e20b248f44bf38b423ed25f8cbf117e62fd41218d9297e709341208bf297e3363c5f882471b1936fe2fc86290c7e203c9024c5f8c6a09a41b882a49847128433049158ff61dbc48a85a69233246471c8df70486317a48cc919184609446df4edb8cde3b6a982c3790315442e292910aa49b0b749c751fb8c4a2c5a8f6d3370cc546fe017801d0259458603f848f22c1465e256846aa327189c3128b5696d72dac2968b86a2cb06d47b2515d8cf61a0c19b51439d92186a1e9c6e506ee0f4a87fc69f2053353419b427d84fa40a418550f98c7216ca878cb85211318c442c50678c7a07b277ecefd25ad41561b99054a0cb18a4366431986321364404472982121ca22c5c63524020a7c31e858aa0ab43c49b08c21260940ee0dd854e9fd718d4134861e9f6b10f483d4f7f814203d47944f7581ea02827b1c09b08d13c3e5ba86d89def1a0433c83349d8711cc0d387b099cb0b3c8b2483d822220f24f1c0e719c9248649089e307060e244f24de386ee0f520c4c1b30311373e07490889b97193c248861e9b8310dc6d9c6332155306e2b88c1a9b533dfc0354d9993323dd41524d4b9ec608e2672c2b11f353226238819709b6322400689529913065c26d8c0e989311c481d4c418b2a16ca619c19b1b51304e0808c1298571d1c37f8c10984b14342a84c1b891e3bda003c0071821305e2e6896c98270b0c7da4c1181c201aa607cc3307f93036396878d09d9050e0db8142980711bc1ef8430980304649c44bff80c2) (ReplayFast.packedGroup 6 0x37ae3158dea844300c400e8220a2bb14b47904d4ba2ba352a94dd29b1709080e101861ca25b12fc8965455897e1a12a29cec115b15146214804b09a5513e1cd839d01a9513619a83390736421aa19c54f282306d428b53fd853e350c15153cb8d12146c2958f20a70f3d44268537d943e13a451851f59d9a47d406a53798a6a3d6a9b8c4970586035276ac62f1da9202e28f880aa69b18a494646df8d420b0416186dea6633ee489e8fe0a65f189c47d531187c234aa976cd4d067921462cd8ad88cbb14b432e456b8c4e15aa32ec8510cba1c7a7b5c6c31ed5197632e865125d90e661cc80d48b1f0dc42c7402383b21b9434480230b120dec24d894d05a223ba987c393238d0d561c493c70a56051c1aa8840a59f110c30c4809813e063217dc3891d8e3eac404852705f546b629591ac929b1b940ec8de287a707644a683d3259d008e01191c2a607192c32680d49df70a8c77d8d42a5fb148c7e5417782ee141295ac02106650b9e0a882e6a4bb163484f40cb8196063a65cc43d26611c3665c803701b21c32791c51b1e4538ce1bc8e32a42345d448951f583b6162200ac01523e91f0600a87c0981f00546074995802a26527a8c0151ea1474e00a93fca3a30054a194769802a1da28a5c01522950f4e00a83d28a1700542855161802a45827c8c0151f21304e00a8c1299cb00546724ad9802a2b6286fc01521bd237e00a88dea38f005498742e7802a0b9a6dec0151b79470600a9310872700541c951ab802a4de28d1c0152699458e00a9386931300544c45135802a497286bc01525f91ea600a87a8a16300548b15069802a42c2833c01521ad417e00a906881ab005406a4ecd802a3b32019c01500653b0600a8ec0a05707148d44fef90fa08aa3a7c58d0d2e1d3a7c3c5f92821058e0b185149dbf0ebc12c82d111b93ade31d926892170ddc4854e338c76027c1524e258c4a431a6dbc37123a1349613492b51fd5347e30b836a9a1700541b981592662110c9814c4d9322134260fc04f09a1300615e8fee975f2ebc1b08936975f18cc21e8fb50c3a166c82d4b4da1ea2ebc33f843d1f6a313428a48d5802a265446a803291a721f43424889861204b243ec015205521e617091ec90d73f8c99793dc884b096483341dd8c1a1b52066c4e91e41032e5a6819081771b1476f4067835205ec0ee4065802a01e446f4063802a18d4a1d82691fd61874340893d1825018607e92108043300409e40158042005421280bb00ca018c03080cb067e21ac7af8eb700ce033426d8d0b17a6084c12888790c0a347a066c0bb084a032c19f80211ebe3adc469801500ca018460f8d251b7609443028e3280cf0054212806700ca01846db8c190426094443c86051c49032e469842501761b8c35e869d019603343278f5300ca222443e8eb72269005605d84250dc60052750cfb91a2b081c5dc48719d0238542e18e9890cb18ac47d40238a4e4b3a00ac0150046219410e48698c6a186a432c0bb06ea005401191aa90bf0dd488c485ba45628da388c4f71ea504c61218d1481933cac27991d28177216c09880bb1e5621a442d886b10ca1adc301905f10fa0b844388888817721a442d8f5f10fa02ec43c869f0d5e032205dc0bb004104c642f8130817722244328ea105c2032c05d82ef10b61c4443e887110d53a867c388689ccf0dcc8e04d278212349a730c4f90889349e27c814a90b70d2c43440c9819603241d385b7019a193c432888910b617ac31f83831d41240e3fd876f26e22f3a47dc6c527951fc627487f0918f0bd48e3488386f2027c31d82a6815702ac0354871819a032c03380630c7e193c6934869918e1096033806111060084278886b0d1a10842128f57095a17a443888690c4e1b1428e8fca91a713c401048c780ca018c46991f9118e4a8c9be48d3819602ec17788650192019403183a711a6513430180cb019a193c05d82ef120623ec31f91a31cad240e43280cb01920e9c05d82ef0706513a469c90305c2234a693cd271cc2136c733544f85c2391aa26cef10041512e1268c1ea0670754819522f84de0daa8e8c26921fa0da4340830103763c441154e218d0a0d8c7104ea58c32187c1648e209d4718dc8e84cc7889a205a607c07b245d254e6638ea5089e3a8a006c953001a303a63cc07100ee31e27c9c0731f251426284848f07d53dc62fe8f70a8930dc41b24ae58d1a2b927eac46f089a12947ea808ca88f01d40388077194947d676084d09f330f74695c05f08fe3e62671c4d71a55265626384c50065175e17091388bab01343f380bf22e607cc2eb85cf0baa338a2ebc995082a175a4cac995009a1f9c05f917303e647d411145d7809a1f9c05f917303e6175c67154458c76465aa21ce4b09b63482a20c605279950fe2c481af0b0150f62ca93eba81e4e8a6a4cfeb092208aa6a1c0510445342676286849a0b03049f54cfd99fa06540ce8d0499fb350c67b4cf38c6a1684133861a833f067c0ce8197034635220cfccf3032a067c6844cf399fa33caa1dc37104d2400a8fac60123e91f0603e87c09e9b01cc7a6543989b23aa2a1bc1b306be233a94dd29b173550d61b78364a2271b0c88951b980c2012c8dc484d9d3e213470c5431888250c2a19c0c70882145428b90690cfe1882a18c5430a2950be1d08e6e9e0b3c14754542d85d6)) (q (ReplayFast.packedGroup 6 0x4a245764ab5956a1484a734a8985ba506a17dc2fb0d4a536ca38821317722b5c8cf86c914962a246208aa4a9b70bec5dc90ef95e6536c55f42fb8d4a51c4a768bb921de0beaa76cfc1103e1dbc5dc89cd28f22c5aa75c8b5149153a616e8286a9cf2e0491554d3a5ae2b7a17dc2fb29a6188c9b954d3a8ce48aaa3cd47929a546468c884bf15b153963138aa4a9c73fd47fd8584a5db0c0497683669fab037c7ea5493a92616226a0c63d1a814dae2a7903b26d5538601083368efb034c3be546d8cfe51b426854df803204ac06553e986064fa2119c2331c09377e3138fca987b377c61e824d1ca1058e21e8d8d1fd64e8c24b80d102c553760da80d4a9b7083c9c252178cd2485aa6cc43d1b1a4e8ca6bc48b08c95356049809926064b3a991d1792645534e315862d15050bee7e0881d0d121b0c17d8b811f950bee534948d05f651aa9edc5e90b61294e9ed8a52a9a344d4235423f8172031411f45db8b9e176a102c2050d094f9603e8079017203149f24205840a3b024e3c9c7139d533e3a68717054530b6a2f908c9833469460c824118592a6e1708a9aa99b10dc06a4d2b92da34aa140c2dd050151ce31494729bc724f40b04d2b933e18725bfd2031bc50f8e1f18d2a85e301441784a9b85ba2a6a57ac6270c4a2cba535caf514ee14745354af58a4a147c5ac469b8d362b8c34b8af48d371a6434d8b7e938f271c4e5547385ba456a551c6290c4e2a8a53cd47314f1530e31294c2a64f18a499354bf84d252fa99fd33f0dd9532616794c8a96b52d401954cb8c3618742cf8444a9834b240278c5ea93b52741b354b5932a52d256bcad729812b1643e8ac50065532693193bb0a254b3e618807d10fa4b3c0194fc98bfa3f22a63c68d0d162de2a62c497274551f6a3e8464951f18943148a8ea98718a455a49b39392147c4d94b8b97162ceaa60cb630c5e2afa5cac6c30d8a2e52a5fc36b29724812a5ec9bf0a4628baa5dc365074e52e61b281b306d552de1748a02957b18a43128abca63b013c7ba526d8132032a780d0dd242518262d0887d0c1201f46184bf5913a26542894afb947218fc51e44c582b21314221851695a3034c9364ac597ea528a304c87d0c2618240628f00923b24745688389158a2bea6c7c6c326392dae5b58d8ea96b110c1f754b387ca100c9d142c98c6641ec1648618a96312b4a57c63308d552b6313862516c152ae37086bca813189ca0454a98a462d5268dc02f1a35529e20484209fcf3f9c5c854a5a8be108268dc4431a35500e2a39402a7df1a449f74f018b3e30c4780864ea94710ec83d54a1891e1872990d3210a25500e5c18e94879f0f3c7114b938d8e2c9a5c0c6290c4e18945504b6b96d62e4c2948b809b1f2dac5ce4b8396ea363ca0185291705527e21d8f94862b34b473783151c2552766a68332a93718cc2345499943a289c29a8a3ca897512c2dd85bd1d0d512e70785b91c3538166e5861a9b7710fc30c42c9859209c2618c61b0c3a01fc43e4c099b7630c460482471ba536ee702944b1b75525e05f80cf03bd525607081cea92712242c2549181fe12d294ad2950d51523e78c8582953f148428e852514e1290e52185250a3a2912521ca430a3e2a7aa46cb0b0a4a296a533c51f0a3a299a53dca7b0a3e2e1a861c68d09d2430a595d3b116563d3aa45c207050952264b68464949f293c28f8ae6a90f0cec9e9821b002952161039384a90714847e54a79970a147c53c54818dce3b8aa3fc6e7176131062928c40a8fb25b4210547b86e20c1c132836b127a4812a3cc213251151de018823a95270b7454954758abe46a2a36c12b0252437a9eac2471b354c061238e46824304fc0a0811902412996a368a64a4eb26ec93a89fe89c7036427146df857e1b7a819c37520652be63468af889c31a4c270523f8d221782755c0d91d551b2633486c89e4713a4791506381d2418a89dc0e922753cd63728f349a4b0dc46924c7980e631e20a1c32d028543fe26084d09ecf146c7b3450b8992142a18cc69306310cfe19f90fe8767148c1d9487b80be21ea271c04309c541de312923e8bc317e42f04edb8c6e41da364c6c91db52ff60738bfc9b9f066c6e752c98c6a4f52831c47120c544ee0cd913a99bf1b1c66f51c7a602471a5add2c916b5062e833818a80ab026c02a54738a36148c539547189e20d1c1e950cb8a42432a9a5d34b145551be5b1852514fd2d5e36786d1053d0bc614882f08a0312e429a850094d329a42928b56a25318dc894546d8a36299aa35cadf0a4a2942a34c68d0d1e2b82a33c9bb0a4a283294dcf1d1e2306cc788526b80a6134a565d26b25350df6565837c96e7102c1f745ed8bda28625b5cb6b0a562dca55ccaa50a422ae2987c36f261d5166a2c829ea25b44b47a345879e32161a534ca730a3a29a25abc51f16ad2c8659085211615519634486da82b726540ad8516a8c7014402981908cbb148c32e45978bd218dc75185b50252165aa30c6e51dc151767b4858909663b3a1dec3bd1ca106de8a481b71d4541b60698408836f19e4340867f20da043c09e80cf036e5172a2fc0bf01a612d29c3c5e927990ef61298c3c876f0edc1de45978bd2165c00f85af0cfe19e49c35143a2f2450aa2ec59904723bdaa2dc1b3201d516694282a2a25344a426554578a522e72989d3130a9d) (ReplayFast.packedGroup 6 0x18415352eba8da16ba93ec4f51ea548d68bc8e6b06c9166631c8599043216ca90cc67f246a3b02861c6c321863dbc274865312212d865cc927d16c22deca568ba1094214b497544a9895a13c490c943f0952154242ec69f10b9506e31b859529b1503e3189460a7d31b14294850aa7931654702517b8c5217cc31f917aa76718a48bdd17b26514de6246876897231b0c3628b90a6a707cc8a14b23897e18c42ca9455164631348b15029860240a41b34ed19da24ee2962c42b0175426e8dd90a309364b1242ec6e110b90cde84d8f7322e60cdc067813ca69b1a0c2654d4b8d3e352c199433f86020e4419f9286a67b46fc87f5291a1de4372469c12911a512a6319843709521192947c67f0d0646ca8fcd291251e0ccc8fc94c9284d4c76887812b025221f4a5a53138876428a985c6251b6146ae9ad91ab0256134a979c6c327654b2618089609b631a5c31f8db0a58b10ac9784db18a5a363a5dacdb109952a7e1b894be94cb2a7c5324ac38d862ed410b8ac296732ce46f65293897e4c82936c63321ea10f48774a6786020e443ed928702a2055498591790d42166ca7042c9887a3ca447682c900363dd2532ca6514ce52a2925c4370405490e06084af294d3396618861f0922339291ed24b1d69485e1338eaca42306d4612520f8c4a199a904c09929bd47461c8920ea39b132ca1184d2a3830dcc31992bd116a44b6319843b08c943ee1338e32a1df531430c50cd887600ca7d8c09f0c6638cc4418263211a11aa756cead11393e8e2578f5c8bbf179c20885de9dff1bb49628efe9f2718cc21b94d69a831014a594d0b82564d02665cb211ea10b9e173943a993347a48a3826f00652d3631991470c3209b4a664b218062490a53fc37b14fd2a1e7a7933d186922d645a91c094ff342c095910e94df105c2654a63843e008a527c43d2259292664c85c31995120e7ab84f1090523d662f8f1f013a435a471c269297522d613791c68187166c319849d0ef210f48e6940f1b663ed4133803301864c0c89a90fa90b723b4794931d221d1de604e88ec8eb718f46d947138c7a100229dd0cd1a82238a24ec43d1fd6349433f8b20812f09a44b08d49012e0e4a216ca4f0a4610b2241c43d0c6612fc86e8937036a4c4a22bc4570a36147c52344579556148c522442d8a3629321fdc26908021934a5d425f84d20eca105c5f70026081c9684013977247ec50691fb17720feca3788b5177247ec1fd80130bfa1494537868d0d5220a43cc88250dea207c3b188ab115a189c7d8834d1f26292416f8ebf27ba3f8c3798457094612743238199050e435438c820b0ebe097a1fdcbb923f617f4313885a86330c1c5a64013977247ec0098a36842b47ec5be401394c614945dc91fb116a189c3619209105e29fc00982f5070643ba009cbb9004647ec313852524121b0c38f877910821e4436687890dda3cc4595831927921dac38e88f711ea2b5c543808705be4d3417490d5050e06640e0838503d2097c10a875b1f46004c389842d07f61274322853b09050c665668ac905ea0c6253fc6c30e3e21043c8922b15c24d4c32c925894c722d45318bb923f6519a531d1fb1772294417a8a6f0c4e29fc3619209070643bc41748b58bfa008c5dc91fb14c6189c45a8b489f632074763881f0f0229bc52d93b126f23d6c0a28fb114e543be763877706313ede40f88290ede1e043cc8b2a97271b0c5c94f9386023c7a7aac7910f26485c38f4f1f92c23d548f34de389f23baa6efc2411e3d346e1809454975f1b0c3764b4d8b424a4a591c4bf1a35299654f8a648187006406148558c6221522cec59d27d1299e28d8a6691ab167ca51465d8d261972285c62725e5020e349808282ef04a4285415b8a3e05da032c04f00c9030e061815a913b227446a4b21975e2d3248ac19d1f252156069943c8d9303048e845fb85ba3b52011c5fd0045162e1098cde804747ec2c5802317721b245cd92ad282a17ec59386c721862df22fdcb8115ad162e6f18b211f82209437a881f0f76008c1ba8ddf0c4a2c8c87785fb0c6a3b8c42a82131f6e24542c58b0ca1df18d477188552836308c168863d054e33cc040809921c63b04215861909a204a443e4b239bc6377c312802316421b247e088250dea207c1ba85fb0c6a3b8c42a87fb04262454591858b8246162c88784d104ce130c9368ec09bbf377c5dc8a0c9bbf1a2436190ef0a42377a877c6c9177228aa6f1cb211702008a620c4e908b92e0631a91e718be48f403c809905ce0e4c6a4868110fa055487e4b2197721b248fd92af281248aa56bc2692592530400c801d221e2ae43408de321f92ae67f58d4908892ad6610854e9543181c21142e784d23494622858f09220b9a364d2d90045169e31e858e8047008c5dc8b81162d0bee33682fb1019008e5dc8023146d0bee3b792e280470bec2fe8fc1103e1dbc3b186890d862ee42d38aa117021b245dc8b8109e2008a364c20f271a3f2c3648b2095432ee417d85a70bfa3f0440f876f0ec61a243618b811f96083c9c6948d0d931f6c12c93168b4f17f45508ab5154213c45c0802329d50bee2fe8bb905f631048778ad70426467c3648ab90b4d43be5dc82fb18823f0440f876f28f21b0c9084c41a1de3f0440f876f1882534c5504c419f82207c3b786890d862ad4317948326ee))) (q (q (ReplayFast.packedGroup 6 0x3b7c1a941c7813e0de4867818f037a071a404c381013e20243c8876f0f023d3c92b8c3490134e6c7f081bd05a2202444181452809285689a91ba93a718d44b082690d02381248cc62925ae083c3b9876729d11f6e31786ec84f314a428d87c304f21f8c0de93488b1718ac2c5475d89e23d1a306cf871741176e10793168b671b0c952440781c23e0a1f5c9d323f62b32098c13118110f0e2969131252d0ea650984a114610e462868922867f006c842433399de0ea20eed0df2291076e27c8546823f1aa44108fcb275e5392048c11f0c6216542d987db04de024408f85950c62076c33d92b307d5076e1b78301246a0e44a6b91d0823f047c959821f004618cc19f809106de1f6c1378301246a09b435d92870722076c199833d23be0f0c33c81dd0032044400a41dda4da087c30381dd02c222cc7e284d083bb438464c943d2381076e6a69286823f0dbc3ed826f0602024491a92b307220cfc08f94d70cf619e40ed86d526e60f0c1e681dd25a6151c5c184070b66150ea31821c880f3aec303821f210238d41208df283bb101c75d8607043e0774a6c85471706487c6f9440797720fae626821c83bb2d745518ebb0c0e087c5bd8ac31225076e1c8809106de1f6c1378301246a047ca6b867b250e09b435d92b3067e1b3c318860d0c1e18cc92083eb03b60774288875d25f6153a0edc21f0c0e490420385110a8603540ed83d517fe2462203d20522210fae1c8833f25a6101c0eec21f0c0e3aec5b085471706084c6f9411f87220dbc180949c81234acc350859b012217f41f58d1b0fb609bc18086bb07220dbc342811f043e008c3198db320164dcc2a392ed2052173c1e581dd08d23e749098df31cd2093462d41dd8c663d8c760411f8d420e441b790a1279a173c97640919a360fac2cd86a10fb609bc18086bb250e0e440ee86cf21561a14048811f0b0f04ac760411f823e1a849278161067a3f1426485da81234a1c18086a103ba0fac36790ab0dca0cfc68d8b950fb6096495983910122493c53e833d0b9e4f3455e86cd0ed6487c98b89ce81234a1c180859b0d421a141f586cf21561f6c13786bb06de054498181d50322024476041dd86de0e4494392b32482346c2cd86a1060234241c892b31a361f6c13681dd080f25340ec82ed0202161a0eec36f07224a1c95992410fb607741f58d1b0b361a843ed826d04de0c0435d836f0d0a151c760812b09a6101c06a81d501220642203c40719f6105c24c43eb8fb60dbc30786d50fb6183c2158d1b0b361a84943814504de0c0435d92b307220cfc3728685175a12dc08f803314ce493c0b091df01a208a41f58ab70bfa2d3440f88250fba1d4c8798505142a2acc9f08aaaa1e7493422b4a158a0a2acc50a92210c522722559d24d15652d367e0937d0d592ade5c18a7d169a2adc5c48dab8c5202ea5a6ca27169a01449f38abd01752d362818b4d0246134c273846b093643ca5a6c7df1e624a2c4e74a67a50e0c042cd86a10d0a047c3ed826f0d762eb401980350dca475413692b325de185468d836f067e0eac0b38151169a3e44533812b00420f349d694630092008c5c1938b1b56314c7048d3ca5df346c2cd86a106021aec943839106de02f40608685175a0fac76288b503aa342a68dc59b0d42346a94cd3451479246657d8918a483401c9204f418d3a4bba49ec62926510fee36692991f9508ae7a08f4e812f16549e88371093a09a41158feb293e471c86b93a921fa025c49e83fb1d8a2142a70c2db041e41322d5c5ab07b1535e1b794d6a9bf17d49c254db840e008a8e2c5f305ba08bc8e292d6a9af0c0499192eca9a72c8455c5473842640ba17dc62928e60bec99454cd85d244fc76b54c98bfa4e123fbc213262e1d9479887f725c619cc5e7535785c24132835d35720d52a5e17082dd152d2cae3cc87750f122caaa62c37104d241baa60c21b043200caa5fc3410d3e0d2aa5dc52d227152d603a82b71f3150a602f807708ee3e6a99fc6cf08d54c1e2fc9274a4ef31242f583f4a477084c1078a96a34f12fc870930700652f46870885095972f445658b7ca34b13a493b50d18c4a4cfa777c43d1ddd30866108550a16743f43408feaa05f0b849984fe790920f6242acf9510aa457a777c59525b618dc9d18f932141238e1b88595285209a49e888d5238e435c16788e29b9b1b948174d978bde16342e3429b80a24344859829b1dd1306622a8eef189114ee40f881d0fba3b1c29d4233a2f208cc8a14c0588de1124418435f86be451249fc7250f4a137c23e893f23b92f4e01e806b245203846cb4bd195963f9a4e1c2dd05c2270a098c1311b9a2f441208c1909b62f4a5e8cc0509b62f426e6d1a5049a091c8d34d0f9a1a2f8491d864e97ab28c44ed838313f904c66e684db1a1e04c45ea54b38842160424983e892b7256c50b54ad85260baa520c2e114812a4e1708a92a01b034c80654aba726033c7eb54a99332480c14e54a3975a11126e6cc191b99520e34f94aaa8f3016402f8c38a8df120423f8e82a8cf1b449d6818f035225ba02ac12b00a950f6245864ea43f487c4e7528f8cf64a3a5d2c4c908412e66707847d1c2d0e8e2fe83a2856701741594b6196c22e925bdcb9917422e945bd8abd1b61509e2cc9219231d508e300896d1a82267c85042b383d60acc7d94061854a) (ReplayFast.packedGroup 6 0x36540468e1308e2035c05e8d051e32154c27c84a50f8e1cc43d987070ba646d488680051c22339c2868d1b1ffa354467e814a8b6f113406e8e0f191e30540468e130b6e38322e9c0d7017a443404591b5039116de69186fd0f3e00dc22a8eb4889b001c06e8e0d085f03c46ca80f31bfe03bc60a808d1c26383c238805f01ae00f4854806b0b6e1bec37f879b0cb6386c82d8e0b03322fec6018c191bf103760468e130822386406e8c8f01e60b6632f8dfe81bb03042088e19011a384c16c8dff01f2305421786571c363bb4706808d1c261154040800701ae174c06e8e1108de12942a98d04885f3ebc3e440dda95e1422003c08d1c26385c003855b0aae365470a80fd1bfe037470782d988220234709865f1c3103760468e131c2e128406e8e11017a02fc060808d1c26156c6ca9069191e03f46ff82d904ea305a16cc0bd017e03040468e130ab636548348c8f01ee305401b805901fa37fc23980d7102e1c247cb82d9106a14bc9ff8e0c81bb0234709855b1b2a03f46ff80bd017e03048348c8f01ee305423983e1089a0b7466387090e0a3e5c3cd85690a5210ba003c08d1c26385c4c98e0f000e323c5e68d9501ee03f460a8dff006e03747088e3505a63f5206ec0f7182a03f46ff80dd011a384c23980d717fe12943e38707189a205a5ffc08d09c6384a5e6c07100be0234709847301ae2f346e78bfe979b03740468e1308e62f3460a80f91bfe0abc1558e0b1bf23b7c3e487c71f2e1ecc30a8e1107c211342b49151085e137c6a884f91a2e0d840b24edf811a384c06b84a5089a306630a8e1081bb386c76f8dff01f203f402f80dd011a384c23980d70c8630647064faf8dfe348a06ecd9500e202347098dcf0df6037276fc08d0cb6384a003c9931c1e385c0038e1101de30540468e131c1a30ce60287c70f66300a003c0f11b2a066c0798dff00be0234709847301ae001c37f942b182f196c61948198c2a386a003c0f11b2a066c0798dff00be0234709847301ae196c70d86151bf250ac0038f971031001e0788d9501de001c60a4819811a384c0798dff0cb6386c0778c15103216dc5f049939c2e3b7c7088993191e03cc60b8dfe9327385c4c98edf1c222f3460a80f91bfe0ac41558c339866386a797d0531a452f360468e1308e6035c69187030f9a2f3276fc08d1c2611cc76f87c70f6602347098c031c193b7e0468e1301ae1294761c4491c19264e0468e131c2e264c64780ef01e603c460a8dff1d86305c7088c051c193b0e60a8d95011a384c06b8d3f80b21f243e286ff1b9e000c0354c17811a384c32d865f1c36305c70c4993811a384c70b847301ae01c44c98d1700b606943d88bfe932702347098e1708e6035c4c98d9501ee305402c8d3f1d573d346a68d509c6b305401b80591bfe01c40468e1308e6035c05f844d1faa129413982750f8a40e46fc8f4d1d86457c6a883611c15264e038808d1c26385c23981bd1a7e1e6c6e780091326384422684309327016460a808d12da104c20a85831c323bd42fe89929a7f023470980d717ff1f145e6c4a509c71154706438d80b6345a0e4cce71a363842046c0d701ea03ec6478c15006e01ac07f8d95179a1c043a486fd0e0e1bec39780fb182a03fc6ca80f5191e04046ff80d7017e0234673816f229e42b40e48eab1b6a09cc1d68df922be07d4705834d1e5e40b46a8408d871a385437e87070df61e940468e1b01f6305407a8c8f01fe36540808dff017a138c5ff8e0f1c1a1bbc70b8d1b1d5630ca68dc16702d6354408891e29a1345c46a84cef9346313613a8c338c2a37e25ffc0fb02022ffa271c0fb020238442718e0f17ff103435844e3871a385437d87a5011a386c07d8c1500b203d4647807101fe36540808dff08ee15a469f8bfd09ae16dc705905b1c2d0e3606b849b020237fc07a8c8f01fe365407d8c15011a386c273847b09c6339c205838c89c71c043a486fd0e0e1bec02c8bb702de42b488690c103960724755852105aa37e430a883f1866384223dc19b0332385c5ef8e0a871b383c3808749011a386c07d8c1500b203fc6ca80f5191e04046ff80d7017a0e3423b8b991c2215b45ef91d51c1635441d6908a871b1bec0388bfd1c162f7c70b893f106e345a06ecd23182902360808dff056203ec60a805901ea323c01b807101fe365406b8c110df6023470b848103361ec2046c0d7020203ec07a8c8f01fe36547068c15006e304481c86fd0e0e1bfc02c8dff011a35440b5819509c63aac044936101ba38446fc827319ce11fc0298e0f0c2e183ca0691f0811b1bf438386fb1c1a04046ff82b101f6305402c80f5191e00dc03880ff1b2a035c23d8bfd0f62382c0cb8d17022e02342278e110a1a0e340b281671d560d846fc408d811a022c13a816722d237e223dc0bd017e02e423f847b1c1e38444ce850d23463c325e6c195032e2e9e6a88ba19a9a345a0e7c2e1039d2e560c7825924c1131e0ab84c7126d2dee31a8379054e40d404c921696c3081c9ed481585be413217cc20f05b61b2c40688150ec61dbc3cc828725c60c447f182f91f5d2d7634e86b8969b2b0c09493130b2a4f449eb94c121f600ca561d3d7290d2ade01280969567091c5e64aa3857a5162306cba70d861832533c34b251d0d4e0ac8db721b5071e0e381231e9e1db43b78fab0f22)) (q (ReplayFast.packedGroup 6 0x132c7ab867b0cfe0454947813f1a2e004460a804b0836103c0ee8e190d7e383c2f184db143617b450e40119c2a111c01e8c110df61bf4392879f07e6004440d84d90a8e385a08ec419182a3834089c0e1007a102c0358e5f1c1d03f636784471c1a4f147fa8d1701fa106420b840b182a3864707803d1d6a1e743d2893f1356385c1298e1b1b7a37fa07ecf571dce03e69098e1681ef3da46ca40f1825a045426540dd8922190c70d40b98cae386a05bd1851995023e7fb8d16811b11d42398e1b1b7a385a044c0010fcd010622a88ae8043000483c8e0d1aa2339c0b48ffb1c2e10642098e13173203a42ad81c9000b1d3464740018002323c0778c1501e637fc0108e17016e36540468e1301ae01046fc8005051a40e2020c19b0ab611cc8998749039d00160008c8f01de305402c80f31bfe008470b80b71b2a066c0468e130ab611cc00286810cfa1a0c06b80bf040209c4710835d1aa2382c03983ad1b5900060108e17016e36540468e130ab611cc06b807117fe12943e387c50f961c1c3a480892276022c0008041006e373c6da8c150e2e37fc16a808e811302e467380b71b2a022405e816702d6113205cc08d1c26008470b80b71b2a156c23980d702de073205bc0211c2e001406080bd017e41a407e8c8f1bfe02dc67380b90e6603c4139827501ba37e46a881a1040209c40b68107208103c605c8709017a02fc0609069191e023470990571c1902e605e80bf018241a464780f71f5e305205bc0bd017e03048348c8f01ee305401b80050cfa1a0c0468e130172044c05b80f103ee3d441ed8223043a168c1398e0d08aa415c38783f481e303dc07e9038816f03f407b80532071022601084f921b202240b3808d1c26008470b8473000a02f408e943702be382c1b181a71bf202dc64780ef01e603c460a8dff1b2a44cc2ad83ad0e92525205bc0050112059ca1b8e0b023a02f40af83631bf2008470b81a7011a384c23980d7016e37fc07c8c1500b23ebc5fd40b7800a02240b3811d017a057c1b18df9286e382c15c80211c2e069c13a80b7182a03dc6ca816f0666339a05bc08d1c26008470b847301ae016401b84e3106902260468e130042385c239800501ae050c647827b1b2a03dc07e8c151bfe0cb41e88d17011239642178d50811300dc02c80711f121c2c05b82d3011110be07e8dff01ee305406e91ee87a304647fb432d8042385c00281a1034a069c6a88d171c160cb48a0427b8286323c0468e130042385c23980d70ab6073670681c988aa239c8284143811a384c0108e1708e6001406b80ef01e603c460a8dff1b2a01640e481431c160eb4157913b1d561d0a0e4c08d1c26008470b80f11b2a156c0778c1501ae345c9c787470dfe2f4c7064021800a023470980d704f6365440b8e0d039a30545e9803d0df61bf4380872f0e0e1d240e48d51004241444c581cb191e154c0798f0d1bfe13e41d6814b1c160424398402187a2323c13d8d95039235440b48ce7009e0014089802102590726706808d04f6073460a8bd30df61e6c01080051c2602f408e816122e207221e8ce0d011a09ec0e68c1517a61bec3cd80211b2a001470980bd02d616dc6a88e11023a058427c91d6839b008413d8d95000a02f40778c8f039a05ac0b78d5119ce233c199c04b11110736706808d1c2603bc6478021000a09ec6ca881720a21c1439781cd028650dc78c8d171a4e35420e6c08d1c2603bc6478e0d20a21c2c3a480f91bfe001413d8d95102e035c80b8e0a80433834002827b1b2a205c0468e1301ae059c0108d51085e03e40778dff191e44bc021845520a23d7438587490cb6386c1998e0b07a20eb41578929039a20cc2b084711c2a127e2098e0e885f00846a881671c1a001413d8d95102e023470980d7182a2f4c01e90830df61c044c58c8f0e5e1d2407981cb1bfe154c1d68f0d1c1613e40a1838d829602560848d168043059c706800504f6365440b86810cfa1a0c0468e1301ae02fc0108c1500b22f4c84186ff191e03cc2178093012a37fc710899d1bf23844237942a8043059c706800504f6365440b86810cfa023470980d7017a03e40778dff191e010c22a905101ba1c2c3a4865b1c360ccc70583ad055e073424f8021071a20d240bc199032e382c398c1431a2d16de0b785b68ba71f3c6a8427b9c1a02e406080bf216237fc05e9069191e03dc60a80050cfa1a0c0468e1301ae11542e98d512106268c0b6827304f6339c6da811300a63d4481f83db0b4646ba2e9c0bd017e03048348c8f011a384c22a80b9216237fc07b8c1501ba268a0e4c4f90391037600286810cfa1a0c05f827304ea03720e4d1d71c2103767108df8800f158468e40059c1a001470a80dd182a072464780f11b2a0234709856101e637fc003842f17a61c0c3e6865b180a386c70883e520b2173421441c99c1a2ffc05c80c1000e02fc0e48d95216237fc06e8c15011a384c69189a30df609d43cd8df90cb6386c30a8c031c21072670680dd182a001470a803718221c0c3e686fd0e0e02347098561000e02f422a9051180a44340e445b79a36339a06ec08d1c26037470780f91bfe197c20a8e1881bb001470a80dd1c1911369028d5081bb03dc6ca80ef191e023470984550086418c3e487a11d69001600380dd1c1e113464785b71c1a0234709845501ee) (ReplayFast.packedGroup 6 0x5132045c0471a2e00449fc82a9008642940008089012a383c7fa8d95081e30542568df7191e036403880591c2e16140cd86d10dca3e6c136848125620d947888e1a808f025470780891c2a010c00885530002022c0888d51039a011c709840d03261bec38087250e9250e470b84ad0aea37dc6ca8927191d011e0e68c15011602547078e0d008e11d484a8e1a8117010c05a8d51011603dc60a804b025903de6ca8e0d008600442a980a50e021d244939021191d022e70680890086004400080f71c2e15dc0d785751c26050c7b48c150116011c6478475259a386c14c87c1176a019207bc0b51aa2022470a80110aa613646069438816b022405a8f57237902d605a8e170112385426c80951c1e383400885531b2a160c2078c15014a1c043eb84ec816b02240218edd0995029601e8c10812b022470a80430022154c2658115012a345c26d8d890faa1e94392893f0ad23aa470b8d091c21025604484cb022a38341ee8e151fea36549b38ffb1c2d022e69187030f9a1c043a480d9008600442a984a508e611d42378e171c3638448b8807f19de35446ff8927011a3652044c4f10021011e02180110aa6050c91490051061010e008855302ce010c647804f030605fc6ca8d51032a38340238e1301d2072c3a386ff2452022460a40479c1a010c64781831b2a05fc6a881950022059c2a98047182a00f4036c0e1130a072a023c40f0022383c2568e0d07ba106470a805f0086323c0c18d9502fe35440ca8073030e013c0b38011000202940459037052245ac7748db51bf2385c02381e90dde1e9c375806d0129022e2a98dff01ce072c3a38f970dde385c14d841b1fa5010e706804301b2036c07b8c148087059c00885530086385405a8d17011610642098e131c1e11c40e4408b82ce154c60a90831c2615ec6ca808b271d02d60218e150022059c2a98001021e3fec70b806d182a420c709857b1b2a066c797408b9f5e1d1a021c0010116345c02180b51aa200442a98d230e021d244938ff51b29010e0458d17021e059c00081b102f606046ca804308aa113c7098e111f2201b460a83bf1c2e14347b2826d256204ea021c0430002073c05ac06d1829022e273804302ce00442a980b509b613647078e1701fa05ec6ca938f0e8a1c1c0458447089e267470840fd8926010c0b380110aa635440ce810901fa111c09740fd9aa204240ce84930022010c0b3855301fa04be04587050e161cbc3a4814b271e13e439a8d9481fb04bc1e980430102059c5db8455089e11647098e11081e15d42b98eeb12da30546ca912f176210348fc91ef1c12248417440b58022139c1e9804302ce08043d5870b016a41440458e0f1c26111c2278e111dd613e407e8d51033a1ca207ec167133a05ec70b8d95077e03f2100c1670022154c78187491d524e3c6a8817b1b2902d61ee80430aa6192437783fd0ad2384c70b80b508fe38442ba8e1b1b2a42741399075189a37fa0e7cd2301b241fa0a4c489007a383c00f805b000203840cb8e091ffe42a437d944b0e5e1ec45ef82a91c1603541bf81b5029235420c9cc151a461ac41258fa5191d00ee0cd80e90f921f2c69f86ff0e92348c01d9495191e0b5c6da8fa51bfd050e000844708aa37dc6474011828638540088e13032638347ab81cf1c1e09c41008275191d073e20a8c1524521c0c3e681cf180a38444b68eeb0b9a111c70d8475106109d60a18f571c1a064c70a80111c2609d47078415182a48a438087d7039e13b213ace0d028638540088e1307f24ffc21087ab0fae13b42b085571b2a385c0d781831c0d08069ff804308aa48f20c9c1430022064c100427189ae136c70b8ffd1a2d080670a8e131c1a3d5c20f8eeb1c22112450581cf8ac2155c6ca8f1b1c2d064e70c81431c2a004470984cb2252514433d8e0d08521afc07891bb032636d438b82d8832716949a5921e828700447098001099238340a1844703263b3c60a4193807a48a437e879f1d6a0fcc1fb8e0f07b60f7c2088e111c3201fc4b686570b4a386c6da90950bb23d420a1c1430022384c50384a1142d050e70680111c26050c70783dd0326073460a803d233a48a20e6c0011d9d064e70681431c1e000422884550892114c6478e39009e37dc6ca816702fe35440c987e71829064e0ca80e924521bec380872f0e92072c2ad8e171ffa345c26e80bb1cb1050e27a8e0d099200042098411182a386401e9229003e1bec37e872f0f3e050c22a8449191e384471c804f1bee3bac1f2896d1b2a059c0bf812909f221446a890d920fa06541c64143942217dc1fb411d807a044e914844907be4672008c0111eae03e207ec40f1829004600884c901f203f486e40118022000408940f98a8e03e2089c485096903f6a089096802303f4089811d1c1e121c9ad8e0d09963d5c33d86bd081e102460a92db00223c2c0a140118cf61af468b8193002236520c9cee70287385c09acb8323f62b2a08ec1131c2a111c08e8d951c1a3d5c1ee93671c2e129c2a48193036a06e46a88d170212136c09a87270e5a1e7c3c683f123f613ba08ec1131c2a38347ab8ee7237a3fd470b8d511a2e136478286ee8227111c20c8c151c1a00f4089840b1c1e3ad43d187031a4601ac64780e3052a37fa089ce0d083230540898d9481fb1b3c22380fd1b2a047470a8e0d278a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112461984a5182a1f2420e8f970f4249dc70c4043800a384401d8e0f08ee017c03b801119ce000470680430912106420b8c151c3203848548fff003e512c37d847b0f620aa406a81b50372354468b81690291010e70680051c2200ec7098043083a305491486fb0f36076c8eb40439c1a384c7078e19008635440da801f0002197c32b8dff26e2386a021c0051c22384c224801119ce011423b8169007e323c0218db50b4a1ed2021c0010cbe195c6ff8e1b05863f3201dc0051c2238341ef840b1c2611bc2248413182a48a48ed86fa804350cc2a340058022339c09380051b2a0084647816f007e102c0108c8f000a36540088ce702de00fc7068045024e02542238419039e3052010c0051b2a010c70b819b008e118470980430042059c02384611c2600146ca80431c2e156c23980891c1e03a42238127094a104c01d8c148087022470780051b2a011c2308e1301d2049c0088ce70086104c6a88c150f9e13e47e780b4804300146ca80e91c2e00842ad81ca808706d402140898022339c0028d95014635440b48195020e01cc0458089008e118470984471c1a01fc0008bb701720aa406a81bb011a382a05cc47107ba017c07480450f623e6c7c28f830f3a3e5c2af83f51892083486840a381124844045c04708c2384c7068471000a365407484470022339c70b80210336156c0e584a502d21f246a88f9701164ffa044c04708c2384c23880051b2a03a4223801119ce123c21a8e170042066c2ad81cb094a059c0b487c51aa224fc9278d16808f00146ca8e0d0022339c00080471c2603a404480d108da123424784911c1e385c0108e1b0336156c0e5816702d2429c0518d51182a006491490a902c21bec27c81e70c7e1502044c0b9000a3654093801119ce02247078eeb133a13e42098d510f9e3052044c0b9024e022460a90a700920de406e856f223103760448c150092429c05c8005002247549824089808e384c2388e0d07ba017c05c8527000a3654074801119ce01142158bb7245242a437d87a50e5e4ffc34b80890aa6157c8ea8d5100e6041c0ca8169029640b437492cb09720bdc2c88f328113011c7098e0d24521c043a4847100be02e40028d9501d201fc0088ce70002022406a82a901ba30946a840dd80e606540b48406817300146ca80471c2603a40008e170336156c01081cb02ce028c00e84450022443a010ce0d024e1d1c37f9229182a127c3a18e0d0e8e1bfc9148c151f2e385c0028d95024e00449ff808b127e008468b4047800a3654093840b0129001609380010212323c002848508c203f2002ce0d00fe00047098005182a016407292290df60374707848d008e03548b08c0f035a385c6a88e0b08e63d34046c2bb10320ae2023c00100fe049c709800501ba383c246896d0822011c68b8e0d182a48a437f80cf1c2630540728059000202e470581a3033a02343d48bfb1bf1067670c82d91c2502e670c8e13059e02e2023c1ab0282011c80d40dd9c1a001460a92290df61e9437f80e500b2049c624819d1a2e045c0d58d5100e603740d08e17091e1faa06ec47100fe00047cd82a901ba03520cec471024e023c7068005182a48a437d87250dfe039402c800123ba385c2b891d522c235441548073033a3e6a047c01119ce040c082808e800b0014084c011024e339c0e68d5102da00fc20c8108839b3834093801119ce045c68b81051836385c0e681e91c1e2e6409d41e98816049a0e6c127022e345c60d8e17034a0044673810500b601c470680011c2600fc06f8167028611cc707848d181e104c20882a91ef2064a0a1c4710277477426f872d0f5e418208bc1171fed04be2ba84b4824f004426940b589263bac223801119ce154404481b5035e06ec3a287430e9635446ca8e0b0e0e1f340b480b520e2384c6fc8615094a11d470d41158022339c0d581b10ba6365201fce130022339c01f8e0d20a21c2439181270022339c0828107174d04260088ce71aa205b460a80d926c103f62bd84b4812b025420c8c14812b0254707801119ce000407080fd0df61c043a4810902ce05bc647822723ee143470b893f1a2e06c485291411f2209a41b892b08213121400084b50aa615b40e5819b1c2d03f607080f78022339c01c806a812b00446738419182a00e407089851c1e106460a80e10022339c01c8d51032a05a4273849b0856072c03587cf1c1a1bec37f92f10f4a1c9404a8ea920c2345c0dc8b98816b0044673844708c24434647409580023e44242801119ce1ccc81680951bfe1ea41608350812b00446738107032a1ccc0a584f900023e4404a8e1b01ce072c05a8e1501ee102c70740f7832a01cc02f847f13c502d62a984850ab2152470b409585860b3c6ff8e0b01ce405a045c4df174102260088ce7037206bc0da8d171b2a35440b4938e808f1b7c358404389263092008c0110112025470780471a2e010c7ab8ff50b0606e47654043812a383c021808b081e10340c9408b8dfa1e7c04a8e0f1c1a022402180110002103c256840d182a37dc70c8f13007a323c04583db07ca1014708844f16ca0fd2045c0951c1e103470c801f081e011c68b810f01161a0c33e8f510495022e04a8e0f0002010c00884ad1bee323c2068e19003e1c043a486ff090e011c68b85531fea36544938d51214a022c8a090590d42) (ReplayFast.packedGroup 6 0x89e0e580dd09e213d40728a2f143a139c25c851b25e24e2c84d8dab139d083607284f5039613c451784e721ba289c28d81df041a2844313845d23061fba106c6c701ba13d407290a30403273c0f4c6290f85077e27a80e5143a12e40e584f1145e139c3f187f508ba28443198f668397039427a8a1d09e2072c51740db8d8e437421590d9028a12fc87a8a110c4e14842b5882f0e3a431c3668fab0f7a1dd42688c3521c6048c15a80db1fda0c4206ec0e509ea28742788a2f01ba072e2968a3c81bb072c07284f501ba28d431284f1297a28bc50e84e703be216c9c592f31479077e0e580e509ea037451a862509e252f45178a1d09ce18d40ef89f30d8e20fc24d8f272715077e51a94bd145e127456b8a112716081c22e87ef0ff63b643068401147a18f41e141cb81ca13d451380e509ea13c45178a1d097214a406e8a350c4a139c36294bd017620fc215849b271618cc23240dd81ca13d427894bd137e28bc50e888709ce072c51386c5097214a42858a11267a077c09180dd0c52273c5dc94c11e2a044440590fd13e5037636280bb01ba20fa0efc0e509ea13c45178a1d0a52139c362850b142218dc25c8887290e3a8c4e784170c524b1423241cba21e048c0e587ef0ede345418841cb81ca13d42788a2f09ce2ee40e5852708ba3dfc50840e581ca13c40ef91fb1455077e27384f101ca285c8e488250dea21dc9c38bb90c6216548448a2d1462494c31f8527267224f486c9291221e110c4e58111298103960f481df09ce28ec4b2881f0ff6039451b858d179d039627381df143e2ee410380e51426189c86540e58906039451441e9a112077c0f3d1fb146d077e0f484e70d12079c353881d1d8e077c9e68601040216547b793250c7a283c6c680e5144908062788a071436120c909925283d347ec273868903ce1a9c40e8ec7103e1f740ef8a0d14323dbc992863d146636cc241842b24e5079e0ef868909ce17c42fb9387141a28cc31984830b36288c355853b097228620efc68909ce148425081df03ce17dc8ae8a1883cf1484313922083bf189c27384a125ba14849c389110a5a422450d41cf963e073c50b8a2113da28b417b84b90e9d073e58f92f91dfd073651589ef141a148466f41cb897e144c88792a924cd06c61708892835b17fc5ae4181830224da0d5c2bd203903c602980f0833b19ec34184c3066d064e64080e101b2321426f8c60830b37646f0414b94ba2f0c54041498a4a1f6a09dcf6d1fe247f2097cf6d0889049e9808c368243512c426411da89e4a7a08dc213041e2afa00fc213003d045e1c99434822b3f0c99684d082273f0c996812082134c0c2004107a2922204a3640fd89e23d5c25440f98b2a3fac10c821b27b2110c01940f78a4e3ab2074c4b11eb9039634693871e46469406ec49b08563cb205cc04f022205fc09640b5845e0002056c379013e2e5471940ab8d164a542e240a584621eb2051c0990545025662182471cad023e3fe8c42811b1b0c7c3408b8c7a4b92022c3810745010e314820f276600fe2128ed680771894109941f0ce2468201cc837027a046c2674011800a004401c86250cd6084c01cca97043e0bac1a58dc9003f083c4e640118bfa0016175821f1536487c1a58dc8800338340088ce7007e305401c803b003e36540028e110226384c243840d1c3209446da80010dfa348c0c98c8f0d62061484882f1204e118a000c01119ce00fc60a80051c220f7c01d80390226384c2068e1904a236d400f8d9500021e7c7be83f3088e113c647928502ce05f4021914c807f049c209803b811600fc00f8d95007606ac00084f103bd00fe00f8d95007606ac0028e110022339c0b3803f182a00e40458ff7011e045c08d8d51008a15c42bd8e171c26068427e80e50e6d022e00f8d95007606ac0088141251e1332022d32101f100fe00f8d95211e00ee707801f1b2a000468b80450076137c26d8e171c2a407c0b3874d191e106401f403b800a3844707803b0ad2001470883e108ee473a022c01119ce305468b8105000a38447078477003e3654706813b008a385c26d81af1c2a15c404590971c25022e002811d1c2100ee0088ce71a2e04140028e111c1e11dc00f8d950002111c01d8e131c1a04ec70b8489025d011602290610f561ebc781870301564e7a01dc0051d86384200fc03b003e384c2ad80e9000a384423c801119ce383402283df0892439200fc03b03360014708801119ce3834022801f011610642058c151c1e038403586ff2851022e70a80051c2201dc706803b08f2066c00f8047182a0f7c20793671c1d007e01d8095003e305420784191c1e135c70a401f812a02b4154801119ce383402280051c2200ec23c808b00d61bec0528e0f2152135c49f8e151a2e105c04680a31c3237fc00f8c13289502960088ce70002102c243840d1c2a3864390801f1a2e0354051c0051c2206c44278114812b02b404a8c150022339c7068045000a384401d847900d61bec38087a50fae4184707840b1c2a15642764095800a384470683df0076103c20c8e0f26ce3852046c001055e0aac1588e0b1bf2386c03e903081173c0c38080ad01ed022602c8f79182100ee01d8126808f01640708f790149010e0838d508077385c021801119ce383402280051c2200ec70783e108ee154c2b68e1301d2)) (q (ReplayFast.packedGroup 6 0x139425b84ce801f14b429182c50c4e12842a986930592191432386c30a161be40418567071620bc7d587c30f7e070c85c863f0e7e016c08191830fa20e043768167069a02140438d7b0112003c085810d02be13540b490a517da103c6bf41699a72103c5ed415f89ca0f8c33b410d8d8614b4323863f0d2619d417e84e51f3221ec22d410b897a0bfc086410382ce0d34081808702d6360c8528d3d001f4fec7c6875f001e042c12e83588207111c22f8cd7008e429c629405b888e059c1a6916f1a0a016c2a7848f0926040c0b5845f008e3e644a990a71895040e081815f214a36049888d7c82bf34ec9888d368207136c7c68d7d0206057a02dc447036a06e40b48cff00b626a47c68179001e042c04393f282d3059c0b4816b122a33846fb8c688593148c29686931b1d0b16231845908a20b142418476858b0b4c2288633111a166c0b3834d058a030c16442c588de180c34e84510b361164291852d0d86154c2a3847b028e344c8ab87df1e7218f43e99147246e177416283f909c2139c41786b90ca6195432886e31cd24234759447b8c0611ec51185230c4a020c4ec447b914627ea23bca330c4a0cb4512446f86ba116429186c31f0e28d2231c45908a20d742918167069a4c9498588410ede1f74689846327122e3a231d3df02463d3a22cd44108a24b6c1ae8a39264a21043ee8d131dde289a22ac1231585114622c84550a4614b4361845108c611bc9a8884120462832237ca0f0c06228c4ea446388c60f644fb44638a461b0c420884920461e646a78b2e88b3510422aca1106bb148c29686c306ba430a228c6c3264a210c41084511422148c98594411419114634984e906ba1a9a226c59510d24f245f08aa28833055446a887d0c66471c788861a87ef036c1fa83f7083202344fa441987ea10644f2843513da148429189e7121626d220cc9e9086a27b44fa86930a5a10641fa8605089a27ba20cc3f5086a11544e882e108a21a7c4f689f50a5a0eac20c845908c639a42a384bf288239d47a3446387560bac14887171fb64034a5582730a9e36bc66c8c5b038a47ba22ccdf31bae3f6c806854e88a3081c10989ef08a216c222ac43513da27d429686c3258e3d0c378917d1d8e081c4da82d105be270444189e70a425092228c60507e911364fa83f50c0617844f8443587ea10d438889d11ebe27c417a91c50266270446689ee886b0fd47af89f1086a27bc2c689e513ea1064312863f179e0b84407443587ea13dc37086050d7252fc360418189e61b848059125097e0604527442f81b6237a20cc3f50bf20fdea2089ee87eb27cc2fe89f307ea47ec4f741758d4205d21fac3f713820fd440e8ec713d227d4431908913e24c94202d42713d90fde1fa881d1d8e27a44fa908913e24c9431f89ed13e609cc1fb83f5103a3b1c41286f5104227a44fa86c325c24f744f589e5087a503c4f3814913690fde42a8bb887eb27d47e089f287e71a3c798882125122d8435443f1a65e2ee4798928287cb3cc4410830b0cda44121eec62b0a42244a157c6c30dda1dec15785b287b7048c1e9c0db09a501863678061275909e69eb8278822f1aec08b40a386f2028a1e8d1ff29510f0e1bc920886bf4c3434d41b383660d7a1dfc64b1b810e3631a94d482c718d40b1437f8dca47d20dbd159036d0d76274865c86a3043ca714333a78a5342196c6c50a010c7e18f9322864f18a486a42f18a424602174c59f1a810b662cd860885af18c45d842d5860203e493d42d3838a16aa15cc37306c90ad668588b482c33e3c0b042af85ea377c88942a9828e0c9c1ab429ba89e4b2214ac63529010a1e3c88fba84f73ae421293dc83e312fc88788ed271205fc49b4175a69a1a120b9c6c50d9a1e2458493a706ae14e40f88fb282df09ec316821705be0a1c0b9831102de05d494641738eea1dbc366879102e63f8a13dc2170c5a1d943b587671e621e54188830b1fc619c40b886cc84f303e45dc40fd895a463c27880fd267e12fc9668f8b291d09d67ab9245221d09c68068fdb020242343d492b084971b147c34231a13e19bc7c342278be63952106c21305c2095c4818750840352145dc41cb8c7e17c496f411d823a3d5c2a8411d823a0ddc0da93371c46039479a9461206e253208ec1d90f1503967ab854681bb292466e40db81ca13d408e8a1109e228bc2738a1d01ba072c06d820d27d2289c313845d0fde14848c189f30ede080490f805706210836517862708ba1fbc290918313e61fb47638a1d041a0d4c9f48a26841b28740488af9147a151c53f8f448403139c27884f501ca28bc0e5811d142211743f986f501ba00943138a2f139e4f342f48a88823b036c06e80e509ea221c2788201146a51b45a692db0c6e041c9e789cf14723e8c20b8207257a3fc43148f2d2802471416e91d5091e02044f08287023a1d9468189f2840313d427880dd039603945178a1d09ce168c3128483144e1b1425c851b2136487c41f80bb0d9a126c215877520ba0c44091827881b7037427884f501ca28bc50e84e701b627cc86d8a270d8a146c0ef820d21360802106c0e509ea037406d89f321b6289c3628373039613c45178a1d09ce28449c5845d25e24c243f7842b028a42cc6f58a3517723e5499a8ff081b7039427a80dd02ce13c451784e7041a10ac11380db144d) (ReplayFast.packedGroup 6 0x134a024c3c3073212cc02481d310da01cc038807500db019c14b8c710c1e31e2024c4b309ee3d7c370855302ce161447e804902fe01b420d920680db01b4286839107da00c4284811100e201d48b286310c1e3cf49518bc7190e08ec1218c8c80db000c058807700e2320c0368bc8809301bc37084f70b0a12cc47e81b51d9a1b4c0b380a9001601dc03a81910092445400c801d07220e2c8b2826d19d20d14613438b82b20e2a1e1d25b06e60e2a1ddcc6f0b8625b463b43998c661b8427b88f323b2465a1c5c07100ea219c42b886121ee1e143b3832683e307c41c584f3000d0e2e1c588b107322344038807507860eec1b7891f21ee1e143b390bd13422ee4314948a8787029c319852512a90eee2a581f087334b640f8438b83e24b641c54397a17a4a843b2438b91a207c4a0789a100ea1fda0f8c355136207c443a8355130201cc03b90ed0a561f7c3f287e31e621e2442390f7123e024447f8695278e1b641bd863d0b1e4b5c46841f183e20d5627a800681bb21fc038807501ba0e2c6468c910c2a16e464d40dd90fe0d5403880751956185406e438b80e216ec2de8ccd0c2a328a1aac07700e2413c649432d8a46148444d41f1865a22c44d889970d8601bc0f884c502b232e44aa852121721efc0f488d104d22e0487e8cf100a2435a0f8c91f21ee1e143de8997217207c44aa434f8a424dd2196c9970a4626c4361807300e20cb41a780578d9a1d0402b8178869f18a4468432d932e148c4d8832d0f721ef47d5922521ee247c24e89550c5609e44d0432d932e01dc03890e312aa12740f8431b8b9e3b220cac195033635da17ec67f098612fc260813115720f0c01942e38d4a0a52169c6a500210b1631a8010852712fc262905521c2435a0e7c0d324950736319846508d6026c07241c9872e0e6203fcf4f07ed01f603e807f018a031c5f2419f8262088a064c12b025202e40bd80c883273bec14f417b9ff20a9a098c0310c6a1684098416b80fa037a098c26701bd04b601990d72329044e953822281cb01fc86640df8c36505c30f40c980664bfc0964083809a1082006c1f31a8500262f985f91465001e17e819f0192020c7ab800709a604ac0b58ef3001a0eec2a384cb098205ec8e981931c720f2406f86e31dc2188c33d86b90bd2048c7a9837702264d8c63c81c902621034204846d2426002410780e483930a4ca52823c833f1b8c8cd800709a604ac1bb918d11be037c37184cb1dc2188c33d86b90bd2048c7ab80831ea603240c982c5262a0c6400f80e5839e073206fcbb90107132c04180070dc619ec35c85ad1dc1002600384d31ea605ac1bb8113033e0724004804198a638b41238e648013059c07280df20ae0eec0bd80410e0a340400483df0f62398c1568e288393325c5e582471961067e6238e1f048e3972072c0df039201041ef8da681c331ac26d8cc8800f001ca20882309a5001e0728f570192064c00686e31ea60eac90984d31f8646fc17182d3000e510418d40079a2237c46f38d911816136c0708197007a37a4003919b033e255a18dc01f0426277451589bb144628dc1aa8ad707ed0b4e0b5833f237e00347a98fc301921b8c1e494971e0e08dc8cd840902610a4e169869d0ba21ae20ddc2e309a5039607280c98dc60d3c2c285892882032410f837524d20a4c1ea81bb07890326064832d0dc60d3c2c28589001a3d4c18d8f5f071604c442f9007078b3d5c808438b8dc63d4c26982c5067e08ea064c6e3069e1624a2e841b019100ae00e8031005610ba196c32d07ce463a1a7d441069e134a196cf5f0dc60cb21a7c1d902d60f247a986e3001a0c6c7af945d237e0cfc411823b026222cc17f840d22110cb617f840909564422169c23d01a61caa0c9c6e302d6064c169934e8637409468c8584862f2664901829e85ff124c82c86031df1064e485819285db1d347b48fc5277206320c9d44109963adc341867b1ea6134c0918f570dc63d849ad82e3067e019492182ff03263e044ee91b713bd064e7a98fc3043e0cfc11d82ed02460c5c00f8dc51f8e064a176c00d02d60f2478383e90261064e006816b1ea60cfc11d86e30d7217a47e1819317e204c42ac856120b2067e2068dec83270b441dc9013200e0bb43d482c304ae09541f492050a92484c5ee8df5032608bc0cf8de7296a37a218bc21f1812404c8038549003e484c6f842ff8dc63d847a989db145a47144e5400d801a0bf6371919a801b3d4ca20800c85c7012c8e642d3878a402a006ca1b143217bc4eb8a1b001a2862164c21314190b169fa8b7e84bb1b0c8bd400d845e0bd434c858d04262f3c3fc88010eee1f643aa8317063617146cb825503460aec32082e30019070e3a6903d054d05ae371920a82d318a477e415f96fa2c4c1c08b36821b130c26094c11771042e7a789ec820720fc27384d281130b844ff408597e204c44ad4083a62a087a02dcfb913d9003e291852d0d261b0c2a9835d058a189c25082c90c7e1914323850b065a1be48c1882f0f86020c2b3838b07021f447d5873f0f7e070c85c805b001e05141a7816b122a057c87184b7097610ac21985190f6e1c6c498897f24fa23a2007c52d0a460b1431384a10d260b2432286470d86142c37c80830ace0e2c3e187bf038642e431f873f23061f44273800f08be05e47cc81231352))) (q (q (ReplayFast.packedGroup 6 0x3efc9e340a991d60e0c4c34063a7be0384031826f06021a7c03785870256234a031c0e106021a7c079800306e6059c054800b00e201d41b5927f06ca018c1918325016620f48de944718c631fc2a68ca91fba329c35a86b71096528c7758cfb01b902ce00180b32882087a059c0e106e60c041b2800301e6018c191836b02aa1a7c03780b310fa0812059c0e106e60c041b2800301e6018c191927f0d3e01c403a80b3190e053c9c9896f193a09345e3414fa88e4d04a51849103da007a059c07700ea1d3404d80b31bf6309c1218dc6816700747758c2b10ea2ecc05386d50d6a1acc20f406386020dcc1b5869f00ee01c403a8e3f193e2eb42a6817d1c86053c6e18063013630ac5dc80b3131a0844464406380ea370c03b8e3f00e2327c03180b3041e23220a7c07500ee38fc0388c9f00a2018c059899b051e25da079c0e100de0a4a058c00301c222fc49c80f3126632e4495862f0a42250c05890b881e724e400188bf0a361b140398077128603be0f487e321d90386070800300e601d41fb80ef06ae0e043c08791075e0b6c42b40ef80e601d49b688d681c3000c45f890700e601d49b640c993da14b448640b396523902036cd8b1ab2170c6bf406388c24452010c06f01aa01cc03a8cf11aba03bc079832317c5000e064800300da31e4038807700ea32940318021197a41248a5402180ee01b4038800301663354010806302ae05cc66840b3800601c403b806d00c631e4a2d8cbd019200840b28c6702ae334405984df09b233146678cc1029e038456581538c7222f20a7c07100ee01d43f48ca481c301c403b8075194a173466985a519160a24657825308262f22064c02100c6000c036815700e201dc0698c7902ca319c6689263197a032424a81a91989032603b807119a205cc66a406d82ae018c010800300e2032406980d1092212341d280e1029e05948a2850f0c2e1a1434f869d031221fc75e818d00d903260ab80630042000c06480e106f233c40a9807100ea516c65081af11ba3f6c0bf41af80ea01c4678816518c632a47758ca30353137c059417f9eca00bc0888fd7219e11120a9c2c3200503860018cf100c60de40708fe520050386038800300ea32b40ab8ca900c600840b98ca08193055c0318021000601c430a80c90d3e1a741d0887f12da3af40a7806d02ca0382064c0630042185406490e7029e45142879406829f055c0318021000601cc0388c7b18fa05cc63a40c982ae018c30a800306f201cc03880c9276e053c63d8c7d031e31d436b812302a5053e1bc91e919e6000c03781a9029e064401980531f6103860c681888193055c0318021000601c47758445294600bc0bf816527420624059818d18d6332466180e109ba06bc0648938835f01dc5d981d30fda158c0da8959130e114c05d418d816601c40b98ccd09be31b20c4c071197e32ec63284df12c625cc295895c82ff055c0318021000601cc0388c7b18fa05cc63a831d18e505ce36b80b3133614a44c341578042151a031c0210006055c031817f266605ca0bfc07300e201d40a8912682e7000c039807100ea449c0ab884b0006059c054800b00e201d40b9836111ba32a464f93931ef61ad463f8c631fba329a0b9c15702e609b446e82c30b1d05ce0ab806f1429018e319806f00c6119a0abc17302ae0084001818d031209a467881b302fe528ca1d869f26a905fe001837902fd0636001802102e6317c012858f0c22534a0bfcd0d032105ce001807100ee01d41348ca482af00840018c5f0262009469a4153a2022492064c99b070227b2059c92f12e60e04486402180060de403784bf0166054c0ab80210a22110c22080c9097e00841bc80b302ae02fc26884bf0a22110c31a83790256227416c8267054a381434e8f50819318d41bc81e501aa064409580c905b20af2010c63506f202cc0ab8153097e34148ea8021092e0794679819102564b3a059c18d21b206bc94940b18f7a4892057d0f7120d000e04f8273015202bc05880b300e60a2c0bf8003036a24e44a5897713da189c28e8172836b01cc03b807100ea2ecc0e987b921c60a5c495417f933606d44ac400386f205fc145922d0126026404f828d1296189c001428f8a6a258a001c09f129625dc28e809301320de40b380a9000601bc039807521fa18d4134868106020c2461883691a9223c467282cf210e351479f8fad19f10a36037807300ea43f431a90b304d21a04184889f1862358c1b48ce520be35142ad8d64851705fc04f83450716027c039807506a60d3c14783911ac635e4146828b058e4eec5bd439180e601d4250895912120d5c3c4884907b22512147c09f051e12844ac838112110a3e1bc807300ee01d46c08d63051e0a2c30a86d51ada361c32c8d750d6636121c5c89f22da4e921a7c07300ea24ac1a78906868b05fc04c835313360f1c49c806f00e601d44f6835707021e24424923310fe110c2cd834517ea26542938ad926a223c21a2c63500e601d41338e311abe4eec86c42979212251c79d835683a701cc03a8fab03a624cc4c38357121d074e7d58f3900e601dc03a90ed0a0a43ac49241b580e601dc038898712e6438c3f08fe882ff05fc04f806f05fa13d4266404998b20122036cc9719b6170c664404983e21b84039807100ea13dc1e18049135a50fc0eb806d09ee) (ReplayFast.packedGroup 6 0x2f9c1238d68815701bc1378033022201241d580030d4a01cc0388c7918e6185430b834918fa514c9b4887f06520eea010c2f50ce601bc0ae8161004233c40888033177202ac0ad416180de01cc03b80751ac241ec088887c804301bc21b8bb902b602ac0198129022202847bb836d017e00820adc15b0005057617a8673000601bc19d80150156056e8fd88f68157000c2fe806f005a0c642d0859d193208a443f863d0155055e079804900061dbc1d586a5061a048c19d801081e7012441487990ede01bc13480f311aa23d41b8849d00920384134820706220c2c09182f321fa2584a5c837b076206f4867816081e71dbc024800301c2207476383ab00de03cc1a98013040e4aa4185867305e619b487e896102ba0dec7f7863d28ca17f44d391e512b103ce02488290f321dbc079814f840e3c7c07cc68305e6497a079c76f000603843ee830b0ce619d4336907701df01cc03b894f016225ea070cbb9040e0c44185812305e62b0c06ec27924f503263658504816701c403a889681631474282404980060124031d10500061a24346897280af43dc48b404980ae012440f8063000647ec40e8ec70f761e04037807700e202c447b89a70d1e037448b8269019202cc1bd82e725b2027c4c690e3129d02ce36d923101650376039807506b5032640f87dd0ede000c03980772512081c96c8013131a1274876897a816718f4900887e8163018c40f80b10ede01bc55b8bb901f2081c973927a81631e0487b876f11b602be68a9288814f09a455b844c80c7000c8fd8063119622e45dc881f0ede4a0a031c629103e1d8c031404980ae029c40f80af0f0243dc05880910f0243dc3b180b3009222ea031c20f00c502ce064863f10fe1a84318878121ee1f743dd806f00e601dc05992d9164627b4876890e81931e0487b80030bfa14f41ca88bb25b20322059cb4d28c2242485c89ec8163024449240af8f0243dc048891680c701c403a828080af015c45f862900e201d4058881f0ec6432202bc057000602c440e8ec7128602bc964837b074648c403140af8162207c3c080ae8163000c2fe86a90d1a24ba02bc8e1000601c403a80b1117e015c314893b07e61d9468a828481632384001806f014e24ec1f98783015e238c495827907e224ca053d1fb0005015e0388075072d000e0f8800310cd012603880750c524322001c00300ae215a001c003041e0b7c0388075064e1d9c3ca83b50eca3cc413e83110ce205c402440978efe3f82001c003116e000c04b88a500e207c444c8057111e01d419387611e72037204bc00300e207c444c8057111e01d419387611f5643dc44a87651e62025c44284bf224a048c6e288912546491c2ca88ac812f000c04b88a527da221204bc1f1000622644548057111e146c05840579116025c43a80a700ae07c405980ef1266147c0f8805712662214370807301c213cc8ab81ad0c7e21fa077c8850166029c039807700e201d4079851f029e03bc1ab82a90f0e12dc39f817902464062077c8850dc203ba079c63500ae221437084f321a606b4487940b10fd02ce02b81f100e601d4059893312f603cc1b8890f06ae1e0c79891b0816702cc05340ef81de44620a7c07300ee12e428f807505524d0c8ab837b0c7a163c1fb40b38c6a22140f8807300ee053c92d8371016624bc3c387e30a0d053e28f807300ea053c3f2878906ae03cc1b88434829f01cc03b80750a0e03cc0778e2512cd03ce581888481df0dc448640e183e224ba053c003012e22a402b8003114a03743f180a681bb01cc03b85071141029e44286350dc21e1c86980dc812f000c42981f100ae01cc03b8071012e261c4a181c502b612e44b9409780ae01cc03b81f1014e42dc39c8f3921da148c0e9873b1e621d0402b922d0d9a000c03780e1012e486c4bd40e180de251c56b862b040e25ec94482d511d5029e0f8886680af03cc02b888503e2250c05386e1133642dc0e2873f0f2e46a2053c05701c224941b88003014e03bc4cd40a781c2015c492837101e6221492d93bd014e14944ac40f380ae000c45b40ef8daa3b4c19680a681c3000c02b88b700ae2214070899b224a048c88040e180ae038485b87391f5643da070c1f11285015e00181f100ae038444c80ef093a241c007892e81df03840f880570006226429186c3125642e4313883881c301cc03a805701c242dc39c8fab06ae1cf43de87410a461b0c001807700e2438c90d80ef093a245c2ca92db02c503be4848279129d038602b86c3000601dc03880e1093a09e4196889b115a18ac89040e18006015c44a80dd11421e247f340578c6a221400181f100e601c402b889912721b84869890721ee1e1c39f91250302048c495852502f1015e31a86c3110a000c0708371093a09e492d894b131a18ac454852500e601c402b40e1910a000c070889513da1b0c03980710302242431385250f861cfc0bc812322490386039807506ae1e0497b40dd800607c40398075112a0d5c44c40b383e202ba058c6c5009102a627888de80c71c4c43f400380062212024c07100ea0382001c1f10092018c05880030152266c46494e111e102a600180b101e6018c054922d016502a646288eb01520bd45e240b380e201d428d80dd0166235c070c6290505037628d807300ee241407788b881670e0c039807721da)) (q (ReplayFast.packedGroup 6 0x18148a486790d7d02ce4fd81c5144102c62fb92d0815702fc0608988814309642ed408d8be624f2039c1ff046501c61b9925a80ab18a40e2805480df4f3c303406395d647145584057816a2b8a021ce9b0b7a3a0a01fc48929b90016038820700c60fdc17b827700ae28d431880051422010c313806307ee1b1c376400580de26fc03183f700ae28d40028a031efe289c0a3803f0eda1dd479c8fab217e09640398f9525b210ac51790ed147901ce03789bf00c60fdc28f86c720ca273a01fc071040e018c01f407180ae2ee451a406f80c60fdc3638057146a01bc5088b4d139e28f4038862903d2460c3f1884100e501be02b8a3500c60fdc17b86c70c62189c021806f0dd9018e51e8057146a18c40318a110086189c0028a030122278403ac2f5175e01be7988d150615018e0028a0306de015c51a8dcd00de0014501809113c228f43618057146a221c55b8169139d015e51e86c30426015c90d877500ed015e03a89bf00ae284428f806280ef0f6c188407580ae2844361862500e2408c89588411e7201ce0388633000a280ca308a2f0906289c94c918b147201cc25b80bb143a10ac3ad929680e70014501863328c228bc44384832532462c51c859b144e01c487080730c7a47a430c8bd1085627842819351278e05141fa837b23a501ce94b8a1c80e318cc0028a0328c201be517851b00c7120c51340578d86168c0028a03088e015c31a89cf243e018c2cd85f90bf60f747c389bf145e4d64a3880db097e05d2031c0570c6a273c6df8a3880af0234021c0051406149429089bf28c228ba01fcfb907ed00160028a270d8a0eac01f8a1126b2018c1fa8627265e1b34798876b00ae010c03785b1040e0c2c179927b139e0b7ca5b8eb91daa0dec12c82b9137d01be51c8a110d8a189c3e1888700dd010e02b8a39007e28440028a2726b21b1431387c300c60fd4443804300df28d48688207243e077c56b82fd0995010e2f48005007e4d6451386c51422189c38f880d0d9a1e6403183f505c23eec021866306f6169c4e7405780ae28d43008057279a28d202bc005007e4d6402b406d8bde4a02031c005007e4d6450880630b1628d2031c005007e4d645088bb9040e189c66f403f807e0fdc51e838100da071c031406d8702001451386c5137e2cac0a3851f2446172c90d820702460cec51a4063a732273a01fc03f110e018c51a8ab7139e01b413780db235501b616f86290b2e0dcc46a81ed0c7a21ac8f681bd06f60ad2031c03f0c662ec41d586e700c6273c16f85a3243e00fc1b98633110e28f440a89e100da09641378d93235615e495e8ec080db0c0401f863306e628f4002888724fe4ac41b2836b23460dec0aa92bd075e0b6464c94990f1e18f49b24063807e18cc0028a27013e018c28d9197145d018e00280578496289a01fc005144e1b144df851f00ae28e401f8a3502de486c86889cf0f321dd40a7403f800a289c4df851f0d8a221c2ca8ab722924f3c4e785e9040e18a416f803f264d015e0028a27137e147c36283ab110e015c51a8ab722b2273c54d85e90085015e0028a27137e147c1254005800a28f2024c123015900163618057146a00144df816f139e189402483f5093a284429286ed097e48741038ad6800b015c02483f507560d4c002405780920fd41d5805700c61b9c16b406385c2018c4f08d152099018e02b804907ea287434984c502b250c42ca8373110e399c1bd839b25ca419c57d93372321015e02483f5110e015c55b804907ea09e402bc9bf0d86273c16f8eef1422083c76a4055a7824cea024c38105ee2f144e7902f12d651cc1038a390b2628d2005c2110c5a0b6c3cc876b27560ebc13f913f07ed000e001800b103e018a005c00b00c6000a005c00b0f0243dc00187dd00e601dc02485fd121a24942838275121d01263c0800b040e2ee4109805680171f743b7876300e601dc038807501e6002c024820706220c2c0918675221e015405982850192251a02ac07300ee230405888c48093002c079800310421f743b7876300e201d45dc801325d2012407790bd11822194462404986e601bc8878159098a04ac09490d7245e00ca005c76f0092002c103831102460c2c33a80f30ec601c403a910f00aa01b49c888c480db1f743b1807300ee01c403a85050d96147c142888e80ab1344261867f09a643fc3198049075601bc1b98bb1043e041c0368015193222d402a929a80db105c95e405580420dcc31980490756000c352806f116a513c07486e6804318cc21b8f930c31002e31980f300921dbc1d5806f0016006c00c8bb925d201b421e802106e62ec48d581cd0256026c02a857928cd00863ee876300e601dc0388075004101b63b792e90c661f743b1807300ee01c403a8f632936013c887802180da42f44628021111d01b6039807712f622b4010c51f0a09002e319800b09824d6c21d859f07de102c232400b80de1dbc07c80f3104a200c0ab802104de005403780f9004209bc0198ec105ea01cc03b812302520444188893701563e2c7ba80a11f3a4afc7bb80c100162fa41268d6a8017043c088800300e6185430b8bb926d2056c35085510bfa25b443f806d001605745f7824d1add002e33686730016171a036c04900e60ca41988d471ae20eb46b3400b801601cc0368cf71aa6050c6aa415d8b86) (ReplayFast.packedGroup 6 0x1d429180b3010e018c06e8f8702d22cf454a863902a6029a06ec2f50d2a1b0c2918063038a0e0c85a805527e24aac15786f11f3e201c3b881250f261e543c786230c4a14c4103877b1d8e440c92c86470caa194c0a380d7048603b404080dd06e20a94153826105dd037655689a5155d02ce04380750032018c5698ae720561e44145944115d1021e03a801900c6021c569842d15ce2bac81585fd23f61e447aa8ae90ede18a40708a84810f09f4031807516822e240e2902b02f21e44558876f051603845c7407580c6297c00c8a4d14520e0c9ab929d040e2ee4539401980ea28a4361808714ee29c400c92c9148a018c52f820f042a5104539401986f6021c538806314be28a400c8a4505be0ebc3c78ec70dba29b200cc39d07360dec0318a5f114e28a418090fd01ba53147628a73003200bc312885114ea1a442f5863f1f3e19842af8f6a810f28a4361806300ea0c0404380b3126a298454a92c906f60e6c1ce90fd01ba53147628b3d003200bc8118851108248c459f40b380ea021c0598aab259202cc0858b850c4a01d40438aab12f2018c514830106f60e6c1ce90fd298a3b1400c802f10a22e1c34885eb0c7e05d47b5410b80ea021c0598aab12f20c0406e40b380ea021c18080b302160cac06e410ba8822ac2059c52314521b0c0598f87155902ce1958371038a148c51486c30602018c96490fd04d218d41bd839b073a0ecc8378f9f1d8a486c00c802f10a22e32043ca290d86018c059808714c2148c0b794411709021e03186c301663e1c04340b3968201545c440878c521c7c3c8806301663f8ca208b3c80eb0434410881f00c61a942fe8a290dce1b0c03a808702160524530845702de29e20a4d023275e2ab2085c5fd00c61a94086881f0dce28a43618075010e20a4180810b02c2188c0319023167a097c5c2410ba77a2992043ca73233e082c9de8a4480eb018c35286e700ea0dc488e4075945201d45558a4506ba2a9a03aca29021a20a43cc88250dea018c2fe807514be29c49a3816480eb01d4361810d103e18a49e040758b46043441286f50bfa2cec31482050519018e031808700ea0434514881f0ede0a2408581491556246c5c28ea1012227b20a4c10b010e01d451486c300c6043441085fd051e004c1038bc301222c1c52b814915190a3e07e810ba5b20a240438075021a207c3b78a290d862084538910b16aa0a3c085812315860a2c5c2428f8122018a146d0f1170d0a2e10989028513018c048808700ea28a42fe828b24aa2f0c091820700260a24365852306762c5c5394289810e01d42fe8a2905162f0c103801324aa048c361810d103e408c19d828914e50a2e04380751452295c115c35d162103c67c38a22810f49f40314075810e1b9442f8074810f2e240438b1d14ee28a40078b6c810f01d4959806280eb28a4043807501fa29aa03acab10c522ebc798807500c5021e558862900c629f45d78f3100eb4e340488b1c80c70d540788aeb00c62e3c3128a2900ea2ac40438a7d25422eba043c0f106aa01d451486c300c62e3c07e8a6b1f0d01d6078835516da2bac514869500c62e3c3128a7725b22e2453e8b751b62003c6c78a390e262c72031c35501e22bac53b80751562018c48c8a39010e4b6c5ac407594520d54078822b16b2189c535807515d508ae1aa80f115d61154514869506aa03c457582f513062adc58e8389045609640f6863d24a20c32115c389045503c614680f1051628a434486c3270e0a3c4408ac327a6486409184cb09ce3454938428f8026081c7e58627270a2b72146c0f105160a3496c8a64851b2b0c4668123270e231c21640f1851628a4078938704021a243618a4d15ce2a1431492fc81e30a2c43684f101e22ee2145d1fb14450a261ae8b68835f1b940d740fd81fa21b2141c6c307810a068fd89fe84ff1684016826f060e06d47da927884fb17f413cc3db118d09de2f893e284eb125482541438f5e050a125c63f15e5062e068818a8467098c15e900284530e047d0421b8c76027c21c8468842b189417089031f0e17e43c8880d28ea199a108c37904d24b2404982a306f60b442e440a780fa0dc405342058c7e4c7a0bac63f0d96459c8f68175108907c69198b2b109106160c28de48127024c04c92c90602513c87e8d4902aa21f20f4d419037a0e0454341df927a109498b41d385d637220d6d385035a011a0e3c10d103e1dbc7dc8a8e836b0c1c91740dd956e03720d9c013040e1dbc38f8fb9282506bea1f837e80b74ddc02d41ad8c4e2b7a0d2c627008d051e0d2814683534f545fb418da2f23f7a0c4c38305ea1e643ba86f7075e377c94441818d3e05fe3028f2a82f34b5c89e8fe282eb1a4431f85eb0b1a1ffc40192491db105ce1b988b482670bdc09941658c5205820b1c62929c90586086881f0bfa1c7c91586c5145104362fe8fc1220a1a340b08aa9042a44142fe8fc10d1a25d435684e7021a132a0b0c5fd1f824414346919f16fa02860508bb882bb086c5dc40f9871e0f5c07c40a1840e17f417d83e50c7a1d94050404787f619a43388fa88007000c023415b8006101a0abc00317f9053e001853e828f000c38a414380061c6a088c0030f61041e0018f9a81f3000c38c40f385ba0b8454e40a1814207b2077cf8704264c6a064d1ff062d02ee568903a816b)))) (q (q (q (ReplayFast.packedGroup 6 0x39e265867f0c764f1404f8379235650740bd40dd8c764f141ba809101b6132c76980dd013e46ac0bd83cb1da20f3a06ec09101b6132c7ab806f095a134c09184b701ba49f48e680ed009e526c21580df81ce01fa06ec06f0c764f142cc92190996105c9e6406f80de18ec235809d2376036c8e6406f9e5201ba040c21f05d6484c00f89c31ba901be1e9863308d61d3404080dd08ca01bc0f691e10b7e2a82037c63308d61d349e284650876013c078842109e2184406f8ba50d0a1a1c21185e910a2139c31e812301020374215800b00de081c8c483110eda3b1c79c8f0f25862e7a078c27512da10a4264885081bb18cc232843b27be252427a867f174a03c48a34081810203e4268867b27be134c31984650c2e1854235874d01223fcc5dd93cf0bbe037455040f989a24f7c31993c508d603e400a801100a20cea07cc1fb14cd020631984650c2e4f14235843b0e9a013c04084cb1292214406e84231fe601ba040c63308d63e2c027812308ca185c30a8259278a10dc215874d0102002c25b84c309923b0464c947d04d607d40fd9089246e4a3c07c834b035e0edc08e810300b64ddc4f694c30ee6039c91c876709f60a144e38df08207002c28d810304622b2a081c51b09fe1f7c410810d243e2ce46f840f9809e4732078c275085103b653e917514f1039e005876d0eea3ce441484ff021a2e0a06fc683183e458a06ec40b291102ce41b813d09861342057c63506564b24134829b20be5282056c1f501bd011e2928046814343a44d7405594a22bcc576835d15c1002e02a8355001627ea046c5f905160b84480408b8bf20832038c2130429003e27b9152801728a404689c9011602344e48071141218bc3618055001e085c16d9331209a0fdc4ec83730602002c05088010a4201b45108f5f144901c604689c900aa003c31980ad00e202ba056c08d13922884056808b811653844ec40af87ee0e049cc40ad811a272410b86c30429023602a800f04e60de4514808d0d8628245a6809f0c76202451183f700e2288462f8207042902364e4844714521b0c007887300aa31640988a2125f24ce431384a10a16040c273812b11bd022e045808d03020152046c08b00aa003c0468c591559022e057800f011a2ab41bc83ab14522e4404580ad2326027c4048b19287609c48dd40ad85c202345568ee503620dec9648b1881170b84514800f011a2ab41bc86cb16b618ec4048b1916d22b2c34980ad171a4b24200837b011502b6007897d0c7e17cc108408d945202b40578b8501662e3431f825d011a148417c40b3815a02bc31482df14521b0c13983ab001e0bac10f820f205e2c641b9830101422d6c1df8c2115963752057d44100a902b602a869f02fe288a050c20f05b65332022cfc110521e6440e8ec7103e1e049d88f3728323d6c7f0804503420adc07384811f65015600280ad014201540578ad320e6207c3b78055001e4b5c54a80251772081c06e40af94520b8400285fd015a02840078fc1103e209441487630dea1e647f080b3158e00940578a8481670b849e18004815b02b40508ae9000a41cc4148ae900aa2cf40c48a288143015405080ad000a0434414879901662cf417083af06f64b2458c8381145102ce00780a1004a02ca06ec0551f722bf2059c0051772081c086881f0ede02c67dc83f4814302844e440af9772081c13d40a180aa028400840ad80aa168c0088055015a003c1038fb106f218d4098823f1dc60bf437380a9a1c202a2056c0b10009015600291fb015a0154050c0a1000902b602a8005177202b410380af151a0244a648a84815f01542ca8631015e17a42d740af80aa00145148d15178502b6002800f169a2ee4103863914520094a0793871f82209437a8bc3160e27b4611863f10b22c6a02ac0ad25b2003c05681d90dca0014514868906ee2ab402a85fd0a7a0b7431e863f11de2e34805849b0b36008c90a822128c6248c8f88620815b02b458c80af01222ba4556800514521a24882881f0ede4b5a057c0ad16320244574800514521a24882881f0ede003c9418b80815b001451480ad155a083c2fe8bc2815b001451485fd000a003c7e092551786207c09182070f0202b45ad9193230500762ca86311f2a037c21f801d02762ee2043c3730602513c1b288d904da054406a4063894e4efa02ac6250c522ab2007c055000a003ca208a22801f018c4fd8055001e001451486c30b461b844dc80f102de51cc4d9852507ee4ef45044055a3f626e40078b6f14460154043888115864f4c90c93870246132c2738f59156e10d2043c013040e28242928075a70e069202ad38700aa28a47e0881f0ede3a841fb4055a70e2dbc031834d13f621bc4e4862905be1aa410088ef22b61bcc414847505761e6484483b5144a07040df81cb01f100667fd8fbc801f28a4510805500c6006457e8a5f001e2cd202ac0191442015452b8a2914da0b84a5d405580ea28a40e285230d86015404380b3015e08a2059c22b163902be31382f707023edc0138771040e02bc9ed8fd1156211545ac40afa20e2e3a043c1c5010e188c05785ab05ee0e040f88771040e2da44d28a24815f510458c40878d864f043c8902a80eb148c58f8f8680330064059807500c62cec0438b8517164a72043c0af00c62cec3b7879117163eea03aca290d86) (ReplayFast.packedGroup 6 0x1864f680611649025e16e82e1153101866ad8b0a809f003c07c800f009e01842cd837104d2025c8fd908928d215945908ab9009209f45798adf28d60a0a04bc0230159013e007908900c2025c1ba86350046152c04c85fd23f6081c027863506ea152c10391fb013614b49c28aec8137081c8fd938515c102668fd908900c251a404c809b015217f435488270fea02ac1c48adf18822b82055d1fb1616310458940a98bfa470a04dc061211247ec2fe88e5238502668fd8b6316fa2e6c95684a10199025e84491fb00c22b3404b800b001e0264534827d15e62b7c570862724dd02660078097211247ec030813101322b3404d82e30262159431a859b0c323bac2f3867b015102662cd8999046e193443440978aca166c04c8fb50ef2025c0614099a11201848fd8acd0132026e31e83a323f62d242fe941510f10266030908923f6026413e828115922bcc56f946b0c4e06c204cc59b0c6a18642218cf30aca469a030d089001e03c484480ab01da0c042b2800f060a0bcc086881f0f021dbc410859b00c2002c05b830b061a081c091802300260de405680cb04b2098c04c835922c605140c5809a816f47ec585941311f5026e2b2809b0c6a166c4c493031b75018605580ed0aca18d4007830506060bcc341810d103e1dbc4af830b040e004c88d8545071a0de4185830d040e048c03040ab801e422407880ed060a1a0c35090890156008c05b84d0815703b4180908923f6043440f80ab17260b8c0d940ab81da0c0c341908923f61a9495780ab052a03e684480f081db4224076800f01e31a94531801081db003c07685650b361a8434284c328aa130405e81310066004c029886c81db4224007859b0d421a14086881f23f6515426080bd00162ae45ad86c5036502c635280b081cf01640ad40e59f82207c3c0876f17860054a6d40df82b203761b99335208d02f625f84c10cfe18d40b582fc815b18d414f81ab054902ae0898022814f048c888409da21e002a04dc0bd0155020604088ed013a088a04bc21b04ce131c019408184ce2fca03fc65b1ca501e60078a6280ef1444005406fa1b2002a032c00f24d6237c01885a10159018e5788b4703122e8a02dc6352745015e31193a2809f4e14579404982b209a41a98c4520661b241c94039812e4ec200acfb91e9e081c024400f809e005427a8007129219ec01c800e809f005427a800700720d0400a84f5000e013c9ef812b27da151c4a4867b2882483435f8fa30c061f9ca3e80e70101013e00a84f5000e00e402783412419013e00a93df129219ec33f8ea700a613d419f80650376001c01c846b009e180c1a08ef4809f001c8a18341283a40e200ac01501b6015a00ac039009e00148fd9469002a120c53c934b00161b1409a86ab2176207c311806e80af18dc00a84cb09a6473433f8990809f18cc4369197009e13c48e68015802a00e402b84f110da12b48c78f350c6652c409191bb0cfe0d2460083a100b60fac7378e47000a01fc572865f1f4d016e43694b1030e18cc8c784ad09e24b6c176947c80af0f4c00a84830072151c02b813500f2018a02bc4830a8e01dc01481230072045400a92db0c6e165ca3693cf06be1a8c7d1834703e640f40fb8685099251f4a06805b170628e4a018d311d06136c02b405b80b61aa203cc483026a151c03b8633007204541a38d311cf60eac09581671f46029c3f38c3f007a38246d2818303a238c419940638742018a03bc0770c66039203bc12b0252005403c809f1589018e1a483eb1ce5005603b80dd01be18cc7d193c506e600e426890ff0cfe130c04d801500c605cc0da8c9907263c4204dc4d10d0618cc7d18373257a026c9a084a7031e054460781e504da045a06fc0770c664f14094812b01be46ac2c38033087644b443e8b7281cb04ac09480e508d1037e09586331f464f141b980390062018c0b9826f036a0e4c20c40dd80ee0dcc43684ad296204a40e680b9036901de241807709e221b407e944528f6019203bc63300ed029e01c86071d760d1c74d4077800a120c01c91fb014e431406e92db17724e1c4a88207103e1dbc03b40dd84fa29e45658a5115da2b8456a81c50fe1029e368803923f6120c13f80dd25b62ee405393cd043a49ac028841708d50376572800b14f22b2c9a580a1103e01be3ee934b14563c8424d846508564b2c50c403981ba00e406f806f27da004206fc03901bd01be01c806f01bf51041a580de80df03740378039095a151c0404039a4fa00e4269809102460014086805b903e1dbc03f40398906002c037841709ce00e493e80dd095a126c048805b157a530c0e393cb0235016e00586c500b6146c7e4800b0a361b145c1883e80b7151c10f805b26ee27b43ba8cdf105204345c192c10bf237ca01cc06f01da00e493584171db503b6a1084170b6900e603784af094e22040e4863725b6037410e90af1fe207cc0ee84170996477c01c80cf2791037e96d806f036e105c265819d2841037606d80dd00de134c7ab934d01ce2a7c31d806f1eae134c06e80e7239a132c33f941d009e014c15386d1293610ac4c884ad0016048c25b80df06963d8407680f10d96146c52c8a79226e29ea078c4ff0fbe3cc403f40ed959649745b540df89a64734027949b0856132c33f89911eae048c33d84b700de12b435e80ed01bd)) (q (ReplayFast.packedGroup 6 0x356a208004819b1e543b980ef2352084c0b8831081971a443498a1a81870bdc17a8ace816f0d5400240b188120f9c4b68076815b0004438919909b2338a04fc09f26de28c204fc535013d02ae50d8aef0a5a2bda001c0031b3d02a65eb8c39011e028e26d8a1a81430ba44cf409f8a56285a042c3e90841001e002800703c2021201cd1390072149c29a814500dd027602a91608137076c747409980263d4404e409381b6108202ac0cf1e91013e9138078809301243198055009e19fc877403389823b0401986d3036902469fe81f316ad021e50d853528ad011613494490612163c692849106e20da431a80451c023bb40249458810332d46ba816d19d901f662784fd18a501e603c8584806700cc1378c310c3e12447304079a926424a03ac67f0d02347c0274065937a28b40a68a0080c7034406080c726f101862428e6080ab012402a400b8a26002a02ac5150015013e28b800a809310f4005404782b2002a022c565021100fe31981ce804b01ec01f401181a64faa002c0110009008e00884ea803b0044277401586c24992009c4bf00150046009801527ae00445a682fd00461a245dc8219040e16540ae8635003a17f48828bc3103e1dbc3ee802513da4bac46f84d10822048c0bb931d061e10ac95c800a804b004400a93d7284d008e00a801100262d345dc820727ae007402785fd12a2207c3b78fb9161e2c54202804f0bfa254441387f5002a00440098bb90432057427484a108ba3c8c07b800a80430b8456d4015803a47ec009801106f218d402786a50bfa254440f876f0f020054010802300161b543738025164e3d3c091875c804b007402791fb004a2c94a098aff05c2072a012c0130bfa00441bc804f23f63ee40f48207168e2bd492981cb0a4e0b445bd4023809e17f44a8881d1d8e208400e91fb016e4cbc5b18b5f24662cba010c379013e3ec40108f8f0446014c04080ca802b013c2fe8951103a3b1c41286f5103e1dbc008801d002647ec96c8023002a039459289ed264a2c4a00ac7810ede004400e801323f600545934023803a47ec0118207004a3ee459340258026004496c85fd003a013c8fd80e500c1008631a85a119e6099c1198dca80231a94010807900210086086881f0ede00745dc82070161007600980451772011c31883730daa00942ca93d701be3db406e815100420074137826d1fe2150c766804d03ae15f404193630ed1008601280dd281e165431893d706e6008407484ad232e021c98c8ff30831011e0228bb927ae18c4024800b008e139c0324049808a2ee4009802501bd011e02786a50026011401293d7009213e40238bb90c6216549a9805501ba003c03292eb003a508c3518417083a0d1c1b18685174a00045598cea80ab1a9400980450c620244a3f4049824601243528013008a011c3188bb9009e16549a983730daa1b9c1e681d5207a036c9ce40498d4a004c022802527ae2ee42ca863106e63db4024884b03224d040108fa30dce3fcc9874049802613e40228bb9004a0dcc00e826f0a85011e0228bb9002600949eb90072026165431882bd01aa04047ec940101be013c09793a2808b011c022807905d501160278013008a01243528607008e087c1a38fd28093266411d93f5223d011e13486350026059c02786a51d76181c03e804912a220943a980471702015446e80a3033d0156103826904e60b44172829104aa095c4e983b90e1a3912023c6a5009e3aec8fd89511052181c31a804500260dcc064834300c6230c1258ad51d3e25047b8404580260dcc027809106021d6402a80470089015635280910589011e1a98269012643f4958943b02aa38144a0900d211a0b6495e94ca808b02441694013808e01149eb9427008a011c027938712a2207c3b780e1001e004c1038045009e254440f876f1f7227b4529805500ea2c3a02ac00f0026081c0278951103e1dbc7dc881d1d8e2084361805506ba442c5824055801e004c103804f02964c9452a4045809e47ec04c804516f22b842fa8278808b026402280470c6a013c8fd895f001e004c103805509d22bb4a6f8b9680ab47ec04c80a1103e1dbc0078013040e011c31a804512be4a2402a4099808a011c31a91fb021a024440f8b9312be003c95781b2808b043440f876f23f602645c981e7008a2bfc7dc8207001e004a022c10d23f6013ca6380451f6e003c585948d07810116086881f0ede17f4023827323f622ac52d8fb90412011204cc099021a20a43cc91fb008e4b241bd809b1f762d2204dc099008e4b241bd837104d20434414879923f6013c31a83a30c7a33cc9fe82d1075e09dc5a34099a3f609f40278af10bea003c009946b040e06b2023c00f0026081c02385fd178603c431886c30132013c4a888250dea207c3b1882103be4e1404d8075221614845239373147d026e54580911505011e2fe804f12a2209437a881f0ec6003c00980f102c6081c0ef8a4b008e2a9204cc5fd009e25444148799104a1bd440f876f0ec61a940088bb9040e077c04c80f314962a7456083b506160c44345867102e2003c08f40998bfa013c4a8881f0ec61a9400888250dea2ee410381df0132189c00789c4813317f40278951103e1d8c3528011104a1bd45dc820703be48ac04c941b1365026652184bf254e3fc40f6863d0cc6290417085251521) (ReplayFast.packedGroup 6 0x3a5c293806f026203b436786d10156102403e80f900622c847358053272e0372037c0591d2e01bc03e80ab831e121c9ae407d881203e420a8b21270501be11d823d006241b202cc5e901de04c402c806f1d3216e42dd8e81000251dc204406f8bd203bc09881470d9e24b4050839e80b317a40778131028e1b3c069818f047a394400086590b7a3a640508e8080a304ec2c2403580aa448a011c0310052006c0b9401f805a00a400d887d04de186a00ec23d01c240e2004c03507a6002406d800f003e3074628805117b200742a9815502e205840118c4b0097124c015402389b6008c50d87d50b861c9462b822f02722fac5f08066803b003c0288bd9009600745fc405180163f0c0878321106e35347fd81ad01a22fac037807d175a398200ec0db183a0074028896d0056124c7808c5280a3036c0808428805700ac204401d98a2312c21384db0202007450d87d5045e1c9409b404b983a036c06a800b02b206b40cf934d00b230bc080824107d2301c5d28e74803f003c1e980d5001606b400f8823043e02f473a401f8012002c1e981ad01c220ec06d8225269a0cf4767804b02ba036c18c88de8013002c1e980091d9e1d3406080bf1f8a3c5c7b480d5222e036c0b08051015645e4757829d0026426404f801f1bd902ae1e980db044a012c11a88de80130f4c01a80d50016445c6038009185e093c62a8135027a040400591eb01b602ac00591eb01b600d41e982391d5e00c40098ba5296606c404f8c528013036c0078ba901aa445c60382d1057e02d40d9815317f20584164821302ea28ac0958bab085e08d400440b5857e480c4cc814d0d9e1b4407e819d0549008605b802080cb02dc0324097816e025a00cc0b70031001605a8004837f02dc3be41b7816e0a820dac0b71525005605b8014836702dc8c341b185fe0012044c0b70111057e05b815e81e702dc07941af816e4d520d6c0b7297d06ae05b8a96834b02dc995419f816e52aa0cec0b72039064605b94ac831f02dc806418d816e343a0c5c0b717a9062605b8fda830f3d040024183a90600120c0cd4b000905fe05b93e482f702dc6164179816e2b420bbc0b7123905d605b927480cf02dc0334171a7ee00120b7c0b7159905b605b837c82d702dc4904169816e47ca0b3c0b72475059605b894082c702dc4db4161935a001200bc0b7002d057605b904882b702dc9314159816e34320aacf5f0009054e05b8fd682a302dc807414d9ec200120a5cf130009052677a8004828f1b0400241458d72001209ec6b3000904ee3708004826b1abc00241318d3e0012097c69d000904a605b8b32824b02dc5a1411f816e2cb208ec0b71661045e05b8b2e822b02dc0f14113816e0bba086c0b7074d042e05b89f6821302dc4ff4105816e27f2081c0b714090406301800481fb02dc17540f98c0a001207bc6b7000903be35f800481db1af400240e3816e2b6a05dc0b71695026605b8b44810b1ad4002405998aa30741248c2e807b02dc8354035806a01a400284f5085100d6002803507a6002c35b86050c0600f40288059222e45e48f58323010a374471d8e5b003e512414e83f701724ada042c0b700d2403415f82390062529a02cc005016e002c30186af0d6e380c806805900d21a0c0424059800a002c35b84ca80832c84204403d848600d42f285e9241e001405b85e90c0a00f4333800f15e900f600285e90cca18f430186051d7e199c188876f0f223eec1bd803d17462aec998858f164900f600286050c7e003ca0a4035848e0f4c05d80052882002c88b8d3503ea37f4155821f04e613d47158f8f1642461400780e305a2016403482531c5e1abc35986031cea026414c8ba51c3a378c64a82ff081200f4713844f008211b401a8537106902ee1e98253049a37bc6dc80ed006202ea076c0050c06002c35986af09ea132c002800b23d613d40348013174a52cc17f809f1bd9038605b834081b31024069823881770014034800b04a609346f78db90d6e1abc301823923d602ae21080d307d1026e05b930680a302dc0284081816e02ea03dc0b713f101461a0800b800a002c6ee80510c06181410980f680a33a4405b800b1bba093c12882451c9e30ec4b8800080170014005860309ea3bd201ac06b22aa0072005c00b1a9a001405b80811d22181459082071a5a00d402880db1d1a13644fc89d726ae287a028c0051d22181407b8e8f20b239fc02884db01dd014650d9045143d00d669680050d3e0c4c5908f8f040e002c0a2807b066e1a0c1809163276a39d41fb803500a230ec6768813196a036408281a31b51020600285e901021a7c27a86be8103001405b85e91de2002c8a091ff0002092472789411fb6403474993550a9e16ec18a80ab1d1d014e05b818c80170014070800b01da09cc1b8809b0c0a03dc1098ddd1e3a088c026803500a2014c61d8cb5010220aa07bc0b7146e02245198e4f0c7e2504749409b801603dc748868101da3174004400b800a02dc0708f5f01da026c07c86831b6e002a07cc0ed01ef43f4070c0f701f2026c07040f990ba0012070c00509ea038207bc0b7124250ba078c4950c9d026e04f809a81df13d474640ed816e270ca1640e98062435c132944881cb02dc07981d281c3004c26540df98b20012023c1451fd2011a06ec0b7043e046c07982eb1ba5))) (q (q (ReplayFast.packedGroup 6 0x63c80a4031806204c407686d10d9e03bc07c8090806304c401d80ee8043008409880ed01de1b3c3688031007704048bc4031854a0a8c0809176804326641e8812f030e03b436786d11b320242008c011004a05940c7802101de04c49018a3b00560482010c0210022063c0c4802501f200c42a7803b01762e8c5ce862500e202342ab8bc0807700c42f4802100220b4401d803101f22e6c007808709422d8a01dc2130c4a3b6440087ff0ff61e643aa880d04aa095c3338663045a0264320803b019a46a47dd855d0332039a018c0f9002200940b280fd031204ec0c180ed035e480c33d8001006208bc5798213014e46da018c0bb17462bdc018929c8043001401085e90295008674b8011004a059407e8189000a060c0d78e71004200c62c7816c8043004401280050306480c0b2818f00fa21c2008c0250042004405d80f917460b84312828b177a02343c8807109360ed45ce81bd02c1008600880bb02962e741708bbd00e203545d140118022051c07786cf0cf216bc00880ef0262051c36886cf00ee032400086b1045e01a404e401181f201dc0188001045e008405f801100d2027409880ed0d9e1b440e14011808203e403b8031000208bc01080cf017e40e40478207059e0044022800f010d01160c180df15e6011406191a0802301dc31a8f8f045e031424d808304460b640748011085601640c18af302662b3a02cc00f0059010607c80310042034c20a8041207100c601082cb01a6016404a8e471ca208ec0fe803122f203e403b94490812263ca218176812b008402c823b059a33cc0794059a2f204c407686d10d9e03e404880768043008402c823d22e604c407780f31b9203e408d4021800208bc04a80ef026200841134095800208bc04a806901f202740c1841b001617a404c82e1177a0b840458b9b1756003c5b14099813212840078128813b2bcc04580e2812b1ac481c8095287a03c404180f9044601dc0fa81f90c6a381204ad39d20721ac40008095011e027461480f9081a2c840058e490812124c2468e531c9a155c619409d8cb61034005408f8002023c04a4087801605eca2f8025287a021c03b805900020274206841b012a02c4047c08f0b863c22058cb67174602ec313808c80d700940bd8003005a170c215806b09ae286a04ec17b004a517c043807700b250f43588fd3009a33cc111408781f2051c07786cf0cf216ba03bc21f02360392035c02522de517c729943d1d3a017c01b800080bf45e402440378cb23a6c20d937e805b000c02f8025000a01dc043802d22de517c8b68e89017a3e4444f946f0562035c07d80ff196e30fc058803700d61bec3ab811102ae065c0ca8e731a6200540ad810d065e390c1a6825b000100b60028025000601dc043800b01d611c405a802d00020ab405b80bd1a0a00d4745809d091e02c42a78c89037234ca05ece9d1d12182c30886151b9502de0028025010e00b400082ad00be033c02a8e9d1d12184430a93a91c8639cc0f5857f1aee02dc8a08d3103460b747d940b782624ad2016c02d00aa0b3474e402d804a45e411c823d003600b409880ed01de1b3c0558c30816b002c0028025000601dc32d8086816300146d28da100aa123c8ea903b0a9e351c6ce81b90302341c11e84db105a0002043ce4d1ca6123c682916f013a00d481d854f0016366c72b8e4703720aec6448d2080ef000c02f8025000a11f426b8a1b00de2ef472680730016517c242943d2922395c6cd85590c7e2dda039c07b0aae2d3c5bb8627094617cc4b5863f070a069c408851d029d01be001800509ae0b8403d4059a2f208f48b9813116ae03b2001c0251c9601bc005916f28be45b4741943d1d0e51bc15880031cfa227c7c88cb301ae03ec07f94791872367c01b819b00d61bfc0834003804a517ca1e8e8700ee45bc741802500b2517ca1e8e87056251bc20d8073187239dc00185330a5e2d4a02cc05928be50f474382b100e601de32c8e8480e711e48b6841b187239dc2278cb301ea000c0cd81a11b3e35cc0be811480070694001406f9c960014075865f0cb63a147438101015600d40008e8308e6155c02c82dd00e601bc73e40738c2a4ea471e8e6d034e0aca037c4491ced0166170811e80a7135c0da4005800a00960808148800b001474a8d0500aa00d4089802526b9012630e86210d9e19e407640259a0a01540ed916f004a0122002c05900de014c00280730016003c0bd40739436126c03980f9085101ce2938bbf00e604945cb8b9d05164e5414340738a5a15547c38ba2800b014c0c7806f00b2286c0438527177e05a405882c11d024e5c26f8b9d017634bc03881631746368c002855b28be002a029c06f0a4e01dc03983bd187a3a5c8ff8f7301f204c49cb80ed0d9e014a039c05900de01dc8bc8e51012e17545ab8073028d01de7288001273a092474b807388364d72037c05914360594728807701423a0402f847d09be34bc0378001055a09249ce8e970836058c0058e791b463124075819b028501be49680731d91016602c8e9700de02ac5f08165273a40f487c40778a4e1b3c31886350c1603b406e81b50cf614d403b40aba2f24dec18d82cd026207fc6e586cf01d901be74c806f10e218fc8bc81ed01ba18d4029d17900a603b433c861a80a71b448bc80dd00a645dc048406f80b2) (ReplayFast.packedGroup 6 0x13043418123004a0044007800b029a035420a840d0812012c13a80150012034c068818f0166006c69a801701b2007419e809f28120ea41bd8e370c7e019200dc33f0036003426584c100160534204802504ea003c0098de3098619fc00f802300420dcc06080c7025a23e2012c00b029a003400884cb09a61a0c2608f69004a024ca5981590811009600684cb0026130c33f84d3001e007c07f8067004a006c0148032804b003c0d284ab001a134c07f80670996130400980610d0619fc005814d003e005c0db83670da64e8a00bc01f002e161a00fc02501aa000c005814d001e00ac06d918f0cfe1a0c09884d328ba52cc25580130982018402b8123004e084c593801f16c5009e00180d500160534007813101b60514015918f00261a0c269945d2966126c33f84ab0982018402b8025004e084c107805b1575009e2f493ef1e4a14d403d808d02bd009606a800300160534007802b01b600948c7867f0d0604c4269945d296612ac00984c100c2048c0de80570936009c66f86c52826472a013c6cb0a3a0c443b987ff004e2c340368b0a804f009c0368b5116c6045c29a85d6804f02c4013811c804b00ac00580030262036c0a2800f029a0054a49805114de1424269867f0d06004c1a89093009e033c19e943d004900ae1e9812301b6003c06a83f7281245fc26580130a364bd200accf50017003c01586250276002c1d4808d0205002e01585f902761b0c005810507ba042a005c02b0c4a0054005808b011a01a424d84288057035450c813b001628dca048a0d021228ac04486c30a4200e45d58ee505e24b541fb809b06f61f8c9a6804711b100968bc862080430d84310401f8a3a45fa000c31f0001005609e8000802304d4000400d81ee0002005c08500010016098800381c2000606d8001027603b433d918e8003000401280030156002c265800f00261304030805e8007000c00080f9043e002c20d800d2071000600280250016051c07786d10cfa04c4008801507f2135c00f8001004212240409097006a2ad40dc80308043003401280030086025c729401f8022001400a84d709b603bc0988025047a263c02a8d30802b003402080250016121c015401181de04c433c81470d9e00340128003143606d472a80111c9625b405086188023003401285bd0b7200044968e56801b000c07e400b804a0034005814b01f2004409d85270b01002e005800d01aa007c00a80118006087c07e8011004206ac6e48f812576059a010c00301fa004491f80970426372200fc02b092a124c0bc80d5000a000c008821f030a3e040b393770706155c739400d826203b4367800d0056132c33f8062801b000c09880ef01f2087c0c180fd0016003400a801f1ca637841708166803f060c02a854f207606e40c040158006087c00280fd0aae4ddc6ed80531b910036001813101de03f400683010042005405591b3060204c407780ab067203b436886131a9a0daa00ac30101a604c407686d10d9e060c00f8239066a126430c804903b6005403a4021830600da006c0d3026203b43678183000603f40068203007e10ac016400d837e04c407686cf01de000c055849116023bdc752400380221b0c006802f062604c40c1800101de001402e85e9004a03e4065802101a211b40c7803b0c7a122c24a84970016003c016800307c2011436c8e531082210c15687fb009a135401e8151066a0bcc40285c103de02941ff403d9a92479c2d0803c809b03ac15683e10196017403d8a1b07fa17043d38f970f66041c6018431086609041c385a9089646b45b8404589ae01cc50d403b801e00ec293802f0042063c0c18005001a0004022802d00de10ac72b806b09310116010802f0806009409880ed0d9e0034695806304d206fc77b403b8042063c01d84870926002c03f8e9c80770084060802f007606fc02280af1d39011601d8021037e003c0178021031e03040c18005001a0004035800b015e01fa01dc02f026203b4010818f0d9e060c0068ef70c3200de2158437005900860178183004200ec01b800f1d6100de017813101de008401d840d030600dc020c00f000500de017800d0002060c0028025026203bc010803b081a0104022803709ae023c50d40379d3a00dc7294041804a05940204045805e060c006936a808300bc09880ef01f2009407686d10d9e003482187e91602064a01dc03b084100f6041822280770094015402f807600bc0688140805f00f401d914100420034012813f028200bc08c80cf031210246ab864f0002049c047816c807b402401dc021004a003401d8179208600f4000939d008a102404780a91436091ca21403b804200340008025007605940208005006a06349c081a9024e15640c54041807600940b28021001a000409d80ed0cfa25840b581268077009401d804100550116358903901f22c82020c03b00420034008818f090e124c0059397008200049c081270aae062a020c493090e05c201dc00d004a163c018c001002200c40bb816d024202b407c8527247e05ba018cd2912d239b40518e70804300840bf800d0996134c33d867f0d0613047a591b8804300849af80ee8043013407c822303ea008436786d1299d00869af80ec801b0084018899900760104097818701da00345ab4041806208ec4968cf280630084018803b8312)) (q (ReplayFast.packedGroup 2 0x7c265800717620dcc0958003231a0004760800903223c7410f80b9287500267608319003d001e00684cb0986400400486830022003c005814d003e000c19f81bb0842001c067839d22da08e400c833c800f00340dd84210996004c012800f00160534059807902f6517c11c80068013003426580130d8a) (ReplayFast.packedGroup 0 0x2036c00580050289000600684d3004a002c0a680d5001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29213 : (runProg 6 (evenMask 217) (s29213,get4 s29213 0) p29213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h56 h64 h76 h84 h90 h98 h100 h106 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3783,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R (R Z4833 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u36 36),(R Z6796 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u100 Z2695 100),Z7581,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z247,(R (R Z4032 u12 12) u76 76),Z247,Z247⟩,⟨Z1099,(R Z5050 u127 127),Z1099,Z1099⟩,⟨(R u7 Z1997 7),Z6939,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z7750 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4364,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),Z5516,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2318,Z7185,Z2318,Z2318⟩,Z3355⟩,⟨⟨Z684,Z4643,Z684,Z684⟩,⟨Z1557,(R (R Z5810 u107 107) u127 127),Z1557,Z1557⟩,⟨(R Z2501 u110 110),Z7383,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R (R Z4876 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 (R Z1866 u98 98) 100),Z6816,(R u100 (R Z1866 u98 98) 100),(R u100 (R Z1866 u98 98) 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7614,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z294,(R Z4087 u107 107),Z294,Z294⟩,⟨Z1125,Z5262,Z1125,Z1125⟩,⟨(R u56 Z2044 56),Z6973,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3059 121),Z7796,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,Z4416,Z436,Z436⟩,⟨Z1370,Z5566,Z1370,Z1370⟩,⟨(R u62 Z2362 62),(R Z7238 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3413⟩,⟨⟨(R u7 Z720 7),Z4687,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1601 u127 127),Z5855,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7447 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z971 20),Z4924,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u117 Z1911 117),(R Z6846 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2831 56),(R Z7647 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4211,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5306 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7010 u98 98),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3123 u122 122)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4466 u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5630,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2425,Z7292,Z2425,Z2425⟩,Z3458⟩,⟨⟨Z772,(R (R Z4770 u12 12) u76 76),Z772,Z772⟩,⟨Z1641,(R Z6559 u28 28),Z1641,Z1641⟩,⟨Z2629,Z7501,Z2629,Z2629⟩,Z3679⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3995 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z4984,Z1051,Z1051⟩,⟨Z1954,Z6902,Z1954,Z1954⟩,⟨(R (R u56 Z2899 56) u64 64),Z7717,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4319,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5475 u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2210,Z7048,Z2210,Z2210⟩,(R u126 Z3302 126)⟩,⟨⟨Z647,(R Z4594 u107 107),Z647,Z647⟩,⟨Z1487,Z5741,Z1487,Z1487⟩,⟨Z2472,Z7337,Z2472,Z2472⟩,Z3527⟩,⟨⟨(R Z807 u76 76),(R (R Z4811 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1672 1),Z6766,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2662,(R Z7528 u28 28),Z2662,Z2662⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 (R u20 Z866 20) 26),(R (R Z4851 u12 12) u76 76),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1817 u107 107),Z6802,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2746 117),Z7587,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z268,(R (R (R Z4046 u12 12) u76 76) u127 127),Z268,Z268⟩,⟨Z1103,(R Z5221 u127 127),Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z6948,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),(R Z7756 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4379,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5535,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,Z7193,Z2332,Z2332⟩,Z3375⟩,⟨⟨(R Z700 u110 110),(R Z4648 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1566,Z5821,Z1566,Z1566⟩,⟨(R Z2506 u110 110),Z7392,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R (R Z4882 u12 12) u76 76) u127 127),Z917,Z917⟩,⟨(R u100 (R Z1870 u98 98) 100),(R Z6829 u28 28),(R u100 (R Z1870 u98 98) 100),(R u100 (R Z1870 u98 98) 100)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7620,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4095,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1129,(R (R Z5284 u107 107) u127 127),Z1129,Z1129⟩,⟨Z2058,Z6979,Z2058,Z2058⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7827,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),Z4425,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1376,(R Z5580 u127 127),Z1376,Z1376⟩,⟨Z2402,(R Z7248 u28 28),Z2402,Z2402⟩,Z3425⟩,⟨⟨(R u71 Z733 71),(R Z4692 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1605 u127 127),Z6011,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2584 u58 58),Z7476,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z977 20),Z4931,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1925,Z6863,Z1925,Z1925⟩,⟨Z2842,(R (R Z7689 u28 28) u98 98),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z327 71),Z4227,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5425,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2166 106),Z7019,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u62 Z3181 62)⟩,⟨⟨Z620,Z4524,Z620,Z620⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5642 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2449 u107 107),Z7298,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3472⟩,⟨⟨(R Z779 u12 12),(R (R Z4776 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1649,Z6725,Z1649,Z1649⟩,⟨Z2640,(R Z7512 u28 28),Z2640,Z2640⟩,Z3691⟩⟩,⟨⟨⟨Z141,(R (R Z4006 u12 12) u76 76),Z141,Z141⟩,⟨(R u117 Z1058 117),Z5006,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1975 u98 98) u110 110),Z6912,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u57 Z2938 57),Z7730,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4337,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),Z5482,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2248,Z7112,Z2248,Z2248⟩,Z3317⟩,⟨⟨Z653,(R Z4600 u107 107),Z653,Z653⟩,⟨(R Z1497 u125 125),(R Z5790 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2479 u64 64),Z7346,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3533⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z6773,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2666,Z7549,Z2666,Z2666⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z877 20),(R (R Z4857 u12 12) u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1852 100),Z6806,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u117 Z2757 117),(R Z7591 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z284,Z4063,Z284,Z284⟩,⟨Z1114,Z5236,Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6964,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),(R Z7761 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4392,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5551 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7212,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3382⟩,⟨⟨(R Z704 u110 110),Z4656,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1580,(R Z5827 u127 127),Z1580,Z1580⟩,⟨(R u57 Z2522 57),Z7408,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R (R (R Z4888 u12 12) u76 76) u127 127),Z943,Z943⟩,⟨(R Z1894 u53 53),Z6835,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7627,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4115,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z5290,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,Z6989,Z2071,Z2071⟩,⟨Z3114,Z7837,Z3114,Z3114⟩⟩,⟨⟨Z509,Z4437,Z509,Z509⟩,⟨Z1385,Z5603,Z1385,Z1385⟩,⟨Z2409,(R Z7254 u28 28),Z2409,Z2409⟩,Z3443⟩,⟨⟨(R u71 Z742 71),(R Z4731 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6255 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u122 122),Z7489,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3974 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z986 20),Z4960,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1935,Z6874,Z1935,Z1935⟩,⟨(R u56 Z2879 56),(R Z7693 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4247,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5434 u107 107),Z1182,Z1182⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),Z7024,(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,(R u126 Z3203 126)⟩,⟨⟨Z628,Z4532,Z628,Z628⟩,⟨Z1461,(R Z5719 u107 107),Z1461,Z1461⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7322 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3509⟩,⟨⟨Z787,(R (R Z4799 u12 12) u76 76),Z787,Z787⟩,⟨Z1653,Z6750,Z1653,Z1653⟩,⟨Z2649,Z7517,Z2649,Z2649⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4018 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,Z5029,Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z6920,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2944 57),(R Z7737 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4343,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5494,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u106 (R u100 Z2279 100) 106),Z7167,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,Z3328⟩,⟨⟨Z665,(R (R Z4618 u107 107) u127 127),Z665,Z665⟩,⟨(R u126 Z1535 126),(R Z5796 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2487,(R Z7353 u28 28),Z2487,Z2487⟩,Z3566⟩,⟨⟨(R u1 Z828 1),(R (R Z4821 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1733 u36 36) u42 42),Z6779,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u56 Z2671 56),Z7561,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R (R (R Z4870 u12 12) u76 76) u107 107),Z897,Z897⟩,⟨(R u100 Z1862 100),Z6811,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7595 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z290,Z4071,Z290,Z290⟩,⟨Z1119,Z5242,Z1119,Z1119⟩,⟨Z2024,Z6969,Z2024,Z2024⟩,⟨(R u57 Z3033 57),(R Z7765 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4400,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),Z5560,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),Z7220,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3388⟩,⟨⟨(R u7 Z713 7),(R Z4670 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,Z5841,Z1585,Z1585⟩,⟨(R u121 Z2542 121),(R Z7424 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z4896 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1902,(R Z6841 u28 28),Z1902,Z1902⟩,⟨(R u126 Z2816 126),Z7632,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4195,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z5297 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z6999 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3118 u122 122)⟩,⟨⟨Z519,Z4443,Z519,Z519⟩,⟨Z1391,(R (R Z5624 u107 107) u127 127),Z1391,Z1391⟩,⟨Z2415,Z7275,Z2415,Z2415⟩,Z3451⟩,⟨⟨(R u71 Z749 71),(R (R Z4743 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1637,(R Z6455 u28 28),Z1637,Z1637⟩,⟨Z2619,Z7496,Z2619,Z2619⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3984 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z4972,Z1023,Z1023⟩,⟨Z1942,Z6878,Z1942,Z1942⟩,⟨(R u56 Z2885 56),Z7698,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4314,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5441,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2196,Z7034,Z2196,Z2196⟩,(R Z3232 u64 64)⟩,⟨⟨Z635,(R Z4551 u127 127),Z635,Z635⟩,⟨(R Z1472 u30 30),Z5730,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2461,Z7329,Z2461,Z2461⟩,Z3519⟩,⟨⟨Z800,(R (R Z4805 u12 12) u76 76),Z800,Z800⟩,⟨Z1658,Z6759,Z1658,Z1658⟩,⟨Z2656,(R Z7522 u28 28),Z2656,Z2656⟩,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4026 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1086,Z5036,Z1086,Z1086⟩,⟨(R u7 Z1992 7),Z6926,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R (R Z7744 u28 28) u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4348,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5508 u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2295,Z7176,Z2295,Z2295⟩,Z3341⟩,⟨⟨(R Z677 u30 30),Z4624,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u126 Z1546 126),(R Z5802 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2497,Z7365,Z2497,Z2497⟩,Z3574⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z6788,Z1765,Z1765⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7568 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z4836 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1792 100),Z6797,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u100 Z2700 100),Z7583,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z263,(R (R Z4042 u12 12) u76 76),Z263,Z263⟩,⟨(R Z1100 u30 30),Z5211,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1998,Z6940,Z1998,Z1998⟩,⟨(R u121 Z2963 121),(R Z7751 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R Z4366 u127 127),Z387,Z387⟩,⟨(R u121 Z1276 121),Z5519,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2319,Z7186,Z2319,Z2319⟩,Z3359⟩,⟨⟨Z689,Z4644,Z689,Z689⟩,⟨Z1560,(R (R Z5816 u107 107) u127 127),Z1560,Z1560⟩,⟨(R Z2502 u110 110),Z7389,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4877 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z6817,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨Z2772,Z7615,Z2772,Z2772⟩⟩,⟨⟨Z295,(R Z4088 u107 107),Z295,Z295⟩,⟨Z1126,Z5266,Z1126,Z1126⟩,⟨(R u56 Z2046 56),Z6975,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7798 u98 98),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z440,(R Z4418 u127 127),Z440,Z440⟩,⟨Z1372,Z5567,Z1372,Z1372⟩,⟨(R u62 Z2364 62),Z7239,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3415⟩,⟨⟨(R u7 Z722 7),Z4688,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1602 u127 127),(R Z5856 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2560,(R Z7449 u28 28),Z2560,Z2560⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z973 20),Z4926,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u117 Z1914 117),(R Z6847 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2832 56),(R Z7649 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4220 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5312 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7013 u98 98),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R Z545 u107 107),(R Z4467 u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5633,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2429,Z7294,Z2429,Z2429⟩,Z3469⟩,⟨⟨Z773,(R (R Z4771 u12 12) u76 76),Z773,Z773⟩,⟨Z1643,Z6715,Z1643,Z1643⟩,⟨Z2632,(R Z7502 u28 28),Z2632,Z2632⟩,Z3684⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3996 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1053 117),Z4985,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,Z6905,Z1966,Z1966⟩,⟨(R (R u56 Z2900 56) u64 64),Z7720,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4328,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5479 u107 107),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2212,Z7050,Z2212,Z2212⟩,(R u126 Z3303 126)⟩,⟨⟨Z649,(R Z4595 u107 107),Z649,Z649⟩,⟨Z1490,(R Z5742 u127 127),Z1490,Z1490⟩,⟨(R Z2475 u64 64),Z7338,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3528⟩,⟨⟨Z808,(R (R (R Z4812 u12 12) u76 76) u127 127),Z808,Z808⟩,⟨(R u1 Z1675 1),Z6767,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2663,(R Z7529 u28 28),Z2663,Z2663⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z869 26),(R (R Z4852 u12 12) u76 76),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u100 Z1849 100),Z6803,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u117 Z2748 117),(R Z7588 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z269,(R (R (R Z4047 u12 12) u76 76) u127 127),Z269,Z269⟩,⟨Z1105,Z5224,Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z6953,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R Z7758 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4386 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5536,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2334,Z7202,Z2334,Z2334⟩,Z3376⟩,⟨⟨(R Z701 u110 110),Z4650,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1569,(R Z5822 u127 127),Z1569,Z1569⟩,⟨Z2507,Z7396,Z2507,Z2507⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z919 20),(R (R Z4883 u12 12) u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1871,Z6830,Z1871,Z1871⟩,⟨(R u62 Z2789 62),Z7623,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4097,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5285,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2061 100),Z6980,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7830,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4427,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1378,(R Z5586 u127 127),Z1378,Z1378⟩,⟨Z2404,(R Z7250 u28 28),Z2404,Z2404⟩,Z3427⟩,⟨⟨(R u71 Z736 71),Z4704,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,Z6079,Z1606,Z1606⟩,⟨(R Z2586 u58 58),Z7480,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3895 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z980 20),(R Z4936 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1927,Z6864,Z1927,Z1927⟩,⟨(R u117 Z2863 117),(R Z7690 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4231,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z5426,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),Z7020,(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,(R u62 Z3191 62)⟩,⟨⟨Z621,Z4527,Z621,Z621⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5646 u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7309,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3475⟩,⟨⟨(R Z780 u12 12),(R (R Z4777 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1650,Z6728,Z1650,Z1650⟩,⟨Z2644,Z7513,Z2644,Z2644⟩,Z3692⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u117 Z1062 117),Z5010,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1976 u98 98) u110 110),Z6914,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u57 Z2939 57),Z7731,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4339,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5486,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z7118 u28 28),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3319⟩,⟨⟨Z654,(R Z4602 u107 107),Z654,Z654⟩,⟨(R Z1498 u125 125),(R Z5791 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2480 u64 64),Z7347,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3534⟩,⟨⟨(R u1 Z823 1),(R (R Z4818 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z6774,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2667 56),Z7550,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u100 Z1853 100),Z6807,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u117 Z2758 117),(R Z7592 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z287,Z4064,Z287,Z287⟩,⟨Z1115,(R Z5238 u107 107),Z1115,Z1115⟩,⟨(R u71 Z2021 71),Z6965,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3030 57),(R Z7762 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4394,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R Z5553 u107 107),Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),Z7213,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3384⟩,⟨⟨Z705,Z4665,Z705,Z705⟩,⟨Z1581,(R Z5831 u127 127),Z1581,Z1581⟩,⟨(R u121 Z2535 121),Z7412,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z954,(R (R Z4889 u12 12) u76 76),Z954,Z954⟩,⟨(R Z1897 u53 53),Z6837,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7628,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4116,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5291 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2074 100),(R Z6994 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3115,Z7846,Z3115,Z3115⟩⟩,⟨⟨(R Z514 u12 12),Z4439,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1388,(R Z5607 u127 127),Z1388,Z1388⟩,⟨Z2411,(R Z7256 u28 28),Z2411,Z2411⟩,Z3445⟩,⟨⟨(R u71 Z745 71),(R (R Z4734 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6271,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2611 u98 98) u122 122),Z7490,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3975 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z989 20),Z4968,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1936,Z6875,Z1936,Z1936⟩,⟨(R u56 Z2881 56),(R Z7694 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4248,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1183 20),Z5435,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z7025,(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,(R u126 Z3208 126)⟩,⟨⟨Z629,Z4536,Z629,Z629⟩,⟨(R Z1469 u30 30),(R (R Z5724 u107 107) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2454,(R Z7324 u98 98),Z2454,Z2454⟩,Z3512⟩,⟨⟨Z788,(R (R Z4800 u12 12) u76 76),Z788,Z788⟩,⟨Z1655,Z6751,Z1655,Z1655⟩,⟨Z2651,Z7518,Z2651,Z2651⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4020 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z5030,Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R Z6922 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z7738 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4344,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5498 u127 127),Z1235,Z1235⟩,⟨(R u106 Z2280 106),Z7173,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3333⟩,⟨⟨Z667,(R (R Z4619 u107 107) u127 127),Z667,Z667⟩,⟨(R u126 Z1536 126),(R Z5797 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2488,(R Z7355 u28 28),Z2488,Z2488⟩,Z3568⟩,⟨⟨(R u65 Z840 65),(R (R Z4824 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1734 u36 36) u42 42),Z6780,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7564,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R (R (R Z4871 u12 12) u76 76) u107 107),Z909,Z909⟩,⟨(R u100 Z1863 100),Z6812,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7596 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z291,Z4079,Z291,Z291⟩,⟨Z1121,Z5245,Z1121,Z1121⟩,⟨Z2030,Z6970,Z2030,Z2030⟩,⟨(R u57 Z3034 57),(R Z7766 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4402,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),Z5561,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2351 62),Z7223,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3390⟩,⟨⟨(R u7 Z714 7),(R Z4671 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,(R Z5842 u127 127),Z1590,Z1590⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7434 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4897 u12 12) u76 76) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1903 117),(R Z6843 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 Z2818 126),Z7638,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4199,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5298,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),Z7002,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3119 u122 122)⟩,⟨⟨(R Z540 u76 76),Z4447,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,Z5625,Z1392,Z1392⟩,⟨Z2418,Z7278,Z2418,Z2418⟩,Z3454⟩,⟨⟨(R u71 Z751 71),(R (R Z4745 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1638,Z6471,Z1638,Z1638⟩,⟨Z2620,Z7497,Z2620,Z2620⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3990 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z4973,Z1044,Z1044⟩,⟨Z1945,Z6881,Z1945,Z1945⟩,⟨(R u56 Z2888 56),Z7700,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4315,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1193 20),(R Z5442 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2198,Z7035,Z2198,Z2198⟩,(R Z3233 u64 64)⟩,⟨⟨Z638,(R Z4590 u107 107),Z638,Z638⟩,⟨Z1473,Z5732,Z1473,Z1473⟩,⟨Z2463,Z7332,Z2463,Z2463⟩,Z3521⟩,⟨⟨Z804,(R (R Z4806 u12 12) u76 76),Z804,Z804⟩,⟨Z1659,Z6761,Z1659,Z1659⟩,⟨Z2658,(R Z7524 u28 28),Z2658,Z2658⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4028 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z5037,Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6929,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R (R Z7745 u28 28) u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4350,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z5512 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2299,(R Z7178 u28 28),Z2299,Z2299⟩,Z3351⟩,⟨⟨Z679,Z4627,Z679,Z679⟩,⟨Z1553,(R Z5805 u107 107),Z1553,Z1553⟩,⟨Z2498,Z7367,Z2498,Z2498⟩,Z3575⟩,⟨⟨(R u65 Z849 65),(R (R Z4830 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1776,Z6793,Z1776,Z1776⟩,⟨(R u20 Z2681 20),Z7572,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R (R (R Z4837 u12 12) u76 76) u127 127),Z859,Z859⟩,⟨(R u100 Z1794 100),Z6799,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u100 Z2706 100),Z7584,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z265,(R (R Z4043 u12 12) u76 76),Z265,Z265⟩,⟨(R Z1101 u30 30),Z5214,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2007 71),Z6943,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7752 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4367 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5533 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2320,Z7189,Z2320,Z2320⟩,Z3372⟩,⟨⟨Z692,(R Z4646 u127 127),Z692,Z692⟩,⟨Z1562,Z5817,Z1562,Z1562⟩,⟨(R Z2503 u110 110),Z7390,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R (R Z4878 u12 12) u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 (R Z1868 u98 98) 100),Z6822,(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7616,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z296,Z4091,Z296,Z296⟩,⟨Z1127,(R Z5267 u127 127),Z1127,Z1127⟩,⟨(R Z2052 u36 36),Z6976,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3071,Z7818,Z3071,Z3071⟩⟩,⟨⟨(R u26 Z446 26),(R Z4419 u127 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1373,Z5572,Z1373,Z1373⟩,⟨(R u62 Z2368 62),Z7245,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3422⟩,⟨⟨(R u7 Z723 7),(R Z4690 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1603 u127 127),(R Z5862 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2576,(R Z7450 u28 28),Z2576,Z2576⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z974 20),Z4929,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1919,Z6849,Z1919,Z1919⟩,⟨(R u56 Z2833 56),(R Z7650 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4223,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5422 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z7016,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z599,(R Z4519 u107 107),Z599,Z599⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5637 u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2431,Z7295,Z2431,Z2431⟩,Z3470⟩,⟨⟨Z774,(R (R Z4773 u12 12) u76 76),Z774,Z774⟩,⟨Z1644,Z6718,Z1644,Z1644⟩,⟨Z2635,Z7503,Z2635,Z2635⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3998 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,Z5004,Z1054,Z1054⟩,⟨(R (R Z1971 u98 98) u110 110),Z6908,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7724,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4334 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R (R Z5480 u107 107) u127 127),Z1210,Z1210⟩,⟨Z2215,Z7055,Z2215,Z2215⟩,(R u126 Z3306 126)⟩,⟨⟨Z651,(R Z4596 u107 107),Z651,Z651⟩,⟨(R Z1495 u125 125),Z5745,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2477 u64 64),Z7340,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3530⟩,⟨⟨(R Z809 u76 76),(R (R Z4813 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1698 65),Z6770,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,(R Z7530 u28 28),Z2664,Z2664⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z873 26),(R (R Z4853 u12 12) u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u100 Z1850 100),Z6804,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u117 Z2749 117),(R (R Z7589 u28 28) u98 98),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z270,(R (R (R Z4048 u12 12) u76 76) u127 127),Z270,Z270⟩,⟨Z1108,Z5227,Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6959,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),(R Z7759 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z410,(R Z4387 u107 107),Z410,Z410⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5537,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2336,Z7203,Z2336,Z2336⟩,Z3378⟩,⟨⟨(R Z702 u110 110),Z4651,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1574,Z5823,Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z7398,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z924 20),(R (R Z4884 u12 12) u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1872,Z6832,Z1872,Z1872⟩,⟨(R u62 Z2790 62),Z7624,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4099,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5286,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2067 100),Z6981,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7831,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4434 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1379,Z5601,Z1379,Z1379⟩,⟨Z2407,(R Z7252 u28 28),Z2407,Z2407⟩,Z3430⟩,⟨⟨(R u71 Z739 71),(R Z4706 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,(R Z6195 u28 28),Z1614,Z1614⟩,⟨Z2599,Z7483,Z2599,Z2599⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3915,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z982 20),Z4958,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1928,Z6866,Z1928,Z1928⟩,⟨(R u117 Z2864 117),(R Z7691 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4232,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5429,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7021,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z625,Z4528,Z625,Z625⟩,⟨Z1447,(R Z5652 u127 127),Z1447,Z1447⟩,⟨(R Z2451 u127 127),(R Z7310 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3503⟩,⟨⟨Z782,(R (R Z4778 u12 12) u76 76),Z782,Z782⟩,⟨Z1651,(R Z6738 u28 28),Z1651,Z1651⟩,⟨Z2645,Z7515,Z2645,Z2645⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1064 117),(R Z5021 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,Z6916,Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R Z7734 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z360,Z4340,Z360,Z360⟩,⟨(R (R Z1231 u84 84) u120 120),Z5488,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R Z7132 u28 28),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,Z3321⟩,⟨⟨Z657,(R Z4604 u107 107),Z657,Z657⟩,⟨(R Z1499 u125 125),(R Z5794 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2485,Z7348,Z2485,Z2485⟩,Z3563⟩,⟨⟨(R u1 Z825 1),(R (R Z4819 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),Z6776,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z7558,Z2668,Z2668⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z881 26),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u100 Z1854 100),(R Z6808 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u117 Z2761 117),(R Z7593 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z288,Z4067,Z288,Z288⟩,⟨Z1116,Z5239,Z1116,Z1116⟩,⟨(R u71 Z2022 71),Z6966,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),(R Z7763 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4396,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5558 u107 107) u127 127),Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u125 125),Z7216,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3385⟩,⟨⟨(R u7 Z707 7),Z4666,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1582,(R Z5837 u127 127),Z1582,Z1582⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7413 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3617⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z958,(R (R Z4892 u12 12) u76 76),Z958,Z958⟩,⟨Z1899,Z6838,Z1899,Z1899⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7630,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4118 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5292,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),(R Z6996 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3116,Z7849,Z3116,Z3116⟩⟩,⟨⟨(R Z515 u12 12),Z4440,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1389,(R Z5617 u107 107),Z1389,Z1389⟩,⟨Z2413,Z7262,Z2413,Z2413⟩,Z3446⟩,⟨⟨(R u71 Z746 71),(R (R Z4737 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6395,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u98 98) u122 122),(R Z7491 u28 28),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,Z3665⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z3976 u12 12) u76 76),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4970 u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1937,Z6876,Z1937,Z1937⟩,⟨(R u56 Z2882 56),(R Z7695 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4250 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1184,Z5437,Z1184,Z1184⟩,⟨Z2191,Z7026,Z2191,Z2191⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z631,Z4547,Z631,Z631⟩,⟨(R Z1470 u30 30),Z5725,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2456,Z7327,Z2456,Z2456⟩,Z3515⟩,⟨⟨Z798,(R (R Z4802 u12 12) u76 76),Z798,Z798⟩,⟨Z1656,Z6753,Z1656,Z1656⟩,⟨Z2652,Z7519,Z2652,Z2652⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4023 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z5031,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6923,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z7740 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4345,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5501,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u106 (R u100 Z2282 100) 106),Z7174,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,Z3335⟩,⟨⟨Z670,(R (R Z4620 u107 107) u127 127),Z670,Z670⟩,⟨(R u126 Z1541 126),(R Z5800 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2489,(R Z7357 u28 28),Z2489,Z2489⟩,Z3570⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u36 36),Z6782,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u20 Z2675 20),Z7565,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4874 u12 12) u76 76) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1864 100),Z6813,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7607 u98 98),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z292,Z4080,Z292,Z292⟩,⟨Z1123,(R Z5246 u127 127),Z1123,Z1123⟩,⟨(R u56 Z2033 56),Z6971,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z3046 121),(R Z7767 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4404,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1368,Z5564,Z1368,Z1368⟩,⟨(R u62 Z2356 62),Z7224,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3395⟩,⟨⟨(R u7 Z716 7),(R Z4672 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,(R Z5846 u127 127),Z1591,Z1591⟩,⟨(R u121 Z2548 121),(R Z7444 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R (R (R Z4903 u12 12) u76 76) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1905 117),(R Z6844 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2825,(R Z7645 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),Z4200,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z5301,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),Z7003,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3120 u122 122)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4448,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1393,Z5626,Z1393,Z1393⟩,⟨Z2420,Z7284,Z2420,Z2420⟩,Z3455⟩,⟨⟨Z758,(R (R Z4746 u12 12) u76 76),Z758,Z758⟩,⟨Z1639,(R Z6495 u28 28),Z1639,Z1639⟩,⟨Z2623,Z7499,Z2623,Z2623⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3992 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),Z4974,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1948,Z6882,Z1948,Z1948⟩,⟨(R u56 Z2890 56),(R Z7709 u98 98),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4316,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5456,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2204,Z7036,Z2204,Z2204⟩,(R Z3234 u64 64)⟩,⟨⟨Z644,(R Z4591 u107 107),Z644,Z644⟩,⟨Z1484,Z5736,Z1484,Z1484⟩,⟨Z2465,(R Z7333 u28 28),Z2465,Z2465⟩,Z3522⟩,⟨⟨(R Z805 u76 76),(R (R Z4807 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u1 Z1663 1),Z6764,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z7526 u28 28),Z2660,Z2660⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4030 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1097 u30 30),Z5040,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1995 7),Z6931,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z7748 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4352,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1253 57),Z5513,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2310,Z7179,Z2310,Z2310⟩,Z3352⟩,⟨⟨Z680,Z4628,Z680,Z680⟩,⟨Z1554,(R (R Z5806 u107 107) u127 127),Z1554,Z1554⟩,⟨Z2499,Z7378,Z2499,Z2499⟩,Z3579⟩,⟨⟨(R u65 Z851 65),(R (R Z4831 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u36 36),Z6794,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7573,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R (R (R Z4850 u12 12) u76 76) u107 107),Z864,Z864⟩,⟨(R u100 Z1797 100),Z6801,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7586,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z267,(R (R Z4044 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1102 u30 30),Z5216,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2010 71),Z6947,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R Z7753 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),Z4371,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5534,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2321,(R Z7192 u28 28),Z2321,Z2321⟩,Z3373⟩,⟨⟨Z695,(R Z4647 u127 127),Z695,Z695⟩,⟨Z1563,Z5818,Z1563,Z1563⟩,⟨(R Z2504 u110 110),Z7391,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4881 u12 12) u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1869 100),Z6823,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7618,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z297,Z4092,Z297,Z297⟩,⟨Z1128,(R Z5277 u107 107),Z1128,Z1128⟩,⟨(R u100 Z2057 100),Z6978,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7824,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4420 u127 127),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1375,(R Z5576 u127 127),Z1375,Z1375⟩,⟨Z2401,Z7247,Z2401,Z2401⟩,Z3424⟩,⟨⟨(R u7 Z725 7),(R Z4691 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1604 u127 127),(R Z5868 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2582 u58 58),Z7475,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z976 20),Z4930,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1924,(R Z6860 u98 98),Z1924,Z1924⟩,⟨(R u56 Z2834 56),(R Z7688 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4226,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z5423,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z7017,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z609,Z4523,Z609,Z609⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5638,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7297 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3471⟩,⟨⟨Z778,(R (R (R Z4775 u12 12) u76 76) u107 107),Z778,Z778⟩,⟨Z1646,Z6719,Z1646,Z1646⟩,⟨Z2637,Z7506,Z2637,Z2637⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3999 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1056 117),Z5005,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1974 u110 110),Z6911,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7729,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4336 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5481,Z1222,Z1222⟩,⟨Z2242,(R Z7097 u28 28),Z2242,Z2242⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z652,(R Z4599 u107 107),Z652,Z652⟩,⟨(R Z1496 u125 125),(R Z5746 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2478 u64 64),(R Z7343 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3531⟩,⟨⟨(R Z810 u76 76),(R (R Z4815 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1700 65),Z6772,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z7543 u98 98),Z2665,Z2665⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R Z4854 u12 12) u76 76),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u100 Z1851 100),Z6805,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u117 Z2755 117),(R Z7590 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z271,Z4055,Z271,Z271⟩,⟨Z1112,Z5229,Z1112,Z1112⟩,⟨(R u71 Z2018 71),(R Z6961 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R Z7760 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4391,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5541 u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2339,Z7204,Z2339,Z2339⟩,Z3380⟩,⟨⟨(R Z703 u110 110),Z4654,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1579,Z5826,Z1579,Z1579⟩,⟨(R u57 Z2515 57),Z7400,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z926 20),(R (R Z4887 u12 12) u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1893,Z6834,Z1893,Z1893⟩,⟨(R u62 Z2792 62),Z7625,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z307 7),Z4100,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1137 7),Z5287,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2069 100),Z6986,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3106,Z7832,Z3106,Z3106⟩⟩,⟨⟨Z493,(R Z4435 u107 107),Z493,Z493⟩,⟨Z1384,Z5602,Z1384,Z1384⟩,⟨Z2408,(R Z7253 u28 28),Z2408,Z2408⟩,Z3441⟩,⟨⟨(R u71 Z740 71),(R Z4708 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6247,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u98 98) u122 122),Z7486,(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3947,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z983 20),Z4959,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1931,Z6869,Z1931,Z1931⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7692 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4236,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5430 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),Z7023,(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,(R u126 Z3201 126)⟩,⟨⟨Z626,Z4531,Z626,Z626⟩,⟨Z1459,(R Z5718 u107 107),Z1459,Z1459⟩,⟨(R (R Z2452 u107 107) u127 127),Z7320,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3505⟩,⟨⟨(R Z783 u12 12),(R (R Z4782 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1652,Z6748,Z1652,Z1652⟩,⟨Z2646,Z7516,Z2646,Z2646⟩,Z3716⟩⟩,⟨⟨⟨Z194,(R (R Z4017 u12 12) u76 76),Z194,Z194⟩,⟨(R u117 Z1067 117),(R Z5023 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1981 7),Z6919,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),(R Z7736 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4342,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5489,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z7155,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,Z3326⟩,⟨⟨Z663,(R Z4614 u107 107),Z663,Z663⟩,⟨(R u126 Z1530 126),(R (R Z5795 u107 107) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2486,Z7352,Z2486,Z2486⟩,Z3564⟩,⟨⟨(R u1 Z827 1),(R (R Z4820 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1706 u98 98),Z6778,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u20 Z2670 20),Z7559,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z882 26),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u100 Z1861 100),Z6809,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u117 Z2764 117),(R Z7594 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z289,Z4068,Z289,Z289⟩,⟨Z1118,Z5241,Z1118,Z1118⟩,⟨(R u71 Z2023 71),Z6968,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),(R Z7764 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4399,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),Z5559,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7217 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R u7 Z710 7),Z4667,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,Z5838,Z1584,Z1584⟩,⟨(R u121 Z2541 121),Z7418,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4893 u12 12) u76 76) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1900 117),(R Z6839 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z2815 126),Z7631,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4119 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5296,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z6998 u28 28),Z2083,Z2083⟩,⟨Z3117,Z7852,Z3117,Z3117⟩⟩,⟨⟨(R Z518 u12 12),Z4442,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1390,(R Z5619 u107 107),Z1390,Z1390⟩,⟨Z2414,Z7273,Z2414,Z2414⟩,Z3447⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1633,(R Z6411 u28 28),Z1633,Z1633⟩,⟨Z2613,Z7494,Z2613,Z2613⟩,Z3670⟩⟩,⟨⟨⟨Z88,(R (R Z3983 u12 12) u76 76),Z88,Z88⟩,⟨(R (R u20 Z996 20) u28 28),Z4971,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1939,Z6877,Z1939,Z1939⟩,⟨(R u56 Z2884 56),(R Z7696 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z334,(R Z4251 u127 127),Z334,Z334⟩,⟨(R u20 Z1187 20),Z5438,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2194,Z7028,Z2194,Z2194⟩,Z3231⟩,⟨⟨Z632,Z4548,Z632,Z632⟩,⟨(R Z1471 u30 30),Z5726,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2459,Z7328,Z2459,Z2459⟩,Z3517⟩,⟨⟨Z799,(R (R (R Z4804 u12 12) u76 76) u107 107),Z799,Z799⟩,⟨Z1657,(R Z6754 u28 28),Z1657,Z1657⟩,⟨Z2655,Z7520,Z2655,Z2655⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4024 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z5034,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6925,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z7741 u28 28) u98 98),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),Z4347,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5502 u127 127),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u100 Z2285 100),Z7175,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3339⟩,⟨⟨(R Z676 u30 30),Z4623,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 Z1542 126),(R (R Z5801 u107 107) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2490,(R Z7359 u28 28),Z2490,Z2490⟩,Z3572⟩,⟨⟨(R u65 Z845 65),(R (R Z4827 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1738 u36 36) u42 42),(R Z6783 u28 28),(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨(R u56 Z2677 56),Z7566,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z4875 u12 12) u76 76) u107 107) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 (R Z1865 u98 98) 100),Z6814,(R u100 (R Z1865 u98 98) 100),(R u100 (R Z1865 u98 98) 100)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7609 u98 98),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z293,(R Z4086 u107 107),Z293,Z293⟩,⟨Z1124,Z5260,Z1124,Z1124⟩,⟨(R u56 Z2038 56),(R Z6972 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z3048 121),(R Z7768 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4415,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,(R Z5565 u127 127),Z1369,Z1369⟩,⟨(R u62 Z2358 62),Z7225,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3405⟩,⟨⟨(R u7 Z719 7),Z4676,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,(R Z5852 u127 127),Z1600,Z1600⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7446 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z4923,Z969,Z969⟩,⟨(R u117 Z1909 117),(R Z6845 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 Z2830 56),(R Z7646 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4203,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z5302 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7006,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R Z3121 u122 122)⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4452,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1427,Z5627,Z1427,Z1427⟩,⟨Z2423,Z7287,Z2423,Z2423⟩,Z3456⟩,⟨⟨Z761,(R (R Z4749 u12 12) u76 76),Z761,Z761⟩,⟨Z1640,(R Z6555 u28 28),Z1640,Z1640⟩,⟨Z2625,Z7500,Z2625,Z2625⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3994 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u53 53),Z4983,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1950,Z6883,Z1950,Z1950⟩,⟨(R u56 Z2897 56),Z7715,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4318,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1197 56),Z5458,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2207,Z7037,Z2207,Z2207⟩,(R Z3235 u64 64)⟩,⟨⟨Z646,(R Z4592 u107 107),Z646,Z646⟩,⟨Z1485,Z5738,Z1485,Z1485⟩,⟨Z2469,Z7334,Z2469,Z2469⟩,Z3524⟩,⟨⟨(R Z806 u76 76),(R (R Z4808 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1666 1),Z6765,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R Z7527 u28 28),Z2661,Z2661⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4031 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5046 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),Z6934,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R Z7749 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4363,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1254 57),Z5515,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2316,Z7183,Z2316,Z2316⟩,Z3353⟩,⟨⟨Z683,Z4641,Z683,Z683⟩,⟨Z1555,(R Z5809 u107 107),Z1555,Z1555⟩,⟨Z2500,Z7380,Z2500,Z2500⟩,Z3589⟩,⟨⟨(R u65 Z853 65),(R (R Z4832 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u36 36),Z6795,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2694,(R Z7578 u28 28),Z2694,Z2694⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29213 ok29213)
