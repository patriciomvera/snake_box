import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s39708 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162463) (lf 6125057710773940551712) (lf 90117)) (node (lf 55528894341157) (lf 900803493190123544) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512009) (lf 105560230330426) (lf 13490512009) (lf 13490512009)) (node (lf 1071983720075411622) (lf 1130512367516958732) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 1035911484024225803) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 7527091331768779194412) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679505) (lf 8265096213702441074752) (lf 1679505) (lf 1679505)) (node (lf 2023603) (lf 1130512369127571492) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 112155286781963) (lf 14295408773) (lf 14295408773)) (node (lf 12819292339) (lf 1008906378532012084) (lf 12819292339) (lf 12819292339)) (node (lf 12691900407449987481672) (lf 954875279644983372) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2105593) (lf 1130512370872401982) (lf 2105593) (lf 2105593))) (node (node (lf 14832377997) (lf 119853881704455) (lf 14832377997) (lf 14832377997)) (node (lf 13356277955) (lf 136347898544180) (lf 13356277955) (lf 13356277955)) (node (lf 12913288357932668928030) (lf 123153758896224) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522861) (lf 8191120055436793167880) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3178857) (lf 828755800930730020) (lf 1597579)) (node (lf 126456052375714) (lf 7822320290746845429784) (lf 126456052375714) (lf 126456052375714)) (node (lf 120410282221763) (lf 112157300195386) (lf 120410282221763) (lf 120410282221763)) (node (lf 59930565173291) (lf 1130491477735243802) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 647199) (lf 1008900880973791243) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 8043645201829859950636) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 1026926275271098432) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 1130511269750145062) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233353) (lf 9329164346) (lf 48930482233353) (lf 48930482233353)) (node (lf 11585104751532957909034) (lf 1008911876090232884) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136903762026697) (lf 9150621000632472748108) (lf 136903762026697) (lf 136903762026697)) (node (lf 3514795) (lf 1103512763877933126) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 1035953265466703883) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 864791191127326774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401323098144) (lf 1103458883646619656) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3473723) (lf 7453376393276635529224) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 1071957877524906022) (lf 10000343173)) (node (lf 32438747488291) (lf 8486457120597125791768) (lf 32438747488291) (lf 32438747488291)) (node (lf 13758980237) (lf 1026943867054456890) (lf 13758980237) (lf 13758980237)) (node (lf 69826438324303) (lf 1103473178908606496) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473613) (lf 112159514787892) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 8486421102795223040044) (lf 11879702701) (lf 11879702701)) (node (lf 121510330785989) (lf 8265096218100487585864) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410315284696) (lf 1130514568553513002) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119307817394325) (lf 954873077803057159) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115691372703) (lf 1008918473160097844) (lf 106115691372703) (lf 106115691372703)) (node (lf 104576584816600607743361050) (lf 8486529211176512684116) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244303) (lf 6051225685288554807304) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164884619280) (lf 9329164394) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670172896167502018) (lf 9150503894947532996662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 1103486371437723656) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 8191020978444014092300) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899151881) (lf 3408255) (lf 972878686393663536) (lf 4899151881)) (node (lf 26941055082509) (lf 1035911485635477528) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958095) (lf 8043681241621995257920) (lf 1958095) (lf 1958095)) (node (lf 974899) (lf 1130525562998865952) (lf 974899) (lf 974899))) (node (node (lf 1220755) (lf 100064886734902) (lf 1220755) (lf 1220755)) (node (lf 11363716796102272647188) (lf 8486511174787770613804) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2023641) (lf 8486529204579442917448) (lf 2023641) (lf 2023641)) (node (lf 2056413) (lf 1130525564072607792) (lf 2056413) (lf 2056413))) (node (node (lf 10671579283) (lf 112159515197516) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744801) (lf 1117012562409111604) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241820749) (lf 9150612001129799385178) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 6493992579054663139336) (lf 3178785) (lf 3178785))) (node (node (lf 3422904355) (lf 864774695634239512) (lf 3422904355) (lf 3422904355)) (node (lf 15503843527) (lf 9150593966940080570422) (lf 15503843527) (lf 15503843527)) (node (lf 134155788124324) (lf 1103469879031496716) (lf 134155788124324) (lf 134155788124324)) (node (lf 3375445) (lf 8191120057635816423436) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548871) (lf 3342687) (lf 828753601639006240) (lf 548871)) (node (lf 125355869642914) (lf 1008889885857628184) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564270217) (lf 954873077803057210) (lf 14564270217) (lf 14564270217)) (node (lf 8121016421) (lf 1130525561656688652) (lf 8121016421) (lf 8121016421))) (node (node (lf 9887797121270329483274) (lf 94561490010123) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1433647) (lf 900814488306401324) (lf 1433647) (lf 1433647)) (node (lf 1843345) (lf 9150539929242110165056) (lf 1843345) (lf 1843345)) (node (lf 1859795) (lf 1103503965503078436) (lf 1859795) (lf 1859795))) (node (node (lf 1253523) (lf 119852807700491) (lf 1253523) (lf 1253523)) (node (lf 9076653869361651925158) (lf 100064014286900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 9150566957436944203852) (lf 14564368585) (lf 14564368585)) (node (lf 2105537) (lf 1130525565012131902) (lf 2105537) (lf 2105537))) (node (node (lf 990879889287708812) (lf 1117012562409111563) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 13624729795) (lf 1008906378532044854) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195679) (lf 1035953267077333092) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391797) (lf 8191147077034557440008) (lf 3391797) (lf 3391797)))) (node (node (node (lf 873787397950750852) (lf 3457387) (lf 7969876235535350530084) (lf 873787397950750852)) (node (lf 319525) (lf 8486403077401597247512) (lf 319525) (lf 319525)) (node (lf 981897982156300426) (lf 1008922871206674490) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 109412288176133265261609002) (lf 1130496975293464602) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433745) (lf 1035922481624170540) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 864785693569187884) (lf 12819226795) (lf 12819226795)) (node (lf 51132995625029) (lf 1035933475868033088) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523800679) (lf 1130514568285077542) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 981890277923356679) (lf 10805780629) (lf 10805780629)) (node (lf 12953559213) (lf 1116998268757737524) (lf 12953559213) (lf 12953559213)) (node (lf 136904298930329) (lf 1117004866230616140) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211529) (lf 1130534361910591562) (lf 3211529) (lf 3211529))) (node (node (lf 1302683) (lf 125352782102539) (lf 1302683) (lf 1302683)) (node (lf 117111747289283) (lf 8043681236124437119030) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321377) (lf 1130488177992351752) (lf 15101321377) (lf 15101321377)) (node (lf 3277119) (lf 5682263784414951669772) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 8781541983078813581350) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 8412697165899917639704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738445) (lf 123153758814266) (lf 14832738445) (lf 14832738445)) (node (lf 16040911023) (lf 1103478676466827296) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 119856096297012) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 8043735273822407524396) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 9150539933640156676168) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410180837560) (lf 134702523875376) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 101715631349897) (lf 1035937872303685643) (lf 101715631349897) (lf 101715631349897)) (node (lf 105565935485086) (lf 112158642372660) (lf 105565935485086) (lf 105565935485086)) (node (lf 120410684874907) (lf 1035944469642133588) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 6051252706886319079432) (lf 3178773) (lf 3178773))) (node (node (lf 15100813471) (lf 774702702684110872) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172895966150788) (lf 8486457137089800208438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1035953273856082082) (lf 1103490769484300296) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 7010456379322219577356) (lf 3260743) (lf 3260743)))) (node (node (node (lf 109960827576452) (lf 774702701744422923) (lf 972881985465417790) (lf 109960827576452)) (node (lf 11068262641749675245580) (lf 819749693805723692) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 900825485704495168) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 1130494776941264932) (lf 811091) (lf 811091))) (node (node (lf 1728659) (lf 954863185889493046) (lf 1728659) (lf 1728659)) (node (lf 65425170161703) (lf 8486529189186280128556) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568621060294) (lf 1035937872572366920) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2105533) (lf 134703329247300) (lf 2105533) (lf 2105533))) (node (node (lf 10805797013) (lf 1026937272601968724) (lf 10805797013) (lf 10805797013)) (node (lf 141300197695665) (lf 123152416636980) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810651) (lf 1035947769519194202) (lf 1810651) (lf 1810651)) (node (lf 3326241) (lf 7305649318299359805448) (lf 3326241) (lf 3326241))) (node (node (lf 12013838499) (lf 981868287690702872) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 9150620988537844842550) (lf 4899528773) (lf 4899528773)) (node (lf 7449927719) (lf 1103473177566429196) (lf 7449927719) (lf 7449927719)) (node (lf 3490133) (lf 7453340366678639755276) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 909828290536620064) (lf 548899)) (node (lf 125355869642884) (lf 1116976278525132824) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829174317131) (lf 109958276907066) (lf 58829174317131) (lf 58829174317131)) (node (lf 991335) (lf 1103469879568367636) (lf 991335) (lf 991335))) (node (node (lf 11610988677) (lf 94561892663307) (lf 11610988677) (lf 11610988677)) (node (lf 7449485359) (lf 1008900880973905964) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 8486484164185122619456) (lf 5704933443) (lf 5704933443)) (node (lf 2007157) (lf 1103475378334548006) (lf 2007157) (lf 2007157))) (node (node (lf 1302675) (lf 125353654517818) (lf 1302675) (lf 1302675)) (node (lf 136902151184537) (lf 125351036928052) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711950553) (lf 1008918473831350348) (lf 16711950553) (lf 16711950553)) (node (lf 3219847) (lf 1130514570298343492) (lf 3219847) (lf 3219847))) (node (node (lf 990895282853150860) (lf 119856096591962) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8338874188302428700867) (lf 1116992771199549494) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070879) (lf 1117019159479009382) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 1071957875511640072) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 7305703377987562766374) (lf 2483101701)) (node (lf 3288637449) (lf 7822338305145354944536) (lf 3288637449) (lf 3288637449)) (node (lf 59928551710789) (lf 1117009263874179130) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742821) (lf 1130507970409906202) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695883) (lf 94566456066059) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 8412616112101741101100) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076821) (lf 7822338331533634011208) (lf 51133264076821) (lf 51133264076821)) (node (lf 2040055) (lf 1103512761730449446) (lf 2040055) (lf 2040055))) (node (node (lf 10805780617) (lf 1026926277485690944) (lf 10805780617) (lf 10805780617)) (node (lf 35738356244535) (lf 1008916274136809524) (lf 35738356244535) (lf 35738356244535)) (node (lf 52233044189211) (lf 981901274113589332) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178765) (lf 5460866824533992112136) (lf 3178765) (lf 3178765))) (node (node (lf 1826975) (lf 1117019159478976523) (lf 1826975) (lf 1826975)) (node (lf 125907840344261) (lf 900819988146356278) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272225) (lf 1130493675550572552) (lf 15101272225) (lf 15101272225)) (node (lf 3408193) (lf 6272559594774731063308) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 7453277332776530870314) (lf 13221798021)) (node (lf 95668988559498) (lf 8412724187497681911832) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989323) (lf 125352782102586) (lf 6375989323) (lf 6375989323)) (node (lf 1958065) (lf 1130507970812559392) (lf 1958065) (lf 1958065))) (node (node (lf 10805715081) (lf 126450682724363) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 9150539918246993887276) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 981894677043822664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007707) (lf 1103489672657010736) (lf 1007707) (lf 1007707))) (node (node (lf 7969822190145161560200) (lf 954875280517398604) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356162593) (lf 1035944469373550644) (lf 35738356162593) (lf 35738356162593)) (node (lf 9224362949183415074970) (lf 116556689129556) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424537) (lf 7010483398720960593928) (lf 3424537) (lf 3424537))) (node (node (lf 15100813465) (lf 8043555118842196099096) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 8412697182392592056374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1130522262853320712) (lf 7315693637) (lf 7315693637)) (node (lf 3195211) (lf 6272613637970259607564) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 83572212318232) (lf 972888582535184458) (lf 106507)) (node (lf 97318390292645) (lf 918828887084269612) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695949) (lf 8043699256020504772672) (lf 1695949) (lf 1695949)) (node (lf 2023669) (lf 1130500274499485732) (lf 2023669) (lf 2023669))) (node (node (lf 46732801122309) (lf 100064887128118) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091763) (lf 1035922479409578028) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332377) (lf 109959619362888) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153058959936684220) (lf 138002266783818) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10403094669) (lf 1117009265149542484) (lf 10403094669) (lf 10403094669)) (node (lf 9445602264933595545760) (lf 125351439925300) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 14832804045) (lf 8486529217773582450784) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 6494001586253917896712) (lf 3162411) (lf 3162411))) (node (node (lf 15235080355) (lf 83569997676568) (lf 15235080355) (lf 15235080355)) (node (lf 4899528713) (lf 1116992771602710582) (lf 4899528713) (lf 4899528713)) (node (lf 131407143526567) (lf 1103478675124649996) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277145) (lf 7453205266386399789082) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 6494001601647080685604) (lf 1335429)) (node (lf 127005875298467) (lf 8486367048604578218008) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 981896874993221690) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 827465) (lf 1130500273425743892) (lf 827465) (lf 827465))) (node (node (lf 7527046280383705464964) (lf 900814492802809900) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1116987273641410604) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 1008911876761583680) (lf 14295916691) (lf 14295916691)) (node (lf 958517) (lf 134702523793446) (lf 958517) (lf 958517))) (node (node (lf 1253401) (lf 9329000506) (lf 1253401) (lf 1253401)) (node (lf 136351858475160) (lf 900825483422728244) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711884953) (lf 1026932872340865100) (lf 16711884953) (lf 16711884953)) (node (lf 3318163) (lf 1130514570432561222) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 123152416636939) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 8043645207327418089526) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 134701315481638) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 7453367386077380771848) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 891813892429758502) (lf 4630618117)) (node (lf 1333091880531165192) (lf 9150503878454858579992) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 100344827939107644646129676) (lf 1035947767908483130) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 1130522264061280282) (lf 7315693613) (lf 7315693613))) (node (node (lf 927837191354318986) (lf 105557411659787) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3288702993) (lf 900814491930394668) (lf 3288702993) (lf 3288702993)) (node (lf 102762974708232082422267924) (lf 918844282260521032) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023607) (lf 138001058709546) (lf 2023607) (lf 2023607))) (node (node (lf 14563877001) (lf 1116998268757737483) (lf 14563877001) (lf 14563877001)) (node (lf 96111964126363120197550110) (lf 1117002666804314164) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 50033349713947) (lf 8486511196778003169364) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 7305541231908302716936) (lf 3293453) (lf 3293453))) (node (node (lf 53328528744465) (lf 136347495776267) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377247941) (lf 8043699250522946633782) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 1103478674856214536) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3506557) (lf 972878685991010346) (lf 1122313)) (node (lf 59926672416811) (lf 1026904285038542872) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449862223) (lf 136347495776314) (lf 7449862223) (lf 7449862223)) (node (lf 958563) (lf 1130512368859136032) (lf 958563) (lf 958563))) (node (node (lf 1319057) (lf 136348770959412) (lf 1319057) (lf 1319057)) (node (lf 12282388627) (lf 8486484153190006341676) (lf 12282388627) (lf 12282388627)) (node (lf 14967054535) (lf 8486511190180933402696) (lf 14967054535) (lf 14967054535)) (node (lf 958573) (lf 1130514568956166192) (lf 958573) (lf 958573))) (node (node (lf 10404224882845061103626) (lf 1035940073810214988) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691421857) (lf 1008926169741606964) (lf 106115691421857) (lf 106115691421857)) (node (lf 6241869909) (lf 9150593986731289870426) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 8191075019440519381000) (lf 3244315) (lf 3244315))) (node (node (lf 8265006124671624741008) (lf 9150359763266782461976) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127007083520195) (lf 981884782781349942) (lf 127007083520195) (lf 127007083520195)) (node (lf 125909316706469) (lf 1103463281961631756) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342667) (lf 828753600296828940) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155211) (lf 1008889885857349643) (lf 7969885260326791331908) (lf 1155211)) (node (lf 103915728511141) (lf 94565113954348) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101173961) (lf 918839884214009920) (lf 15101173961) (lf 15101173961)) (node (lf 2007219) (lf 1103486373316771876) (lf 2007219) (lf 2007219))) (node (node (lf 14295408787) (lf 105557411708939) (lf 14295408787) (lf 14295408787)) (node (lf 12819308727) (lf 94566456573996) (lf 12819308727) (lf 12819308727)) (node (lf 66526963769417) (lf 8412670172889455689804) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529118) (lf 138003608961118) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805747853) (lf 1008926172627337306) (lf 10805747853) (lf 10805747853)) (node (lf 1597507) (lf 1117019159478976564) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 1035951066711900256) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375405) (lf 8191102041038283653128) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 7379517368183718068248) (lf 1351717) (lf 1351717)) (node (lf 5973286921) (lf 981890277923356730) (lf 5973286921) (lf 5973286921)) (node (lf 131407143297191) (lf 1130507969470382092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 891813891624452122) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 6493992592248802672672) (lf 155653)) (node (lf 125905692565667) (lf 918817891968040984) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270277) (lf 1116998268757737530) (lf 14564270277) (lf 14564270277)) (node (lf 1108012517094375590) (lf 1103492968776024076) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9887652990688889487364) (lf 83569997447179) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846773498580123788) (lf 8043600165833586163756) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1843401) (lf 8412670166292385923136) (lf 1843401) (lf 1843401)) (node (lf 2056419) (lf 1103492970386636836) (lf 2056419) (lf 2056419))) (node (node (lf 954846693886673028) (lf 112159514787898) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388647) (lf 1026920777309929524) (lf 12282388647) (lf 12282388647)) (node (lf 12691792317210304249880) (lf 8265123241897275113548) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249018081) (lf 909831586185822270) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684796045) (lf 119853881704459) (lf 12684796045) (lf 12684796045)) (node (lf 13624713411) (lf 900819985864540214) (lf 13624713411) (lf 13624713411)) (node (lf 12913288357382577569822) (lf 1117015861346893920) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211569) (lf 828759097586614280) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3359083) (lf 828759099465662500) (lf 1335443)) (node (lf 126456052433063) (lf 8043681219631762702360) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410416439491) (lf 1117004865827602490) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076801067) (lf 1103472078994309146) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81605370723245044590002182) (lf 1008900883859898412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 8265006130714777223212) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 9150611986836148224064) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 1103490771497566246) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261056276323049492) (lf 900825487919087680) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 11585104751532957909018) (lf 1026926274868150324) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 119311307448473) (lf 1035940072937799756) (lf 119311307448473) (lf 119311307448473)) (node (lf 3547567) (lf 1130534361642156102) (lf 3547567) (lf 3547567))) (node (node (lf 1319071) (lf 125353654567012) (lf 1319071) (lf 1319071)) (node (lf 97926681115941660810297348) (lf 9150449851752004452406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321437) (lf 1130480481410842632) (lf 15101321437) (lf 15101321437)) (node (lf 3506491) (lf 7969885227341442498568) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 7305766428382346068006) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 954846691000483864) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 1035951066443415610) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503516619794991923246) (lf 1130494776672829472) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731785) (lf 116553870114827) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 918828889097732140) (lf 12953460911) (lf 12953460911)) (node (lf 117112149942421) (lf 8412670170690432434248) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284664) (lf 1130522265135022122) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094446217) (lf 981894679258415176) (lf 101715094446217) (lf 101715094446217)) (node (lf 864796144030826654) (lf 1026932871938015284) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245066955) (lf 1026937270387376212) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 6125012661583527231496) (lf 3260687) (lf 3260687))) (node (node (lf 10625756967207516225552) (lf 136347898544139) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7822338331541218279556) (lf 918834387998048310) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 1130507969201946632) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 8781316788803793485836) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 882809992917844030) (lf 79791760533807327459983364)) (node (lf 59926672416805) (lf 1116976278525526040) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893198023) (lf 8265042170506912530496) (lf 13893198023) (lf 13893198023)) (node (lf 1007715) (lf 1103512761327796256) (lf 1007715) (lf 1007715))) (node (node (lf 10403094675) (lf 864791188308672523) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461588500) (lf 1008900881645305900) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1827027) (lf 1026930673317609544) (lf 1827027) (lf 1827027)) (node (lf 2056381) (lf 1130534360165761072) (lf 2056381) (lf 2056381))) (node (node (lf 14698143899) (lf 981901273039798283) (lf 14698143899) (lf 14698143899)) (node (lf 106115557171377) (lf 119855223881780) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305051) (lf 1026940570264436826) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 828752500516749320) (lf 3211553) (lf 3211553))) (node (node (lf 6644129827) (lf 900803493190074392) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177416278210) (lf 1026920777712959542) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1892455) (lf 1130491476795719692) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 855785093665898508) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3375457) (lf 7010510433512864399392) (lf 548875)) (node (lf 1026915284114751620) (lf 1026904284635545624) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972888033719779464) (lf 1008916274136809530) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 6913040457) (lf 1103512759985618956) (lf 6913040457) (lf 6913040457))) (node (node (lf 9887797121270128132100) (lf 94567328546860) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288719403) (lf 918828887084318764) (lf 3288719403) (lf 3288719403)) (node (lf 1008919579920498832) (lf 954868682575216704) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1859763) (lf 1130525563267301412) (lf 1859763) (lf 1859763))) (node (node (lf 12282224793) (lf 119856096297018) (lf 12282224793) (lf 12282224793)) (node (lf 106115288719513) (lf 109955995090996) (lf 106115288719513) (lf 106115288719513)) (node (lf 16711885013) (lf 981896877409255500) (lf 16711885013) (lf 16711885013)) (node (lf 17248821441) (lf 1130534361105285182) (lf 17248821441) (lf 17248821441))) (node (node (lf 990895282853200020) (lf 1117012563684425818) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 15235342531) (lf 1026920777309962294) (lf 15235342531) (lf 15235342531)) (node (lf 15101321423) (lf 1117018059967381604) (lf 15101321423) (lf 15101321423)) (node (lf 3424565) (lf 855785093397463048) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3539307) (lf 828755801064947750) (lf 1089541)) (node (lf 3288653833) (lf 900803495471939608) (lf 3288653833) (lf 3288653833)) (node (lf 981896882577490058) (lf 1026937269984591930) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288176133265261412394) (lf 1103478676064174106) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695889) (lf 94567328989228) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 9150449846254446313516) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 1116998268758081600) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523800631) (lf 1103500667102363686) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268876937) (lf 981890277923356683) (lf 10268876937) (lf 10268876937)) (node (lf 1581245) (lf 105561572507700) (lf 1581245) (lf 1581245)) (node (lf 136903761928345) (lf 8265123246295321624660) (lf 136903761928345) (lf 136903761928345)) (node (lf 3227913) (lf 1130525566756962392) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 125353654730852) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 8265042165009354391606) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305049) (lf 1103469878763061256) (lf 15101305049) (lf 15101305049)) (node (lf 3309887) (lf 5903624713299868942348) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 8781623047872106397734) (lf 13221601413)) (node (lf 783720904639398026) (lf 981868288764755992) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 1035953265466703930) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407076245678) (lf 1130500274231050272) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805715085) (lf 123154631229492) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 8265096202707324796972) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406084) (lf 954873080621727816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 138001058758704) (lf 2056315) (lf 2056315))) (node (node (lf 119307817394313) (lf 1035937874786959432) (lf 119307817394313) (lf 119307817394313)) (node (lf 864796144030826654) (lf 981901273039798324) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029675210) (lf 9150621005030519259220) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195157) (lf 6125039683181291503624) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454623) (lf 7379472332187444281368) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167501956) (lf 954863183674900534) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876069) (lf 1130512367248523272) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 7453178237092054122508) (lf 3293511) (lf 3293511)))) (node (node (node (lf 109961364447364) (lf 774702708119928856) (lf 1071961177267748926) (lf 109961364447364)) (node (lf 11068532859376786292772) (lf 94561892728876) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 9150485886046581620800) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 1103475378200330276) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 981884783653765174) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1026915280154820652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 9150620998433449492552) (lf 1777753) (lf 1777753)) (node (lf 2007261) (lf 134703463465030) (lf 2007261) (lf 2007261))) (node (node (lf 10805797005) (lf 1035944469373550603) (lf 10805797005) (lf 10805797005)) (node (lf 141300197630113) (lf 1117015860944044084) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305045) (lf 1117012562409242714) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 7969732104954111623176) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 1008889885857579032) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1035927978309894198) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1130494775330652172) (lf 6912794663) (lf 6912794663)) (node (lf 3539285) (lf 6494001592850987663380) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 7453340377673756033056) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 83571339903000) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1117002666804314170) (lf 58829979623499) (lf 58829979623499)) (node (lf 843849) (lf 1103472078591655956) (lf 843849) (lf 843849))) (node (node (lf 13758472325) (lf 94567328596012) (lf 13758472325) (lf 13758472325)) (node (lf 3154468903) (lf 1026915279751823404) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 9150566950839874437184) (lf 1745107) (lf 1745107)) (node (lf 991349) (lf 1130496976098770982) (lf 991349) (lf 991349))) (node (node (lf 1499283) (lf 126450682773515) (lf 1499283) (lf 1499283)) (node (lf 105565532897432) (lf 7114014772) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272217) (lf 9150593979034708475980) (lf 15101272217) (lf 15101272217)) (node (lf 3227907) (lf 1103500669115629636) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 1026943867054456843) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 100064014319670) (lf 1613893) (lf 1613893)) (node (lf 1008928926708908190) (lf 1117019159881777254) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 7231979435594699227144) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 8191147093527231856678) (lf 4630585349)) (node (lf 401445) (lf 8043699234030272217112) (lf 401445) (lf 401445)) (node (lf 42336231399437) (lf 116556688949306) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 1130511268944838682) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433759) (lf 100059182432267) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 8486403088396713525292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 8043699260418551283784) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 1130534359494672422) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458905) (lf 1035933476740448320) (lf 12416458905) (lf 12416458905)) (node (lf 69823350956091) (lf 1026930672914726964) (lf 69823350956091) (lf 69823350956091)) (node (lf 51133398212635) (lf 9150566961834990714964) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195149) (lf 6124949611188743929864) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 1117019160754192486) (lf 14966841503) (lf 14966841503)) (node (lf 125908377215173) (lf 9150485880549023481910) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821409) (lf 1103473177297993736) (lf 17248821409) (lf 17248821409)) (node (lf 3440961) (lf 6493920523659648335884) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73735) (lf 3416479) (lf 855785095679164458) (lf 73735)) (node (lf 1417261) (lf 8486511163792654336024) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 126450951569466) (lf 7449731147) (lf 7449731147)) (node (lf 2105521) (lf 1103489671583268896) (lf 2105521) (lf 2105521))) (node (node (lf 11879456905) (lf 126453166161972) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 954857687458938924) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 9150566955237920948296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007675) (lf 1130511270421233712) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 981896874993221643) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 116555346772020) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224371956382669815962) (lf 1117009264277127252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490073) (lf 7231844327605877866504) (lf 3490073) (lf 3490073))) (node (node (lf 12953329809) (lf 8264916047727113371672) (lf 12953329809) (lf 12953329809)) (node (lf 12027736542807803314182) (lf 8486484158687564480566) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 1103503963624030216) (lf 7315693605) (lf 7315693605)) (node (lf 3244363) (lf 7010501415318493364236) (lf 3244363) (lf 3244363)))) (node (node (node (lf 221195) (lf 900803497686532120) (lf 999917876880851032) (lf 221195)) (node (lf 103915728511147) (lf 954857684640104492) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101190345) (lf 8265060184905422045248) (lf 15101190345) (lf 15101190345)) (node (lf 2056437) (lf 134702523777060) (lf 2056437) (lf 2056437))) (node (node (lf 10182836929063844724740) (lf 1116992772475125814) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 9150620983040286703660) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 1117002667207360584) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975227967) (lf 134704671424600) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12684845205) (lf 116556688949259) (lf 12684845205) (lf 12684845205)) (node (lf 9445602264933595480224) (lf 1117018059967332404) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1810645) (lf 1026943867457142880) (lf 1810645) (lf 1810645)) (node (lf 3195179) (lf 828753600028393480) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 1116976278525083672) (lf 12013887651) (lf 12013887651)) (node (lf 5973286981) (lf 900825483422728250) (lf 5973286981) (lf 5973286981)) (node (lf 127008828350631) (lf 1130500272888872972) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342681) (lf 7453223280784909303834) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 828753601907441700) (lf 1597573)) (node (lf 127005875364007) (lf 9150449835259330035736) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 1008918473160097850) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991305) (lf 134702523645972) (lf 991305) (lf 991305))) (node (node (lf 253969) (lf 954857684640038923) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 94566456180780) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 9150593972437638709312) (lf 1794259) (lf 1794259)) (node (lf 2040053) (lf 138001058676774) (lf 2040053) (lf 2040053))) (node (node (lf 18143619751945) (lf 136347495383051) (lf 18143619751945) (lf 18143619751945)) (node (lf 1116998273120780440) (lf 918839882200645684) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123709622493385) (lf 9150611993433217990732) (lf 123709622493385) (lf 123709622493385)) (node (lf 3350935) (lf 1103500669249847366) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 1117015860944044043) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 8265006136212335362102) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 138000521404464) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359035) (lf 7969876220142187741192) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3539315) (lf 909828290939273254) (lf 2483200005)) (node (lf 1400875) (lf 8043735262827291246616) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601103884) (lf 119853881704506) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315497005) (lf 1130525562596212762) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 105562444922932) (lf 1187857) (lf 1187857)) (node (lf 4362477585) (lf 7822338316140471222316) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726246480931749908) (lf 9150503904843137646664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 1130507971483648042) (lf 2039929) (lf 2039929))) (node (node (lf 14564139161) (lf 1116998270033264704) (lf 14564139161) (lf 14564139161)) (node (lf 96114251527134608856825886) (lf 109959619084340) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 104576584825608357357961290) (lf 1008922871877861460) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326221) (lf 7969624018563054534664) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293657) (lf 136348770959466) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289221) (lf 8265060179407863906358) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 1130500272620437512) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 7305577262904345001996) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899020805) (lf 3539325) (lf 7453340383171314171946) (lf 4899020805)) (node (lf 24741897609229) (lf 9150611964845915668504) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 8456585274) (lf 1695947) (lf 1695947)) (node (lf 1007735) (lf 1103492970118201376) (lf 1007735) (lf 1007735))) (node (node (lf 1450129) (lf 8456142859) (lf 1450129) (lf 1450129)) (node (lf 100067571941522) (lf 9150566939844758159404) (lf 100067571941522) (lf 100067571941522)) (node (lf 1827033) (lf 1008916274808094792) (lf 1827033) (lf 1827033)) (node (lf 893021) (lf 1103500667773452336) (lf 893021) (lf 893021))) (node (node (lf 10404368998033136959498) (lf 112159515033676) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691389105) (lf 1026940568519524404) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869901) (lf 1008926171754922074) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 8781370829800298774536) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 774702707247513624) (lf 1335331) (lf 1335331)) (node (lf 13893181639) (lf 8412724203990356328502) (lf 13893181639) (lf 13893181639)) (node (lf 134155788370116) (lf 1130484879725854732) (lf 134155788370116) (lf 134155788370116)) (node (lf 3375437) (lf 6494019602851450667020) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1269899) (lf 1008889888743620632) (lf 8781650087062056714310) (lf 1269899)) (node (lf 97318390243469) (lf 1116987273641361452) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679561) (lf 9150503900445091135552) (lf 1679561) (lf 1679561)) (node (lf 2056439) (lf 1130507971080994852) (lf 2056439) (lf 2056439))) (node (node (lf 10268876933) (lf 105562444922938) (lf 10268876933) (lf 10268876933)) (node (lf 135802505339063) (lf 1116987274044571692) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287234073) (lf 8486457149184428113996) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093884496544902529086) (lf 134706147819630) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684894357) (lf 1026940571136852058) (lf 12684894357) (lf 12684894357)) (node (lf 4765294659) (lf 126452293746740) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 9150621011627589025888) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391789) (lf 8781397851398063046664) (lf 3391789) (lf 3391789))) (node (node (lf 3557138469) (lf 8412535036313332006936) (lf 3557138469) (lf 3557138469)) (node (lf 13490512069) (lf 1008911876090232890) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 1103489670241091596) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473755) (lf 909828290133966874) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 7969732118148251156512) (lf 548869)) (node (lf 125905692565637) (lf 954846689523875864) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 105561572507706) (lf 13490495625) (lf 13490495625)) (node (lf 1108016365720617126) (lf 1130514566540247052) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9887797105876965343236) (lf 1116976278524854279) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 846771849111306380) (lf 8412535047308448284716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101141137) (lf 8486457142587358347328) (lf 15101141137) (lf 15101141137)) (node (lf 2056403) (lf 1130514568150859812) (lf 2056403) (lf 2056403))) (node (node (lf 10671562899) (lf 116553870163979) (lf 10671562899) (lf 10671562899)) (node (lf 12819292327) (lf 100062672109620) (lf 12819292327) (lf 12819292327)) (node (lf 12691900403601361141784) (lf 8412697194487219961932) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17249018049) (lf 1130514569895690302) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832279693) (lf 119856096428122) (lf 14832279693) (lf 14832279693)) (node (lf 14161584323) (lf 954863182198292534) (lf 14161584323) (lf 14161584323)) (node (lf 15101321435) (lf 1035953265735155812) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 7010555456314998652936) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3391851) (lf 855785095276511268) (lf 1597587)) (node (lf 3288653861) (lf 8265042148516679974936) (lf 3288653861) (lf 3288653861)) (node (lf 8043708269824413548682) (lf 112158642372666) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 1130493676758532122) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 1026915282369413164) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 8412580083304722071596) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1026926276613275712) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 1130512369261789222) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261056275853246472) (lf 918839886428602432) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11585104751532957843482) (lf 1035933474257109044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136903762026649) (lf 1117004865827848268) (lf 136903762026649) (lf 136903762026649)) (node (lf 3383707) (lf 1130522267282505802) (lf 3383707) (lf 3383707))) (node (node (lf 12819112095) (lf 1117018059967332363) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 7527172402059630149686) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101321433) (lf 1103463281693196296) (lf 15101321433) (lf 15101321433)) (node (lf 3522875) (lf 8191246156226359771144) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 7453340380972290916390) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 9150539907251877609496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738501) (lf 123152416636986) (lf 14832738501) (lf 14832738501)) (node (lf 13503584176538181550126) (lf 1103475377931894816) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473609) (lf 116557561364532) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 9150503889449974857772) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237829) (lf 8486457146985404858440) (lf 121510599237829) (lf 121510599237829)) (node (lf 9445854497302812229816) (lf 1130525563669954602) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119307280490633) (lf 1008916277022687304) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565935550638) (lf 112157300195380) (lf 105565935550638) (lf 105565935550638)) (node (lf 122610245066907) (lf 9150611997831264501844) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 6272586614173472079880) (lf 3293455) (lf 3293455))) (node (node (lf 10805829785) (lf 136348771008632) (lf 10805829785) (lf 10805829785)) (node (lf 8412634141899923931268) (lf 8265096208204882935862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 1103489669972656136) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 5903651734897633214476) (lf 3211591) (lf 3211591)))) (node (node (node (lf 83572548509828) (lf 3506559) (lf 891817192172601406) (lf 83572548509828)) (node (lf 59926672416781) (lf 83571340296216) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972619) (lf 8412616123096857378880) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 1130534359092019232) (lf 1007699) (lf 1007699))) (node (node (lf 1269907) (lf 900819990360948790) (lf 1269907) (lf 1269907)) (node (lf 1499191) (lf 9150593961442522431532) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 9150611991234194735176) (lf 1728711) (lf 1728711)) (node (lf 2105589) (lf 134702926594110) (lf 2105589) (lf 2105589))) (node (node (lf 14698111123) (lf 981901276328181844) (lf 14698111123) (lf 14698111123)) (node (lf 106115557105825) (lf 1026943867054456884) (lf 106115557105825) (lf 106115557105825)) (node (lf 14832853205) (lf 1035947768177016922) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 7010501413119470108680) (lf 3244321) (lf 3244321))) (node (node (lf 11208532131) (lf 918817891967991832) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 9150611981338590085174) (lf 1646665) (lf 1646665)) (node (lf 6913024071) (lf 1103472078054785036) (lf 6913024071) (lf 6913024071)) (node (lf 3424597) (lf 909828289194442764) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 7305658338692754096160) (lf 286739)) (node (lf 125355399856260) (lf 1035911484024504344) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 1026930672914726970) (lf 1663051) (lf 1663051)) (node (lf 843877) (lf 1130534357749841932) (lf 843877) (lf 843877))) (node (node (lf 11611021453) (lf 819749693805658123) (lf 11611021453) (lf 11611021453)) (node (lf 3288719399) (lf 954857684640153644) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8265123235300205346880) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1103512761596231716) (lf 1728691) (lf 1728691))) (node (node (lf 1302681) (lf 123154631229498) (lf 1302681) (lf 1302681)) (node (lf 136902151184567) (lf 116553870164020) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368537) (lf 8412724216084984234060) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 1103490773510832196) (lf 3187075) (lf 3187075))) (node (node (lf 990895282853200012) (lf 119855223881735) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14161633475) (lf 1035927976698921014) (lf 14161633475) (lf 14161633475)) (node (lf 15101321375) (lf 125352782151780) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 909828288926007304) (lf 3473717) (lf 3473717)))) (node (node (node (lf 872488965) (lf 3211631) (lf 828759099599880230) (lf 872488965)) (node (lf 401447) (lf 9150485864056349065240) (lf 401447) (lf 401447)) (node (lf 981897982089117834) (lf 1035944469373550650) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 109412288167125515646877738) (lf 1130500273828397082) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1302667) (lf 1116987273641295883) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 7527172396562072010796) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 105561572851776) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 1130522264866586662) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393365) (lf 1008911876090232843) (lf 12416393365) (lf 12416393365)) (node (lf 1548461) (lf 954873077803057204) (lf 1548461) (lf 1548461)) (node (lf 9150593986187708924056) (lf 8412697198885266473044) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3260681) (lf 1130534362850115672) (lf 3260681) (lf 3260681))) (node (node (lf 14966579355) (lf 126450951569419) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 8412616117599299239990) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101304993) (lf 1130491476527284232) (lf 15101304993) (lf 15101304993)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 8781650069469870669862) (lf 11074183301)) (node (lf 95669055742090) (lf 9150566928849641881624) (lf 95669055742090) (lf 95669055742090)) (node (lf 1695823) (lf 125351439925306) (lf 1695823) (lf 1695823)) (node (lf 2105583) (lf 134702523744288) (lf 2105583) (lf 2105583))) (node (node (lf 11879456909) (lf 125351036878859) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 8412670155297269645356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834406036) (lf 8412697192288196706376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040507) (lf 1103486374122078256) (lf 1040507) (lf 1040507))) (node (node (lf 119309428072601) (lf 109960491778120) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015575691422) (lf 1008922871206674484) (lf 105015575691422) (lf 105015575691422)) (node (lf 9224371956933029675162) (lf 1035944470984310868) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227925) (lf 6272613635771236352008) (lf 3227925) (lf 3227925))) (node (node (lf 10805780625) (lf 7527046284777389129752) (lf 10805780625) (lf 10805780625)) (node (lf 1630279) (lf 9150539923744552026166) (lf 1630279) (lf 1630279)) (node (lf 6778806341) (lf 1130514566271811592) (lf 6778806341) (lf 6778806341)) (node (lf 3342663) (lf 8191048000041778364428) (lf 3342663) (lf 3342663)))) (node (node (node (lf 109961364504713) (lf 83572212269080) (lf 972886383511928902) (lf 109961364504713)) (node (lf 11068532857727317475340) (lf 864785690750517292) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040845519) (lf 900825487046672448) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 1130496975964553252) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 1008906381418037302) (lf 1220629) (lf 1220629)) (node (lf 1396180759832092722) (lf 9150611975841031946284) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 53332287332425) (lf 1035937873914544200) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007229) (lf 138001998348358) (lf 2007229) (lf 2007229))) (node (node (lf 12684894363) (lf 116557561544788) (lf 12684894363) (lf 12684894363)) (node (lf 7121298999747529801888) (lf 123153758814260) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101305037) (lf 119855224012890) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 8781388844198808289288) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 1026904284635496472) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 1116992771199942710) (lf 5973286983) (lf 5973286983)) (node (lf 61029808136231) (lf 1103475376589717516) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178841) (lf 828753600833699860) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 8781505950983259668512) (lf 1138821)) (node (lf 6912663591) (lf 7379562404179991855128) (lf 6912663591) (lf 6912663591)) (node (lf 58829979639883) (lf 109959619084346) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121000009) (lf 1130493676355878932) (lf 8121000009) (lf 8121000009))) (node (node (lf 112711552835717) (lf 864785690750451723) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 1035922479140782124) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 981890280339488832) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 1103478676869480486) (lf 958565) (lf 958565))) (node (node (lf 1499295) (lf 126453166161978) (lf 1499295) (lf 1499295)) (node (lf 136352328261814) (lf 136347495383092) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885001) (lf 1008918475173527628) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 1130525565414785092) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 1026943869671735392) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 7379562420672666271798) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 136347898544234) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 7305766411889671651336) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 855785095410728998) (lf 1409392645)) (node (lf 303113) (lf 8412634115505134338072) (lf 303113) (lf 303113)) (node (lf 59928551710733) (lf 1008926169741606970) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742765) (lf 1130512368456482842) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695903) (lf 3892740107) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 900814490588217388) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 8265060189303468556360) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023655) (lf 1103478677137915946) (lf 2023655) (lf 2023655))) (node (node (lf 14563942553) (lf 105560230330379) (lf 14563942553) (lf 14563942553)) (node (lf 69823350956087) (lf 1035937872303685684) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909905947) (lf 981901275455766612) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244301) (lf 6493884492663606050824) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 126452293746699) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 900819989488533558) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005191840) (lf 1130494775062216712) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3506497) (lf 828743704692031500) (lf 3506497) (lf 3506497)))) (node (node (node (lf 319495) (lf 3441021) (lf 891813892698193962) (lf 319495)) (node (lf 26941055131685) (lf 9150593950447406153752) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1117019159478976570) (lf 6375989319) (lf 6375989319)) (node (lf 17181819056) (lf 1130511269347491872) (lf 17181819056) (lf 17181819056))) (node (node (lf 1187977) (lf 9329000500) (lf 1187977) (lf 1187977)) (node (lf 3959873587) (lf 8265123224305089069100) (lf 3959873587) (lf 3959873587)) (node (lf 14564352199) (lf 981894678385999944) (lf 14564352199) (lf 14564352199)) (node (lf 2056411) (lf 1103490772168654896) (lf 2056411) (lf 2056411))) (node (node (lf 50031738740763) (lf 981896878281670732) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028256) (lf 1117009263874179124) (lf 175926223028256) (lf 175926223028256)) (node (lf 1810525) (lf 8412724223781565628506) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 7305631303900850290696) (lf 3162395) (lf 3162395))) (node (node (lf 15100813457) (lf 8412490000317058220056) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106405347334) (lf 981884781439172662) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6778560549) (lf 1130525561388253192) (lf 6778560549) (lf 6778560549)) (node (lf 3260747) (lf 7231862344203410636812) (lf 3260747) (lf 3260747)))) (node (node (node (lf 352267) (lf 981868287690473483) (lf 1071975470918910040) (lf 352267)) (node (lf 97318390292621) (lf 981879282806980652) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695945) (lf 8412634137495366893632) (lf 1695945) (lf 1695945)) (node (lf 2007267) (lf 101166076616740) (lf 2007267) (lf 2007267))) (node (node (lf 10182981044251920580612) (lf 100064014286859) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639155) (lf 1035922480751755308) (lf 12416639155) (lf 12416639155)) (node (lf 48933972287513) (lf 8043735291414593568844) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975096895) (lf 118759604838488) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12684845197) (lf 1008926169741606919) (lf 12684845197) (lf 12684845197)) (node (lf 9445602264933327044768) (lf 125352782102580) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1810637) (lf 9150612004428334268512) (lf 1810637) (lf 1810637)) (node (lf 3260715) (lf 7010510420318724866056) (lf 3260715) (lf 3260715))) (node (node (lf 15235113123) (lf 83571339853848) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 918839882200645690) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941383) (lf 134702523580428) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 828753601236353050) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3506533) (lf 8781397866791225835556) (lf 1204363)) (node (lf 100067236438178) (lf 864774699795087384) (lf 100067236438178) (lf 100067236438178)) (node (lf 99740291233317385788735498) (lf 1026932871938015290) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621361843396968520) (lf 1130514567077117972) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 385041) (lf 954857688331354156) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 7379562415175108132908) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 1008911878103760960) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 1130507971215212582) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233365) (lf 136348770959418) (lf 48930482233365) (lf 48930482233365)) (node (lf 136352328261784) (lf 954868679756480564) (lf 136352328261784) (lf 136352328261784)) (node (lf 136904298930389) (lf 1026932873683042380) (lf 136904298930389) (lf 136904298930389)) (node (lf 3416479) (lf 1130522267014070342) (lf 3416479) (lf 3416479))) (node (node (lf 6375596059) (lf 1117015862219309152) (lf 6375596059) (lf 6375596059)) (node (lf 46734412128261) (lf 8412580088802280210486) (lf 46734412128261) (lf 46734412128261)) (node (lf 12986944728738600517664) (lf 138001460928574) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391803) (lf 8191237149027105013768) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 972878685722574886) (lf 4630683653)) (node (lf 32438747504683) (lf 8265096191712208519192) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980293) (lf 1117012562409111610) (lf 13758980293) (lf 13758980293)) (node (lf 1957999) (lf 1130534358689366042) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 109955995041803) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 8265060173910305767468) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400518164) (lf 918844283602698312) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 1130511270018580522) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88520954912905) (lf 105561572507659) (lf 88520954912905) (lf 88520954912905)) (node (lf 96114251522628260181950494) (lf 954875276826345524) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 104576584825608357357961242) (lf 9150593983432754987092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162383) (lf 6124985639985762959368) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293649) (lf 8456585223) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840311429) (lf 8412634131997808754742) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181492323) (lf 134702523547656) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 7453151215494289850380) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1677860873) (lf 3359103) (lf 855785096081817648) (lf 1677860873)) (node (lf 59926403964965) (lf 1026904286380720152) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695943) (lf 136347898544186) (lf 1695943) (lf 1695943)) (node (lf 974947) (lf 1130514567882424352) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 9329164340) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 981879285223211052) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16577667271) (lf 9150593976835685220424) (lf 16577667271) (lf 16577667271)) (node (lf 1711434936395595868) (lf 1130522265537675312) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10404369013426501148682) (lf 1117004865827602443) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115691389089) (lf 1035947767908483124) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321749) (lf 8486529214475047567450) (lf 6510321749) (lf 6510321749)) (node (lf 3293467) (lf 6125057697579801018376) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 819738698689445912) (lf 2885984291) (lf 2885984291)) (node (lf 15503794375) (lf 8486511180285328752694) (lf 15503794375) (lf 15503794375)) (node (lf 134155788370084) (lf 1103466580496564236) (lf 134155788370084) (lf 134155788370084)) (node (lf 3457357) (lf 828755799320117260) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1400971) (lf 1026904284635267083) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 94566456131628) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758963857) (lf 918839885556187200) (lf 13758963857) (lf 13758963857)) (node (lf 2023651) (lf 1103489671851704356) (lf 2023651) (lf 2023651))) (node (node (lf 14295441557) (lf 109955995090955) (lf 14295441557) (lf 14295441557)) (node (lf 12416639143) (lf 900819985864507444) (lf 12416639143) (lf 12416639143)) (node (lf 66526963769369) (lf 954875278302806092) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902398014) (lf 138004682702958) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14832378005) (lf 1035947767908483083) (lf 14832378005) (lf 14832378005)) (node (lf 5033730115) (lf 136347495776308) (lf 5033730115) (lf 5033730115)) (node (lf 12913153249393756454942) (lf 1035951068054077536) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440941) (lf 7305676339897124077576) (lf 3440941) (lf 3440941))) (node (node (lf 6778363941) (lf 8486322012608304431128) (lf 6778363941) (lf 6778363941)) (node (lf 110514274869385) (lf 1026926274868150330) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720846534) (lf 1130511268005314572) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490139) (lf 972878684917268506) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 6494001599448057430048) (lf 155655)) (node (lf 94569074278532) (lf 981868287690752024) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502109321) (lf 918844280247222330) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870067985174806694) (lf 1103503963892465676) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 1116976279800709144) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580074636) (lf 864785690750566444) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1646737) (lf 954868681233039424) (lf 1646737) (lf 1646737)) (node (lf 2056371) (lf 1103500666968145956) (lf 2056371) (lf 2056371))) (node (node (lf 12282175635) (lf 116557561364538) (lf 12282175635) (lf 12282175635)) (node (lf 16577454263) (lf 1116992771199516724) (lf 16577454263) (lf 16577454263)) (node (lf 15101272277) (lf 981896876067078220) (lf 15101272277) (lf 15101272277)) (node (lf 2105569) (lf 1130522266477199422) (lf 2105569) (lf 2105569))) (node (node (lf 846764701211852940) (lf 1117012562409111559) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 15235326147) (lf 981884780365168694) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195727) (lf 9150621013826612281444) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375413) (lf 7305703361494888349704) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597603) (lf 3441003) (lf 1071957877390688292) (lf 1597603)) (node (lf 2617548809) (lf 8412616101106624823320) (lf 2617548809) (lf 2617548809)) (node (lf 927853687049044106) (lf 981901273039798330) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609034) (lf 1130494776270176282) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302673) (lf 1035922479140667403) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8486367059599694495788) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369429) (lf 9150620994035402981440) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 1103492970520854566) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573015638421438472) (lf 954868683447631936) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11585104749883086422042) (lf 105560230330420) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904298930377) (lf 112158642618444) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 1130525565817438282) (lf 3178761) (lf 3178761))) (node (node (lf 14966595743) (lf 1117018061242564708) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 7822320307239519846454) (lf 125907571876035) (lf 125907571876035)) (node (lf 17248821471) (lf 1130484879457419272) (lf 17248821471) (lf 17248821471)) (node (lf 3211583) (lf 8781541966586139164680) (lf 3211583) (lf 3211583)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 8191246172719034187814) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 8265123213309972791320) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13758931085) (lf 1117015860944044090) (lf 13758931085) (lf 13758931085)) (node (lf 16040911055) (lf 1130496975696117792) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 119852807651339) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 918828890439909420) (lf 12953460909) (lf 12953460909)) (node (lf 119311307415701) (lf 954873079279550536) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521802424) (lf 1130534359763107882) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 119309428007061) (lf 1026930675532202056) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565935550622) (lf 1117004865827602484) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245001371) (lf 1026937271729553492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 7305604282303086018568) (lf 3326223) (lf 3326223))) (node (node (lf 12953329823) (lf 774702702281457688) (lf 12953329823) (lf 12953329823)) (node (lf 8412670170696942895236) (lf 8412670160794827784246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 1130511267736879112) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 6272586616372495335436) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900803498022609028) (lf 3539327) (lf 909831590682116158) (lf 900803498022609028)) (node (lf 59926403915789) (lf 1116976278928293912) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714443) (lf 8486403099391829803072) (lf 16040714443) (lf 16040714443)) (node (lf 1007667) (lf 1103473179177041956) (lf 1007667) (lf 1007667))) (node (node (lf 1466515) (lf 918834388870463542) (lf 1466515) (lf 1466515)) (node (lf 34638307680295) (lf 1008900882987483180) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827015) (lf 1026930674659786824) (lf 1827015) (lf 1827015)) (node (lf 2105565) (lf 138001461477438) (lf 2105565) (lf 2105565))) (node (node (lf 981871590588432522) (lf 1008922874092453972) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115288670369) (lf 1035951066443415604) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832853197) (lf 9150621008329054142554) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 7231862342004387381256) (lf 3277089) (lf 3277089))) (node (node (lf 11476967587) (lf 954846689523826712) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 1026920779055136822) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 1130493675819008012) (lf 7449927751) (lf 7449927751)) (node (lf 3473749) (lf 972878683977744396) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 8781397864592202580000) (lf 548883)) (node (lf 1026915284114751620) (lf 83569997725720) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 1035937872303685690) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121016393) (lf 1130488178797658132) (lf 8121016393) (lf 8121016393))) (node (node (lf 13758505101) (lf 94561892663303) (lf 13758505101) (lf 13758505101)) (node (lf 4228259887) (lf 981879282807029804) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 8412697187890150195264) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 1130534359360454692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1499289) (lf 125351036928011) (lf 1499289) (lf 1499289)) (node (lf 136901614297241) (lf 123151745237044) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272265) (lf 8486511192379956658252) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 1130512371275055172) (lf 3195139) (lf 3195139))) (node (node (lf 990895282450497676) (lf 119855223881739) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 15235375299) (lf 100062672142390) (lf 15235375299) (lf 15235375299)) (node (lf 14967070927) (lf 1117018060370149476) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 972878683709308936) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 7010555472807673069606) (lf 1409359877)) (node (lf 319497) (lf 900803496814116888) (lf 319497) (lf 319497)) (node (lf 1679437) (lf 116555346772026) (lf 1679437) (lf 1679437)) (node (lf 109412288176132714901618730) (lf 138001058578458) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1433739) (lf 1116987274916986924) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 7822320301741961707564) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076869) (lf 1116998269160849472) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 1130525563401519142) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563877013) (lf 1008911878976176192) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 981894675969933364) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 8486484175180238897236) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 1130534363252768862) (lf 3326217) (lf 3326217))) (node (node (lf 1564831) (lf 126453166194790) (lf 1564831) (lf 1564831)) (node (lf 117111747322053) (lf 8486403093894271664182) (lf 117111747322053) (lf 117111747322053)) (node (lf 17248821465) (lf 1103472077786349576) (lf 17248821465) (lf 17248821465)) (node (lf 3375425) (lf 6124985642184786214924) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 828759099868315690) (lf 13221666949)) (node (lf 94569476931722) (lf 981868290106933272) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 1117018059967332410) (lf 5302214727) (lf 5302214727)) (node (lf 17248936113) (lf 138001058627616) (lf 17248936113) (lf 17248936113))) (node (node (lf 1187981) (lf 125353654517812) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 954857686116761644) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 8486484168583169130568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007723) (lf 1130507971886301232) (lf 1007723) (lf 1007723))) (node (node (lf 119309428007049) (lf 1117002668079775816) (lf 119309428007049) (lf 119309428007049)) (node (lf 1581121) (lf 1026937269984591924) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029609626) (lf 1117009263874359380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408153) (lf 6493974564656153624584) (lf 3408153) (lf 3408153))) (node (node (lf 12953329817) (lf 7822194189957278826520) (lf 12953329817) (lf 12953329817)) (node (lf 12027628456416746422278) (lf 8265123229802647207990) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6778806309) (lf 1103500665089097736) (lf 6778806309) (lf 6778806309)) (node (lf 3162443) (lf 8781343810401557757964) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 83566776221707) (lf 1071965575314260038) (lf 1138699)) (node (lf 11068532859376786243596) (lf 900814488306352172) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893214409) (lf 7822338327135587500096) (lf 13893214409) (lf 13893214409)) (node (lf 111830139851395718072385586) (lf 1103478676735262756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801155093) (lf 1026920777309929483) (lf 46732801155093) (lf 46732801155093)) (node (lf 1396180759362289702) (lf 1026915281496997932) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526963769429) (lf 1117002666804592712) (lf 66526963769429) (lf 66526963769429)) (node (lf 1810621) (lf 134703731900490) (lf 1810621) (lf 1810621))) (node (node (lf 14832378011) (lf 1117009263874179083) (lf 14832378011) (lf 14832378011)) (node (lf 9445602264933595545776) (lf 1035953265466703924) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843421) (lf 1117012562812010586) (lf 1843421) (lf 1843421)) (node (lf 3408169) (lf 6272640657369000624136) (lf 3408169) (lf 3408169))) (node (node (lf 12013854883) (lf 1035911484024455192) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 100064014712886) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526599) (lf 1130496974353940492) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227993) (lf 972878684514615316) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 7305793446681575456800) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 8412580072309605793816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 954875276826345530) (lf 58829979607107) (lf 58829979607107)) (node (lf 991333) (lf 1103478675661520916) (lf 991333) (lf 991333))) (node (node (lf 13758734477) (lf 864785695783780396) (lf 13758734477) (lf 13758734477)) (node (lf 7449468971) (lf 94565114003500) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 8412724209487914467392) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 1130500274633703462) (lf 958549) (lf 958549))) (node (node (lf 100066162573458) (lf 7114014731) (lf 100066162573458) (lf 100066162573458)) (node (lf 1116998273120780440) (lf 8456192052) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14564270233) (lf 8486529206778466173004) (lf 14564270233) (lf 14564270233)) (node (lf 3285391) (lf 1130534361507938372) (lf 3285391) (lf 3285391))) (node (node (lf 4228128799) (lf 1035951066443415563) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 7822284278442500816950) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690051105) (lf 134700912828448) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424567) (lf 7305793433487435923464) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 882806693175001126) (lf 2483134469)) (node (lf 401417) (lf 8486421091800106762264) (lf 401417) (lf 401417)) (node (lf 12249124504285601153092) (lf 1026940568519524410) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315693645) (lf 1130514567479771162) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695919) (lf 9328607284) (lf 1695919) (lf 1695919)) (node (lf 4362477613) (lf 9150485875051465343020) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632852) (lf 8412634141893413404744) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 1130500274902138922) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393353) (lf 105562445267008) (lf 12416393353) (lf 12416393353)) (node (lf 69823216705591) (lf 109958276907060) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909840411) (lf 8412724220483030745172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 7231754255613330292744) (lf 3260685) (lf 3260685))) (node (node (lf 35736342700049) (lf 126453166358630) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907571875973) (lf 7822338321638029361206) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859683) (lf 1130496974085505032) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 7010429357724455305228) (lf 3522881) (lf 3522881)))) (node (node (node (lf 581639) (lf 3473789) (lf 909828291207708714) (lf 581639)) (node (lf 26941055131661) (lf 8486529178191163850776) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 126452293746746) (lf 7449731143) (lf 7449731143)) (node (lf 974965) (lf 1103490771094913056) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 136347495333899) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 8412697176895033917484) (lf 12282388643) (lf 12282388643)) (node (lf 1777875) (lf 8412724213885960978504) (lf 1777875) (lf 1777875)) (node (lf 1007725) (lf 1130512369932877872) (lf 1007725) (lf 1007725))) (node (node (lf 50031738707987) (lf 1008918476045942860) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926222913568) (lf 116556688949300) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510321755) (lf 1008926170412744794) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 7969714090555602108424) (lf 3195163) (lf 3195163))) (node (node (lf 15101075617) (lf 8486276976612030644248) (lf 15101075617) (lf 15101075617)) (node (lf 12027736546106338197510) (lf 9150566945342316298294) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076771388835266596) (lf 1130534357481406472) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293515) (lf 6494001588452941152268) (lf 3293515) (lf 3293515)))) (node (node (node (lf 614411) (lf 981868290979348504) (lf 7305793463174249873470) (lf 614411)) (node (lf 95119232770189) (lf 1008900880973856812) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843407) (lf 8486421113790339317824) (lf 1843407) (lf 1843407)) (node (lf 2007251) (lf 138001058660388) (lf 2007251) (lf 2007251))) (node (node (lf 10268876947) (lf 105557411708935) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091751) (lf 1116987273641803820) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 8265096220299510841420) (lf 66526426865689) (lf 66526426865689)) (node (lf 69826438225983) (lf 138003206307928) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14832328845) (lf 1008926169741606923) (lf 14832328845) (lf 14832328845)) (node (lf 9445602263833815416992) (lf 126450951569460) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1826911) (lf 1026943868799320160) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 7305658325498614562824) (lf 3309867) (lf 3309867))) (node (node (lf 8338730055520019054755) (lf 819738698957897752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899512329) (lf 954868679756480570) (lf 4899512329) (lf 4899512329)) (node (lf 135805726941351) (lf 1103486371706159116) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 7453250302382673575962) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3539301) (lf 6494019616045590200356) (lf 1335435)) (node (lf 126455515504802) (lf 7527172385566955733016) (lf 126455515504802) (lf 126455515504802)) (node (lf 120410416455883) (lf 1035940071326974010) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030211084331) (lf 1130525562193559572) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 647185) (lf 981879286095626284) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 7822284272944942678060) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 8486529200181396406336) (lf 1728659) (lf 1728659)) (node (lf 2007253) (lf 1103489671985922086) (lf 2007253) (lf 2007253))) (node (node (lf 48929945329673) (lf 8456192011) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576050203) (lf 981890277923356724) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493337) (lf 1035940071595622476) (lf 123709622493337) (lf 123709622493337)) (node (lf 3449251) (lf 1130525565549002822) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 123153758814219) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 8486367065097252634678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348640) (lf 138002266234954) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440955) (lf 8781532959386884407304) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 999900283486847014) (lf 9463472261)) (node (lf 58827831877675) (lf 8412670144302153367576) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738507) (lf 119855223881786) (lf 14832738507) (lf 14832738507)) (node (lf 69826438324327) (lf 1103472079396962336) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731789) (lf 109960491499572) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 8412634126500250615852) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530389) (lf 8043735289215570313288) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775325369) (lf 1130512369530224682) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 101715631349909) (lf 918844284475113544) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691372719) (lf 981896874993221684) (lf 106115691372719) (lf 106115691372719)) (node (lf 104576584825608357357895706) (lf 1008922873220038740) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211535) (lf 6493920521460625080328) (lf 3211535) (lf 3211535))) (node (node (lf 10625612834976808763408) (lf 8456585227) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125908377182341) (lf 8486421108292781178934) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 138001058430984) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 7969660049559096819724) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899086345) (lf 3383707) (lf 909828291610361904) (lf 4899086345)) (node (lf 59926403964941) (lf 9150620972045170425880) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827023) (lf 7822320312737077985344) (lf 1827023) (lf 1827023)) (node (lf 974931) (lf 1103500666699710496) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 100059450884107) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461703188) (lf 8412724198492798189612) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777863) (lf 1008916276150272072) (lf 1777863) (lf 1777863)) (node (lf 2105595) (lf 1103503966308384816) (lf 2105595) (lf 2105595))) (node (node (lf 85232590957989897410068490) (lf 1117004867103031372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691323553) (lf 119853881704500) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321741) (lf 1026940568922259546) (lf 6510321741) (lf 6510321741)) (node (lf 3326235) (lf 6272631650169745866760) (lf 3326235) (lf 3326235))) (node (node (lf 2886000675) (lf 83566776451096) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 1008906379203444790) (lf 15503777987) (lf 15503777987)) (node (lf 1099004218327990436) (lf 1130488178260787212) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490125) (lf 7010528436916257636364) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1663115) (lf 1026904287253135384) (lf 1663115) (lf 1663115)) (node (lf 846773498580123812) (lf 7379517379178834346028) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1843405) (lf 8043735284817523802176) (lf 1843405) (lf 1843405)) (node (lf 2023635) (lf 1103490771363348516) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235077) (lf 109960491499578) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 954863182198259764) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426767385) (lf 9150539935839179931724) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093884496544365527102) (lf 1130511271360757822) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12684894349) (lf 1035947770391609434) (lf 12684894349) (lf 12684894349)) (node (lf 5033746499) (lf 8456585268) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424664121374) (lf 1117015860944126048) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457325) (lf 7453250292487068925960) (lf 3457325) (lf 3457325))) (node (node (lf 6778429477) (lf 819738702179123224) (lf 6778429477) (lf 6778429477)) (node (lf 14564270279) (lf 1035933474257109050) (lf 14564270279) (lf 14564270279)) (node (lf 1108016365720846502) (lf 1103490769752735756) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539291) (lf 7453340374375221149722) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p39708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2148e8c73d10961cc28e7c6e30dc2472c0338131239b04ac0c551cb8dc61b8401f8041031d45c622d9170a393114c22b8f188e371f34051871b0e8d1c5638a91c78e82028a8e2c83d0f8d470e02a80571d4947060ed8250a37f3b5c8dec5ed237945c603c86d522e146f61bf83d6a37744dc154802304a146e636a845308ae46de76c90e11dad46d6312837f0a6e10728c2d0e11e3d45d68ba91850dc61b7c8da8377060a0d128dac2ad034a45628d8c04100c946ae03f919d88b602e28c2c2ad0dc61b8417b9185233a0d328bac2ad22ea07948d581af236146ce11b8dbea3630ab48a4917503ca01e405c821f235f1a0c33d878588ba17f238cc0a30e8a0af438c8784a34f01cc03a8e28a2eb06bc156834d05ee469c01f9174a2c7028c8b18726a35b0ab48d5c2f7043946a6417875aa34f1b8c15686df06920d3417b914906ee073c03291759cee3b2c1188dbea2e706bc8acc3050699452637186df014e032c8a443478dc645648b98079068e45d415691a704fe07b412851a7a2ea465477e51a587f60f128d1c5e307ad46863e18760a32b0d6c8c1c2f7068945d61a38e8f04523aca1a3c1af22e6456413d8ee32306375c1a38349055a46021a3c34722e9460e1a38e6522e601248608efc868f0d1c8c18dd7232a06d409b9188a30745cc8ac9183055a3acc13d919f84563b8a8cad173009246540325183836a45cc8ac827b1dc601248ca86e30dbe0d341a483770616460c0328dd6a2e745648cc91910dc61b848b9919d835606328b9d15923320a8c8b98348a33721343ab51998dc6465e141828700fa0aa43ea5195a2b21b8c05280a701520d2416280cf0506464e14387d583ce09423e1c84b0f851c5e3ab8711909a1cfa004c15b0eae1d6c38887170e7e1f540518009083146460d282a3231f0d7c1a4518d8ec207028a5c6e30dbe452a8c5c1bf0146458c3b051898dc61b7c1a2834d05460dda8c3c0a7059946160d2835d0691460e0d7834d05ee46061158eb2a2ff06ac89b517d81c2045a8bdc14300c945e6426874aa2b345ec77e835b1dc606bc8ac82091d1e0894759917905ee0d328bdc1af069245e68ac82ad05463acc771822504123a3a8bbc067080213a28bace6506ba3bf28b9c35b1df9084603e8210a2e3110421450cd80fe43323b6c7190ed945be0a4916d807e01928b5c861104b214c412421185520932104c209003208428b4c2f906ba0d128b3c6d522cb01ec0728166a2c7212c39e51618b26457e2ca81c2a2bb1b5422a845122b73c8c8708f28a2b31b7c8ac82a30ca945661a39155068a0d340d581a522b2375c77e835b1dc608ac1188eb322a23a3a8acd14700ca3bf437186e122af050c0c55155814e02a41a65153855a45460f2821ca29f08bc759514d83ca087a8a5c0a901a645261bb8348a28f1a0c3398043008a177a8a2c01b2287009c1035141808a42d289fc0c900d144f6354913b8df644e642e8725109f213c36e51378daa44d603d8166868f0be477e4345868e02cc1a251338562192c898c0b506911e6634f83af0ae2132a391c7230f31442e885879a8e431a7c28586c483df07bc0f8868e811f0cac2ba808e8d7b12dc3f486bd0e42211a38ec6dd0e3a2142897c6a30f1544b62ab859aa1fb43f43cd478990a61e22889c2b506a5167e36e859f22262142895c6b30d361c1418686c48e3b1c74894c80d0b35449e42e87251016166a892c6b90d831a6c38086c0a2471a6c18787010d8944860f58028a23f1c943d7511d8d561bf288dc1bb06a9446639287af06a9445e1aa82ed0f5e1e4e42f8792a22b166c3f1911390a62032888c1cd01fa062a887c69f092614342b980fd09991e2e36686fc8e3f1e2c1aa871f0f65443642e910b90be1e1a884c5730de1441e16f90cf8dba433c3c551058d261af2881c5670de1440638290fa907320e433747e5908a1f923a9c7210ea543fe3fe88130f451f863f087f590be1fd287ec85f107d43ee34d86c0a1f31c7c3cb82eca1ef21143c550f585960b0c05c408f83a6023c0c650a18d0619d485050f386561bc2878c2a7049543be2cd90ed9086211440750eb8d3a176a874c6ab066a0baa873c017004a0f0a872c2a90495438e06980648b670e242d950e180fe118c1c4842ca1bf33fc30b8cf8a1bb1ac436350db86521bc286cc6b507c5435e068813d00cd43560d38592a1a702c401450d18dba2064867c84510a907ae0f481eb0d1d4336232842ca1971ac436050c9829a14b2863c0d9029643162048066a18711b405c46c98e0a1b22860c0d10292019285fc52f216642e2400c84b100142f634d86c8a177034c03445b380fe118c21245ad8b6616b437845a78b4e168c37850b99b9a14dc6ea50ab80fe0e0c85550b788ba0fec1c083e2a16b03542028068a167069c2d490b188be164a857c45d08020f8a856c0d5080a019a855c43d08b61092854c6dd06a6214442987b0a14f15d4852c32d0de1428e342867721430cac84fc5750de142762ad86d1082618cc84dc53b0dba1fd484cc85f109d425e155824ca12b1b442ad863b212709ac36e877f1066215a848c56d0de1423e368855b08261502846c473090a02e2845c83f2113217c42e50878d1219fc30185fd210b0abc10e50838d261a9c35e5081892e1264014507f8d261af433082dca0fb1b4c16a83310641) (ReplayFast.packedGroup 6 0x3a5a8d7c647235d492e89b80e30321492615b8356a48f01ec37186e10daa005c026804902ce06840c847858c8e1e12922c33306a548c63718287050a48be14f8250a4271a0c33985dca42321843cec8530f39383e0dc92111c5a383c6d4822b246238ba707d245245e484c7075245a45e383c9088e2d248a08dc6d45245828638ba908d22f1c1e484402080d3248704ac03252119b52484491a47398eee201c39c5241819a09ec166522fa45e38bc09986e30dc203b40c5523990861eca917ce2f247248bc6d4523983720bf491ac22f1c4d48c617e8e26a45f03b437186e1031e472c90452119c5e0bf40dc518983da0a9c128479b9c4e08ac71641b98dc61b840dc879b036a459c0c54be3854208724dec6dd1082214c428479b97c646240dc879b22ce383a3cdd16724221e6c19b81b917de48bc37086730d0a38bc0e789bd1aa248c426649bd8f3648445f7922f066e073c4de80ef16fd48c62858318a28f19ec342813509d12f8e8c4879b17c62fbc917923106ce459c4ff4be397c6459c6d44be3837248443cd8bef245e03440e786e10ce61a144de8065008601148a384d117c62c145e581ff01de38528c4d1671c4106e68b381b89c7320bc3a141b98f362fbc917832f0dc61b7c0dc8e3906de04fc1b94e398f360cbc5f7922f037238e46d48235045e38946ce8e269c731b8c36f813d02860dc24ffc2371c5926f64ff833714c906e63cd8bef245e0cbc37186df01c2045c0538193034606c41b98e3b231206e43288e3c8373388437186e1053a1bdc22c89bf137a29946c08599037238e405184df031a1d0471a804722e220f49048e370f8e36a41bf8061079d462671d879b17de48bc19786e10dbe16d48c4850f1c7a01b437b8da914ca018467852118f362fbc917832f18b6459c90880e1246a045c0d181b11c761bdc8c48e3ca46b1b8c36f812d02520dc2908d1670f362fbc91786d5242238ec0d890b10dc61b840eb818aa423459c36a8c3b18b61e6c5f7922f065e1bdc2bc8e3d188a075c8c4c6e30dbe19441b950ed839e0dc235ec693091e13dc2ac86bc9b3b0a848a84b8fa1da16723cdd235068a367490881ab069a0ab4151879b23123a6c76582251ced1e6e3cd8b8f068a367490881ab069a0a8c15882ad0d0619ec0378215245b17fc62952118dc61b84717835d031536769068e2f174248447164ba186b60d123cdc79b245a48e49188ba106b64904907479ba4722c146ce92390ce61a0c36582d306461e6c42f878705ba07e40ff85dd17c546268c48e2f232245fc0b58023002e46641035189a31206ac717406f80de3a5a3fbc8530fed48e691c92450d96490c3ca524585aa1aac176524390a61e7490f52418562479a91cc2d516fe1a6436583230f36217c3c386730d064902916c6730d061b2c1a783451b3a48e416a83230f36217c3c3922d24832dfc16e81f903fe17746c6522d8d960b54191879f108a1e5c916822d21d148fe35382eb045a0d4a91ec2b5247718f432a5239869e0d146ce86cb160a0b4c191879b10be1e1c3d782dd04660d4a88cd1190f35210e4228842a46f1d140515235a2ce38c2919d191233148c68b38e2e8fc7214c3f152298d320b4c16f4bef869e2fbc9148c5aa45f30045f7cbef06620cdc6564bef97de0ccc5d0522da43e48ae1a9911fa23e1e6a914c335171d489e16982dca44b3c142298f0aa44301ec910522383560d32910c24f049a008c0599136a2cf06a48b3521f85aa0cdc191485d90be2174897474b8e962134394521d9c52189471b5173856a45cc8ba9211045a3a6a8a5c0a701a2452a8b9d211056a1b8c36f82b1035e0d241bb91731d3608941158e771b7e010c90dc13122d142e685c8da8a2e70ac48b952198daa42ca90bc46101710a36145828d1d2548562368592a42701048b45211845a0ad403782b1241d47de22a845123ed483e0d782f9069939a61188e68a41b038c8bf520b83ca081a8fac69923e947ee0d782f9022d47d616991f48e23091405187110ee51dc64258770a3cb47ec8f28deea4130324032520788ae114c2268e0123923814200913f807e44fa902c6d51d82438475f5203a1663c9a900c6d508523804217802d010947fe06280c11b4547f6112822b1b6147ee13082571cd945a606a80648e1b06bc17c9169068a45541a6834f05521c3406380c123d6378c01f91bb826e0192386d167234e1c328c5c7650e5720f4395470da2ce1b8c370870d2376045a386c119026e462c3868761037e08ac6d6518b80aa0a4439e80a308a6115c115916f8daa37348708dca80df0d1c148917523f245bc03781af22ce0be48b48e27068a390c1a7819523f6045c08c81371b6a014c8c551fba2ce1b8c37091bb81c2062a037c06f00e601d47138e93035646ea8b7c0bb018e45bc72151f98daa114c22b91f79d524384752516f818a03046da916f1bd547d616e910b064547ce42f879aa3e303642d881d8a3df031406091711b4547b605a834c9c031b5403f90e10852110470051eb818e03146d651e988f207628f3c6df0ca9479612a8de6a1af010486b51e39d5217b478c51e1909a1cca8efd1711bd544e636a8e271c6e17b48708e34a13319bc36e909910691bf689c86fca3bb1a4c89c912e8e4b1c9442e878aa3b710048e751d9909a1dca8ebc1d706ed47560ca91d38146)) (q (ReplayFast.packedGroup 6 0xce40f080a7016614dc8ad86f725020cea943c6d50ca249e478f92872561456e36a915aa2bb1b547808f0921c214dc7824539a40a14dc7624339a2ce000c92f91a70326014c20b8539067238f4714915d052e028a8dacebb052e3c2a19cc3390a72105c8b3800324be469c0c98053035e4a8c75d8f0b052e028c39f884d0fa24a348da8f04a51b459c001925f234e14e40c980530672105c7858ebb052e028c05a80b3015a1b542168d9b07063bfa2c1c6f70b05457629c84170006459c05a80b3015a1b5493e842d1b360e0c7194dfd885e10a219cd1670006497c8d385390326014c20b8e5501461d0c41788051bfa49f419c8ec71d8206c48ae4339882e37f493e91670006497c8d385390326014c72a80a30e7e21343b9831f251a090c1298338a51b105c00183cd0166076c341867b0bfa087a19cc4171bfa49f418f91670006497c8d385390326014c72a80a30e8620bc3d483cd03c2029c05986830cf617f411182cd05ca0d3c19c5281869e0b3293ec00324be459c938ce0f243a38f220ec625083945769558ec49cab0a549404dfd8a72105c8b3800324be469c0c980b5016602b402986d5085210b421e9171085e37f47638ebd053a366c0514dfd8a72459c001925f234e064c0598053052a028c6cd8e331bfa00b48ea81a31ca9366e3a0883d0f8e0de4013805307d649f41e846f38dc61b840c64539882e115c22a81b11e5d105e32881e083c7465477c41e1846e07840d78ece83c3000c11b9167016a02cc37186e103c246e477192851dae11542278ee11db2069c8ae41e18006497c11b8eb7052a459c716831f1b36469c0c980b50166014c36a86cb01461cfc42687570ee61f449388ed721c23b6400892851dc6189462d8c3b0492091c20d86f30a6614e40f181e10c764262008c295063e003c008815f082e0922938d1670006497c8d382371d6e0a540c9805301461d0441e87c7016a02b436a83f1251a0f441bc837f24e14a3605a80b30bc6179c9464f17879e0fac78b52b384aa2a6a958d0e11e4d4ab6124800d02b147268e48f23089e3ca2951c1b11e114a6639e80a2a4ff45c4782518586a20c7c543515da2e2063289cd289051e3aea001c22f253219440014e8b818a1944725479ba1c23c02001c1af0006016e02d829b053a3a7202dceb305323c2a001d2a3034606bc0d880b3015a016c7598e651e163cbc0018ec704a2079c1138e8e8007459c71e80730326014c8ae80a30e7e21343ab80b5015a1b5418f815902ba000c29b8f29085210bc8ea82e9a2e2383202dd2a3035e06c48b386d500b63abc7848e3b05d23b1418f879b08a6115c3ead1851e4d1e6e1748ec503be459c71d8073032602d405680530daa028c39f8741109a20f43b987c70492189479390e1085a3c7c1bc83830bda49fc78a42e9816602b412881e7044e3a2a02dd2a3034606bc0c980530dc61b5436f845922720dcc02d879b00e6028c3a0883d0f8e0ba43ea8e431d3a3aa474b86f725591f56059822b044e1f52956c3510a6e32523cdd1670f35016e89c916700b61e6a89cc4592546459c0c980b5015a014c36a92ad1c1e389c95891a71c524874051862521c210b43a091391c6a0de41c1883d1c661f1c93f52b1a2ce4abe92e82271c494ab622c92a30326014c03980a30e8220f43e3805b05d21d0c41788050e7a212c39881af016602b495786f7255a14dc760824d0f56094c9488e04a55f01cc05980ad1d7609343d58253252237e2956c1930b054aae37b85370b054aa636a8ebb1d821bdc29b8d6885d302d405980ad00a61b54206842d004e0de41c182511d7a3a4c953920480b71164951819300a601cc0518743105e1ea43a0883d0f8e1cfc42687d10eae1cf44258731034606bc05a80ad0daa0ba48708429085a10bc1bc838322e24aa4955805b24014aae0398ea11bd600cc042405b80e6014c2f683d100b60fac8ea8dfca553014c7218e591caa4a9e2f6927e85d301cc22c819305d23c1429b929d8c4a4a72174c6d50d961bdc18f8c3f067a316c29b85350a62188c30f8ea91b3e0b9e17482e721314a8636a92a11ca14a963128c3aa547068c0d781b122ce02cc36a80c3018a02f47108e511cc239947258de30f5645c472392a19cba4a7e18f86250a6e30ea94ec41d001e056a94dc6251d7520de42988370cdd49de36a927706620cd461f4b998daa2e6464a833717f14a6611b8e96a52f0b1c1b95295863e0ce2949c253252300b4041528f9d8e4974747528d8c963b8a945c0831bd54a2614a828b1d9d4a1e05a80b3089e114c78f8f2f250b17e432552838c4a3c9a8fbc6d523ed4a0614e8ec6a4ff0fac1e8527d8bc6087a93dc097050949e622c915ca4ef1b545ec8333170d2fbe5f78c00a4eb1d141218777900e1dda3eace711d6e01f43ea5273a4e638f292ec1e724b949ce18f8ec6a4e310b476c475d833601cc3ae47bf907a1efa937c209041a49b60f38282a4d70a7c749526981c247ea3e6c7ad0f991eae03c827504991d7619c81590f56201c3ae51d1a3a2028a933c04904ee49960f38206a4c71cfc0514717863e028c38b8158a4c33adc18f8ecea4bf01f48c4525d80fa09c4127525b858e0a0a8d6c1e52359496609f831ca4af014c05e808300c649563958734a4a70c7c12152518356493e15183489c1f459c707524d845e) (q (ReplayFast.packedGroup 6 0x380417486f718ae17b48ef4e55851219ec3418607033a1d0c41787a91caa1bdc19e8c57042a179c7524e558e8220f43e3927900a63c5c791406f80de3a6a70ecea51b3f08ac76b453980fe14e26cdc2e70e67000c311c45b0e6514e622d853581b602e219dc003067614d492f8ebb055a456229ac33b0a7214d4154829f1d3a08ac76745358a720b9c36a807f0a69187e1a38f0a8a730cec75d853906763aec15192ca8a73483c75c433b85ce01fc0ab9279033a01cc02986e30daa187c05b8289085210b4217802700360de41c1833b24be0a8429c8ebd1d6e00cc1f580c522b6028c040873d0506212c39887bb010e0e848f285cb04150cee173807f0daa187c05b842d004e0a2419d829f049e188c365d1712599188e129815705ce49e40ce86230dee45c4039805301461cf4425873100fe1b54214842f011248046f585ed2585188e8cf8eb286770cec05e915a8c3f0b9c03f815724f2067403980530daa188c30f925f0a72395405190ab08b63af46cd842c8c4701fc00180bb2339187e36a82e700fe0cec29ac251004e116c2164531805a021a19dc15724f201cc0ce832f00b6014c051873d10961cc436a82e700fe456c22d802d1bfa0212173c537257e0b9c78282ad05464b1a173c53725923b0495f82890152055c7949279033a01cc0018053063e1bdc17382a11db203140518743105e1ea4402833b069e0d4472e8ef1026607642ca858085cf055c29b8f290dee4b24760831f257e0a2493c819d00e6000c02992d305ce028c0618e5d0a620b9477881331426045c26f80e11e4a047c70e4531865e1a1c33d8b93061204cc02e8a1285cf14dc75486f7063e316c311861f1b3e14c429a819d0d961d0c41787a905ce0cf2964c15724f201cc0ce92bf0512014c29b829f1db2031405791891d523ca41548f050dee17a4961c0a30e8a201c4188644a57f055c29b8f290a6214d493c819d00e6000c02992c91d820a5c96792bf1e0a0d3496180a30e7e1d0c426882f0ee61ea418292d0a587030c06292c31cb94afe760831f0dee248405c80db257d4b3e0ab85371e524b24760829724f206740398053259e028c06180c51cba3b648c88f05063e1bdc22e8f19235e179c62b52cf82ae14dc9648ec100064b54782834d06924b3c1828ea8a5ab1d1440388311e520a5c93c86f708ba3c6479485e70c894b4e79486830cf64b4a964c53725914b4e30391e318ad4b460018ea925a23c149678348a5a33aa40ef82971b3e067403986cb063e1bdc1218249067a18d431182e6a59301f496452cf84563bc41ad8ed8a59346241288ea903ce089c74252c588ce1cca787c22b1d5d055e0ab8651046e3b82750c35b1df11c4e11b8ece82af1c4c05b80af0a6e055c36a92c921c210a421e847f08f64b141f883f71e1d1c5602984550e2a3a82966c0c5017a37ca750c0530f8e0f441f58ea104563b4a965ceb704563a4a964c2af054a4b1e76c822b1d514b1660a857918154b0e8c88ed88483194412052bf9db23b0419786e30dbe03640678e5d06e64af67028283230b095c8c247338daa1cca95dc6e300fa093412880b903ce4a828eac00f079d1c4e23080030daa1c4c399c07f257a10a2389c6510a6e090611b8ed882af055c1208f090562483c77c424180061b8c18f8ec500fa0aac126825103ce118495d415780061b5429b91d502ae4574158834d060a4b04870822f1d51055e8ea853702ae0554039800300a61b541e68455257e118496091951e0a02f4016807f085210b42178379010a1cd4399883d109a1c4c39f80130482028a960c4610d0619ec158834d0c960c1430152bf80061b54230927d1d823aec03f842905624af624080b8a3ab14dc00186e3063e475429c807d0556093412881e7251a3c6422e92bb81721944950c0cf050d4a3603e82ab04a2009c36a84670859475618f853702aa01cc00180530daa0f3422a91d501b2118493e8ec122b601fc21480bd005a02e42178085051247428eac455079a14dc03980530daa118493e8ec11c8e456c03f8429018600b421791d506730a3c19c527d88c21a0c33d807d23120aac0f0c6030c95000e8b381e1018a02f40018e2d1bbe45c4328927ca50f4a143288ed68007068c001527fa2e238228cacf091bf214dc93f515b9d8a37bc29b8e8ba2e23b0219cc6511d6d000e0f080c50186000c7258339232a393a19cc1e1018602f46f191710006497c72383391cca4a840d88e60867307840618e8a83c3000c8b380b501661b5419c81e11c6a4384942927c83c3068c0f04417863e057a0f0c1b10006497c8ad8417016602d419c928d068e0a5c0f091951d71456e20b800303c20ce4943915b22ce497c8d3819300a6028c0d7873f109a1f443ab91a7032602d405386d502ba056c00792b9063e3c0478590e1083a3c1295cc743105e201439f884d0fa23aec75f92051c8e3b1476384190dee10bc2bf85950b323b0c1ff848aa56f1bdc94147478e8e028a8adc1b122b54ad692f8ebf250a4a02946d28d052a0a5c78092851e154a3692f8ebb1d7e4a1472a5281a40a114c76351b59caa46d28adc00303c20ce4943925f0a72459c8d3819300a61b540d7915d063e0a54051873f109a1d5c3b9841702b20034121824904a6456c78f8f2f21c24a0a8add1670006497c8d3819300a6028c3a1882f0f52) (ReplayFast.packedGroup 6 0x1b54206919f05d23c5a750c457079a1b54001859300a63a841bc837f2516478c8ad83d4a5171b54942c07f08594a06144829705363a4c93fc07d0a693a8622b86d50006164c02983cf07ae0fbc2f68ea0a4fb0a4414d8e96a40318fc60f403180de1b5401880c3240242cc916c4e71cb148060378031018602f46f18079018a467478b831f0176000c79691df22e2467a8efc2a10171378e36a90b31bc5467e1e686d50d0619ec7858607216639747328e430c4a1ea28cec6d52166392a78bc6d52166391c3a28de29c1b3b1c3a28e0c9e171a0c33d8f0a9cd31d5c3b98f1685d3020417440319cd200c2761c07f0daa1194001859308fe10a2734c07f0daa01bc232842902a61b8c370844105d100c60378e691d7a00c47615195855e4a12018c06f006239a436a8003089a164c18f840f082a11fc610515d86a2300275ec3cd089e09048e44e6980620a540cd806f00e6014c051873f109a1d5c3b98ebd1cd23c5c761c4e71e3139a675e806f1d86380473482af250a457411b8ed6a2bb0a8415a92869cd301bc1178e689d8711a42368f229d7b00c414a80730336014c0518741107a1f1c39f884d0ee61d5c18f806f00061b5475e8f171e5a164c8ad8ec3079d456e1f785a51e493b0e3ab8ec29e5b117c0374ec380e63b0a78bc31f052a066c039862525593b0e00781589d7b3b0c7968031052a01cc0cd805301461d0441e87c70e7e21343b9875700de000c36a80111e2e02dc1578ebd0b253b0e76192c700620a54039819b00a6028c3a0883d0f8e1cfc42687730eae00441f883ce9d873b0c1508f171e5b09047944f1780620a54039819b00a6028c3a0883d0f8e1cfc42687730eae01bc0088e1c9d870f3403786830cf63b0c794846d1e170a940f04ec380620a54039819b00a6028c3a0883d0f8e1cfc42687730eae01bc00186d50022117c70e8593054a3af61e785a51d5b0fbc7964e1d8006014c36a845f0b260f3c1eb83ef0bc6192c2d28f2c806301bc0188d9f8daa054c37186e11b3745c4174d0b3031900c6037800303c6366c01884572392114c940807d231247e41158ed9053e379a018cd9b053a066c037807300a6028c3a0883d0f8e00c492f8ec11caa0b9e92f837f08be000c02986d50b260f3c1f782e68063366c14e819b00de387401882e900de367c734c4e71d49367e2738d9e85d30a740cd92c700e6014c0518741107a1f1c00186d506fe0ba474b8e69016e164c1e783ef1d4316947564e6980fa09440f38e6885d30dfc02980a30e8220f43e382e8806301f414f925d0e8a093412980309bcf11a429a403180e6014c051873d10961cc46f38031044e4a2a6f3c73d10961cc403992911bcd387614e80730336014c0518741107a1f1c7608e931c3a39562738ebe9c3b014c8de4d9b80de078c7948d9b09ce47226cdcec700fa4624197805b033601cc02980a30e8220f43e38d9b1c03139c7914d9b80061b541bf8d9b07de3cb46fec45f0b4a164a6cdc053079d0ce6763807d23123acc113928e83c7066c039805308da366c92f82af250a3afc39981e30f8e20f43a083390145366e001846d0ca20cec965473382ae49f475f4157879a113c0ab4715851e0a6474b433b85564aea0f1c6d5000611b42c9805303c60dfc1eb83cf0bc60fbc32582ab05cf169476141e3879a055e93e8ec080df055c03782e706761b2c784873303c51b2e38a807303361b2a38ac0bd24fd1b2e79782970daa438478f845700fe014c051873d10961cc43658ee122e2116c38a8e088d971b548708dfd1e5e3c7c22b829700a6028c3a0883d0f8e1b2c7978f1f08ae014c75785ed07a90cee03782e71d8a01fc8c48eaf1b360cea6fec6d521c23c7c1f590ab1e29366e001829f0a710b9e0ab806f1e5e000c341867b1e4e0b9c05d80c3018a02f47308ee11c12464403c8f090e8a3b14312831f1b360a8405c845d1e3e17f42f38c529b373cbc75785e90d0619ec91647ab9d5e3cbc341867b1e3e181c3d4c5ed18a51d1614f87aa85cf055c0378f2705ce3c243a281e39d5e078c8ba474580de1cce19d800305463a841a442e782ae01bc797845300e6014c0cd829d01461cfc42687570ee60b9c92f8ec50c4a0c7c95642e782ae01bc797845300e6066c029829d01461cfc42687731d5e0b9c7628625063e077c12442e780de3abc0ab8f2f08a601cc0cd8053053a028c173833b84563b82174c5ed07ad0b9e03e873d10961cc40378073053e1eac12692931c1101be0ab800305ce0cec03782e90e6602f48ca82ad0a7245d2399c33b02ae0b9c03782e90c3e0a5c03f9279033a01cc02986d501461cf442587310e6645d47678d9b23291c5612b87148e670b9c03786cb80060cf6150853885d30674039831f0e660a84365807f0daa1ccc05b842d004e0a8414a927900a6028c17487430e8a1bdc41788070f5220c419e864505ca178c11042e9a4f20a5402980a30e7a212c3988ee300fe1b541748d9b84ae116c38acdfd0a6101be19d82e702ae366c700806f017a465415186ca80df055c173833b1b36380430f807f0daa02dc216838306f20a248709279033a01cc02980a30e8220f43e38e550546387438a85ed00dd39560ab861f00a6457474e92a71dfd380603f86d5016e10b41c18379051219ec87086830c0e49e40ce807300a60c7c72a80a3017a)))) (q (q (ReplayFast.packedGroup 6 0x38767718e1d08be3a820aec05b1d9e066c230815d24be0abc9438eb707e214d20aec05b08c23b3c0cd803100e6000c029871501461cfc4268757067649840ae4e558daa46da70ec3cd0cf61a0c30386d51d9e3a5c7718ee113231bdc2f68d688a6b01cc029805b2512028c3a0883d0f8e1cfc4268757047600c493091d485cf3b3c19e8ee280b700c400186d5056a016c92f82a105ce113429a92b5250e387430f80db0172264432089849c3b49e401880030daa2b6418f8d9b1216379a29ac2a1079a14e432891c885cf016c150800305ce066c94891912432089a173c05b0542000c8ac82e700b60a8492f82b50062000c70e92871d02395429a8eac9d03187c06d85391d0202e229ac6d50a693ab636a8ec71d761bdc06d89910171387622f846105d20ce420b833d15b1105e22e8f00867b1b5418f86f7187d0ce6230845d1e450ba622e8ebe85cf016c150800322b2016c150925f006201cc00180530daa0ce432891b501461cfc3a0884d107a1f443e38ead05d2105c3658593067a0b9c8ad837f0f363872174c07300a6016c92f82a1067219448da80a30062000c36a82e90a6b0c7c48585348673016c92f807300a60ce423091b501463c7422f8f089e3b1cfc42687d108c2016c92f845f0d950ce602d82a124be00c4039800300a611848da80a30e7e21343e883391d5b3aec30f85390f363c12740ce811e093956150925f0062000c36a8ad91c020cf472a831f1876242c3128de71e312b6636a8f1f1d8a3cbc870831f254a3c9a20bc741107a1f1c39f884d0fa21d5c02d925f006201cc00180530d960cf41e782e7001e105a365c03100e63cbc76286cb1e4e1e6e1bf841c85cf1d0441e87c724be0b9c760433980e6014c051873f109a1d5c0188de305d31d0c41788050062160c19c42278336067478441e180060a8c1a4835b2322393a02dc05b0546000c1a4835b045e3a6a02dc03100061b540f080db00b61134328922515b21e6a02dc1e101b600c4001805b1e12117c3288ad905d1016e0f080db006201cc00180530daa0674113865100b6187c051873f109a1d5c3e88ad91e0243847828e8101720a7c94e8eba9d031b5403e929b13092b6630f8e9d0daa1a0c33d83cd0bda181c4bf8d65187202e414f8ebb058208fc56c422783c23a74039805308b611742308f051e02016c30f837f0bda028c3a0883d0f8e0fc41e841e18062000c0f082270ca237ae2738d9b8daa054c37186e11b364722113c44d0daa194493c8f2f08ae114c958919e83c3089c22f819b00e6014c001865100b6028c3a0883d0f8e0784750873d10961d8436a85930b2a42cc2d284e71cb23c743b5c1210381078636a80030b26014c70085a51d5a0782113c03100061b5411386510ed63abc75986f701b630fc4c880b9063e49aa3b5c19b00e6014c113865100b6028c3a1882f100a00c436a8e8121c237ac3b5831f18764adc61f476b80061dac0cd80310b053a0601880030daa1a0c33d8607233e3a042f68c391ad20c7c752c6f70ed73cb4762422788c2016c3b5845d044d1dae0cd807300a6028c3a1882f100a00c4341867b079a181c752819b00e6014c0518741107a1dac05b80b100621b546f585ed187235a418f83370dee3b148e082169bd7066c039805301461cfc4268757006237aa907c7c5109a1f428f1c07d053e02e2214c07f085147568ea815ea33f1b5478f8f230dee30fc18f8ebf1e5b0a7c93f4eed859202e2752ceaf0b063aca740c73f109a1d5c0cd803100e637ae19c8de3863e0572113c0310daa3c7c7528f230dee30fc18f8ebf24ba089c74047139d261d146f541e1879a0f3c1ea837906fe4a2c8f18f2880df37e43a28eba8063000c037803103c202ec06180c5017a467c8ce8de3054601e4386c45f0171078603780030dc61b7c0f08f2d0e260ab41a4834d05ee48641bb41e183c21b54037920f0e263cb485984e71d4a396476b81950e1a3bb2796c71300de000c79681530dc61b8490c82a301b649f605c80790319483e03780310c3e19443898f078c3e0ac400183490daa1b8c36f90b3241e0dda389c1e100de00c4174c4e71e01078603786d500063cb42c9803100e6014c17481e10e26187c8ba84571d9e3c1c8cf829107de0654090800581461cf43a0884b107a1c9c3e38063000a0f3a389c3cd000600c4960871283c30ba4796803100de01cc02986d503c2187c22b8ea124fa1f1c41e8741014606548ce90b30456390a8cfc6d5251d078679683cd03c24a4c227806f0daa00c40a986e30dc2467c15892a79b363c128cfc3cd233d0786341867b05120782949c3cd00de1b540018f2d0b2600c4341867b25260fbc78382b103c13c1e2d28f06a5270ba41e68f2d00e6014c94980a30e8220f43e383cf06f20dfc94592c6a52700c403786d5032a467c158928fa16639428cfc6830cf60782174c3cd00de000c796803100e6014c174833d05424864328861f2392467c14b929101464a3c8ac8f04a52306548ac8e50a51f0dfc150800300a61d0441e87c707ae178c10f801f2503036c8ef519fa4be456475d42e9879a3cb4018806f00e6000c0298f0b0c3e115c9408ea10f8e20f43a080a3032a0ba490c8e5d1ca20a8c29c42e980620f347968f0b0c3e115c03980032502014c0378ea10f8e20f43a080a302aa06540a986e30dc2) (q (ReplayFast.packedGroup 6 0x2fc0d18e208a73000c6d48433216a38ca173c53902ba0b9c05386ca8f5318945f745398ca20b9c0ae80a7034606c48ed833b80061b8c3708dd72172375419e85391b6d0b9e0ae82e71e0a02d4785861f0dc61b840d192a30a6e0cec31285391d750b9e0ae82e7016a3c2c79486e30dc2068c0d88f270dee4b4c18f8ec10a731d140c642e78cf6057405a8f0b016602b437186870dbe068c0d887ab0a720784128824106120dc417387d483c30784762415d8f5219ec0018dc302ba01f414f825100461d1437186e10d0e26423d4c15d00fa0a7c3d489ff81b6117405c424181a609023d4c15d00fa0a7c3e987a89323034c1208309022e04ac0c747d381b61c323d4c65102ba01f414f82510f56034c3d447ab8cf61a0c30380030daa36d46eb8dcb217226446ea47a980461a1c33d868504820c2408b8713827213a2120c0192375021e8e8808682bb1a0c33d815d048249c40cd82271e0a3a7475d861f09ce18943038f01067617b40aa8c5284831c4c718824100b51c4e113824189ce0902365c00323b6370a0aec15d0ca249c429a82e90a6a034c20bc6e30dc2472c20b4539863e14e43128c5b0dee1eaa29cc67b0d06181c7918f2f0a6e14e2320c3e5239d14e636a831f067a30e42f58eb28a6b000c36a86830cf636d46e18dcd1bae0c7c3128c3b2172139c30387a91b9510b608b801724350d1e3ab85370006378c6e1415d82ba0ce60018db705d3472c90d422b9d823b1c2298e9300aa1d043a1883d105e1f1c402822b068e3b12115cec11d8e114c19c8e2883c33b1c341867b1d7e181c0f092a882bb3b043288ec708a63a4c02a80031b6e034c714815d234e1b8c3708e4705d208ac05180bf1bde00fc20bd243031508ae76384531d2601543a0883d0f8e08ac1a3c4e71d7e0dfc0f083d684571cfc42687571d8e114c0018db701a63a4c75d8ec50a6e056c115800f25710ba676386830cf60ba422f845d03c23b1430392a886734aac75d415d82ba0a541498e9c82bb057475d42e78a6e3be2120c46d1e15059e226844f232a3c02018c351037d000e8b38003006227fa0abd28922723ada001c6510006059c120925f0542055c20b424182ce00c400186d5048201fc2168025226e48d20abc6e30dc21b540ab41678062383c00180b705ce497c0b383470671059e05b865124be105c36a80b10006059c011821f0d0619ec1e685fc882f00c470780031c7a14e490e434785d2189429c845d1e310b9e05b80030a72090632891670062383c71e8e27255e48720f0cec70bda3a4a0aec2991d25055e03d816701c602e406680d70321017e3e1872680b7067c8b38e3a8063000c02d80bb018a00c402f92cd00f21b2c037c2b1242d017e018805b01860782018c05b018a030c018815d00de017c8ce82e71dc1017e039803100b6027c037815d02ae187c001824105423a0420b85391e0a1e6c3e9883d0f8e0dfc029805f079d055e001803100b60904150853900de02ec36a831f1876242c8ef845f02ae0cf49414157800600c402d815d0176090436a890b23be030c732845d08be055c02d4241848208bc74e433b9d3a187c36a86830cf6181c78085ed1ac90906037823b0062016c0ae80c30daa0c7c61d8241079a438419d833d0c4a2b648598e5c867705748a742418daa00c4037831f02ba1a0c33d86071872057436a8031187630fc31f805b0186399402e8a0702663bf2037c05b018a01bc9668eb700f24624926406f800600c402d80bd02ba030c36a8e0d1e2e01bc120925f0542391c7628ead0dee11748a3805d149d090602d80bd045e1c4a115c6d50d0619ec1e685ed0c0e3a946b4415d80b6031405d800308c21944966807901720abc926415780621b5402e9147140d016e02d815d02ae09041a3917503c608ac8fc424182ae057402d800300b21b8c36a86df0c7a0ac41a4834d258a0cec17b8377216646cc120433b865e3c1c120822b23ee3aba120ced908a23b820abc15d00b600c437186d50dbe055c120927903c60cec18f8c3b187e190479790b306e63994208c35117f10cee0ae824124f21b549128f0921c2366a120c15702ba1134001833b232a0abc96282411e02113c7824241889a000c96280310daa0c7c1208c3b1216104405c848118310cee19d85351b3e0cec0ab805b00621b8c36a86df063e37ac859837317f20d449164deb9bd63c3c19d4deb82ba0cec11591f69b3f0cec0ab815d02a61b8c37086d5089e11546cf92a71e11367e0ae8455089e016c018831f1b3e3b0c75e4d9f84761b8c36a8f2722e20a0c7048b9984ae2a3a19dc05b02ba0cec76b8e5508a2139c77047d5a4ee2e6219dc15d00b6113c22a8ed91d863b820abc15d00b6055c93c81e30676115c2298deb0daa1f5219dcec700fa46248c041e3a3723b8a0abc15d00b6000c19d8ebb02ae4814206845103c63b120abc45502ae367c762433b889a0cea0aec23702b914d61158e9c82bb016c0ae85350d9745d4926453582ba016c23082b10a6a4a1c926453580060ac4230864b069a1a0c33d83cd0c060bdc765415d80b601cc0298ecf03360574771829d01461d0c41788050a6a3b5c7678ee3033600c427385831dc114d602d8ecf033601cc029815d1dc60a740518741107a1f1c39f884d0fa200c400186d51c3a497c75b853505ce0fbc3658dfd1db9) (ReplayFast.packedGroup 6 0x1b54115840f0eb636d475785370dee263439987568eb7103c29a80550eae1ccc93391fc8eaf114c29a807d0e2a066c03986e30c8202a43ab81490a720a1c127801900c91d5e00190b91baa47fc0518743105e20142c1440f8a6a000c6eb8539081d14d603e80031b7603440a485390a6a1cf600c803f2462093a29ac00300ca36ea115c6df006e1b8c1b781b70022000c0e1873d045607846da8e931d5e1eac1a3833c8457071c0db41e1806e00440db81c30e7a06dc229822b019601e4008803705661b5405c81e10a6a0c7c31283471875078622e81e08457015401b81b70386004438a819b00e61eac6f780c10456028a39ec0030dc61b546eb8ec724e63cbc29c853704fe3a3c12a8a8e83871d5c75b41b7802200dc38a873d036e3aa476c8e5d00aa0d4406381c303623c9a0dbc73d036206da207ceb303c7089474741b78dbe1b8c01b83730022000c2078dbb1d2e392c0f18ee31dc201540db473d806e004438a819b00e6000c36a875b1b9a3aa476c8f291cba01541a880c703863c9c379808108be164c8af8767105e1d0c90380a28387000c6e68e5d033601cc37186e124f2028c39e884b0ec2472c0c681c3037e03242cc8119218a3c923adc03700221d6c20786f30ee6393c0018dad0f4f00fc5f747738e2a066c03986d506a2031c3b98eb323f2117c2c9915f0ece20bc3a180a309ce470a3b9c0c706a2066c03986d500aa1dcc22980a30e7a212c3b0845f22c11dce02a80c706a2066c03986d508be164c8af8767105e1d0c051844f1c01103e36f86e3006e0dcc00886d50de61dcc3d38351081e3acc8fc8eaf0a6e24a40db47a7807e314c730440f819200fc3d3819b00e6031c02a871508a6028c3a0883d0f8e1b7c3718373036e103c2298055237a3c7a3d3c03f18a63cba3b9c0030daa375c6d690b91baa0d4437b8c948eb71b7c37183730e2a000c6dd8e971c96078c7718055036e3b846cf8055033601cc6f980bf01461d0441e87c709ce46fa320c07d0dc6464c12641b78e2a066c03986d50a6e1bdc1738c95026e293c0dd81b70afe028c71c88048823000c6eb8db71b5a189418f915c802300440d1841080231b8c01b801100fa0aac126825103ce0a1c20880cb242d104600882ab00fa09440f3803708223aa476c8415844a3a12208c037002201f4155825103ce104405a864b0362029c36f86e306e60064341867b082a15ec3018401021a019a20acee10a6e04543ea44118dc601f4155824d04a2079c1438415082215ee00191fd1b6910560018dbb0823032490b4011806e0044754822d1db1004600881a3002206c4208440f880201a2121c6e30506000c6db8d651b75004601b8715033601cc00180111b9a3aa4760805503be0c7c2078243007e430477842439d823b6437186d50506381412b80c1151e090c54d8773109a1cfc051857b2405103e760831f0006373476c86e30daa1b7c1b98e5d06a20ae4064803f02ba11b42c9848300d1057636a8bf9180a000c6e686e10dbe3c9c2bc8bfb02ba16d215ccec11db21b8c95e4011806e1b5400890b30c821d5c3d582b9007e2b641a3c03f0eae0c7c36a90b30e2a066c03985371d5e01541a3884d0e7e103c051841505760c7c06c8c0108262fd409891e900cd105686380d90daa42cc371867b0dbe1a141b7814922ed103e01f90c70daa42cc79586e10ce61a142278415081e3c7c6108401088e435c78a84d11c3e12cc617434780e6264215cc31f0daa42cc01b8715033601cc0018db52172375402a81df05ce11441a38133109a1cfc3d380a305720aec5fc42b9863e066c039834f252a0b9408b80dd02be1d6c41787750572090a3d5c31f006e1c540cd80730dc61b5414188f70f56095c0608a8f111e2a5c29b84151d5e028c0ef927491ef000c36a90b91732368a3abc31f01b21b5485980030dc61a146dd8ee10a6e0b9c48581490a7209fc7388a8f04b637cc01f809902f2019c85690c70f3238647698edd0966309a320c6d521663b1429b864105cd1cce01f90c08c83000c6db8479a3964302008c461006e1c540cd80730dc61b5436f837300223a4c74b8e43063e0d4406388f718022fe420a853701463abc39e8593109616543b081c280231b7c371803706e6118438a86d500aa10442c986f3019e1ccc18f8ddf1bc600fc6cd84790eae004415d86408eaf113c916401180aa066c03980a30e7e1d04426883d09ce1d5c3b987c70022396223cc3511802104c5fa847900d1378e2d280030daa36b46e8835118022fe42098bf5088e11e46e38bf309ce0f9c6e54ddf806e1bcc6cfc0031b7600fc5f78eca8c833004209847f17e900460088641079d1cce36a84610b26165438a8eb71c8e0d4406387329b3700fc3ea810f24111cce0cd807303861d9c41787430146139c3994d65800636b48c28da298731d0c05144118dbe1b8c01b837308221bcc01f8c390a6e2fbc77c4c39807e30e2629c53718730b9c5f7c1372411104600186d51b6e36ec6d690b9063e104256cd0c105cd26463ab817902b2387a3d5c6e305061b546f98e090a6e2a3c8f282e70a73010c86042e78dc61a1c33d86df06120dbc3ea415d8a26143c033415981be056201bc15d015a02cc0c982e71c6238dc713807700aa0a6432892711c7a49743a2824d04a2114c7128ddf04a6006401b8539010e))) (q (ReplayFast.packedGroup 6 0x1eda3d2c7b90f491e463dc87908f031ee43c04811902620423fec8130ff91fa640987e88fbf204c3ef4823906620a23eec8330fb9206e419881a8e1f217c38747f390be208a3d6c7ad0fe51f063d687c0900f201c4184805905e20123f8c82f0fe11d9e41787668027213400947bd909a1ef236ec85b0db920b642c86dc9013214436e47d990ae1b723eac8550db919be41d866e8e1f20d433740138e1e004a3e8c2a904a11f1e2b991108f5706540ac47a9819245b23cdc699244d1c8635887208eff01f4878477380fa4392364c69b0d91109603f8424813301e404c45dd8d3a1772213c07f084d10ae03f842a84a301f4128424b80fa092a126c07d0499093e03e824e899b1a7c266454d8daa15322a7c6d50a9d154636a85508a971b542a545e18d3a17822efc69d0bbd134e34f84d2899f1a7c26744cb8d3e132a268c69f09a11b0e34d86c28d8f1a6c36346c58d361b122a9c6d50aa5089e20682268ebf01f4917405b8336016a3adc00322dd1d5e09692688eab1abc3604743808642ea3a0c0031bad1cfe0018dd48e7b000c6e847338006373238ac0031b951c4e0018dc68de7000c6dd46cb800636da320c0031b69187e0018db08bb7000c6d6457f8006369a29ac0031b4511e60018da8885b000c6e14417834604cc08b4415834604a48be415980e60562208c78d081f20cc3bf4375865209fa0c4c1a30262045a0c3c1890dde061a1b6c51521950d1e0d18131085900c60638030867b164c24d855086771b9c377836e86730dd4374836c844f459c11380d30022464420b42e98f5a1f62173c04321c50ae60209242844f055c00882a306b60d2405391910dc61b8415c82270022464437942b980220a8c1ad9191000636d43798003248208a46d8424390961d520dfc761037d090601283c8838701ec0d687d282af000c6df40a38dc219cc3428067036e040c20484ca8023459c008925f02ae38dc93881e31c6a113c1bf81c3014638bc0018da901a2052403280170481028e92f91a71c6238840cb81e31c6a015c71482951c5a031c0518741107a1f1c157824303ca468c10f42439c5a08cc71241c382ae004492f865124e1055e0e18ee70386055c00184791b85070e0ab82e9038509060d182fd022d070e121831f0386055c008925f00061b8c36a8dbb04820ae419c8bf9056e2a3c6df827f03ca0b9a19cc003217d0ae600886e30dbe0dbc92f82b9019601e40018dbb0dc61b5415782e703ca36c413f8255151e071c86190b885cf0abc17e821c8573000c6dd86e30daa0a0c85988f68487055c008925f0671070e0ab80110ca2090c06b82a10386486a121d25f0483000c36a8dd7216610520e1c019002a087c8d78167834602e20aec0270791055e008925f234e070c0ae8f0523ce3b3c72880c7032a000c6e1925f02ae0abc0f181671e02015c1bf80a30e8220f43e384610c96178c1e883e922823bfa0aec6df0dc6070c1b9801124be000c1208dcd1db2397476082b906a20c7c01f80c902ba195401f846d0485090600881c30dbe1b8c1b986f30482472c37186e1239a4822121c0d50daa01a40328483021a164a120d25f00061b546db8dbb1b5a090c18f841106a2078c6008bf91b96104c5fa847b088e2fcc1f48dc68387004492f80030ce61a0c33d82a1038619441208dc31e0a3aec30f862505ce3c042fe821f0bce00640f290b51cf6177477f85d51b09090632881c300220a8492f80030ce61a0c33d82411b9a3b04794831f05ce3c642fe821f0bce00640f290b51d0a177478885d51895090632881c300220a84341867b04820b9c2fe821f003e06c43e942e788be034c370840100d2005401f80451bce112c2c6848a8483497c8da82a1000619cc3418dd71b6e114c312831f1cd2213441682411b96190c2f1821f216e07946e385db1b621754626424188a6179c3214227a2ae45b20e1c01124be469c00186d50cf61a1411381c31b863c1475d8e511e12034c22885370ca2187c8da862513021b2c780879b0fa2213439f80a3017e37e401f871300c908ae0518743105e20142be41c38022000c0e18dcd1de2090417e8be28387004492f8651067608ac19e82e71e5e3b1417e81c285cf497c173833d9df214dc75c833d1df90b9e29b82fd0fa908ae37186e10dbe0dc40c680d305421a0c33d803f22da01a418584010bfa088a0f1c46b232900de03e9096802300dc0088e27045a38b20dbc045215900460088037036e3a720f0c04300d106de1168ece80231b540db90b30021070e18f87a8802306dc00880370006070c6e68f291e4e1bdc0f083471de107860018dcd081e14e477841c3845606dc00880370006078c0e181e105ce375477c834781a201f40a485390e7a0192173c4530e2a066c29b86f705ce068c09982e900e6000c1a380cb03b205e42ca8da70afe037c404815b0f5a1d7a1a3c6d5131a19048ff80a9014607643a18595105e20142bf41e1806e00440db81c303c61b5420a81e11d8a0c7c31287ab1876068c1a341e1806e00440db81e30a6e0cf41738e930346078220ac0031b6e42e419e8dd483873b840e185370a6a0b9a0f1c0031bae3b8c7598f2f0a6e0b9c29c81e2845706dc01b80030dc61b7c1b7822b1b9a3aa476c85390829103e7428ed90dc63b0413f831f256508ae36f80370dc60dbc0db80110006) (q (ReplayFast.packedGroup 6 0x123c84e515d902220b2629c03d18a5456e03e82a901714566156821ca2af12cc2814e4b8302392a3a5c3f50966018c3a580f4a29f014401451498b8a1adc34741dd8516077412a8244a28f115c2f383d0a1bb118c86e5139819a026288ed0f70f65444619b908321161e2a878c575012e0642872c2a30699438e3e98376a16b20444324ebb8fca218a4d8c5290ade16d24d6c7050de126862b586f0932f15ac265497d8d66252638086c2910322044a489b10e0242d24b5d0eb072612d2468c4cb114f1a248754881914e25f44a489b112d6265c4d084eb0aae25244d88ef90a322344440496b929226c4453897d09d614a428e888112d6156477c88d181de23424d0c50b12d5244e24a84ca914f229c2b486d521c5229e039807700e201d419688a711a2244c16983270f42103c4118ebb04da07e410089a10bba26b42db862ca1c725244d890c38d36430a86ec38907c5432e04b8286a18b0b841e5c66b0bad0f061e0801b0795430e38086f0a17f033c04c50bb8096110c85cc383078542d64a4883d136142b6168879105b9425e3f4882c9e5f06d42da4f2d8fba10e2795c5790aae167278fc565092a13324a4c9490c2e2682752c6311d493ace249850709993abe24a84d0936b0ccc19249499d663abc4a489b50d463c7c4cb84f922093b0631a884f0fe618aa757c9b50d463b0478f89971d5e26d4351910509de25ac794c3b31e4f124c2674f1f89063c7a792c2d1066a0bb278fc9b50d46252478f91049e471f64411862c870b1a242ee90eb00a20e141e14f1f9d5e13ac279896b0ad63c7624984cc9d6721043ce8eb29e330ee42ef4eaf81da23444898eaf1e2f1e7c78ad0f724513c4638386f09dfb3bf425b4eaf80e601d47574f0f83ae0dc23edc7f30fb53c261c984ca9e0f0ecc8754f058b8600a2780c57309953bfe2bc853e9dfb1fa442391049df301cc03b8e8f091e1fe4776c7e5096d3b8e33683269dc318d43164edd8d46441276cc2a906913b5e38486f09087210c25b865f22093b4e08084d09d9f170c2e080289d97126c2a64eb380e601d47594ec785823bb2747c5591d1d3b0e91c835483ab141c2da41c983aa072405c4ec189d6441275fc0fd09993af641187d89d7718d44d64eb98dba196c8824eb7909e0b4c8f983269d67244c757c8d11d5b0b4c1934ea98a421b02752c07700ea3a4a4dec9bd22093a863fc8e9d9086441274bc45f091202e2749c5bb0c593a3e24785409d0b0aa49114e8180ee114c3e74e7b802e081a047c575011e0cac93e4e718ace1542734c04d041939968f087c48e1b069c06c870c9cc31a741064e5d8ade064272cc03307d60f4472ac05f00c5163e2c7849b0a9536fe0418dbf038139460968116841f1a3c0f580290b82083a727c49b0ac616142a54e4b82fe1bc2723c40900d917d62f785f50d1d1c5e3d4818686d701d414a871686cb0dac1b286f09c8706040bf8dd49c7711741f14e39820615cc0c64e338926132a718c48f0a7538be208826a9c5b433c1704e25835e02e2710c5a903b10d8e1b186f09c3f018c70ed255010938660d881169c1f193c3784e0d81a63802704c13723f6005c0324e05835e0a8c1ad82f906853806020917a9bfb155c3ea4df9826e0b9a6f9c2a5059937ae14b91c69bcf0b346f1c0b70915377e2b886f09baf371c1664dd58ca61bc23e9c2a303661f4a6e8c1b31b693736284879989261e626e5c37b079d371e196828480df06bc0374dc3838202146dfd1e10ec536ee3ee84369b6f158436e4307860e0c043474db58562430a6d8c74d0e691ce601680bd0e7136b616983209b531e6c88583209b4f101c0354da3804e08326cfc7890f620d4a6cdc45d091509f613e86f09b0b0e041e14d65804e0f12079c83901e5314e25980f498771f3c8c64c2f83d6083a600c70f0f0d2fbe0218064973306bc8be4ad98f6e1b72547c3b121d5264686885d6931b0ec485090ea8cdf1c8c3374981819e111c04c492987020f1a47bc32d05051ce604187390489223e36e87b706a90e1e1c383850d1d217e3c9878690b7034409e91b090b3036424548578fbe20b242ac48f072a12d2429c6b9061121460168082801301dc004408780e2021a37ec6cd0df9028e02080a2909b01d4929441d80ee10722c1c4590b05212e36691dc908b01c492b483d8d36432a41dc69b21b914c6038853090731b4c8fa48358da6487a419c003217120c60268206905f1b3488e482981524522031c05300c518be367862e8c571b3c315462d8d9e18b2314c6cf0c51189e36786268a7f1b4429f453b8da214ea2ebc6950bad022e038808a848b01d4122415b80e6056a0afc07302bd0f4e02b83d287a3015c1e8408380e2020a20dc07708350f3e02b83ce87af015c1eb43d580ae0f5210bc055042d106603b8418810b01c4042408980e20222170c69905c10b7e34c82de85c71a6417144b98d2e12e225ec697097912ee34b84ba896f1a5c25b42dd8d320b72124c07504911be636686f886431b4c19045418da2150229ec6d10a790c9e3698326864b1b4c19243238da60c8a25ac69709691bee36686fa8dff1b3437f424780ea091a1b6c69b06d9206642288388f2f21143cb4751908a1d42409c8451031202642988088ef7214c3bd47ef907a1fba3a6c83d0e991f3e42592988f73212c3e747b78f72) (ReplayFast.packedGroup 6 0x4b8e3e183cea5c3399404252df8d660c3493b52dd81de12f2880c6b1220139661bd8e589803300416e52dba3fa0b7296cc6b10d814b5e382836ca0f70cac0ec504da0f6411c2f3904ca0f717ac2f4907aa5ab0cd441792d386a64b463db8866a1e30cb48784f61845a3d827a7cf4b045a3d3a967c22f046e401a966c5690de13cfe79f822f1fd54b2e8e09228a593445425a52c78b7e180a7f1c6ed1fc507de344868d03ed4b162b48190a5830dec1f383cea57f00fc06480669b4f01146d352bda1a60f8a95dc0ab0152192a2a2c54522691f5e0f7821c8837106c32188070fad4ae629b815e842f0a4c10b52b78ace107c2c752b58fb2208c31352b38fe61e1a958c153064527f64fe860913f54abe31d8436a55b124c955c6b90d1d436e38590daa553010403550c58732431425c86690cda175c8fe82dea18b1f9c3f5881b0f224312953c65f0cc2472a952c1a522b512b633484ad0bad4a8e0c6818b008e026294ec5bf21d51f7e3ef881ca1731774875805121714a6e3ec87dd08754a6635c84e8a52b155c2bc853aa5270cb404b8282a5230e9c1db80288483005c120528f8c7207f415b826ea5130cd41aa52878d3247a21f5cf73206e0fac81c5283a05640ec3129040a4ff16fc93ec3dd0c0549e635792778e0a1b0a93ac7d524e743dc16e527180f201ec0e78186a4d71b3c48c52698d5a16f484c52618aba1a5c92dc2d5066e231292bc7090ca949561308fdca39b18cc8e652538e0a493635886c2a48701fc03d92358ad2153a918c01f043948be2b48416a45b45742ce52278aea122a912c5112179488e3f484b4a43f20442d0495b8c76256a90ec69f1dad486616f92098f22212488248ab8c6622aa903c079002a01f400f820d0509481603c807d0505480e28d84caa3fb206c3c648e78652239a8fcc2d105bd4776195807900f647728fbc0ed031d3ace2b58eb2a3eb07ec8f4d0cf0f35479e42087890f3547960fd81fd119d47762b781d70319210e2ae869309de20b43ea87e91085256e31a895aa3b7104c31351d5882614ea8e8c4f1239f123c25b511780fe01ec2b29116a39b16ec11f84130c59472e25b91c985be47063c887ea9c7301e400e801500f638e40c35117892a154287cc1cf063143b603c807d0509414e00a801f040d3f8e73082849d7b208c3d048f18b7e1a3a476c28511d7005400f820c91d33af431448e780f201f492d48e1911618d446a48c58da646c2449c6a71125218e87c886291270bb48828723109110d61699106882f01fc03d839d893615421a1c02d00c64954298408f91260074056811700f201ec8e088e1073a023c20b86e70dd210d2047c39d0d2600740568117221e224c05880af00f201ec19783430656073c04788e5030e063407685550ad2231447488ed11ce23ac24784ef096e1fa47f188f0918b1a4c77e88c51182232c464848f09de12dc3f488d51fc71b4c319882c9dfb1a9c16a82df1deb217c1764ad992ae13bc4a8490b92ca13bc4bc4417882e0cac8764435831a10540c7441780fe0044349910f0da601e403e890b082e0cb4141828511ca0ad40fc8ad91dea3f8c8338ee50de20d4c2aa85750f6242a43c484350f36230277ac92709de24ba472c07900f615bc0e8818c882f242c88788e5082e249c27784f3125e120c49144178d4e0b5403c807d00f60cc420b90531fc60bb40da87950f2e061c3c487b301da0d4c16f82571115239688788e909de13cc476848311c92b6656c84ef124e0cc44744ad9925e0cc4476490b80fa01ec7fe9059063e41a220bc6a705aa0cc488b439d803a02b408b88e12382224c057839d0dd20cb41958343082d238603c807b026604b40c3441780fa42f4479893b115e0cc4829823f13750e7600e80ad022e470488788930da602bc03f807900f60e740da81cf082a105c1a1818f0dce15542ba90bd12be23cc4b8893b0d2e0cc47f1906706aa10d456c439d803a02b408b91c1221e046403c807b030e0634076812d02561b9c2aa85750ad242f44af898b12e22364247807f00f201f4914878f0fd212ec1ca839d1376104c7f28f8d20ae08fc4224893803a02b408b807900f64704449812d082a238448e90bd0dce1ba40c648e1803a02b408b8893082a03b4887890711c201e403d86a71dea06342aa85690ade242c486848f09de3bf277ac893116e238435382d101da0cac16f88fb0f0e1e4c17683351241224e00e80ad022e470488789070d2e238403c807d00f6061c20b81d1121a15748e486e9065a224c85e891d09de420c7f390591dea210412f8808a39301e403d818f0dce15d42b4890312161b448e490bd123947262ae869700fe01e427790831fce41c442084351011470603c807b025e04d40c351bf9032218a8dec329058e0dda776ceed0fa946ee84b84b4a3731ac428c87050d8946de15381ed043d46d6150914ca367012c04c42678d321e24404826705c544f636686350c7e44f28d8c635047e213c8f98320a34f07cc0fa868ea3470cb485f519f81ae0d9c166519d88a60dfc2f683d687ab17b41ea5195884e4a142b38ecaa32701dc22887cea31b0a640cf91c6a313033413a8098a30b1aa437d518181ae45ee0d280b897df03445f751778086019a42ec85d107d45d62dd85d69cab39541e7516f86261b128b6c537083145860268102a2bf))))) (q (q (q (ReplayFast.packedGroup 6 0x1584685545180a20f1aa27c6a527ed513631f86a90df1512e247870ea89315642ae8b589a0715642b0855d1a05511e2ac855d1ab5511607792a6a88718d455254418d021a2c2fe52758d3249d225ed1c9097950fe30085c717c512ae36786970c4e209c41190f710321f6425582dea87b13bc5b3543b8bc217741de8f04a87347f417154378d9a1a8c9fb54358f6e4922a19c5b7286307e42ee542f8a3220f2889d1130ca950b686e84e8a857186c58c54298d1643aa8ddc49b253123c635c88f08e1f1a5c8dd44a98b761b3c34b82d10d56504c3c6878710361c3c2548e36a84f0804a12d2ef2105508e924911d05c550860da8356a83f2e0431f8b78a83b1ad41ee84e8a80b5014595541ba6524fea3efc4390fbe175aa0cc5270d81505e27793f6a82b0804a09c2d105b94c2e98586dca8231f64411940aa81f07e497e540d84020b8aa04c63128114ca6013801b2651502e2de863f0c4d29c631a863314e142b632a82a11a33036c1664aeba15a1b72561caeb0c7218dc5614aeb95d618ec68c54098c6a18cc55f5329871e0e0c9945407a3fa0b82a01c81d103e1e443f4940305c14da627792a7a54e4da2a02c63f1649500e33684baa80318cc3188d1aa7ff0e3c2e453fd895a12d29fdc45b084d4fe63c787910fd21b7433284baa7ef1a644de5097a12e12f29d4d3a916fd4fd61c48463084d4bbe16892eea56b1b3c2dd863125694fce2df93f18d6a1a3a302c60522094fbe03f9081099613341c193ed81f200a29f5c47125093b4e2b883bb1da53a763cf86a31d394fa619489ac9e1313ac78453e78d261a545b953e586623b0a9f1c3351d854f8605a8116a7bf008c0128251016e4a129d7c0b3016a4eba9eed13523ed4f6e15493d983560d229ebc7f722514f5606a80689d5b054c75653d3804a006c08153d18c7e35729e7d161226a063a9e6c2d105c111f623e80b8a79703bc16f53c989d21a2499a46bd81de1af2749c6311d254f1e18e8e72a78b19b416e53c38d560cd437d53c1838a02e29dfc0ed02a6063a9dec38f25094eee35a84e8a77313cc66a53b7a21636b29dac6d3086b1a6421a50ffa1fe3a3a9d9c7e910394ec623382ab275d07d60fa81e70bb94ebe128802725093a8635184ef1d424e729d6d10d0df54eae1d8929ca7530cd45825369a20a21043c487e326d14e9e33684b6a74b16fc9d053a3a12e12ea9d0c6af0bf94e7e87b82e28c0b1814420539d891e4a529cdc49f0d1d4e6627481090a594e5e2478e8f0fc212d29cac05104194e4e6bf85791ad54e4600d820ca71f19c4378538d89de12f29c5c2c5050d26b634d89aca71302cc0ec53879d5a442c3cd485d90ba4412317c5bd0c7e18ba9c2c333189d4e0e3c891f89d873b0c8415381a1ee0b7a9bfc6930d2e2d529bec1a101714dee0fc82e29e471b3c7915379866620e29bbc4ed09de33929bac4ed09de33ba9b9c3991c6d4dc625e91c105c54dbe1ff8600a6db310c31f8c48a6d7484437d5369896e19b416f4eb78da63ada9b3c6cd26bf1a8c4de534d89da13bc59c533d8d9a1b3c5bf532589de13c44f95315836a4c9220dc4530835444635591109b7f02fc6df436b83360daa8c6c05523191dae061876a8147035405152b98c624d326dac0791b694ab606f931480270154009507987e241e28e8c55923a1480e0ce92b8a37b1a7c95649b183a226c21eac45707a9460615191809dff155c77f484d852a213220ec4530839160e0cf8582908b00b442251758ad6480a77cc1ad267938f638491bc9c6f18c48ba4e35866a20ba714c5591df114c605e8530905303344144e2780e61b5403b8e3721c238d403a8e2924be389c9468e3d0d0619ec9af4545835a1512912c703244922ae31d88aaa4d71b4c93551b9862246e29b2c5091c654d8e03980751d594d8623682ab01714d7e2f6860711014d7636687d8a6b71b34368898ea6b31a6436987d8a6af08041364e55a5321052005c2a1044500160118017041900060028001001639529aac1e504414d4e3458602a6a30dec1e9534f8366164a10bc1df042d4d361cd9174a69715ac26653498d6e16fc2fe53479a960e6c690454581d615126dac0c91b694d1609c8409257d4d0e24a854ca6831a3c1c3933f8b8e00a23bfc1ed0efd4cf623285470b254cee07291faa673035c0ec82cd266f15bc1968f109ca3038417a8e50a66b1ad42fe533385a24262998c57503214cbe2b984d0a65b156424784b4a6571be48459104a2bb45742d05329840e177a993c57508954c960768186a64706640e05321887a42ac98fcf1f07854c4e2b9931281eb129407a531d8dd6064298dc3f71e1916be2d585ae802701d40ef8012a63300d405f8084a62f15cc78e5315806a03d26d8c035017e36c2989c49309a14c4635a86028b5f16bc378530f8aea13421b4c7e309710d8e1b48362a61b0cb497b530b8f220b8a83cc3f707f241e2984c493132d4c1e9459305844e1cca8e7c559239d48269049228a60715c4719530190821f8c25e52ff8d62144438190faa5fb16fc2ee52fb9d021c9a302c78905c51806302867d0c014be62b88f1ca5ef1a7437852f58d461be2979c147098e14b2978c333225d10661bf8418a5df21043c482dca5db07fc3cd52eb8e1243ca6d8c0851b6203d22cec55d0b394ba6380924ca5cf155c37e52e58e4e) (ReplayFast.packedGroup 6 0x1564aad55c786261b0aae2c0150206533aae1d1c1265957062b790c2aa6f54dc42755bf8d5e5062aded5bd0ab2156c67f55bd9a66158468455bb873232eaadcc573099956de3848372a8ab2024a2a55b189fa28fa9fbc2d12b624fdaa03c201280e38da3aec0df0eb956d638490f506ed56c627595b1099951fe34a947eab67156c68855b181da441aad7c6b50d1e4cfe2e2933eab5718e4ad5559b8d2a566aad6c9f11e13443c5a9485d8d462172600c2010c721a54600848d04021a9c16882dd0f1a1e4440d88490bae3c2488252dba5b638daad5c69504021f54abcc81321ee0b8c16e80ed0cd655e426855a98a123c72254c4a915d5569e3bd87b0ab4b12742e293f0ab4718e43188af6ab4315e4526559f8376223aacec4ef0aba1a54a7e85d52945566e10094fcab330e6c95c93b32659565e3dc8730ab2b470425d559381da5612ac8c7012af930061688c00a88f511c69f558f80fe02e2ac6c0ed2b1715ccac253cb85a24f2aac4c55d0aae34d2ac3c153031556162858f1cab0707fc53e509583f60adc84a55818e021abcabfc30f0d8555f6358850b21f54e9e27880ef0faa441c3f293a6aaf71574077930aaaf30e4c2eb55778aba519aabace35221a504aab9c0fd0a4a1332ab8c5bb0c5155be34c86fd2adb1984883539f84024e7c136556b861e1b12ab4c26d0f02207aab3c55d0aae34b25a5c55d0aae2d2aab2c6d10d9e357aab1c0d10321558688d955fa23a0b7a23ec12d0266062a237c46f08f947f68fe85d6aabb443c4f8555b8732528aa88c0ef2a2155660dd89d4aaaf034403654098a561b02561d40915854346367869721a24ae2796cf2d0ff555560c59553831a55460238102aa9f03bc9b847d7855e1f5aaa6c0ef0979552e8758051040d5526882908b0df5551e27d8cc8aa8b02d4245554389ea2cc2aa0c1bb13a154fe3499366a7af155c9eb853aa86b06eca1a86dcaa7b1c041b6553b88ca10a2a9cd1790f8954de3fa853caa6b06ec9165533872a13b488a932caa631fe43f2932caa5f19b4a57552d8096063a8e4c0ef23924742a95c569218554a61ca870eaa4f4a44875552580a2450e8a183c2aa470adc96a552183ca180aa8fc57521852cf62af855d1679547636686cf1b29546e40488610dfd546624d868eaa2f1194213550d8b7e5432a8ac0ef23a149f635a927caa27421499a551185a2441aa87c4f7288954361ee9334a9ff06ec1ab4d039a0653faa85c48f082654262768395096a10dc3f3c7dd0fcd541e8779104a9ab535431d8633159d535667e8635157529c653894d514f1541655c860f15e9423e247908eaa07006401383c2aa030e5467654ffa9fe157c2ab8cf4a9ff33dc2ad8d2a91e31a744784cb19962157c66054a98d9e52a2a7eceb90f220b743338661137953eea7d86330c6a2af2a7dcd110c762b8aa7ac61129e953e667b86331a7553aea7594dca9ef13bc27984f7144953d630d8cc4a9e7170c10354f1a1c213a2a77c04d031d53b62ba801b01260ef49f554eb89e213d466e54e99a7e13e466554e785a21a9c17554e58aba15646ac54dfa9be3202a71c5590c6a528aa70c2b706a54d369a68b3916d613b45aa534da9c24d3427c8b2ca9c32cc42798b4ca9bf13e462f4c8d8aba156464654dd94aa28b42768a44a71b15749c653978ab24e5aa6dc5571a65536635186a70d4a2faa94dc0812535535e5bf857916bd1f1e2b980fd0f8e46cc0c754d58c762d12a69c55f0aae2cfaa68c0a5015a076471c54cf80f601e40c754cd83b20632883c699220d4f869f084288197062c0c780cb03b13ae64248eb8a997157c2ab8bb8a7d74fac22554c9853e092aa63c391005153163c8855f0db9530e1dc94c18706109a957c6a32431349e42b92ae95f32be43198635158d2be657c863b1a4d52fe84e8cbca97b13f427c94bba21e28baa5cd1270df152de34c855f26cd52d627e84f9221e28aaa59d4b30c6618d456254b395ee18ec69245238ae603f429184d2a963074c1b952d3a5a61beaa57c1fb05b9525e2b98493292d4dee076937aa95b0abc30154ab82a615029cfd39f0ef952a636686d11ad9529e04091f6a94b07eca0953f78d4e4fdaa51c6d128955286404949f8f620d5aa4ec55d0aae34c2a4dc26105c54e061c1842a8cb74e0432d86672431341e2af85571a0d523e31c948ea8ff0804a3f54998a161d52a4bc50b0995525638086490c020a8432a5493a926156c2ab8d12a92735642af8d08a9232f5c64983351add523e1008aeaa91b1adc2e3868ea91735842ab8d74a9132d042ad8b58a90f018409353818d264e02a40d4810aae157c685548597b6155c5e854838d2626f2a40cd150ab6356a638cc7118e6156c6464c718aae157c6384b8f971e4412a3fc7d528eb43dc40982e128ea175aa3ec04f078951ee07691f8a7034fdc3ea8661270151e635186a51a4550e6a1c8e36a8ef1ad49a054438c62510aa3ac39301da1342a39c051009a1342575c69915d551c619a90a8a8df0adc854516b8c7e502c8b59184a8db34d42ad8d00a8d718cc3188cf8a8d3116c21454679592155c565546583f609aaa31c6490391508615a9420a8c3502c8b5944ca44718e4404481da4462072a2fc5590ac23412a2ec8070f95516e07784b6a8b315642ae8d56a8af13b41cc84b4a8ab2184a2654538ab2)) (q (ReplayFast.packedGroup 6 0xb729bfc69926fd5a7e14a875cad3b07ec810569b88fe42fa3aec31f0eb95a66158864aad2f1edca70569588d20f8ab49cbff0c1e2fcab48d643153959fe0d1818aac8f591c57d4091acfe0124048968f82c2081cb46c5c321d559aeb358ad0ad172d745b54f258d563c925f8cc5d06622fc29ccc67d0d124e6401456898366164c05b8348ad0f0ccc1aa5685a9c244743cd5683908221243c487b706a65a0c3cd82b715355a0e15b8a7c8123058434e832d01223c44b3ec68321d559e6b3d8028a1a7434c2454fa387d23e8a048c0972cfa59e42e18091011a058494e80792d0338ec33e8689005240cc9cc567f82c21782b3dc5692cf559f60b090eaa0e741cc37b9074acf7128c0b2967b2a2e1542b3dc5692bea1534213816521a559e60b096778b8243aa42fd41310be3c92b3ac1630a99535e3cd941f16f92d76a6b85790c7e2d72b39cba7175613bc5d956718c22186c63356338c222acab01d60d253107d6b19865482c3012c03c869d03ea4bf4b01856f0e0e2604196808d040609ec13e966f0caa46bc1d68649005202e40e480f902c159be85d80790d3a023413d827d0caa01bc008564ba952511c665964b19e159ae6448c311a9e2d54b34c23f2be10b6e35a94770c060c0c16d5603930259ac1dc81f525fa023410196032cd159b635b94eb0d1d59a624580b708ba18049a4821cac070234b344ba3ac062e8ab35c98103ea1ad42df804b012e02341e183810bfa59a6323848aaccf0ccc5c156658c363182b31c61b0c22303a602c02f00c52cae595879b180941b683a905920da41c41bf85e72cc3189420d565f999633c46768cdf167615743678635289e33cab2ecb57265a2d8ab2dc1fb270d447e19994e1223e0c92b2cc69906660b4c4625095ac8e34a46578b811ade1a6484a5657892a57d289ec4ed26ea44f4675560ba9be0cccac4960b188d595627c8c08aca71c3c25a86350fd62df462c87912ca307ec3cd558999120ccc6185447ab12511ab27c0a9014e0d22b26c3332279592e31a870eac932c5411f8b7cac8f365411f8c5c83eb07d44c056438c36590ab22cab72c87184c5795505aa0a2beab20c69329b226f2a75c2d729d526060258980ac7f0bd4347563d956e2b942768ad0952b2a5431f8a96ac77138426b868e93b7276c57d5639893657d2b1bcaaf29b958d6572857915b507d60fa90bb2987116ca61563388c2122ab17c6b907860e04b0684e8a9d70b64014503388be122a0fac1f504f6080c0468097065a1a74a75962f2c653e267c49033046e3de27c4c22d045e3e22b19d10f063a44fc24580b7043e3e0ab18c2af043d53ae34e832d03ea09ecb178203011a025c1c294eaac5f1c1c78886552c5744cc00854eb80960f0c1c090e72c5614b424580b508be53aab16d62d144213f4660562d89ee13bc51255498d465522b15d13f091602dc10f810f2c530c547c155e388da0cf4059864a8df31be437f86a918aa0ccc653532b8d464caa63ecc7d2bc632bab11c5c30bb907d6196913f0d3a588c0fa961f9e22484e18e815683eb587c2b9832d0d3a07d49098dd4ac4f06ec2af85a083eb025c046832d04fe07d46564ba398060cdc5d1554789f6299aa75d299022d5376a7594dd2a8e34f2656cde304a105860b0818a98fb32bc6028c7d193a32b434986d30abe18cc4de562586661e2c9088324ac47443cb0f56218abe166ab0fc04b012e50161e185c10bb94db6a028b26988b4db46225201a4023082b0ecc590c7e3152b0dc55d0abe3402a85c6332a1558660fa8250ac2f058407b81c5030d127e35c849f05b21a3ab0acca90c2631b25c3c6fb170e1be2b09c573210200a407c84ccac1713b460955e79a06579c64d507fa0fe33cc3098d92a0ff53d483f932d0c2235a283fc7eb0fd21e44423907f2c13186c59d5301a20a4c04a7a54e9ac165824a74560fac1e30c25c3d3c306662e242bc8b86ac231bfc8c28d670af235eab07cc23072a304ab06c10f0a594dae199936b06493ade34c8eb6a9bf537c6358c8909da326aa6fd4df09e613bc631560b99e6354c2768d82ac1313cc2778cdeabff32bc63684f31915579eaff95e6ac0f0ccc190400180ae0002b02c04f0205580e19a8333172158066188c3d1846311ca998c12abff324c2bc8c9a97eb2fe42ad8bf4abfb2f5c5e08bcd176654cc5f055fb815602d40ec55f980d2073403553c1839a4f027c1d5dd205a08bc7c14141831e45840c68141031d04ce184831d021604cc09695f7a26a061aafac5690a9557ce5f88bb50c1e2faa1c8c49d072157c63cd8333276d57be5f98bf917ea54cc5fb55ed83b2061a5c9d413172557aea8f90c30ad21092af4c21521d1579e63d8c93191254cc63553d78af24f5aaf2cb2116322c7c58d8b1d0af254caaf1c6a51951578610a8d7a9e2315bc78855df89461532aeec22d046e3dca9dcd3b91a69576e0468282a8db293c27a8cd4a8a7514ca3649db957213fc88789daaabb2cdc27f955c94cb33c427f910f14c9576659d84ff221e27d2557caaf09e613dc4e54aaf955e13fc4e74a43948613cc27b8a2a9487331c27f8a4298031a9c60055d798fe13cc6305537891e1564a9b55d58d6a17faae9ce1909d15746526855b1471573e2dd8626ab9b156c4de434b85460d2aae5c6cd0d9e3542ae4c33506a556ee1cd95baaab7) (q (ReplayFast.packedGroup 6 0x157c6374ee1866658da5c9c0a5015e0b3258bc4270b8242e2107d2ab2bf22a5402d92ab0c46004c10780db059a0a2422590b702de552c21791ff056a3b7442487b706a6572419996372c1a583c8364a7d86fe18942f6841a904b0594738420f841e209488286a50c3633b2412c20f081a4aac4208789104a2e4c0fc8a7d0f36315c3078c1494fb2c5c5bd8b7f14fa16f411f8ee0841f016c07d93292516437403f954b25560ad4009869d1dba21243db8357036a2e4c73d81e9087a43ac344867d2b920d4c1078333009a061c77c96032c6f18445c656158612583e087831c972710f42f04a9b962e2a6c0fd8b92aa974aacaa595f9a53a4bf42df83bd040e0794aefc6512ba9563e24d9476aa97016cb0a950580b63b744208789279f5a4cb48965128554aee34e8dd4a557016c1af4843831a064407180ed226a57d42bb8843152b541430d965e90871b3476e86a3265620fca7a90890f160ccc9008a95188a18ec42152978aee58e292ecc7d1dba21043c4818d0322038c07691352bea15dc995936d24525a4a925d4eb238548360b295dea3ff0a7c12651c389364aaa8c3c6f1249606322a7c33d0a9d45ce994842681f702dc07d4ffd8d7204ca7f7c23f0641188e37385730ade15d43118de71e334a74a9292fc9be70114afc4de783ea4aec32a4d59a96630c4b0794a318792f56a7a84ef09e6184466c47198166461a311c05b0ade15d41afc0db1bcd05be95d8df281f702ac166405b80261a74195870900b615bc0eb8f11031a06440b7920d252d016e384832b069e004c34e80fb0ae61bc436a835f04a60b1c414919905060814101801106e6497c128928d27be57e420690e1275e116c8e182890e8244d4379842d0eb6164c22b8e2723fe016c38c435f8e121a7419585730de21b540b781cf03a6071c036835f0de645cc008853588b64ca4942435f85864644311801082df1a7419586f10d0646c40b785de81f71c2419580130d3a2f5407d86f10daa0d7c1639199050600441b993af27be073c9e7435f82de073c0e3852d06be2fbc39e86f30a6a58dc12b8cad8d96290e0f3824e86bf1b5433d868505960b0c8c8801121c2563c23284e882df0cac0c681912c3e20c207dcbd50656004c2ba80fb03a605bc1638203195a0a0a0b7c0fb03a615d438481f501f6073c5ea816f02fa071c2ba85690aaa0d9c1af94a914860d3c6ac4a43ac6e5374a7b8a431e31356673d925d0a5a045c1728d5883d31a2c0f4954a9ab33ff482c8fef2d3e41a207dcbd50e120cac00980fb058e080c6ac828294871a4c0fc82b51486535411f90929e333c64614566f830e06a489a565d8352039408b4de38152378ab2ac1ab226903ee2ba8bd51cf659548b080fb040e009c2e183c321d559562b4857517aa004c0c396359cf644d4aa2c0a72a8939ee0118e7aac0301448754bd58e120cac009869d10522f5437886830bbe46c40e781d30a5a01b439e85350c3e58dc130825b0de61b2c161824ca36306340c8807b2c3e038c906804f002230fe1c1802897ab2f540e981cf0aea15a429685dd070a19f48598c3ea2e33c6460584f318513c6627796548123354c0488d8297ab004c78c92fd257615d42b487090bba17840fa85c121ce0b0c1e18bd50c953c6600987090aea15a42ee85e10caa170487380db09160f0c5eac0b5009e57da5dcc2151a7120a616382868f072ee43198bd4812336546798d292a1635ba009c0910e121a7419580130ae61bc436a86830f063c64a348011227e20a41ae815690530244384869d065615cc37880110d06177c0258f1922e238f44148098a2e30244384869d065615cc378913f00220d6c612d1730de51e0e04887090d3a0cac00985730de244fc3c181d7184a45c43ab8eb2a2e301243848e3d06ee081c0f2917126091e0e04887090d3a0cac00985730de244fc0ab8c2506b60d743c180490d0a15cc0b8961f09a2081c1dc808d03e93096384869d065615cc378917100211d76a598c250af2580437e86610d5246c46c840138122004c3ae85750bc2012ca0255c38e120b1c13f8d598fa20dca61fcd9b09d130965628adb15a258d4b50485595ca07ec5b5475d8e120cac89f869d0de21a0c0ab85df217600441ad875d0de51e0e3ab818a8ebb42ec23ed1730021004e048832b0d3a004c2b78f1108fa59f2122c6250489004e02480910e12004c23e85750786009c3ae820688fb1c24b37898080270244384832b227e1a74009818502e21bc40ab847d01c2458223ec32b08f9004e0488709227e004c2ba81610ebb023416381f48aff1e243f1857f0f3659745ab8b3b072a2d222bfcc33187e305442a8c24857b34f46898b6b19ba356462383952b861e6a009d26700921c24195834f0d3a1bc436a871302ae1b2c2bf803d0eba081c1298097058e51a437980110e660a2c8d6835d06fa19040c591eb22fe0af406e80130f051d762bf832b069e079432082932c3e062c23c81cf06ba0c6421682e50eb9587e01380230daa44d48bf80b521a74a2c008438d871a10920b0c049217d02460b08091227e1a7486980fd0306587a869c1611d6602420b0c1610bc25a3c101808d012e0124048857302c243ac34485c109a203e4869568f80925a3aafecb6115b630f4b348d6aa923579c6819491066a2f842bc95fcad4354cc55b471f8e3e) (ReplayFast.packedGroup 6 0x157c36991e88973210c57d420f8266016c34e820f253a4bf41c983b9077e07e473d81e9040e007c25c86578daa1254a3b44b98d9a12e4a5986f92bfa524c5358f051ab20ccc7fe85790f621ebc40490890cae1e2a535d4b314f62bdc5628a9926b2104c6dd44b98d9a3b7435188490f6e12e45358ffd0d262a5c4de8a8b951630d42ad8c1a952f18ec31a8c209517155c2af8c1894d73b7441f908910821e2453583330f3644bc53b857914e929ae54b8a8b14d62a4431994b689733b7442086930d9a31c425c8a951011083e09986230026083c1dc875d889601fc99493eb092a134476980f92d1a00a2107c6cd0266016c311820f0eba5914a5986f910aa2d7424a84d101da03f461f83331ffa1ec43d78789211248a45bc8b7d283e461261fcb151846284434c855f28692d7642a94b30d9a524c54383331ffa1ec43d788092112195c34c961116ba1e2a543c6cd18b22c546118c3d0d3207ec20991f68ebb04cc02d8edd107e422461f92ab2a0a506cb2b8577265644bc19986930d9a3112107c6cd0266016c3118393150e5914a5986f91fa6125410783331ffa1ec43d7879d2112530cb2b85510aee054c3ae485590aa35623aec3230cc21e2a107cc47162a308c3ae86990abe1034404820f2cad3f4ea5986cd29263c141998ffd0f621ebc40490890cae1a6437d968b0f153c1662c8c47184630f4209875c950f04cc1df83ad0d9a016c31186931dba20fc8448a87187e445c24a96570aa215dc0b2932b225e00a42e18f0506664aac622d201188a18ec2af935e9e0b4cac76e88410f124db4b4994310f3530fe76e88490f6e30fc9558ffd2cc5349e12a8dac98f31ba41af8de6987f1a4c63892ab26ce2a5631d863518f12a1ea6181328ebb2c5461186990c76157c69346f99652300c5558c9b18f61be434c879b0c76531225cc8410f122a1a255c23b1b590af635a939a841f15dc894413382664dfca8e820f1b2a2e0457d8d531b06317431a855d23e9083e15e81332a3a016c009869d09564a7497e8393077a07e473d81e9040e59ac00f875d041e12e23aeca9915ca2aac53d833305a620e42ae9371187e1c7a255c2bd0266547402d8623002659143ae85e1089607e420684aa8ebb54749bf83930eba215437c8a950aba3f4c33696528ebb0eac1de83932a3a4dfc34e966b097212ac827840d1ab21d742ae85d9040e594c00f848d2bea15dc15b92d524963c1431a8bec89574dfcb3584ab1ab215748fb8b1516f259345be51f7a3ee18d442787d50fe643dca05879b18a947de62c83332d092a560fd8b548ebb4dfcb35904f1ab215743ae9653091a19b473882dd02a62c54b248a94a09f32ac5948c03193618d43cd855d219d3f4e0fd8b1516fa0ccc462475d8f221e2436e87b10eba0cbca704d59988e2dacb348d7e8ebb18d45be8c592be20ccc12f8fd2895732ac5948ca7180618d416986a90b7a18fc25546f983f62ca225cd66b29ca594c24795fd19250af6099951d00b64dfca598d150dba1e0415e8caf17022becb2382b728c90af6099951d00b652cc9bf8d150faa43dc40488611e3212e41c2904f0bc207e415e95f50aee1be4a6b961c857b34549bf95e71ab257f415e83330eb9413e1c284b900b604cc78c8623002654942ee85c10786013c82795f506be379c22f88590dd20642827d51d29664dfc68a88090f62579c6ac96451ffb0ccca704f05a6fe1b743c087d521ee59ac135870f278a592268acd151a7a157c67f4d158aba15846894c3f82a64c5242bc55d2a1210dc33288569613413c92a9020952b4e1c88f8b288a6b029405694cc8567586c69f85611a29050603f8c3e8267188c009869d026614d494e92fd1e320e4c1de8e7b03d20acc8a0884302822c24246849b15292c26103801f1cf651da54ac61b2c95050637180110e7a45fc0a048438c362ae229ac133152912e629a93292a2e12e2099c69d02664a7497e85bf1e320ef473d81e9040e007c0f282b32baa18f4aa4832f00221ad4a3b84e50c050ace97e8f19253a0ef4103801f03d239ec34e8535041f1b54ac7413380b63b7441f90890d46083c311801302662c242bb932b0f1618f419786550dd2117c78288430902112c1de8ffd1486081c00f81e5056602e4386816303193ff622583ab0bba1a242a8841702ca50ea421c3852a8a2164421925c9e0b01fc99495171df210f40c785e121d6013473d8f04961304ccb1c820f026612e4311920d2486016c76e88410f124ca486e841f279e50ec521849b2c062c2431e84811ff92c2676e883f211255249e18ee089730e14a0d95f482671a8c107805b0c46004c29a930108e204ccb448593035a069c00895e327ba0632099c6230026083c29a86a32602112c1c9805b1dba21043f194f5265a11c485b9141075653b441f90892732177473d81e9040e0794099863d2d322c24b324133a9ea3b7442087e30caa1ba4b1496030d72123409984b92caa47da9ccc6890b86580c0479398a7bb1ba432a5301841e188c0098de71a061ba4aa293010bc243ac73d85c3226a53bc10353018726439c9ee9300a557590cb19524b8daa492a7fed24309363b2cb018163068a4d5415980b8970f0ccc191447d88fa1bca551ca9f0aba2a8a595c18d24b2063a584cffd170d2a6e5958a9b06621e6c5844a87950e1e6c536506d8aba)))) (q (q (ReplayFast.packedGroup 6 0xa0c03e820507562fe6084802897eb016c099857f15ea2d7634e87430aea0cb453281571ba92c2638381d11e2239740c691870daa03dcb2a8a6b816a215621480108aff2154099832d00261a742bf870703a2144c2da858d230d15fe009805b026621541968add040608140fc8a6b21d617045ae82830e8646d4532810f068a2b1c2bf8a1d882e59e22bfcd030afe2c2450e4b5d80fa0944054968094d7004c0998855065a2b74101869d0bb242e454382830e8646d49828dd490ab29ac02d856f0ad21554099832d00262bd40fc8205040615fc50e8a9b05921d0c8da885502660b2487585c11b3640cc9cc4855870a21541a28ac716130cd47704af582660cb40098addac461f1a563d035045e3e2a2bfd4e90afe210488294790d4a41fca8094f495370a0c543cde304a129ae02d8a65821e0c5250ed4df2bca3b7442087890f362fec5fc85792bdd276e14282870bbe0b042e1825090ab40ccb174843969a4cb45ac47c7850a0a1c16082508c4703f40e8851f0b6a061c2a284cc8c1f54c49ce41338c1e4a743e392fd00a204cc311805b00261a7473d820703d2007c57a84eb10862b723e3c60f253a4bf42df813300b601440fc9525040e079423f934d29be53a44ed960b2cd658f43e384ed10a9276e9a694df29d2575435191710c7a1dee19993ad0f351a8627e8cf68c1f183c23f86a100b61dec6948afb0c762b1a3bdc69d0c1e1c1c09984eb0c4629ac02d8a870d43183c23f805b0c1e04cc275862300261a743bd8a9b28361a8424a8f1f02e61542350c05b02661dec34e860f0026188c2758a9b0d4205ec78e46a180b604cc350877b0026188c275860f0d3a2a6c3719309143a2994aec89db09d60eb41df8b5d063a2fd411f8c190b861764127961317262c2260cceb301da48a43c391f320fa57cc2ee81e923792fd660a84ff14252d7607e934b093259ba50ecc6d09fe443c50e477b80b61a8430787070266188caff8c212836393c57c869309d6514c40487b10ef615dc2da81b503a20d5c15b8aae8ef74ee434994f509e6123ca5f8cf08d43183c23f869d0026016c311813309d6183c3508a9b0e0e59c4955966309122d742da81d102f601b426983bf0ef52d761998577225e5a5c433477b89d606d40e8817b2d0e0c749a587b10d121dec3c485dd03f2081c3cd81e514e25574aee8b1f847e09aa54ec5771e5e0d5254dcf1110861a144cb46a18d3a183c383813309d6188c3508a6b8daa3c440b6c58502da1eba350c6a10c1e04cc275801321d60e142f0867d0b82170c73d8207009a38ec27490b30b1a57da350c60f15361a820b6c16d0b691ebe2c28eca8d435494307813300b6004c35092ab0f5e53d4b3184f709e60ccc32b89e28f5f439c0e8966f009e5012350c6cd0d26575c54e8a950d421f54b31942b0df343dcb2846a18ab2156c637460f826613ac311860f0df253a41dc86a109a6360c67980fd2a8d1be6307813309d6188c37c805b0c4604cc30787af29be4d34b05963d0f8e215427681fb2cd51f1e32b8c128f5f13ac5ea86f9877238ca307c1330c1e53a44ed8a6b0d4352f430d8cde8c1f016c09984eb0c46183c350891329be2f54b1e8b1f10a91a8630786d50d9a016c09984eb0d3a1f1ca5986f92c8a215458f9117092a3c7c1d683bf2c2603f42e18c3f06663ff42ee94c30f5e07acb2b90890d4215dc3c54b1fa69a4dfc68a960b137a44f461847c78c1e016c0998bd5222e0eb41df87c709d62d723e3c4eb1e3e03f4035831d0bba081c0f2835f1f05183e02d813309d6188c3e38e330c1d1f1e3e3805b18f11f1e02d81330c46004c30783bf075a13ac3e3807b163e2d762e196128f8f13ac0c6818f0f8e130cafd83e321aa395258fd6350bb9210e34291b1099a37cc92c81568c1f537c5ea8b5d2c8904ce099847f0c1e4bf494e80510b7e1a7409986230026549473d820703d2007c0f2884315eb1b8c56ec49328ed210e788867b235e46c4a3185fe8c1f04cc23f81331086308457c805b28362b1c727860e958f32bc57d8b8118ba591c15b81fb1c5e5942307cac70c1e582456e855b15e9183e691860f19792bd66b4860f19a92b763498c18958f1a4c5638af515ba1a94ae64a87a9662a1cb22484380b604cca0d8843296659147278a86963708fcb288aa7a56618a2543caa7150e0ccc32b8b6116f22d1c5be841322d52a1e61e8c230ab62a1a553c6cd19562ca46538c0318f6324c11f86990c7e104c2ad8ec09087016c099870728364aac7278edd10921edc4218edd10821e243498a9526ce2fd4b288b1f0ab62c6a54eca9d0c1e2a9a54dd41b1c9d26f619986569087598c1999549247a0d4a3aec2d3170d195e0fd9684897309541a9420f8a2616142da413380b604cc25c929d041e4bf40fc83bf07721a7473d81e9040e007c32b875d212a2bea3aecaf90d265204a7e96088973083c0998623002612e43ae8c2115f2210c6228afa90872be442189bd092a134487585e1020253ca25cc20f1842016c0998623077212e457c8a9b188b360c5c08d2918ba1a640fd855f23d12a6e1dc8c7d15f20efc1d6869d137a1b5488b8495298615440b280290b8617740fc81eb0d42441442096830f121ae454d4c218da61b3c62d49bd8d2652a4a4089bd0d4a2dec60cc1fb29f929ae6c18b811a52317434c81fb0c76) (q (ReplayFast.packedGroup 6 0x7ec0fe8b7294d329a458181fb150929a60ff81fd14d148c691880b885ff088c10f82ff03dd4e662b5870b036a3acc26385b5010206c42c2916527170cac0c653899f4a14dc7d0536d8e5a1fc42815369805a018a9b3c45b29814d2e00b934aa6bf0b5419153598d9a55ba7e3c07500e63f1a9a5c0250789391e06a8e46a687010c875820ca66703440d181d8854f06c485841ed83da0a9c10e532ba2a2010c0548064a65359fc06553278082040a988cd711a8213bc6c353018706545a321d45d0c854aee15782229e333c64959cac50c22185c30d8ac1157e2ab4905c3dd0d6a16fc94e920b25f93c66ac8953d1e31482e1db920b0c053c6655686130c322b0478c8abea56317141ef8602a5571a242a68551071e545a8dfd1bf0f15274e36a952a939f119421248039006274c27789cea51b2b4457284f113b1200e27e84f7159515f62be815b2336200a840d08109950ce618581cf067149a619482c72b6d497686694f090bf1aac42f48638d56218c4175259a802362c92ac6371a49463e386845d09d1440e0d2918e84e74a349d882730cee1bac2a642738c9e0aac23393b104a2093401382732206109a563c02f01be030c0ad8ac700c5492e22a92c0a487113c1bf83ce9c3f0fd42198e1e8e9716640cc876a86c300bc3a5435986c20d64378523b86f60f9c259839e8b4b102406a85a5206547d68fa87b0a44715949a1520d8aba4da2900d2d5046655d2886d10d245147de16a92b09d7f15cc75f51f58f3a45ae1698322a27b15cc87950d580260f125c7c55d09de2e3a85ac709058e195284bc709058e48ea84ac72b00c541fe1d9929ca0f3469c12850718bf258c282cc097264d413e31895ce9fcf15ccab94fd38c6255c26dac1b31b6926c638189b08f5f158c3d74fa38ad24832610c6cd1841244e2b289129e5f1a649f346c58d661c0c18786c49e0b438400846d78d324cca133c6cf24d100ee01d83ed06f6175425983a284cb3c1436b826504ce527a782c8090faa1ec487b949b06ad3b8634a92228b37166c85a878a9d831a5c84b4e33858a0afc05c4e2f8ab61f526f9c04100cd1b1629486c49bcf013c1e14dbb81b2485a6acd55f2d0d348e2bc882e99ef02349c54cb5808a01aa29ac07b00f214d2658c07900fe112a63ec07b00fe154263cd0791f463e6a17dc2fb0d1d31c603d8079014a02b4af64c5b87c2191c99a4c45855e195261fc0c901312fe6a69948897eb17041d690ea97ab15642b0895496bb50142f04b2b8ab2528a584cc670c7e31a243dc87b09f213f4439487b90f613fc4a24adda3220042563d19b0e5117de2fb868e95370cac0eb8e5c950f123c25d4a1d8aee16d24edc1b3069104ce658855d0ac232d2048c45b0915016e35b8602802704cc009809100b60cb41dc89db04060814993807f150d016e048857302660cb402d80130d3a28744ed8205158e2a6c7888b0900d6055a563c573063a03f40c8814d09a52a6e0998013065a28744ed820300b6024439c8205150f15cc84084d101f259dc0144a1d812215cc099832d00261a741d68a1d1e221b548d8923314cb10ac0084a1d80b604cc19680910e72004c2b983ad070a0efc01480f9158d1ce62b994cf01fa53421c2c5c304061772075d25f05b617fa048c133065a004c04892fd0b7e080c075828305b6497caea42db8c920942075c091253a0b6c1d5857525fa04cc02d80130d3a1d0c1c280eb063a055c50e43858aea0cb46ea91b124660042075d2fd0e860cb403f8a9b25fa080c102832d062a2cac01494eb2c2e03ac76391af11e10b6e099809125fa080c10285bf253a016c34e83850e7201ac18e815721ce0f0c1c0802105b51ce6048813325fa080c196805b00261a7439c8b09150e0a0c3a18a651537055c95d4739812216fc94e813325fa08141e1838104060cb4009856f15364c446ce865126910246099832d00b6004c34e8091063a1ce42ba8add040a2bd403581571e22080c1968b5d143b15d419692ba8e73016c048831d02660cb4009869d143a2b74102820315ea01ac0ab8f110de257ec39c8b5d850609440549388962f068489a473982660cb434e820500d6055c7888253002609c48da864f162e1ce257ac191031a038c8b047398a5a2bd439c4a1d80b6024418e8133065a004c2b7852d17ea0814101806b153646d450e8af597aa537250ed03d045e3e3a39cd05920e240f47f38f8f20ea0a4c0ef86250e710246009813301222fd410182050aea0cb450e828300fa094405b8af5264e43ac2e093bd0052059407b818e95eb04cc009832d143a0a0c0488bf5040601f41028575075600a407b8ac781ca063a50ec0910026016c0998b5d17e9024634e801302660cb450e8b0901220a1c14181e7150d2876048856f0aff1b9c6f340918afe04cc196805b00261a7457a8bf90bc208141018743236a2c2487585c1021e287468a8ac701212fe62bf805b0aaa15a42b78bf90e8646d4048810f158d306603d818697f3178457ac133065a1a748738af5040a080c3a191b502824c146ea857f02660cb434e8af5236a1d0c10190e7040a05049828f111a2a016c1c282c90ad20244819962f158f0c541a29491158d2fc65f88cae97eb0cb456e457f82660cb40098af5040a080c5fa828300fa15fc87585c117f115fe2bf8af50266080c009832d17ea) (ReplayFast.packedGroup 6 0x236411c876f0f121e6c48e464fa5fa09e447393490c9e16fc02d86b70d3a02c405780ad00421b0c18782f721a6252699c8e38917701e403e92fd11ee414a3b6cf7d0bd63dba295cf870bd63dc210bc217011d0ce63409352842f085c19c833d8d66029400a806900ca14ac8914339842e269c052801500fa007c03289bb06720cf449d88e70616247410588af03fa15b611f9020867b02bc056834f06910ce64dd89a700f201f448e8339127623ac19e8281115e0adc0fe823f203d0cf605780a500f2007c166832d0f8d0ce648e80a5002a01944d388e7115e18e48f288d905a60ce415a8b1f0efa43dc17080ed24e1085e0478217015e02b419e89b3136e245496f834912660ccc0578015003e087c1068f7504523d9219ec08f042e0cf42f5860d015e02b400f89a71356244496f834912620ccc10f8f748a033d847ae44e3815e02c43254217842e22ec19e80b1015e02b403c8021002a138c26d876d0b26375c2ca898b0ada11fc4a484a509963c741e2875707ca42cc2808f3b1eae4e641a4450180fe14043f687c324863e324a4c971134e0cf401080150792257c205839b129e0fb47cd456d8ada15ac7a389ba8edb02c4052807f0042005403d91170f5e39c41e4840b0915085e45d807f00fa01ec10b8f451efe3e0429b876c842f22ec05780ad042e0d3403f82f91f19085e45d833d042e1db605780ad069a01fc03d86b705f20c1402d86890aa625244c5421786fe113c2f180af015a01ec1eb87cb0eda0d341728305042e3d0c29b8f7891773d7c45d808e9baf02c405692ff0b2523ee357894891771abc4a492df015a029400a801f061e08346eb8f691176244443888b711f618640ff88ff2b7e24340ec81bb1e9122ee00a801f041a01f403d833312623d0445d4f69802a007c106807d00f626ac49088dd1e8307fc7a04dd7802a007c106807d00f23d9405780a50466375c7c24f5f91b2269c00a807d003e01ec48e820d03fe3d947a0cf41063e3d7a7a3c971134e01fc010801512be0f241cd84131f310cf67b489bb00fe3e844d3833d08fe120c4af8f47129e0e5c7cb4f6980f2005403e801f27124b7c1068f691b8e2e4c1198f86a71302bc00f821d1eee0054a564f47804200544af83c90826445c4c5433d934e1c5405880ad00fe008400a807b1e8e0cf42c98567222e257c1e4897107363e5a7a3c07b1e8e01fc9c49235131552b6114820d1ed152a614291e3050d355e20f85870a95341e68395b31aad528e19991f52d0d518e34e9462a93f0b9c1bb549b881a413aa44d48916a952462358166a0e30794838548987362d1aa40d1df0bfd51e65b281fd14ed368e0288da3078d51de0ff81fb15bd518e13d8208a8a719ac16e536da6da018a72bc7c30fd9017e02f92429c83075c2da47ada3c24c623b4c7ad0ed129f672b8e631c8a390453e8e5aa4631a7434d869f1cbb335c9bb8cc29b3301144944a538d3a1a7c4944a418d3a290424184f709de0bbc3048a5094831a7434f848309621824ad88d36896334e427e8a40894f27cc1008a5a85df13bc27b8a52839b13ac0e684b312d10736275896909620bbc30686170c3207342538d990ce219d41ee85fd0cee13a423681b10c92121ca314d998d36179652f80ef16f1129e4b4860d0c2e18640e6869b08ea121c23d84a716f234840ff86370d362de4348951d23d23152253c6750ce20f742fe8603021e043425341cd81da19d433886e50d362ce44a78ceb01de28b42f281c5039a366499a86550bfe0f848ef4d998c9236ea2f2c6eb0dda1a6c0c8913f02a2043c08683150dca033c2f283e10d5b43d405c866f8c9219522f2c6750ce219dc27485fd0c06117c253c64924610bbe275896901da1a74376869b0d3e0bbc1f284f509e613b41fc8a5b1aea074472e913f08fe0f046e242ef89d625a425380ed0dd61a7433a86710dda1a6c33b945316e633944d380ef14b651dc27481b1021e0bbc2fe860308da0abca3180cf27820642177c69b0d3a2dcc5f282d10dca1a446c392bb042a1ab47518d9905de179433754778d361a7437283dd1b0e043c95d8be5042a42dc74f545389d625a4277861109ee514c27384eb28f20f74a3b54798dd61a743728a2719ae07442da545389d603b4375869d0cea19c4376867709d206c4a298a2719ae3384087858b0bfa180c0e881910c92033c91854538cee19c427584e9036219d4243845f28c6514ca3bc69d0d361a7c2419310a8c703b437586ed299e02e24b4c69d0cea19c434d869f0cee51e44b48d450c22186c6a08cc328c651daa3cc6750ce21a6c34f86770c1a185c30c8d4b12e233241ee94778bfa13a40d8846d0c92519624380b8a8c71a7434f8cc307ba350291dc03d24750c9e169823f064d4aee95d800b0ca9517636990a8a2131a7c19691089b530b4c6d45453a95a17f26b2c0191ac94f169e28f1ca8630f742fe542b8ae20ee4265541f89360e32a0dc1e51cd1502e34f86d50aca1bc297ac57925e950163778282a10315cc8404c3f807e30fa9f3d0d3070600429e7ceb30ad6141c9e2c04f09954ef619b82d50641419634b869913cd32a603e82ab1b752ffe83285eb20692e7e6548bff066e2e7a9dcc2ab04a148ae83e833124554b469688233045240b2968d023045a406a944d2d125114eb6381851d21f54e6e00d8068950b))) (q (ReplayFast.packedGroup 6 0x3c649d588988cb7000c1998617135510d603f807b0eda196c3b780ed0006232421a81f905c61e3c3f4889f11d64a74445489f92ca03b40108393271a25e423f84831bcd10d6001843500064bf4445c61112fd1dbe32d80fd0145196e917865a8edb15a41ce465b8006196c23d861b1285196e051910f0502255419e88c90146000c34981d11216196c4b881f929fa18cc4c2465b8006242c1408693113e14d4acd94fd12f607e497e926b289e25fa21ac61712f5028e051807900f6061c3b684350cb6000c35d869300fe007400a807d11921dbc71c81030da2222c19588b711aa238411f87d9104622fc46788ab1182104c18e9056917f23540018615239a22be45f847b118121fe84190fd20f9196e47b88c9133a155c23f88ca886b028c21a865b11ee11ec241895690f711fc4b3465b886a028c03c807b0cb621ac457894290d7156c2ab893f08fe251232dc4350146000c35d8021003a005430a833d02061db432d89570926141c86a89968cb711fc45589950aae25ea21acbd5014601e403d81870ede03b4935843510d621c416991070c7214d4455887e886b000c051865b24d601e403d818701da1dbc27e84ff086a21ec48688a308f60b4c4ad9106886b49ac23f84830a6a10d447f4d5980f201ec2b9938a8cb7028c03c807b030e2f5432d88ab0146000c076876f1ab1196e051800300f201ec0c3876f01da196c48882d3255e26aa32dc6151b3e18e432d4d9f8006226423d8d598a6a196a5eac0a300f2007400a807b0206061a453c3b3114e45d2455c571077232c2051d22f036a000c34980ad014a22ac0ec87090656028c6ac895724d62f54465886d119213f4916857911b9356600e85751ab257125eac8ab014648bc5ea89579b3e255c2ab89549b3f156c2af89789ab31a7c052807f002a11ec37880671831028e05680a51156076419588e700fe007429a85752b8a533c90e80a31833004456e8c2497ab02b405288ab03b2239c00f8015040e22a493580030d262f548f2861723d224425ead26b25fa000c349861103f647a448a48a98006185c30888a525fa22a24cec8c90ab623024b8c07900fa371a455c8ab0006120c30d80030c2e251a4a8c20725f922ae00186bb0b3f120c009453592b622ac78c428197aa25942ad895084cb4a2471a4003803a0a0429a800304ca262c88b859f0ad20cacae248f780f201ec457c1870edb445c00e80150205167e88b80ad014a007400a81d902060cf603c8c1884cb14d41408003123a26742ab86d1110e01e403d88d90d320b4c2cf81871c721dbc076832b115e24ec0dd956104ca0cf22cfc0ad014a000c14081d911ce1db429a81b511b214d414088af0c6a1a644ce85570da227142bc859e8edb14d44dd46c787664d92001d10f0a6a0a04001807f00f61b1c3b6857724691db629a89bb00060a04363854f0ace1db22a7c6d5016202b403f807b0a9d1db64ce89c50d9a25c42ae869712be18cc3b683dd28aa26ca3b6c0a51b351b1e4dd899d138a25c434b898b0af2123c363909d12bd1b1e4b8848f0af215d465886c707f613b44a746c78aba32c41c992c88a6b000c010801d002a007c29a953d257914d614080a5002a02b43b686af0d8e076403c807b030e007429a883d0a16040a29ac6e70dd214d2363c51921f61b1c37386e911ee533a4a4c22f046e3faa47bc07900f604fc0c64281a5fe0a0445791dd08fe257c4dd891d047e23dc4c58413123a24ec05780ad00fe01f44e283490666416a47bc07b0f5d0a0623f895f137601ec47387af138a24ec319898b0ab62474199828091771a5495a477d843a17fa19ec07900fa01ec7e2831f1fa10a0646c86d30d3201e403e945d23d20ad40fc8280842f0b4c6ac4003842e000c05780ad067a1a6c3b6808f0d6622ec3be92050e021b0c18789488efb023c3b680a5015e0b3411a8237002a007c103877d05fa408a45dc08f0d661db437486c3065a0bf43bec0af014a005400f82cd040e14aa3b6d2df011d14ae1178237046a406219ec91d0a56239c10b89bb046a08dc19e452b842e247411a8237127623643cd87890f6249144e2433d915e18d458f877d21ee1e6c46c4239a38a490a10bc0af003e08e419e821f042e22ec9688079002a01f400f88f7040d085e10b808f04720cf46cf89b30c26253c48e89bb24d6007c057821f0d3a01f43b6852b08f608fc116895f115e190431988e71bad367e05692df0d661c044be90fb061e47c403c801d002a007c03d81870ede20c408184c70bc1193e2f58fa6867b08e404782170d3a02bc05680a500fe007c10f864f25be1acc19e87010d860b34982830f26721dbe1968e388c9f247479d82b50472193c49d80af11b21dbc4d9801f043e01ec7a190391ff208a418f8d9f0f353d0e2f385eb1e8319448204f3b8472193c10b80a5015e0b344d98613129e26ec367801f043e1a7403f88bb260a11ec4af86331baf236434c807900fa0cb47888739050a34544d3c1f923d122ee0528079002a01ec45d476f847226cc00f80af043e029403c801500fa01ec3b6876f1177430470081868edf40ac2f590548c9f08e44d989bb003e02bc10f808f014a005403e88e7123a22bc11f876d00ca0c2c457801500fa007c103969d11b108e610b8015003e4bf4103821725fa07e404785bf00b622ec15a82130c9e) (q (ReplayFast.packedGroup 6 0x27404f8651002a3a340ed828507b311744ff88af0e1a46040d08e830a963a2473c929f1c450a1673e86511d1a39fc1bd91470bce1f2c403870d0c8a3a2437b91031cf1076e03c869d0d3e111c1e0817908060fec23a8e131d0e4f0408f88e4810f0b041638087018602f471f92411bc1042e422869b02324f1a043c0530cea19c416082c704a6194400a815d021638fc7298e63248209c40198de11156391414b80871cbe076c23d83ff27f617f472d91b5086629f20edc0330d361a7c0ed842f08fe14c4296873502324252043c6511cc60a5c6f08e531b2e005434d869f0d220b1c15a84eb010e076c23f94df246225a42e884af2941076e9fd8e5b0866189465c40878ca2398c129847b08ea4fec4768e5b0326114c21980868217057400a86510cea19c416082c704a6076c2f185ff0bfa1174476828508f60f641ff810b1cfa3c4c9208121108a37ea085c19300a600cc085827504f639ac7468e87052e22bc0908e8325f6018a085c69b083607946ce8e61009a4fec085831d11a63bcc7778df502361c460198e1e8837094c7438de502422112142c285022a3672142ce7d050a04540f642859d1a1a74376869f050a39ac14b88af1d060df43128ce3198e0e6c20d41db802a1944029869d0d360b043be91b5043e46dc746802703b639ac3888e3b1cfe179c47f47118ca23a3414b807504a611ec23a93fb11da3a0c0c9862508a61c423bec0150ca20b0416388f7248209c4455877d1c76237634e869b11ba23fe675861719c11df6328801502ba23dc13882c705824904455847b08ea109c47681930efa08bc758477d8efa08bc74f8de91d223a9c14b837d086659823bec05311ba17a41ff8eab1bd23a44753812126d20a5c97d415d8ca21a7433a86710d3e0b043be83c107f617f40ae821f272a23de1178e6682bb1a7434f801902b923b634e86ed05923b1c8f1807911d9239633a86710bfa1a6c18e8efb1de63bac52085e714bd1df600a82c704a610bc23d8447119609c46f2802d0a621cd4395877c820b0414163869b02120c7434e8005046a39ca470c1a323e1234e34d831d1c3522fe0e68e1a820b0b2400b88d3058e22fc160801700d2007423a81050171237646e85e90bd63c8246eceb10bce3a8a469c2c70592005c45f8107119104fe0a6813f119f373c0e68da491931a6c18a8dbc917f019445b477d8d36018c08c8235278d005600a877d117e3c341f683f11e2623046e248bf8efa0b1c00a88bf07ca1a7434d869f05920f048a08471088e232418e88cb0216478a465c69d0dda1a7c14288ab28a1232677583f11b7922fe34d83151dd63ba41f891411b791df600a83e50cea19c434d82c1058e194445f83151dd2294c85b80190ef922fe1608003022a27fa00ac3f70d360b1c1f488bf062a3bac00a8dbc917f0fcc1f488bf1b923c6c460c1391c8d22fe00182c1058e00544ff810b116f1a6c18e8dbc915f11049fa48ab804e006c7f1401585820f941648069002a01b408689fe915322a411782291ec522a680d82351ee522964528f35045a3cca452c22f046e3f5a44bd2cf1e9d222e0f482088893033c224903290f708a41178f6c8edf1dbc800822f1e911dbe11a82291e95166e19b859a8edb164c2a780b88adb053c723452b9e7e25241168f3c8a0315b429585008ed312cc1f38a208e731754661465b866a599a2b6c233046a08a47b845358d6655fa21acebb26590aee069814f00d90a06022806882ab034c03640a3a1720f02001c87b000624540aa865b04a6005400f8950800715b40aa82530cb621ec00a801f000625444994003814a02bc2b6815504a60b3400180a30cb621ec21a86930c360adc14082bb129a11ec29a89c10666517215dc6d100fe01f431a823f0dba41443c08413163e503c3b441558006196c43d84350c36055448c88ff122a222c94e89030766248420989071d42120c48641558006186c2b6887b0cb610d40518155057618cc3b4876d0e7222ba3b4c94b08f6256239cd2fd03f21e6c3c888490d76004c19688e50e7211ec56c8edd12c10aee140807900f624dc4a689af25fa4a7446a81f907260ecc4e082d30f3625b4199878f091e1c7c3f493150975055632d80a3086a000c30d828110f61b443498155135e4bf44d388d482ab028c21a80030c360a042b6887b0cb61b4434980af015a0d240aa89b725fa07e48f488dc82ab028c21a80030c360a043688693109e47cc3fa880910c215b443d865b02321a8c45281550576123c3b488970ede104c19688e5252a24ba3b4c003014610d430d82810da21a4c404886100fe0ccca2e912f045a14dc833904505fa023a15dc6d10d26202443088410f6222ac199945d2d0e3b7489782bb0b32140c3b481c0914b229445488ab9266248c83f8926915301fc03d8333136a1bec3128ffe914b423c747876f066626d431286fa8adb028c473865b011e0c2c43d801500fa007c10392fd115226bc469891503f615b243dc611000521ae1fd90ea8cb7000c30b865a850314bc03c807b0ab2155c435828108f603f44ab81d1030d0a0643d8280913f005400f820d12e1196e051801500fa007c10689a30cb6239c45291e51222023c11f830b2041196e4988911119e005400f820d0cb6195c4b888a49133173c84c488b91fe4eac48a476f924a24cc9d589228edb) (ReplayFast.packedGroup 6 0x34f21ebc6d10d2e54da1eac68b0cfa0c221e8c2b122f50b3697582cc868f033402480990aea4bac920429388864e02128c0c704a1092619583728417110485f801b27f5077e0258140811b1dcc89a8569011900760f288be8017007400588e0803b3ecc0058f31045e08d47d78fad1f6a0bf46ce400b803a002c7e1800312220abc06a92168017002c2f185e71f76035447f400b801600767d7822d1249002e00e88810416077c7dd845722823ee41f4837b07a21f3406a805700060d1c7d58911236e3ec414b800b11ee1d1c48a88071f65002e0059355116d00760ef863d0006007430082490086079401485c52669092631e81df04921802128c291238d092610580d50006244440388b68417077c7dd91411f720fa44918fbf08ae0dec1e887c9100a03541a38fab12423f040cc85990b021bdc7db8e091f69077e22e8003003a077c7d9822d04663ebc7d6804303ca00a41c0838b2685077e001891101a6477c7d7840111a5057e09d811709ae1384b1f413787e2451a074c199232502ee06d892e803b007405d8fb305423ebc2f6822f1e6102ee470801d0152005c09b401d803a3edc4578faf045a3ecc7028fb4803b03947d480dd004603a405d91a9003a11b4233815f1f8100764578faf003a2444116822f1f66232c798415f9f7a480c18f81de817703a40728fa9033601cc14988af1f5e015405d8c39003a244422688e5017102ee00e89110176485a074c0e51f5222bc7d7801d12223f0c07480bb0172117422f845b1f763f047de853702bd077e1288fb082bf4674485858281d33f0c0728fa9033622bc7d7805500e60a4c07488dd1872471c40291c50212057c7dd83d707aa3ee41f28cb507e23cc20afc0e51f52009400e891109ce3f042c1852f0a6e3ef471d846f0b6503a635a8fc301ca3ea40cd88af1f5e015403980e901ce0a4c06e8025002e008c6ed8dd90d1e16fc1288fb103be0c7c3ba884d0492094c3128fbd11ba30e48d4815f041614bc7d690cd03fa3f0437b8c5091bb116422b8fc109ce3eea3bac073052603743ba91d92352498c0af845708a614bc7dd90e11f7922be45788dc8bf717cc2fd868e91cb036c06a890691bb008c10e429385260a24011821d052623747e1829d11d923762308293051200740118911017209447d882951f6e239446e45f78be217da149cfaf05263ec4144802304a124be1529216924f030c0908062826b04d48f84245852e0912491c56d1f6924864908fb301aa07841198fac9243117c06a89110006477c4698fae922324447d789211e62248c492c5ed1f65248e488822d1f5d2486488822f1f5d246621e93f4922b031c0628fab068e3cc2488c0a701662444457821d003204de09b806492233cc405982351f5a3ed417e9150921b492c2c0890b900a1f22483cf31046e3eca403c47523bd0d1e40388af068d240e157949091ff10049cd90ae900f3ebc11488071f5923de0cb88ed860a3eda472c23501aa3cc2470c2371e6123767da91ad1f59234e06a81e104523eb2465c0d30171232603a8295238d22fe1c3914e916f3eb41198fb2915f0bf47da48ab827206da403c5391f69200e21e93668f97151c87045ed84523eb46fc8fb4826f04dc7da43d78bda0dec22b83d68efb3c5c8b5408d865a02340c84691a9c24474a574645a9ba58b4a7b84ff09f228f22c8c9d50a6318ec51a44dd8c6e2732257d3851945106e641833318550f665cf8c5706622faa1a1cbe7194a0cc462842c185822e7419b8bfc85830cd41998b8a850b2e7c19a8333171909d626e84d50d1d053e5d18bf0827f1644085413d90064a32085c5692ce9041601381f10bba0f2200ac2c7002a053c08288b71b5604fc00a8dbd020b04140a7869b058e04f418e8149021638440e68e5e827b053c726813d1de6052e0a58e4684e328d40edc0ef168504f645f8105829e041434f82c91c024c9c09e8e4c83270dec8a3415d917e3bca0a7c14f058e005445b810f1191053e16482c70572053c0c981371c360b1c16482b9029e064c09b815c83271a6c18e88d302bb0734779414f836a1bac37681390f520642085c69b029e0c7200ac2350029021e02883c8802b0574085827111561a7434f80151196014423d83c8802b1a7408588eb02ba021c16080150326076c3288e0b08b21c3470341db802a0b1c08280870216076c129884483270574085827111561a7447580870dd619dc16482c10326194413a8e0308b64fec942847b050a06840d3854c850b19d433889ff23be17f446e42758ca2382c13886751bda1a7447586710582189413a89ff0bfa46d446e847511d909d670586eb0cee06840d281a71bba15346fb8e070dee14dc6b64193858e0414043810b03b6094c05e81930685076e34d869f02320c748b088d3023e2384779419382ba042c13888ab0d3a23ac02982c1058e10bc0ed8ded1bf6194403a80331c164fec14b8e0306fa09d408c80630e4e1f0c3e79147032627fc6ff42758d360c746fa41db885e0574085827111561a6c163825327f6076c219884502320c7477441db83b61a6c18e8eee8217057416382531bca005408541db823221120aec1db04f609d47358079010e0b04328815d002a3a3414b83d91cfe115c14243d984f609d473580790dd619dc1ec41db84f609d47358079010e1bac33b82c1058e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c2710c55d28ad376619594b0963f18d458f41a7834e38826cbc0231bb133de1958cf682db15bc0b64419889e10625a9c3ff16a52f562b58d9692231c2c5ea45c58e1224422d1c6b50b8911262d18448826b068c09a4d578ac6355a711c0bd26d10dd616383749c3f04c49994e1b8d6a4ac2708c5091e51382e20481449c0f01c47e34e0589264f3a701c1a922c93806341867b286137d631c947e89531b3425448578d2e215a6f4c70122dd379634c94fc9bc318dc8684ddd8d263ae26edc69727f11f7e31b87de9bb3005cb3d4ba38dc646c2311c56f0c4505b6374816c973f18e49ab4b8d8c724e7a5bfc55d2a652df62b993ee96ef1b548e14829865220a25b8c5952aed2da62ac950a96bf0b5ca464b5388ba26aa5a2c3fb1b352cde0269120964f02fc0e04b1384f60d1a582c1432551214612b885095b357541f14a7980960e0c22183c494a706ac8ad4a4187fe16cc3d78d9a83270fa40c949f1833e1bdc96147b5820203e499f453b87024692218c82d16561ff4218853a89f3294c5b48a41164e1ed45be8b7f14f213e49f18b051626205408789f0902b5a1c91c896689f3294c5b48b7f102a15e45af849b0f6a2df46fa84eb09f213bc59b8b53283a15945bb86c70c122dc253ccad916e21ed453c4ad9968a2e7c5bb8ad9107e42245298b6914822c9c0dd89f1221e2d4c6f08b8d0fc61e745bf8df512d6043c58293a91a462d7c2b48ba292d71234344896a973f294c5b48a41164e06ec4f8910f16a637845c687e3168a1ed494e86b51bea004c1c983dd0a2e12d424684e8971b2d143da8b7d10822e7a5a2ca41164e294c5b481bb13e21ed46f48b7c95b31ed45be86a522091ed6380883d2afa2d4c5298b690f6a2d142af8dd90d3629045938b8d1bb62d7c2478515166e0e5425a87e3101a146456c85a0971b1ed45a2957d16a64cf434b8a5316d2157c5208b8d164d376e2b486d5214a29c246ad32d0af244523dac7b516e20db430c8b368f6b2c4c6ec8a5316d2290459388d5133a27c40dd8ddb16a615745bf833306aa487c3da4ddb87722fd487586890b864cbc76993ec8a4b1494ab54dd994a62da4a9e8b3709f613b4ad64ba38a9a47dc5894a798c2e2df2520ca4106561c245298b6914f22df45bf857916be1b542b492f71bb129e6520832b14a62da45bf8579174529065208b7d2372376c4f84a4194f229026cec6bb002529e66ce8de5267a1c246ee8a79168a26346ecc61716e129e65298b690d2629e431d871c9b3b294c5b48d9d166e54f46ec8b7c9bcb2dfc7008b7d1bba294c5b48de525be1aac5824e0196fe37745298b690d4637920f3c1e7277137fe163926f105137ee2b993649b3b294c5b484f909f636745be4df98d5e4e9496392fd055e45426fbc40f04dd37d62bb88149bdb0cac384940a9b3f0cb48614815902a27c44ce8b7d1bc2367c5298b691bd313bc7844de194a62da42ae8f089b3f37845938d9f16fd378640a89f114a62da45bf91b91bc22df26f2d0b50c7a52e240ac8151bb737745bf8a5316d2376c5be84fd1bc13776384832b1bb937868778edc9bbb294c5b4855d0aae2d4ca058b5e9bb74b7c5828b13066e29f616a8862902b294c5b48b2703762dfc6ed8701107a142c5a9859d14fa20526edcb2714a62da45bf8b7d09fa367e6cf885c9bb313bc27e95ac9baf0cb48654d9f86662c4a2cec1bb09e216726ced1b913e1365e28e84cc9adb1c2c19590e3117d315e28f8ebe98a303b4ac34c398d6a0f749e44bfd8ac254a25f8c3dd0d6a124c2744bd58ade39021e8c46107a12e8e4e98b5e9483290459b4a7d8f6e29f25cfcedd16fd2e760a987ae971b13ac28c915d15b306ec4f848e58d3e2392563d2392d0d29f6b438b1294831aec5204a5389062cdc97f8b7d1483004c30a8b70947b0ee494e48b786521c2445b49cd90a6045a0a4c14900d927063188639155126de34a8697198526be2b884ca935716c442c49a7882a16d206bc0d703b1268e07095d293431b54966499d8e0250ba4cbc04f098e439c081499585a60b824c2c34520d125fe815831f206925ee285912a92f31a5c776496d8da60b5441b4969a85e0db45004965866654fc76e885d1092165c4b2496789fa3b724b2c7b72d0d2586401965692b71a64abd4959a3ce3b724abc55d282d25562ae8699274d1c6e02b871a92a30f542ff494da1ea1c24124494b862a2526a178312928b040426394c6928702fc05e8f4c8fdf047462947ed82362b1a281c68b05b20b5ca9343c787621782050c023004e540ca1d83c6813f140c3f687ef0f861d941e780a1013e070249fc4550b320f3c72b8502926f302c0dd8bf292670cc419b8c6c886310c438e493187ea1d2c8c58926925f037c1b0492588a245b2491c18d008e062a490c6291d7a0c8248ac6370c663632488c3292815242e30b8ce6920f434c34745899a1218ec56d410b8b12042a47fc027049d1c6e0c984570e3505160a292a891ef010c03548ed8e0e4242472c7071341238634c90a891bb358c9e88d5e90f721ec7bd82352039234e1dd930e91970cb40c545c58b8a0f7c2fe44b188b6110421442ef85de12c245fc70b06563c3a45bc2c706dd22be249942a900f143478e48058cfa3c1a3bad0cf29491dce11f93bc8bdb0e4c0fc8e368b03185c6bb446f87524cba236d4e529b6) (ReplayFast.packedGroup 6 0x166410b4815902a3bf459849a7a21e289a392c899180e0b5432d820f09ee15cc353870714fa3acc2838b1901da1c944d34a7d8e0e0b542b98a7d09d63acc4d3857710c529f63839111158e15dc53e4c078cb6226410784f717e6301c605910f140224dc27e8ec2980f2fcc2b986a70e0e301c2758eb3161603b44d382d10e4b0b7c2bb87250f0d301e383857310ba15dc9f18a7d836a075227bcc1519ce31b427b8cdf14fa2ec627e94ba94fb15cc84193e5108206d40dd879d145e4d7c07e815311962ae4a138b3a89ef30547598b3b01da3a9a107c8990cb613dc107861714f92e560a985691d9529f66618fbd1125083e27b865b1132083c30b8a7c91270b544494a7d8ade1c1c3538cc318ca2ccc4998a2703a229f45ca84eb0b6a15dc7268e892aea4b54076815304c63d2c5584b958d4e420c729942524122104424815301da1e743db8f4b09722ac253ec707172a13ac2da857714f92e563538fb12906158423f8cb689ef196c44c820f181a30245f984f71f7e302c841855d10822e5458593e3286e48340da863701da42625cacfb11f8513de608856f0e0e2e5427584f7140207442da85770b0a11fc659884a972b1a9c7d894830ac211fc603420f8d4e3ec460a8ce7199631b410794e919be420c9f2855d108206d4a41879d1dc218dc9af8ab9197a054c36bc32d0b9f025c2ba818c841f1c1c59d820f0c6233c2107c6a7126628bc0e8856f1f62173c1078cd48b9f1a9c2478559250e173c36b493389ee3e5a44ccbb5175a2e0c5ca889912662eac40a8965a21e27e2499cbb5170622642b98b950e0e2bf4759850701da269c2bb8e4c91331a8c5ca89650ade2bf449981d117621a8c4998707041e2262499cba71f723e5c4fc489985a62e9c35186931f622ea4499848f11324a1a4b2d673175625945d8c6311761426e19b908923e620bc2bb909b26bd3bb62bc92e684cb099477685772137054c9115099a1e2301a84ac70b03ae09227dccba709ee27e26b6c1d723ba35b44884eb98aea3ee2499cba70ab22ea232dc65b172a196c4998bf28cb73ae4198865b1769422e8d3824ea0b70b743c688231f8b3f1485a50558b7618e43cf87a11026103c41185d7173e10cc316504f8d3e44f2822c55f197533863088ce0a0472eac2ab8ba89f7716ec6004fb79f6e3eec5585021a7720a0a24cc5731e3e133424c8b16a03f07ec0fe8b32962f2c5c0c750198ae63c7c26684d30932125c1e2901900962c5a80ecc130a8a20e280ccddb07893fe687894211bad15162a28b389fd70cb493d4c5783d64e52311d65d265115161008ab68a3f15cc3118c5701fa147c0e88f270b6a012c22385451ef93f8e1cd8a1e996715642b08cb29faf0b4c3488ab09f9718dc3188cb89f8f0d4c11d82b525253f1631e904e9f873b845444fc18656547a7dfd17118253ef69bb8cd69f7718d46714fb9865a025c82c818f081a52aa7dbc6390c622ad2608c63118213ed666495bb19c93ece1dd84ca9f631b4c3678c10962f2c5c0c84faf8da2426a1d4c3a9135d3eb68e093cc9f570dec1cf4e2f8c6e38ba7d4c7091bbd3e86385832b23ad3e6638491089f2f03bc9044f8d8c66476a757c5651d5d3e060a98e829eff14bc0ad44b9866212e483e4f7d8316468c0c34e2f8da238ba133c63504cd3de626396049bb7013ca9647d78fae361c30c8cea8faf184c3068ce48d1b1a2c34086870d1a180c3eb944091a3376c16f86670cda4e8a290c3b30a4243ec37388d09ee31b6c9b845258d6614921afc35f0ca93db62e181e50bb920de16987890f3650cc41b4f69808201a27b2cd73047e31027b0d47728f13d7e196827e9ebb01ec9be4f578e1616d279fc32d1e7d3d3e376931c9e9b01c403b8fca871b150c232838c9e931a5434b8d449e8b15ac26944a3a28207947a28f4903ca010c9aa821f020e08340578ecf26850e8e259803d0745128625184a09e9707442b788ca894312840144f49808608342df93429e8f497c1414f4580860194054914d228207947a285f126853d167a3932b008601940548f4522993d1e0218065015245348a081e50be64d0a7a2c1e5269208327a1c04904193cfe37490ac9e7b01f49b04ddf8d3e377a79dd08321164f0a79ac6cd15d53cce0fe958285f753ac17d4f299e52061a798c187032215a4b2a4f29a58a380a790c419241e490a74fce9f070a4a4278dc09727d52b165628d1b0c762bb2562c6390c6e2b12789d5a315da18d46c54f0f83f21e6a758c1531d612dfe2bc8b7e9e1b1aa42bc878a9e1343ec2758e909df73c2477d954316993c264f189eb09da279a77dc4fb09e22cb2777c50b115d3bb619891191d053aee27d94869d73196c60a4eb1a3ea0d52755c4eb1e3a1912753c33105aa0b7c3c387890f261ec491f4ea38b1616d274fce9f21d53a8630b861b18c93a7e76782050bc13a76039853708a208aa50ec1b514393a4696591ce8efb0cbc3be4e89a5e248443ae4e8386624d7a73ec1ff1905398e199911a9cbf50bcae346a189ee1a8272dc0650815395e69b86311a75394e74e875c958f2b1c76e4a7d866229f214ccc4b102a327a14ac299052a40aa726d10d25e139160fc937886870ccc42e42c185820d0a720c6810cf21a1c34690789c7f0cdc4174b27832a2c9a1e8c0d907a120560dd88148fdb06543f649318066)) (q (ReplayFast.packedGroup 6 0xc30083090c92121c71243438bde3f2c67143058ae61a243da84cc860709fc7a18282859f0b3c249869f060a1aec1a1863d0c8e242caa4832f021e0c741a483030bee434c0ab801b00d50d2616783430c7a0c1448586bb021e0c74aa4832f09261adc0018e1b06120f5419c84df0ae617ca1a1c10f0d760c7416785a309ca0d0c26d834886870b3c2d184e5068608642498003022600a42b98ed3020213440258f3f162e0644b2b95fb084d0d0e3008907022a044c1af42cf821e0b3c2bb8615060a3a8448586a310ba0d0c20d8bab18022ae41b48932859f242c3668615060a17c425a863d059e3a843518edd2a922104199841b0f122eac16e85d312ae185c62045d38ba6294225ac5f10c7a185418286bb109217e4b01848d093612d45d38ba9174a186c66a8cf119ce18c4ace44b59d423b74aa4884106661f8c20d8bab12a212d4a1b85d114a3186c60649518ab2157461a48498be2185418286bb021e016c296831d1dee3bcc5da45f18c2a1aecb0685f08ca7005438c45f1821e18541828ea10d760c742f889511dba41cc42487b72226194c240906100da08dc7c74951974e2ea45288ab91749241e26f86008c2b11fc08785f18c2e186c5138cb71986185459945ef9f9618cc65b430589d61aec6088893060a0d24324810f0d3e17c418e85ee8be317c408a830316ee48522f7c9db18d90d262f783488be71a7c26693c52552055cb3645ef8432168c2498003022600a49e28565054d0d262738600860b304444984930d3e13ac35b86bb0006043c08a84e9063a044c1f083df060a0d7c32485ef0692434cb36857327890c1635b8303060a17cc483435f87c2124c00195d5267e254405c93c50dce301c164857106bd25460548951180e3ecc6cd48938d76186c4494c11821e318c6084c6d8d6e0c24273833898c7192432380030912318a485c61b1215304635d831d1822086c001848908ee318e08a80b89823000c30083e1022a122403680b912a23e0a4b6c6a30aae25b2603c6e70ca918562b0950e8837106c30a8c089803280430a8a0a89cb3814283847f078a4c2202dc68909ca016a5dac5f52c052ec659b84d097572c2c30a8b1097532cec30a8b74974f35dc30a8cde974b332c30a8d4694a3297430a8a2e926729444998c40973b06cc05c436981de44143029219108217543368368971f03e459b49518d6e0a8c15289508d7b1e6c88e92448b0f24cc35e8c368847161c2a58d5708464fea563c21900b52ae62ae944494ff157c2ae8cf894fb1b3489d4a1d8d9a1b3c6c6489996ea259c4f6485f868202e224ec49d2b5d151615a832f212913dea3d8eb284cb0994384820f19ca1a545d98c1319e60cdc3558fb1065613dc66e854519de18c47768cd30daa426c6ef9045109d15166728b391f6233242ae885f156e151431c928690bf0b1c679833710be4a4c6eb823b03f236a242fcce51f6232ec31b81ff250d13de1328709041e339427b889910be269e28f8318913333cc6098b3917660cdc44c8b9d2039226636a81d724d24cdc33b810b069a0ac485a485f841e33246098b3919a6217c18b847f1f69217e1078cf319ca304c1328b3903ae15bc1958bb3066e03b40c58153203a49a4b2a8e85000a0dd218bc559091e56549144265841e0c5c66e8cf318d6304c5d98ce51672217c664889919a609940dd910f145922662bc81ff2ae9217e34a855d143a0cdc3558fb11dda213c37e8cd323e615dc2b48f811d950c5e1078b390e0e33cc6358c13068a2ecc6728695066e1aac7d8856f143a22642758815134e332428f83171dce44242a2885e9133083c6798ce51766304c19b8345143a1c1c44c851f062e141c8344a1d8c6233ba44cc20f199231ac6098bb319ca22644d3c56112cb11fc65d489996720b5434a8fb1109e2bac883951123e615140768a2d1d06054c7a54815911e287437e472587261a16283930889ef0cac2b781d71f4222fc71e90e5035611fc9c58923217d083e107832b0e1213dc40a872509d622644b28a7d09fa29fc4d38ab901fa3afc80c86851bbd2ae62b994b50b7618c419b84fd0d461a4c7d889e318023bb44e585c5144529fe8878a0094fb185c66b4965975613f44b248999762337a392c32b11321c9476e88410e123ec45d68bab14fa1b542e28ddf14fe2e942af8ee094fb2eac3518ba9204625b62bc9506913315cc3498fb1182a339c5da8cdf19e21a9c31885bb220a21044b6848d1676509c9fb8ab90aae171466a481589ee2054449c6171cb9205627b881511261c963928617222215dc19b8edd107e4224420879d19ae348c66685691d96054c8b58b329127339ca748b3b03fe509240ac4f7041e3ec45da8bad17062e9cb398bab1dba15744208815065e3b8453f9269036a073cb398edd108e20443518bab174e2e3c7958577175215a4b2e8eca902b2ed4b398edd10821e745d5885d0aee15e45d485691d96054c8b58afc89ef083c27b87090a3e3acc28380f91c322442289c507122113de10784f712161c9430b86931986144c27589110aee161423f8ccd196e457c6714513902a44442bb8513122120563538a2712662cca392c617181913de30b8bac841f196c44c820f09ee301c392881518c6443c50a84fd12ce444441f85792136318240ac893221e13ac2b98f1d01da205451289e31c9a) (q (ReplayFast.packedGroup 6 0x255c36e433b980e0cec1e88376977f1ad493f4b03a9061a9c00e861714d237945814af189de0f52560c61717cd287630b8a1c90ff18ec3198af08fcf347c43f8bbe88731f9c21c426785a21a4c133848d27ed21fe5608c7710fe307a55ad5db03e92ab661a8aad0c662ad261ac6350c7632e2608c55b19993006249957897e331042af8c1c976b1e1c3c990e89763126cad7420f9b3a083a5d5d42514e12ea611f870f0cd223a243fc23f10fd2e9e32383e10c01083e00e86bb0c36083a5b8cb7128ce156456a405ba36e016a554c049009a064254aca951e3218cc55446c78ae61b1a5c7d29125392dee78c855f0ab62b5254bc56f0e1643ca02dc21f054209fa00ec01d0906016a48ac017077e2a5c48a4ab999d218d45594a9797ea1a7400190eb0d121a0c33e8bb092b3174c00846b781f24cba352cb0f06662c82099cecf21d5007602d81330d3a000c55c801d07663c1c5fa86890d0619f45c7932e803b04cc02d847b003a11dc08782ef157207e400181131d3e30843028af92906377433086a50f220b745bd46058c0a54fc53894d512b203bc54b89c888ef1adc30884768d6f1adc2b086111a1d2e963088d7c8c0b1a8ca9f860514e12ae60998ab900b52dde00185e12c464a4255cc0030bc21774528c3b712c3044c76746b78c2234e21a3c6111a990076087813300b64a7435b92fd12c2000c28186bb003a16fc10d929d074e11d497e907f0d3a1c24243832b0c2a0d040e390d3049249a41a38e7b22c23ca200ec31d02ae007210dc6b70c92086c2ff496187fa128c9634957a9f613bca6a4933a9d646f248ac0030bc217741df8ece83d31a2c0f4490b91ee32d42f04907875643aa478c003112717841d5943a83d307a42ee48499c7a000c85a83d1116d1ed615082fe80b71aec0098132803b16fc35b869d000623c424f801d00b5147e383851e8f0b18cc209941088ef15742af8cfa86930e94b0942a78ac61bc2099c1330396120c15342998c2e0d24260861105310a9e1538133039611ec19c810f08ed1ab63088d5c88ef1ab430b83490982161c4b3855f108e20442d081bb08ed1ab630b834909fa13022f9c4890c2e1aec26095070b1f184498844898c2e29fc26044778c22327a1b4c01701310a9e15381330906072a19cc6170b1d0a9e00182a7026617ca153c2a70266072c19c92690b8a42cc2b98488867304cc0e58dcd021e185c2c785870692130427e855f06710d263088a56854f04cc08782ef03960a9c328847b06d249a419481b5038e32a41a48283004e05ac0c093fb073a340c30b858f0d463b7442388110b422d944998d3686d30bbc3848369049206d46108ac308ed17ce2f981ca8cdf158469b458f8c2236222c3c6111a2d0da617786bb05663b74420878906d2157c2ae90de898318446b844898a12124c9b295a9216e395223bc6932a7e45742c043699ec2185c5b2879b18810bee0e3832b0ad2058c4918099271504fe24d813e8497009c12542ef8c220bba167c1c706e10a9e92b82c30266000c48a81cb8c2e186c6704133821e0a9c09982cf08ee11fc24182fb1216072c351832b06d2161a23bc6b7059e0a9c09980030d3e15ac23f82fb06820cac3da90950ca237542fe93f500210bee24484770c290a9e09982cf0e121aec17d847b08e21204954861501660d0426088930a5a1cf41538209038e15d412482cd1b9e08d474342a786820a9a260c2cf05f611c4240861506821adc099870900061ed40e382491bda413c328801121c217f21b4d3d30ad2365c0b1955285f704541678c2102661c24001866f1216130417d93d311260da49fd849b0ad2152c2c78577206643d4356885c85f70b3c337813325521c2435b80030d3e124c19587b502021e1487a885904920ddc1788c2522920bea356c32f1bb104ce167813308e2120408a86158e12000c35642a7838e49a2099c2a7059e04cc241848908ee242c30a86a309062a6c1058e4f0b0f185c30d8a271666161c6614615800642d432480b90682072c9344133859e0a9c00189070c2a242c4499545026615dc22f885d10b22122099c2cf1842242c2608369112604cc8dd845d10b10da6351889306d1185616781150cdd04ce56183c10c2a44fc0678d9b2a7e31e409944c18e121302337c4750e12000c27290f50cdd241e15386bb000614b44838915822a1392483c21b0c924dba424c32f1299185619592c48bf317e437b8f91046a409a2fccf8b046a4092260c5f9058e0ca400c8dff019e07d2153d313054e0b3c3848cb5098210f4223832b209e306499844c5865237fa260c2cf054e242c2608eb308be15dc38480032a8a164c42c90f51e3e13ac42e832f0491130675982a7059e1c2435b80032a8a25842628f1d0dde130427483e121ea2164ada82f906e51316153934b1aca0b3c26285f913020cac58b45f9858e42d416d8348854f0a9c267c493099d0a9e2f8848308063c7c15345f386820cfc27245f18a122fc2267c509099d133634f868f0dc213322f7c69f0daa125434745d3a60a30922d1c3a52cd9139623a9464896b0ad418142cf821e0b3a20dc9151a390da6681836887ab185c6a34241802e090472d43699586520a19ccac32a7d0b3e167847506710d7e3d48dc686930cb418143398672086c1678003022a519219cc2cf07ba0ce435d831d0d6e) (ReplayFast.packedGroup 6 0x69e06c81a68f0700946cb46b78dc22e8a356c5c1120d1a9e0398f4c8d271a4c7a4446f892e11ba351c6e30f8d010600b86e30dc21b5401f8041162d12fe25f89448d1b1b3c47446058d9a46fa254c631095102360d5808c8be702c48c7457d833a15f22e8c39510ad028619495c28033006405045a1823e24ba082c0190209163e22a890c86c3047c1b045878da64a1a299d28b2bd5148e2b08de089fb013c1e444ef87320e5c51844c18daa105c5d844779b0215746a8441b95be1574566433996e20ce4a2c823f12a10ce619c823f07b3309c2ab8c28868f559c69b4339a93a34ea181cbef293d0bbe1c98eb885332efc842950c850b2d9c2ae8b50841f09ec89c411187ba0e142df9513177d03f6142811101fa083c23d84750532171485a8709209e51a41594299850a083c08886c709060a6419c42c187661782159d69900210a1600e820f05f604464f880fd041e007435d8003090e0b04107848301fa000c1598e9f003a1aec18a830302220bbc00e80fd070a0884328820f0d76007418a84752d3218447c18285081241a2088c00301fa083c23a82b31d3e0d1c0888ec6868f03f41598385003a083c0018e9f09061aec18a830304420d1c177c10905dd0d1e00e86bb062a083c1ec84091f050c0e2c783850d3a00742df886b0d1a421c9f842b3841e121c07e801d0d76000c15982c1a16a212418c81cf00de49a2159c20f08ea120c07e800305660b0476384c1003a536419c85f30af204fc30b86ac8583083c24182b308ee14cc181863d05810c0e1078483056611dc2608533003a11d407e832d180e536419c91050be615e44238577102216840da830303f22aa41068027084e58e430b88dd09dd0c0e00e86bb062a13f2159c01d041e0acc35a83dd18690ace10780fd05660cb429186b507ba0c0c2e3952086074ee418142c1803a0d141608a1d0d760c5410783472a92100c35190630d4e106a291c6bb003a0c5407e84fd865a09fc0f692d085670cb400e83dd056513be00e94d9220a20fc84484fd0a4613e42778f3b164618245924523907e422497784fd803a226443192f517a618245e844ef96c62d5c5a4959916e912663cd94131715106ea4185d108350f661a2903d20d241d42f48285850a0f62244c6790d190d1e00e82c113090ace99a86010b8e07b41814267a8be33e42ad8d2c8483325c2ae8c8281fb083c241820f01fa1b1c13389f115f20acc6108241003a0d1cb2043d18ae63c1c1d989150d121adc7674267841e120c1e8824105de03f41078267090e1c241e889f1003a090435d847706324aec30281f90bc20edc03288a887a327c4244826701fa09041e8820e84cf03f44f8801d048253641078477220a54fc133883f152a1f9c844879309dd12264f880fd0482083c00e847709120f461e881f902122dda1e8c4771842007430883d08913073c243832b29b2099ca9f94d514e22eac95381f901da17848d98f2884cf11d48b9910510821f8ca9f94d529f625aca83896d0aee57d43c140fd84820ce410784830912090414c820f0912161c2758799158615cc120801d00060cac0e980fd093221fc076896712ae00741338bf109fa2d94914852321361e1a27ec4fd0abe28d2133cac30d9a1a4c13387d516ca3c5462049678c12259c4eb84fd15c1259e3668967146e35e47dd8b66946f13f42af8a3692cf1b343498809291e21045b3896713dd0a6688782988b0f0904107847b1586130430b85870abe54fa4fec48f23a9218e00e88628cdf29fc3378d0c8913083c24182410a6611ec2448b02913300745f3860917d5099e3498ac30d9a202442084fd113228d452c89d50f0a099c2b28a4892af35c427e8a5690ff00744fe84fd10c72f743048bda89df0cd49e1863f0bd2539c27c43d189de0f44a1e8b5089df2f742778bc88fcf21fc3f34347974a13bc1a3458f8d06055c8a090ea8a67185c35d858e8983185c2604241803a083c12082fb8ae6443c17d45239516341c914878d0f0e208c8f98b7b0ee608fc19394cb290a3a4c2998bce89333c9c8d9849885f71ad41ee85090926268cad440fd865615cc29180fd039e46cc0c84241841e120c17d820f253a0e9c9d582410006340c6cb8c39252117e634e92ea87ab2cf45a6856116810bee1078483041e0f541ee8af109d6090400e86bb041211ec68182fb0bf2126c18a834505824eec81285771ec2218c1688b3c87ab083c24183d48bf317e45dd8561178921765ef855d179517e62af855d176d160664e855d19150f56120820f003a255c1a282c107aa007435d8209062a552442e90690c7a10242fc43d58b0215741ea495793e20bee001801d03a6090468182fb041e0f7423a832b0e12007435d800321ea02e43248601055a0dbc87c894c84830904241820e8d4700745604241848227c41078c2118c6255c90586a315e1318e4f8820f24162c0e6108ac316050906107920b048130e67b68bbe986b1944a1f85fc83a702a405380ab03a60d344a6424193e22b0c610820f04122c0c275801d090e30d41204af195e21602120c3dd0d6a0904ae98689210e180c00c81051cb530d623a8487021a18524f8c47b041d212e22c89f08d470b04351953f109618f42758577187127064e094431941307e31a8d8c8d471a4c351913b0583007430b82c087a3504c3c88693284a)))) (q (q (ReplayFast.packedGroup 6 0x2f8e03a8dea97072aa4103475f83fe087232dc21d150a07fc53d4227ab42299a10eca8515d906e660f8aee8283006c01393d5037208744ac801b004a009c20681410eb60fa4389421d8daa497c110915917c6087436585e3085a0044379845b01660abc03a840d28d247bc3a0875b08fe015c2c9884b0e7d06e600d93d502ae006c9ea80271bba19040dc8ddb170506e600d93d5004e377432086d50d0619ec6f08ba10ebe4c14113842d0d9643843ad865b063e180c2f582c7037208fc5594de180364f5411686f29bbb1b7c5f18c450439376e1098e1a97072e0c10a8c0e93474edc91443e385a20cd4ab043ad8926142c35894972b720eb41f189a29b5313646fc42df8f121f8c16f4b1b8c6a2c6a490c33712410b7e16f866d28b52a9e31a823f154e48a26cec2b71b2f07ec208cb1f0822594260acb3b0f3630526c6c7091745080e10282030051360e18986b3063925c64b880629b033d44117900a954b2a9411b822d1eed2a967c3822f206117de2fb8237045e40ba2fbcf85045a3dd217fc2af05fe17dc1798488907f015c03b844f238d038e0c8818d01c64c9a053c83f164607ec552406b8a2a01b403580a7002e045a6becacd03f62d3a6bbc05100961f1a6b8c6470c0d347e24793d6979b347c1f483f71ea91f6e5e6855d17c10ec61d88012887718dc1cd92b903f242d41ba88290c7a08ec0408fd30fb610ea3c2c55b0f0935961a280109abb07e42c34d578d3a42426a8c699261526be4ec823f142122be24989af072622bc6ba92f901da2dac0ff94391afd1ad61ee86b5134535362c285631ead09ae15b826a9a3f405c1f88f529a2f07b42804d118f52034c0364adf954a556456f44a7894e2762687d03908aa40fa4b5c63512d5128e03284a322960c22683ced9249e0a0a67ec11325210236046818699f7159c21e839c99bf170466f4cf9a2162652670c385005208144494cdf822600a265ec579222a473a65cccc90ac232ea65ac3b322e932ce31f8b6c993b16f43464c998d2e1a645964c8d964606ec4f64c8bac3e555263fcce70af233321d5c3ab077a53aa63cc069115131de6a7855d1afd256e100895a94df07fc0fe8a6e98db0cb44e94c6383fa07fc44c4a7583fe07f453a44ad8d2a0e642564c5183fa07fc4e343498a120ed41a44b3d8ae604046ed932e876b04041da932e8683360c2ae8d52859f0cac1a082ce95e335ec2af8d2095cf040457843bb8752584c1dd810109a520765b5855d16a9198e644855d193512b625686630cca20742eb48dd967a23745654ad395ce15745694beb991a2faa5abcb6d0aba2d5a61ccc870aba32625d8c23f17620c9a61ac0b3016a192a60bc56119010d261a4908097f71e243ce8a7e97e302fc6e14beb98fe155c640414d829a051c8784b4ba8922d2c5a64bdf888e1adc54b4bdd955e2cda5e5c70921412f2633d938e955f009c9c84a7fa45231448b541df9aca4d2c0ef427d84fa2bd23abc7572676062a25dc39b0975201651a8a3f072a289a277c4ef14fd125e2e58aae8753125c1d44521900a148240ac6cd10292ea634b8ba88f0b1b3c3c244bf81f212fa5dfc19d1d39212e14e884a8e370fa438d4bb184024152589d46316252eae2498e54934f269c7d04ba58322038cb2a459183fe161a2bdc57b0de50d36054834d06e514c6195824921f20dba26ec5910a6213725d1c32b1341255e1968956971702dc8984b7b86560c2c0e78376926718fc2de896a877f0efc1d6893296ef1a742ee86830de1210e5a68b4116620e5442140d381a60a1a383c6b90d1e0be400842a78e0e0a9a10fc70b054d07c60f88ecf015e087a2e4cc23082630f2010c01f004217225a8ca4d082628e25a4cd1b1ac2104c6c5426b84d6569ca704269ab4e09a259ec55f0aba2aea107c049041d13c66898cff09e228e2592c0db09152c362ba8f1a960727c47da49918d2a264257cc4af1b1d29ce5398d8a95e30ed47574ae18aba3102560cbfb0aba2fda55ec56118512abea009254952b47fc9ee4a8b95163e4c1f8907695170fdc1f48f9494ff28847f18a2694e7313c11f8aec94e3587462e470f8bd2179c82144ad8fb23b04387881b095918ee31d86370c722aea4f8c9f114e2351231dcacd0c7633e2538c3950732346a4f8c397073233fa298c6390a610a9e36a82a687c727c41f1434d814e0d32536c4331e4128de5118a2f0af22892518c19522ce11e22c5d3e1004a10aa24ec58d0b1643d215ec2bd093a00a250ecaaf15a213d44ec49f1816a45f24ebc5730aea0f0219dc709067526164c285e90bd641ba4c2d0390bce4102327c64f1eee179c7bd443f86ea4ee485a4091887e0242327c5e90c9d096e80d8fd904b640aa4b8c02f005a002a4b6c0d500d925ae11f868c92cf02dc8f649578daa15a497b49339d9e24ca4a2d149267e59b22dac7070b691f5e3eb85610aba3442334c66909750bbe8e7932d01da0bba497d13f1ee524562869302921b08546ae490792e23b1c95080b891d33a7c0094347868e559c2ac8d5491bb158455e489994e6157453b487f8abe305a431cb0d0aba2c3a42bc1ff2825214623d8012908f01b495f92a92ac520fe0ff81fd14d91f5e67e855f1a751a963528b6c8be702dc2f94711817a1c420e5c1cb0fad1f9e05e88508033007c00c410583ca04123ccc6e31e8d) (q (ReplayFast.packedGroup 6 0x1c1434d832b0111189e1e380190aaa4fa404b8627002222dc23d8471061a05049454627858e46621e3c8dd0aaa340c36a8d9f01fa345200cc0190c4e0f1a32ecd450aba35d2313c0fd0cc634541968555103a10643a28340883330c42ae8c4687b34eac00943c7803203f4174cad10aba2b920fbcb970aba2e6a0f3d06d182e31ca0f0c1e1157a306a0f0c55d10fd06f619b8335158104ce6eb81e72525006634d85550e0200640448d9f0daa04cc0b2c95107b104ce2aa8d9f0daa2d2c2aa8d9f0daa511c5f5833304b2340a044c9a116e1006619680190836269c31e89b311322dc4976878d104604cc0a9849b011104ce19688991546006420d89b325da1e1c8f9875d15a502265b885550aa2526c52f4019934e0cb446e8b711546155401b808903f2178497e83c70bba0ef400c96310d1231f44498165087a07da044c32d16e2237452f863d136622642aa86db0f361e3441180890bba1a242db8c7d0c4e224c2068824811326cc19686e3111639ec44c879b0f121ec43c6882316e2237452f863d085e14bc38085550db611ec240865103c206f4451865d0c4e1034548820702663b3c0f28981107a2294552841905d21cec04480c1017e0d5a0dec8dd090211ec0f0865111321e6c3c487b10f1a208c5b88a5f0c7a14bc38085550db6157444e81bd0c4e197632e877b15a506f64458e7b085e1034548820702663b3c0f28981114a20f4552841905d21cec04480c1037a0d5a41ec69b04ea20f2548c093077a112a52fcae30aba2b3a4d3c32d134e106c9ee82b51366226455188dd16e215542a78ad30d7a07e42f088931463059467d49a793660cb45518ad3134e0ad49ee49a7934e22624d9c32d151a157454849a798c61af2491c6b30d361b5494e85bf07565462468cb1d0aba2c82250c6af21f507de73881f70941214ea758852914f10f42e9c0110ba646b40ab48559462176a0e2c69d012e071442a90a70d061adc87548558dbe1d4a0e1c5750386152a3a9c575065a430c42841c58d5a1d4c0e28ce08ea715d4196869d00fe481456e8dd4838b1d4c3568851038a0aac04b8575065a03dc0c781651a0e2c34855801121851d4e15580970aea0cb442890c313a648cc3568011250a11fcafd4669812e20a2155c2ab058e4a4a155d619055642d2092c12518a9163634c888f11c21b740da82b50f2243c49bd8dd6824b04946c9425d8d321b4c36e87a50b0e07e44708dad056a08ec7af425984b203b491487870f1247cc3d88fc71b5909662ba8097065a43c40c781b51d6104965bc81250f361e443c48258824b0494653833304ba36b43d2879d04b31ec412c858d1af509760fc825d056a08ec12a8f5f15e509760928ca706660d4c3db8699024a329c19986d306a61af43d881f90f121e749148dad01da08ec33486dd04ba2bcc7f587528cd308ec0fc86691fd62bcc11f8d908cd334845788561124509660928ca70d320ccc36992452236297c8878d4b0aba1b7412c95f104c62bcc19686690ea737746904259824a329c92282b504760964579832d0cd209fc7878d210da62de434c87910b1a2bc46ee86dc8e8b0ccc04b86690f621e243ce9229277e45aa334d687248a06d415a85cf1bae054c72245e58cbe3bb22cfc69711a116362cf8d56864f2154378412598aa2de46c98327136604946a5853d87a2004a092c3270d3a04946c68d66824b04945f483370d561a6416a848f0a7a35ec2878d230af22184302879d277a18846c8453d8b3e0c9e5bc8d871b2214f42c6840d03fe0c9c0928be905aa4b6c1c99059268d16366c38d91064e16344138fc48b1b43dc5bc812510ae2fa229ecd911b0e04941938709058e269c6bd83270b8a359c3188695024a2fa46c9850f8d560cdc77642e185c2500c3c785d70fd219a2193cb790a1e0c9c5794435886a348a287c50f15e6364462a8b790d3204945f482d5118a0cdc6c9450f9af6155c2ae8b131acd04963848c55024a2de40e7830b06560ddc15a82c715e6365c6c8412596f21c242f28c5524521e3c3f482d3114e352c52f832b0da604946bd855d2a2a359c88389a10d3a3782092c5e518aa48a43c787530a7a359c0eb85e514be3534275850f19d60184092453d8bca315491487870fea229c6a58a5f13661564748848f09d613d4488858d19d615dc846853d067e054c3a248a78bca2aa44538d7b18aa2de416986d3220e155c6f68d66914f229c6abc4830395229e45380129553364431986311a4221446c345e59b2603b42f28d4b0ae63c74275849309a22aa46bd8d571ace155c62a8b790d321b4c2bc871d1bba34841dc8de19b0e18c46c84ddd8c6636426abc5e5162737b46a54aa981da1794491ceb31a9511e6199826a864f364462a82d3064e1e7c87b94ae864f0b4c11f83270642054c19784788ebf075c2b7832b10522aa42624745917e42545bc81d70ade0cac0c58e0d0ebe11e684a88bf03ae15bc195818b1c1a03b40c680cd0102248c15a870b058e2bcc04c81fb08f20b8c6c3878d0c7237da23ccd5718aa11e43a2831f0d951d7e21690950656075c2b7818d058e0b0c2fc875f162639e454b4c8b8d9a51c213ec005155209f4645820c9bb703bc7b890c484fb09f41044c1f81fa053a0a4c0d10291273e2a389ce924b0df421989252b2e021205ac0b5266e122a5cec45f1739) (ReplayFast.packedGroup 6 0x24c2d4903f207a04640db9037023a100481c924b0f8a1ef442d8bef1fda00ec80d417f90b64022049c0892012024c42d8fec812704640db90370112402406a80ed0346387c83d8f2701261b9c2ba817f207601fc22d90f5067505fe81e80091fb2046421986a1217a13c2049c119036e03b40449009207a3c9c06a81a320f6387c81b80091fb2063c072965d22562c5c322852f09360f94200929920723be4536903a80130224804811902f23fb40bf842f01261104223903b206e0df40048f73257e431c1f28401207a40e4227923b25c61eea004c17f088240ec2178089201205ac7fa81791fda037c0c08e991d36047c81e813503ee136c1ac8365207e40d481684510a6e0a3c062800882ff05fc1358285841e22a2135cf8302ff09ac044900902d605e40bf8181023230fc424932884d7022480481791fda04642d8903d023e1ea47b941f7833a036a0f3c8eb17b9048626f9038823b046405a4089823202247b98e4701123dcc06a903d023a0ae47f640b581aa01b2044c121207a137c090903d09b6046c7f6811903ee02240d780b3207e066407080c31ef201641f59037206a3fd4687903900a63a6474d84d709c209ac7ec9079050902260fb8059036a048481e84db016a046c7f680e10232035474c8e9b01121ae426b963b03ce3f6403c80471d9e55442848bdd18f1079e7fa8d0f207240fc0cc80c3005a0384039805301aa3de413990371b9624948e281e7207507de090903d09b6343c81f819902363fb4061811902e23f6481c80e1005a07dc81d8f7904e640dc921843325c107de03881a901c2014c06a8f7904e640dc6e591c503cf471c14491aa816b048481e84db207e066408d8fed01c2030c029811901aa02d47ec807103ce0c047bc903704e6137c81c8d0f055607dc7fa8e03035246acb1c41f7a07e066406181f685570a248e391c51b9507de0a981f684e703847bc805909be0faa0f3c0b51fb20164090903d09b640fc0cc811b1fda038406181191732597426f90391a1e079c0fbc1f704d73fd481a802d00e240fc02989251b9640ec8e288c9238e40ac147829d205a09cc82040b580b206d4090903d09b640fc0cc811b1fda0384061805304d606bc0d48ff509be343c81c8073206a011c03c8e991d3606140c1828503e600a41bc80b5079e47148e3828f053a40b47079040816b035474c8e9b07ca0fac4c0844701690a1681c807320560a541b588c9246e003c00691c50eee21341e7825313020faa135c04700f2136c070811901120c0416b885309be40d40b8810306f240e46878ff5098e01cc1f583cf238a23248e3902b053a4ee48204145880e0512120c9270e5a1d9c3b541f79ef240da0f3cf7907d5070e2a38e02837b066406dc4db207d035606a8f7301b6059611b902c811340247b9811b22fa3fb201bcf6d2109006601b81bd011200640b2823f056e48aa044c08903cd059627c8089837a006401b8089038616040b281e18ee61be43cf41c3803206f401b83310cad06f601b80890032218c1688ac103c206f4348403783ee00dc00c81c310ba367416241f7806e02240fb4165811230e201bc165006e022400c84770b022d5c6ce81e19892157461940378aaa153c13586b30e0214d40f089d321f6391c361869b0daa0904356892308f638ec24d803703f223c451885e0806f0064129803701120aac14284f9057e5944309878918d21ec47fe42ab8556184c605855d18110a1604480190db608fc23c88d11b2e0ad411b822d0caa0bfc7b742418032022419c8285059e090439d966908350a1600c825304d608242aa854f0d661c0429a81e121f6391c044834101f61c64328847b1a324a041a3860d0c3221ec14282ab057e367458443478d661c0487d84df29290d0600c82530412078472387010caa11c4240813f01720abc2804037806e2a52135c1e1003200741a0834708322144135823f18ed0d1e04484190666198a135c08900321b6c331865d03fa09aa0b2d44701122fac00c8b4b137a05920f3c08911a1078600c808903ce1f5c0f08d9d07a90ce600c825318c63d842ae8d7c811303f404442e98d3a427a044c089103a022417483d4858b2c042ae8afe8113155404486d50bf20b1432e866f05d3022436a8fc0859f35cc2ae8d42858b006410085550656022436a89ad0e12268400c8253083231dc11f82cf0caa47fc16242cf8032094c20c8c77047e00dc162c2091cd50afe6bc855d1a910aae616855d1885070e5c2855d1711022637d801904a6070c1048d03065615544d6808914860ce4a7693d50d95070e5a5801903f60cac129855501fa11b44d683391cda23fc108824d016e434a044c7051319006604481c308da00641e382e90556185c1a341c38c4e00641e382e90aaa153c3ed86770dca0b3c18581c3026642d20e1c09706560b1415f83670b9e2bd40b181c3083e52a2167c09706560b3c1b792b71c650dbe8cb836e8fb7363400c46278c4e022437dc0fd08d9189e044862701fa0d02313c2e90112006407e87db0d56106419b862702a620d43d28867212e1bea313c0890fb615542a783c705d2025c00c832b0b9e063c07686270e1a0afc9498dd7047607e420c881d19f24ef239dcae11855189e2aa8eca88372d942ae8b4e85d32dc436a808905d200642aa86170bf2106a044c6270032))) (q (ReplayFast.packedGroup 6 0x115c128412f80120a94158902d006240d2094c383008a1014990411d80023fb4061874b0b4240fc81b84e7215640e429783ef0fd9026629790aa8127116c2ca807f00023fb406a8035012640242d881a11eba0a2404c809b033e40d41549181205640b412b8083207a1cd48e2924b0239026681e807108b601fc04c80c1205a02ec8c09041206a1bdc2c7811d900640da04cc45500ae471c11591c50a5e492c8559036812701c422a8057001203540cc80bf18760a240d491aa80d300047f6803500e2115402b85950012037c0ce8069207a16c480480bf164e36fc61d876304a60a248cd815b0f5614bc11e842b049640aa034c0011fda037c22a80090afa14bc8559037008f492ca9c8c52806700cc493402d835640d2000ce9b1d3200040168fd901aa011c01d802d1fb200040c18e991d3623b201dd337013100e68a08f72805b024c7fa817300d2402401d8f73007240dc02780011d323a6c01685af207900b603d80bd0b2a002406a802d023a40e41f78e230e521cb48f0876703821d2c0cb903f206a117c52987d3023f40ac3f3902c823b0fec91280130a7500b601680bd1d323a6c21780850b4e1cdc81f87670e95024e034900900763dcc01680bd007240dc000859500122c9c3b287630e564784711808507ca10bc04983f92079024e097899680d300ec7b98039206e00040b48ff50f5e074405e80530b2a00242d485b1215640fc81e903b04d62efc29b9039051221dc22e81c8807700e408f9036807300e405e80bf02fe3dca01cc039207a00042ca800901aa04bc26d903f05723dcc2d89009033207043b2872b04e6388a01cc0d5007604747fa84eb007200042ca800907ea040c3888e23085e40ec396845b0ece2c9c80485a9082a1ae4a0f87af0b6613a201dc00101aa3a6474d816902e6402415c8f731262169c81f40018012035403483e5000240dc01d8093085e11047ec80390206047615c8f728207388c05e8e1c812700ec00080691d323a6c049900902d205f40bd810310b6102c2d984e71d95040e6ea8e0b1f05024e08e8fd9000240dc03483e50012040c81c837b025240f47058f731c46211439382530f86451c8208651012640b2094c001206e01a406a810309d60ae4205410387fe100481e81031ee50476000903700d23a6474d818502f2060c0b890090de237547fa81950c9a40b40399041018e0a4411b871b057d00ee000903701aa0ae47b98033207601a41f2800900763f6471180bd0866387201dc03b207a40ec03483ff2072113c06a82b91ee6000481b800902f240240618e59023a261201dc0d5057200042758069081600ec7ec8f73206e05e480481039262139c81f403b81aa0ae40008f73206e40ec00487108003200c03483fb207210147b983e5001240ec000817103ee3f62000c0d5007601a4001810320123fd40ca83fb207240ec22784051ee6030c201903d07ca0024094903f08be06c405c8289000104a6155874a8207013c0708129020501a6974806881ff035421784332a8a378c8d5903a80d301a401d812f0a5903de1688bb523f101a60349037207a03fc7b983f501ee00ec41d8645021e099207bc83b002501a601d8069028a03dc1e082c50a32004a162c03b01c2581207bc0f720723dcc00484471fb210f481d83f103ed01a607b9039207a01a47b982c50012111c21e8fd904d640ea162c0f720720fbc01d800901aa379c1c1903b04d6490c7ec87c902f21d9c804874b206640fa034c04f01aa01a2155d1a124850a062ec88a881ef000c01d804f12520e041e181c5050239ec06a80f71be622a2140c03b009e24a41c083c31d9e15d40e2838101aa3a6474d82811f060b3405b82a515b103fe06a8f688077002406a803b01fe40dc155903b06fa0b146cd9033207e595c1808e0b07d6143451b4301a07e40e42528009207a0f9c49f8bab20110b3e9219038858b03fc155903b07ca40dc1be84a500124d940c28fd9007210cc1cf87bb0f821f0c39792431c460afe81c84011ee50aae01d80d508b6122c155850920790aae01d845b01fe13ac4898425004e006c5be40ff900603fc2028f73007603545a29039098e40f4264804f2076002474c8e9b04d63f648d182371baa40b207fc03b01aa2d14263848b08c220ec3008985011303f4092403b81aa3a6474d803b01120ea407f903908ba4c0c1d7804f09860ee486c8ddf065a30bc63c40ff81124c0c044903d0012111c21e8fd9207603fc08fc12b036d03fe1358f72811300ec21784a51d36131c044817b1bbd022681b8e0b1ee60224804403b8076245401d80ff0ae2111c1dc812b1d323a6c08f426b87de07de1bf844f25ca388a08fc6e91baa49bc280408987ee030c019800900c61ca43de8fab024100ee6e6857125521ba474c8e9b1baa3e0a004c0d51d360464044900900763dcc004903d023e068c7f684150d7207dc13581d920f644ac32284930be63ea442c426b9d360224804800900763dcc81e811f1fda05ec74c85ac83ef3a6c74c80d502320224804803b1ee600240d1903d023e3fb424181d920f605f476b41658ca240b2004c16509be410400180091fb200ec7b980bd00a601c40449009023226147c19191206a212c81f81a705861c320b2c03b1ee619440b2411d8ca23e0a049c25704c240ac521901a8077046472380892012) (q (ReplayFast.packedGroup 6 0x3f6401f8c3f04a600c4629902d001a4624122902a8067014c1fa80c322c600ca007c0db207a40fc016903b00023fb406a81b308be456c815800f206e00f4259837d008a3dcc02983f5018600cc39387290e561ee43de839f08663f6403c8dd120822f8c20e81950a5e380c7fa404580023fb406d903d001e40dc259903f005a40ec00480d5008a41046da8dd11fb201ec2198db100d3037c7fa40458002003c81f81b301aa117c8ad80db036a011419e87d2808b40ac14b802d2076189431e80011fda40f481b84b307e6011481c8401180e134c66340458326179c321400f8072036c81e83f9018600047f6802f207e06cc06a845f22b6036c81e89270e5247840228fd90106003c12d40458e5245e439387710e56030c0008fed005e014c0d980d508be456c815832f005a40ec0048079130237445ce87d304a641049418289205a09145f1824703ba00340ca80f2807702fc061892f1fb100b6049807f1fb201a480480011fda011481b803d00760024016842f11823dcc1f5810280ff110403f4099a66e30fa03fc069201200ec06a8e99005a0ffc52085b31b3605d41534069808a40dc01d80091d323a6c0348fd908b611045a989ab2072102402b8f7300fe0a2404f904126de26140c984571102396404d8098813f193472540999ee647148e380c5050a40b203fc45b00fe03540b340698076052c7b980bd010200047f68045206e00f401d807f00123a6422d85b1012640e41f5837b020625c421780ff0e4e145c03487c303420f4c4c291f10c9a2e8c214409389be00ea022c0930077000401d8fd9013e00fc0518045206e110c1fe812e808b028c1c4846301323fd4022903f033a00047f680df00763f6481e800918a61d24121815b0a5e110421240a3808a40fc81e903900023fb404c8ff501be00ec7ec8009008e047c81b409f808a40fc01d8fd9081a3a6474d8f7301460314061902d1c864022022c03b1fb2110404f9037071a11940008fed01323fd406f803b1fb240f40048e991d36314c3a48243008a40240c084290f064aac297815b0136066c1b090351ee60c1c0c4404580023fb481e80991fea037c0048c530e9a06c4022409f8076047c7ec409980763f6404c903f0882116c81e816b2012109c2cc80011fda00241bc8383071240dc81c84b307ce027a04cc547096100ee01d900901ea40fc04c81c31fe9026601d900901ea40fc0008fed207a037c0ca81b1008a1d343f7811d206e1d8c855919b1efd01163b28144807740f403f80011fda00240228f73017a04a481c83ef1c4604dc7fa85a10076026481b4137808a3dcc004903d025240e41f78e230e5a1fc439487bd0e4e1f0c206817b207e00047f68547215640dc259837b02fa4d42094c40d008a05ec81f8f73207a04a43e58ff4825302f40008fed0b42246481b4045808a100409b4045a07204a481e80011fda002406a813100ce011481b8f270ed104a681c903d00023fb400483e5025240dc259813102fe40fc92587c50f9245e43f892ad0a0a3fd400e965c82ff04c40d386c91e4e03f4522417d8746182428240f5881a05ec0008fed006a40f400480d51d3202fc0cc85991b86070421781290eca40dc8e2924b2072100407a41379d32035407a843d21ba139c09b417b9ee602f40514137a07e00047f6903d206e12cc97c847f0eaa191407e8cc91a7a0fd42cc8f730262402207ac4630b66122c0b682a6814740ec81e80011fda3dcc017800901aa116c05180f509160f9403187270f86200c81e903724964fd481c40f580023fb40178009085e110421e8fd9206e0fd408140a388fe3dcc00080f521563c7c05140f58b2a40f40008fed005e002481b83f509664db2051c48301460a041e0405f80be018a007c00f0071021e222848b0ad60f02007c0011fda00d400481031c46211421787270e521f0c8bc817b205a01440008fed00121944820817d0a7640e409b8379001e03d4043417da0821764401903b02fa40e4aea90b682fb0dfc09b417b84a6014412b9265205504be1c1931f0b65047e08f8001262e0354025844307060f2403f91b3025e0a4c7d182031d9e1772097c4432601047e22184032176077c28580128127100c48c845b087a00b44d59008807700047f680df0e4e1ca412191e10076056a034c0011fda3fd47b980bd01be002406a90370b4240f452083eb1c461c9c394824323c200ec0ad852f28d100ee06a819d033640fc81a8465254a460408f402da072116c06a8e991d3601a40168f7308121694245903f01263f6401f803a805b01a481c80c302f61c9c39687c30ece002406a817d206e064c8208651037a04bc81691ab006200b20bec45b001203541c18403139e122c81f8595264505ee06180011fda00bc81c800907e2018a034d039036a00047f680091fea037c0ca80691ee600bc061817b0eca1d8c395919b00c6056c04c83ea82f706d481c80691ee6030c0008fed005e3fd40ca845b001203540e0859509160f942018063206e1c9c39587c3028a372c0d88d0e80d33fd422d800101aa10242d2848b207e16ac0348fd9007e3df208ec0011fda037c004903d023a314c7b98129206d051606a91ab08b600047f687590f56051481691e3054625fa0a2c0011fda037c0ca875902b614bc06a91ab025e41040a290e1207105160ca807300ae) (ReplayFast.packedGroup 6 0x18e24782ee807f2d340318c29008e320401f8acb00320964a7c825c80c730a40238c81066634fa023c063010634e402380650e0a0db43098cc0813723dc6884093a53a4bf46fc80511b09020e03280470e0a0db401f8acb008e330430c8d3700ff4a74034d2fd1bf201441c081c5078501965e2801900ca34dc69f8b4d03fe395c79a406580d207e4032804700fb1c0403dc6af1cbd01a60238701178a4bf45dc92bb12960002032cc811a722f145a682d128261e1c3c995e91a7d018e96f8046807f011c5a680631a6e18e469f86cd007e320400c92df008a2f12031c0472a7a00fc640804725be094c66086131a721d5494e92fd1b52017c02891451cf61b548d790d325164f548bf88331a55017e96f869d0eaa16fc97e8df9111609d2023c0fd1a79011634c8774807f34ec6148d9d169900ee15b833525a500e64ea81fb13d900d664d8d7f15ca311c6ce8b6a806718d411f82d51241002608a810f006600247c180030226140c4e682a309c900ce001869d006616fc01781e5053200240ab849f171d00ce0179355229a02bc0f28cfd21d600bc9aa914d015e07948da8cdf021e012402680b3015258c4241865527ba1c240ec8f28805f00242f085dd25fa0edc019802f1152044c0f8402f8066002401782fd0a0100be017953d01fa4bf409285dd0d061a24004869d0f6a00d405780b11376192c31f887a806b17740198a510bc100ce00485dd0b864bf411088a92a7a023c2ee85e1076e00cc767402f8012178497e83b701fa54f42ee85c3138a3b3c0178221115200ce0848318805f17842ee83b701fa54f44e28960801300242f085dd076e486c0018ecf02120384072871680130024021802f1d9e1014875403181fa0c54016402f80860294032810f011d00b6092814f17fd0026084804322d1001e05482a529010006007803100020fec81b4001801e0f940198f73000e40240048e991d3600043948e231fb2390c7c1400180023fb401a903d096600240198f73005a40ec1be800f005e0f9400390090f7a45e41cf84331fb205ac0348c52806b003c1ff8030801f00c400180331ee6001c80481a309ce137c007883b006a00e405d8f82807340d481f90410dee03f46794035806211740018033000e40248c08f828067001c80481310062100405a4031800e4024016903b00023fb40049039089e00c409881b7206e052c81e8f2709664b043e2883b22f22914629801d01ba0622018d0391ee60fc40008fed005a40ec81c80072012002474c8e9b03ee490c7ec87cd0e5e30140628e43205900362d49032800f001c0cc802d207600047f68009001a40dc01e8031006600d41f2840907fe3dcc81c80c300c61cac41f40358066003481b802d207600047f680391fb210cc98c91e1006a048201cc033001a00ec81c8039268a0faa01dc4df006500e60188007033200b481d803b047220fa01ac031005a40ec0038451033201dc02b803b24c500ce006903700023fb481e84b300663c9c1f98007207a16642bb81b5198215bc2da4033805a40ec03b800d206e001c2288199006200cc7b980011fda12cc1be800907ca100449f9038806302740008fed001a40dc01e802d207600240188f73006a00e426f903907d6017a01ccf73206e001c0da80011fda002481e81510b3212cc1fa8a251e8a288201ac0011fda003481b803d005a40ec003845100120f9403187270e5a1f0c3f88dcb20720ffc81e859922ad00c60038577005a00047f6803101be3fd4b1c8e02806300c4816803520560a5c7a04035806240b4144800d206e001c016903b00023fb4004807d0ca2410414e9035035e27fc81c8047207a4d147ec8433263239940c9403181aa0a3c1458291206a40ac820807d00dd003600691411ee6003e1fc83f1024240f2006c00d207a00c47fa807b0352003c016903b000e00047f6800901aa014c01780c300c61c9c3e180e9051202e422e82ce8063003481e8007005a40ec0008fed0a6e1fb4007c8ab1ee50036003819900023fb42cc8039005e0902003d03f005a40ec003844f00fd001e0039041001e40d481f80d5006200d4006829503623cf201ad03f00ae01fa018c0c702c900360039041001e40d40cb802d207601dc3e78761001200c40b24007801e40d40cb80db207a00b481d807700023fb414e8007206e00347ec8035017e00fc01c8053008901fe2739038807f036c81e903f09ce0fb481c400d800e40dc81f80d51d323a6c01f83e508be2604223800c807f003c81a829d032e036c81e802d207601dc0008fed007e3dcc029802f018601168b18926807f001c81b903f01aa3a6474d845f1302111c202800d865a169c2454007801e40d414e819701b640f4016903b00ee00047f68009072612cc0198f73001a001c02b9039008a3f6401f8f2708022502022c4331b610036016903b00ee036c81e800f206a065c14e80331ee600047f6800d007e3f6405f84330f5a498a01fc3e5227d0036016903b00ee036c81e800f206a065c14e80331ee600047f684b3072640fc00680bf018e3f64816803f0f761f0c0c9903908021d0c224901b0bc2134c39c403f805a40ec1be80011fda12cc01e83a3073e1754217820f20350036016903b00ee065c14e80331ee60df40008fed096600f400491c724c63a043a687bf23b21d841cf842f0866))))) (q (q (q (ReplayFast.packedGroup 6 0x12442408207106200ac02494ed0742002c09f87bf03b21cd4045808504be250a03dcc0d166601ec04e8bad02ca4b7c632416582ca339c1998657156209641a1825c813b339c19b809d18ca06543c3879b03f206743ca879d1b5a08ec1ba81a0833b06543c3879b03f202746328ce7066e1aac16982eb042607ec55882c7105244fc280419599ce0cdc8f98dad0476027463282e5032a251c0e9807b0e020824163929325fe07d204ecce7066e1aac1698ef500f6067404e8a2723f24f2c076958b1985067667382e510c2219c3c4879d0f6e126483e924503f212e40ce409d99ce38d42bb89b119ae31fc28c809c832b339c5d693bd04760dd40ca8ab08343407c558419d84760ad40ce416582ca01ea0cecf5f15610596673816518ca0ccc7eb8ce702ca31941998259065a32dc4e98c1082cb15540b2832900f6430c36a8ccd0aae156c66b8cb70337025c3af416580f62ac40b28bad032b338c0f08ce682cb2ac4384830d041207ec73b81650e42330a0b2c5611f8232da03dcce5003a0992034c70100d201ec0b241938c7e1dea0b2c06902ca0c54380894882cb0e14110800101fa4ba4af08be080d301a40b28192830b07140c2416590920c44163870902c9064e03490b508c20e143848329032606549f3818925ed06561c281c5030a121c473806f2169064e85a8461070a212487583190d064fa4b4c8189858e0ca493481812041061685a84610e1221640ad87d124d101a6424929d0b7e061418c8df910d652640344185a16a192447388490622061485a929d070a0b1c19482db0506111c0889544830b139400941658a6242d4230969880ff16f47c6405f82ca003ea9e8b31001e184c5b3400faa7a2cc402f800f24f20c34a4c861900fe2d92031c7e30fee018a007c165030a2cc427c805f001e2d9c3aa84eb03120cb40e289d316ca2d6431894992ab600fa0c4c05f001e2d9c19689d3031213e45a08b5917f218cc0078b670eaa13ac0c28b310d9e0e54a254185aa7a0592007c165164254f400787010d6643ec27586a50e02017c5b686a909f218fc8c292d310c20ad419689d30fc61954099957d1085003ea9e87010bc62c0495d82151296003a0bed57d0031017e27c817d16ce041402f8a77047e03f45b587010d5e1b0c31a830d164206145b292fd03f211e45b6418581fa2dac30c81848313526401f405f89f205f45b38a77020a08fc07e8b6b0e021abc36187552a7a14644a58b310c322d9494e92fd00be369c6564185aa7a2cc20bec0fd16d61c0427c8a77020a08fcabe84f90b7a29dc31a8019007e1a5c659868c82f718c427c416581fa2daa060c493069100f610085bb0c6a0b4c11f879b270e4b6c3c68787007a103c41191f3173e2c7c314862d1b5a0304219829d08a6066c8e9410582ca05ec0c28c470c2e3104082907f007d04160bd8185188e185c620929d0b7e05949d5817d094a0a64082927c830b54f40b2417b82ca310ca9e817a82fb059400e953d188d05960c2818902fa064c621816525f9064e3098c0a831356440c2c01302f905fe27592d882fb302c30c8c4082f718446234165803200fc0fc953d25b2267460584eb14122c3c077937107264a740b2416781de3eb496e41658c26310a0adc329058e2ad20a8c15102b622fc1958d5906e21b7c88781b1060a15cc34f85931bf6124cad486b515ce168a0adc151117e071c0e785730d3e164c20b8dfb092656a435a86d515ce0c142d141518ae6056c0eb81c70b26105c0a8415b9ab205462b9869f1bf6124cad4910f0d6a4f9c02780f9022a39444a2414b9e6e0fa479c41458cb6161a097c5bb1321027e34c8065825e027c0a580e500c904be097814513da04c6ac8801280cb279c27c89eb0d361c044fa953d02a2278c09889e50c662da44f48ba300c905460a584f902a227a4a9e8efb13c61c0400c89e720ca4a7487589ef0b6e18fc0ad89e5072a05944ab89c682cb18cc3678ba913bd056e36a856713be4bdc196896b138d05464f5953d1df600642bc814513da4a744f79127289904c600c89e713ea04c44f5839302a223544f441518e02279c0a289ed13ea27ac36a856725ee277c19689c70c6a498403292df13b904c6275813125b227ca0a5c9ed028b04bc30c89e2825f04c4097413784f21952098c6bb013d04bea9e89f28253189427c4121944628ac2098a1e823f2d44531411d8ad60752081d14301ff58042ee40f589f218fc5c040df81be451471d40f3847e11e2074c5c918b1039624192ff0025037e71d90b70716177a051cb471702028c5b040dd8d72585206dc69d27e503567998aef03f62dd205dc65b1ce500e66288038816b30fc07140b3a57e038a051c78509f1027e07e89f281070854000406593c2277c00c89e713d61b4c83288091082020ca9e8efb20ca27ac00c86d322ba00644f389eb0da6419440488410106019496c409d8eaa126c358953d285a58e2041d325010501960dd906509d6006436988091082019428a808393e6420c00e89dc80cb1b4c00c81bb20ca20b440889e709d6278c03289e50e3a020c4f48b2b073202744f640838da606ec416881100ca279438e8577069e020c30c8c8c813b15dc04189e90af227d2041c1c5138e21b43698fa309f2224c11f81f9056e424a032c3952a521744b108b2b091a10342bb95f513d1) (q (ReplayFast.packedGroup 6 0x131c02780d302020e1c1e28029234e3faa080c6d503ce0e0c92e40eb82260cb487680cb01520134249869f1e02040426d80d301d607940f389450395079e0ab91fb0021079619680d30d0a12c42b981150d720cb4249869f1b8e0a1c14f8e0320f206340ab836701ad03ae08085730226032c02686b909261a7c36a85ef0982152c91193ff02e2469c6e340cb8d8e004c054c50b0d72025436f90fa812b0cb42b990c2809b013404a9428809b02540548dfb009902a604a9496809b03f4135804d09260254997810105b21a7c34386b903ce0cb42b9910f01520b5c34581e50f8e03ac092805b019626120f2c2d703c909ae054832d221e38e416b82d909260254997810100520f7c0e541e581420c72026c09505b20b5c0f2857119620134014838920b1097e61081252926441c05141e5812a02a416c82d70d1615c4658804d00520e4436b842104d5032e03c86b9092600a41c8857321024cbc233817109b6032a04ac0a905b20b5c343809504be01e401483bf03ca0b5c55780a083cb1a1c196827303ca13248614273812a0b5c16c825f00f200a434383bf155e0e941c0810f257e1a2c35c832d0d3e0c742b980eb00b622a2075c0eb04e617f212fc25f05ae0cb43e380950419097e16c868700060efa04ac2d7065a35da026c32d09260254469804d0f8d02a60548687221102a6343832d11ca1c2405440cb89263b2c21484bf09d102a6087832d019605e408a80a881971b9c087832d019604540b580a983b2035c054825e84f306ec38f42739c1e09fa065c115019509ae16c81152269079617a81e481a74afc069806684bf3904141425b9f622cd46628cd91572255212bc6dd220e1e4416982e303f62a62128c3b7074e53ac34e83dd0b7e06f415e4249838e0922125c9fb14ba27543668044848f08bc30e900d0bce403a071c7a910b6038a122c1ff03f62afa121c56103fe18dc1cd82e0848359748be811706d2061a020c64100824f5211cc00522c108a62aa84cb0031034686b80d111a6019a10ac14121a5084e10982290466401a109d003045a4002102c3991bb507f636e89910f22514a0fbc0ef0b3d07c63cd810482433aa4380867b221103ce2bc94b8813f149c381809da1f6360c85e408b8122027404f8a0b0a42001c04586131419022e04f8a0b013a02443578a3d275a280c0828a130116283a04ec09d13ee024497f8105013e282c5078a0510e21c0496c896909d6184c506929d14260e4c0458a03038a248c4e494e3140d02760488701013e282c4b4953d05ca184c506809d0125027e04887010c3225a2048c0fd1421022e0458a07013e0242045c0fd14221c043198579082651845068755253a13ac1c9860f0115024607e8a110e02255c4e480650abe18cc36687d521ee03f4508870125b225a4abe84eb140a54bc5fe408baafa2812043c0191011001e0038a2a80771a6447085870dba0ad40fc87a5095609fa003c1f70d361c0401d808b000e28bc31f8a290eaa13ac04386830b5e28944e990a72212288c0908d1f1441021e01d863d000e07dc38080f3145e18fc5148655059242d43aa88fb0d5e022c34d93a10bfe11740f890c30b5e021c04890591b3507c636a91831e0903ce0458007013600ec31e81f70d3621cc1c290b5145e18fc51488fb25fa4a742df93a5040a200c189838129d6174c15e4007807618f40fb870110e6272c079800700f503ce4e581f703fa28bc07992df00ca27e416892730f3e1dcc50040f3945e272c0fe8a15140218d4079408b807618f40fb87010d361b8c377832d139618d4045807b145e1a5431f8a2911f6195415a8363142a346497f9499068e006464589f881170cb44e5803b0c7a07dc3808873000f084c32a8a2f0c7e08e45148d190e3203ec35785bf000d00ee045832d0116026c01d8a2f042a2854500833300f618c434a81f70d363ec44e98a23047a289499b8741085a44cc15889db235e07c49ec8429106508f62ab85792a35085650081f70d36022c1948215144a0a9c01d807b00ca07fc169905b08fe048210ac03b00f601940ff808b065218c40fb87010b2a28042c380190aae502c511408b807601ec2dd89cb00ca2c6c500403b83ee1c041098a2f042a272c11c8a15007627e4abe80650116288211cc63503ee3ec496f8065008a27e210ac1f701ca1c0410a8755253a13ac1c98a2f144a07dc4ab81c514460484abe860f1441085651781f70e0228a44ab81c5144655f450f90650f0906161c280e50309084e0728a250032157c7778a1e83ef004c516861700f507c6328813283cb5614373872083c30ccc12c41df8ade4c320eec6ef067507562ad89fc80771aac01d406b827201aa0e9c573077507462b084ba8393158c21141c389f6589a006c0d9001907062ac8e30837b171c56341b78ab22a1a0d9c6730dc61b8436f961f170609ec8c381ab0daa491c10681c514d506be369883683530cb448341a787ca28720d0c0a503a5067618885291ad906560aa8dd900d905961a286d50282299204ec701249a15d4485831306563f045e58b77114e43aa045c0e50d664b7c87d84eb01162a244b48bf3126e07ec07794228117039448584a500323ec4169809d01de441c0458aac813b272c4de8a148117071421782d301ca172c8839229097a1e3c1c987e921d6178425b8a430b86) (ReplayFast.packedGroup 6 0x596c45c424f810622c448f807300ea0936b2d88da83cb0864041869b244207942a486b12115086604181eb049a093c05b8027232907ae04181ea841b01cc03b8075125a267c08288a1133226d431a8ebd0c5507ae1058e06810731b40f580831c061a9a041c08303d6381c6368e02810731b49d8825f1db2079410c8c6d03d601cc03b80711f9a3f3c7e486f70106083212fcc6d275d08660d88c6d216107be0388075061e3f720f5c32d13a607ac7138701221201cc03b81ef041b247c4c789731d1e1ffc3d2936311b507be19689d326b607ac71387012212006404b820d03de202c10c895312c61a5c42786331305086603980771dfe1ffc3d2821911f24d8c45c421980e601dc77f87fd10ca1ffc3d2857900ea26d471a8901120a237c5bf859d0d6623f4a04886e841b01cc03b8075125a25dc082803f21fe26d20f7c07300ea47cc0f7892b131e26d448441efa3e61fd4039807700ea3bfc2a08ee3123d07ae0bb81ea824315bc09081eb82e6367a0f2d3af27be44d20b9d1671c4d048603b807100ea048471392211d1637ba090c0470906144409088bd01ca23343aa860b1101048628895c1024226c42bb86c500e601d40b98895112222c40e3c88d03071aacb12417380e601d4b2d816d91f2237ca91891e8243071c0b680ef01d62244072812082db01cc03a816d1136596c482416d82da15bcac28685030605cc85586a6838f01c403a886910de4d8c3d0840f173e039443e412180e201d40778b8d01d6243a023c0470242063e2889100824326e446b818f134a3a94090882a831f0394023410181ca2692074d36311ad011e07480470202270c07480470202235c4c4807300ee3bfc3ff81218f4a4d8c48d4101a37204840c7810100ee01cc0e38eff2202142c4b941c7a2021ffc3d293630a1624120c7d10109d601cc03b80751d1e4e5c3fd83931046063c27c8ea511b62334317929d1101063e03b80731d1e1ffc3d287f90fca54549b1886e824346e488088c710ea142c4b180ef121203ae78b9362808f03a44cd8977220213ac28591b9001e011c43c80ef1c5103a607580e8822f46e40324101a202142c46140eb86561c1434d89a081d31b542b488d71372246c9b187a110463a942fc89a481a718cc4dc40cb934a3a944dc40c98a164402060c2e30b0e28440778c3081531a7c29686451de5028e19f885e812b0e04a3e4067803e0cb42b9910f00ce3acc311804d8042020c009804d0ae60cb4033818b038e00840c78097221e124c997801f2696045a033c49301520cb40108573221e013459e8067012a03b4041801f1f32239418d80fd01460d140a7906907f23e2a054c095003e02a47cc8344815302547cc84c7065a00842b9910f009a124c59e80670106007c18d801304ca307c83183f71f15028e0038c6b19e633745d983e31671019e86b80670192063204ac04d221e007c36a8b990022162c20a86d68107025436f957c809b007c02640798042004a026d10f2cb90086010801f05f5008602680211f31013e9368286809b0cb401088e5024201346fd83b3221e142400f84932b7203b407e8b731946296c5f28d7507c6363a026cdfb07660484887801f06363cbc2848dcd092603f402695b901da4e0424b8125068a053c12f80a320ce0b4c074404d8a123c7c887801f01f204fc08b404b810623ca012cbe51aea35846c7850f189d00868878509003e373436a86e126ca4e04008834512ce19ec24986870d06133435a96992169007e249804d003e443c0108dcd0a1237ec1d280250daa10ac00880510d72044c08082f90945009600f869f019600846fd86b90926315a010c0cb01a615cc010869f0d72007c24981eb019651cc1064021a21e007c010804f003e443c24986e1019623dc0ab802528360bdc9f384d0804b007c88784930dc20084065804b004a23dc01386830d720cb43038f0b277239a414184d114f2079a025c04b009f1a0c35c80ab22ee055c17e8d7080974a2c08988f703cd00861ef83e1003e434c36a90e1221e23dc0ab82f712b1007e88780cb009a1ae4249869f009e012c00f807900421a8c347404b809e012c6fd83a509260ed407580f9018202a435c869f005207948db81ef063a0d7c0ab41e58926012c1da8dfb074a03ac07c8029018214246e686b90d3e086494c811507b64fd40f291a71d8e3d7a10cc04b1b9a37ec9808493076a0e9407580f90052030428480a9009a1ae434f811503ca469c35c9615249e3d7a0f2c1010022593c15c40eb8a124c5a060c69f01d61ae4025804d0926013c06591bd004203048d3837481d7012c284804d0d72124c34186e1099a132c07c8cf705720402027c04b0a12373402686b909261a7c2f88113009e1a0c36a84cd2a761c1c00881e722960ae2027c04b09261a7c5af80c10196227a025c493009e4cbc0f280eb0096086421f404b81d60794065804f0926386c02588d3088e1312025c3c5009620a20f2c04f09264cbc2b9832d01d6013406580a909261a7c0f28287257e012c13586df2292375c1e2426ba4261bc20f2c32d01961a7c0f292bf14f209ac3788157260a0bdc008426b81d6032c025804d09261a7c36f9149012e0f120f2c49301d61ae434f8dc7053e41e46e3868324be577a075c0cb01a702a40e5404f865a43b4065804d0d72124c34f811301d6))) (q (ReplayFast.packedGroup 6 0x1c94050802701da296c03a8a1b02da28e45318065110e020424a81c9021604740a9808b17622764719877d212904763d780818142298c52d85bb00ea286c0eb856f065605b451c95d1023e04740c680810fbe019c253411d8142009c52d80751436075c0ba8a6302a605c408e87f9102638dc41484a6823b05b408f95d1149a01d450d870b0a7e15dc08e40a1804e03b452d80751436075c2b7816d1472298c522839b014202049c5815302ee29340db87e1211d05de0b6802727a64fec72740a1804e05b49e984fd14b628e4522839b01da05d403280a10f0655440ff8fd4814328e42b08a630c66293408f8439036d009e5318a5b00ea286c0eb856f065605b451c8a9b031602040a9817700ce29142b08027149a047c0be402780ea286c0eb816d02ea393c9fd8027014105f6319839b1e5a423a0bbc07514360cac2b781d70316054c5318a5b02da28e403289d9176202420b6c04702ea01d450d8a6300ca221433489d902fa296c0b6817682fb01d450d817503ae0cac385869d05d21a0c5ef85de82ef019403a8a1b02ea19a44ec8a63094e0b8c04589af0f1a1e1c169840f23e62c7c2a2832082eb01d450d817302ee03b40ba8097153505d60fc806502ea207c3c880d282ef02440fc8065132a1e3440d847f02eb039452d8a6303f238dc1c98a3925721a14522417381ca082201ec047007905b601e808a820318dc2c340d38f36022a03ac0650202296c069807508f6186400340d381a611fc51c40eb8e8a022a069ca630202296c31880eb01a6293436880650d32156c20987d90fba019c522839b086d04060758101038a28e2080c0d3149a039452a855714c61b440328699110e18cc209882d0ffa14f45228227038103ae53189d900ca367404540d381a6299a074c0ed1aa1034e048806506660b4c34889d901a6096451c40d381a618cc53140d380ca0ccc169869113b203a42b080d30d3e2912074c33304ba0192069c55f14aa0cb415340cb8d2e36da03bc9d90c6e26bcab492b880c7018c89440759472296c531807700ea291203bca5b0d2a298c3188a551472157c36786dd0f2216ec03384a705c626440768393072e133c516407583fe148a039c39b08f628e2038cc131ffa31aa023c0fd00ee01cc02387790fe60394065404780ee01d44568073008e24e403880e5251e269203ac077123603a43d0882300ea25740e280ca80eb01dc03980e923e61b4c033896f0d2e15844278637020101ce03b891b008e01dc49c88d702da22b44cd807300ea4d8c07593870f3a03b40fc87b11ff2034a0b6c07700e601d446b965b123504863c188e881a725742af80d31d6d01de023812100ed058e07783e2810703bc01f407783ca05b40b1808300e601d40ba8077061e05cc4da83330f3a1ec41a99687056e22840dd886882e701cc03a824d116101de039807700e23bc47f281731ff505d60b686b302c6020c03b807100ea04144488175065e05dc0be8fe520ae05ac3bf901106120d440f994c920bd05f60388075061e022c45a81bb056e07ec134924882ef01cc03b80750d4e3fdc93388b503f63fca0bac07300ee01d40bb8ff71ffe3fec76c81a5061e05d47f8417780ee01d40bb925127b60adc828417780ee01c47f4906702d60c3c80981758376022a0b6c163010601cc03b80711aca0d140b6817d020a247c46f83351ffe3fa4781817502ee01dc03a870125ee547c4878ac31202245c2dd855f1e4505f60b1816d068a3594039807700e205f447a833126be3ffc7f487a102ea05dc411870125ee26a475289be82fb058c0b683451aca01cc03b807106663ffc7f4817382ea05dc861416d80e601dc47c893d125a238c19b88350f461e943fe88671dfe20bc94b892a82c701cc0b18577049e05cc0b688f911c620d49088e3e82db05cc12781630aee01cc03a816d116a060c459416d8106058c2bb824f02e605f40b6807300ea58949c386a90d5607e4100888125fa23ba0bec07300ea071c4484173849e058c2bb808300e607940be8891111205cca5141e58106225447c807300ea097a0bec24f00e601d40be911f020905f6127808302fa058c77c8e2703ca1ec47fe8701056e53fc29a886e83cb1acc34d807300ee01d43ce87f7136a3bfc4848543211505f60b18ef903d5058e03a81e502c608640388fe102ee3b14106417380e601d44508895112222c40dd962510d21aac087888c82c7020c039807502c605cc0be88a1112a22444da879d0f621c04a178e6310d105f604181ef1102058c0b986cd02fa23e408287012932245ca178019120a18d404586972b3d05f60b181ef110201cc0388075064a1e84207882302fa266431a8ea504da503c4c9417d8106058c0b9807300ea0c943ce87b10f42208c3d286cd0e0209ac0be827284d724d4731826a84e701dc03a86350c5a196436e426ba85e220a0b9c07300ee01d44cf893d1162247c36983250f421e943ce88230f6226fc31a862d06aa19642cb86dc82c7079410c824f0dea05cc0b141ef843207bc0b9c17702e608360ba90c283df08640f2824f0d5201c403a81631fbe0d140f7933b1fb9058e04186f7041a15e4139826b02c62254199889084e70cd419b88f884d7238c19988de82c7020c10681ef00e201d413588f91212022c15b816303763f6c06b8fd084d701cc03a936b04bf) (q (ReplayFast.packedGroup 6 0x10bc0b782f900561c6406b8a8b00d201843098a6114320ccc0454069979a57dc297814b017e0214398880100d2160c7cf83e91f4d01a60f9824e80b700dc01480fb0e0208ac29a86b321f61454485801b12fa07a417e93070d3a58ea025c69d0b7e180c0d28274806f1c044ce80372202027201bc70106da00a44ce801b0e02391c32a846101ca1a7497486bf006e4b7c025842f0902016c27180df00d217848758e7b0d121a0cb4c8c350c96047c76782ff03b20a2402485f7154a2294295824d00ae02fc98c81970e62070c22a8f8880d3138c34e843d077a58ac0898c351d9e057a02dc02903d21a7494e92fd0b7e10f41de82070ba609d40de404b8052012c94e92fd0a16549201bc50b006e024c0254037933a4ba43808655006e1afc01481e91c8e1a7402d929d0b7e180c21e895904e9016e380899d25d20c4c32a8029003611847e0832b0a660aca025c7010caa11840728de30c95006e00d914517ea1ab45ae40298e020284025867d0d8600a4187822a8053012c33e80a10e021b0c189832d01ca5344014404b933a56440e290eb0e024504050869d06da4b6485c90e7249a0c4c08a81e702bd00b60729591003200fc082802d0bba43ac0fc839300be01a43cd86b312fa0c3c3c786c10fd213ac96e932d18da291a016c32d0e0219f436180e500d20c3c05094d101ca01a4014c1130b820e1410180291aee1782000c0a1070a02941a283150442000407e81250096053c016805b0bd241ac2358ec7045a4172052c111002500c60d8803080b730d409285e920d500c605280e5006216fc62d85930daa036a018c0ad006217742e0832d070a028405780fd068a00bc02d83152d2a00b2057c01f065a0e1401885e11aee1f1c017844716b900c605081f9015a00c407e81928063039405080a5015a00c40908592806302dc5c58469229a037401840ad89b64b62052c32d01ca039c05280ad015e02c42c985690ed9039e073899d0026042474f40e781fe004c0738e9e81ff1a2c07f90eb0d021a1c05080e50e02430c1b686c3062653ac1d582f31c3615fc1649032849f411c1178fa483e31b3c319820e8327049448e89c5137623640c2893a831307c402f41858d52064a050c18511ce121c1c290b508f601bc23080a10e120ca434e8189064d048636a8753024109362b68896844b0cd416887b70f221c8c1a99413044a43a2121c6d11bf908ae380942f0e020c4c92642278456089c642953d0c26317a113c227045703f46444227844e1abca0c8c5f01ca18646414227990e2c7400c8bf7044e2a7c11585870c6618c463781c5190508ae58e81f925fa39f2113c6350b0e07e410092fd19050866196809a841f441c3368978841b346432a40cd841e03348d985e083e70fc41f48f9c83df094494e41eb8db60d5c1a9826f032e2fc20f2cb3b066e2c2a023c04704550746023918c838f011c3a341c3808e1f3a0e0c047238d06de00f852c834b0be48694183873607fc31b82430cd619b42eb93b303a1036e24d80da82ff2a84aa08ad482fb44046f4417589ea55320b8ca75040905b627a8204824f03f46b781272a7a3352093c1270c3635ba093c3e502ea049c5b1816d02fe4b7c5ec82d12202060c94e83930a16144469a801902e105d647d817e824f4bfc09380191a6a05b40c1831305ca05f2093cc9502fe05b40c18a4f00c21abc0ba8a3d275a342c6ad81c30376203c3a8958d024d05b60b68d62830714643aa817f8c2635a20bec0e51ab6293c0ba8bd925be32545b18177837603bc0bb874f1d7505de07782de82eb05d40bf8d6f09e6443c69a4175949e13fc27d8d6f25fe356a0b8ca4f28da55320b6c16d0c2e35ba0b6d53d0c32335208fd1610d3e2cda060c1a31951024611b8eda80ef0e241c7860680eb03f432d407388aa11642268b930e3208bc940904b09be4122013c0e524b1008e0398a39004e295453180650d3201dc52d85bb14ce008c526811f044e157c31986cf109e3c8c84e87f50cbe3bfc776831f0121008e0138a5514c601dc52d80731472157c01186cf00ea286c0328565092a1714ad589d880ef008c443853c80e7008c44380730a7a296a039c065004601d450d808b05a61c240138a550ae2298c36786990c6216ec6f690a3149a155c3ea8df528ea27640fc86688047008c5228a6300ea286c032832b00e6276404582d3018228e408f86d50ad217e452d84a707362ec403b940702a6529a060c57500ca009c039808b05a6298c4ec863500ea286c011840d00321b3c34c86dd118a1e4419780110bf2129c060407380ea286c0118073038a047c050c70912ad01ce52d8075143601941638073103e1e44050823b1ebe04760fc80d28143296c039881723e601d450d8023081a0194050811f0ad20e74756808a81430b1c1958575012e375c225804f272901ce03a8a1b058e008c206802700322914531843b147215d404b8dd70bda112a011c11d047602845228a6300ca008c52d8e9303fe209c4098e3726e601cc516402380ea286c1638709004e2954531888712ae07145268a3916d228b474f80232772195208ec0751436028408e81f906e904760508027003205b453181c5147218cc08e416d94c6296c3188027003204760328587012102864ec806503f601940458a6313b218d401380818032161a013c0e50142) (ReplayFast.packedGroup 6 0x1a472480c102f205ac75a8e171c560c7c0ac4053833e014c00a88c900f63ad417e81ec800719c433b84e9002a015c001808f846e3b7a02ec2f9011e01ba001c057014a015c00a86e50caa121c00182371c92240c02e8e94814b0fec00a80a5014f08dc76840a5802a24c4048409d80ae005411b8ec880fb01746d940579ba600546dc86e50d361a7c03e80871b9e137c6e4805708aa027429683e5090e11d420186551b8a000c6e5806f0f9a3704147819f038e031c6d58135034636ec30a82af00b303f402c8db2813b1a7434f848308fe001c1e08048810f00546dc86ed0d361a7c0e68da501c255448b08da1050e36bc130813d034e0206241800680fb36f409d812d119d01ee00a819f03a207041478e9480e31a6c34f85b1219101a600a80c5017a37c202ec015045e08b46dc40598bd60492028c051002a1a74376869f04122abc73083c9088e013a025c0590093012498d8dc880930fa41f88dc4802b012c02e80150ce2045402486750c060f8400190f4803b03f4011401580ba0bf402e801d002a1a7434d82090175017634e801504121a6c02e80751ce5017602582cb011e0b0c33a804918b602e434d810d0631012e02580150ca61a6c18a869d041239cc0538a690696035419a8ee4809719c433c869b00960a8c15096148097005468c404980921a7400a82090d36194407e81250cb6399c2f48e8c809346d41508223003a005434e869b0cb60bf4739400f8666223a003c04b25fe001c007807100ba2cd2003c00f009201c4025800700d225ec633400780e2001c6078069801e0176a4c804a800f0174007804900e2012c005870100f6149497680070f1206ec3d89687293233b202ec00f00e2012ca4c8cd8801f017401f804b0092003c034808100f600647d895810eaa001c27580ef19b618c4107405d80d2020403d804900963ec402e8b3b1996560467880070c62255202ec0690102017400c8049009601f465f8579010e01ec1138c9900963ec4ac08755198e001c27586312a6901f6034808100f6017400c804900963ec403e809d18c256043aa8cd1000e13ac31880a4813b021c02540638af2018a03ec07d00d20064024804b2b021d5400384eb01de32f203ec069010201ec02e804919320064597809d1f6205ec2bc804b101201f2056c3330af21b747d78eed047a1e94330812906410276024806900962c64043c30d24f101f6406859d2b02001a039c63912b5017603e80690096012402e830f061a15a42a78073253a4bf42df8923020501ce03d8a6f000e326400c804b1f621d5404e84eb010e1b743d88791182a062403981bb286a5a1c54440739f62089c0398b1880fb31b402540698096012402e830f000e0c340388ced19b22cd46628c6701de06ec10b8c0e80bb01244be804a8093012c03e91b9009601a4025807d0e0a0cac056805d135a15d405881a103ea0b1c1b3804880bb01748d78214815b01f40258705016e0cac880850b015a07fc2e5869b017e1b840ab80af0c3d02fe8aa896700fa012c1959227135902de0369155032902c602588fb00b902be1ae827c815b01f402591010a1601f457e805f1676079458582d5165a1aac025910109d61c1434d8ba3165e10d42e680938d2e15e4049408780963ec40059499136e021a03ec04b00fa0172052c1bb0d2a457204ec04b00163eda02ec07119da2ebc66c808100f60174633809d00ce0cd434a86ab00e2012c55986391dda333c24a8b351fce0b441008279000d02760388baf010201ec6768cc5166a01c40ff84a919d101760388baf00ba01c46628b3505a2012c3828cd90d362e8c66791b92392001a049c48f0c090216195904f0ae6211c30f40818016012a039c0ef041d01c6025860d00d3002c03d405d8192012e07e804a80b715e4896404b80b62adc025800104c9012e0098b390096334c03d805d19ba155c0388069197501c602d8ab7009633cc02e832d19ba304c59c82d319a6253c2ba80970e8a31ac38482c716f6013c00381b72392074c664405d80f62ce40258cd308fe009c65d855b00b9016e60980131672012c669807b0c7208042c385570ab6259466e404b9672012c55b801300f6080431c8cf318261e6c3c487b10b0e016c00c8ded00e1016e0258ab7002601ec10086391826161c3cd87890f621e1c8f982d319e601c40258ab7129e075c02d849502160724677894d065e3fba02dc47f1971012e59c804b19761b54196801300b601ec034c63700bb1644609405b997632e42af88e519b9012e0098265167233bc03d8631129e304c19692b7003e04fc04b8ec7050e11fc0fc8080806f017c6d6810480534f04465401b86562e949c5400b815a2674a9e800b006e1c0400d835b2499006e380924d009611c4005804b0052006c8698fc08097002c01b92df00520b0c8cf82cb01ca0126aa28240805700646a8400b84561c0401486b321f6145400d803701f614d44be81e912162e4c17e804b1c76044c02d8ecf01ca2c9444980490a164584217816f041a0a2417c802b09d61c6406b86bb0b9601a4003825b209a021432780730016014c02e81c2810b06640cf870f2029002e02e87311042091c08d8085001501a6115870100521acc87d8515003600dc07d853512fa07a44858b9305fa012c71d811300b63b3c0728b25112601242859161077a)))) (q (q (ReplayFast.packedGroup 6 0x2c04f8d2d00ae2d6c1ca82d102e9011e01e800b008e01f400386191491011e8dc803c8087063c01e4041808600f48dc804700fa00f4382832b005a15d47e0884702ae01048d7821517423092020c03d001600b403e800725761864020890d17a1011e67a803d0016341403e8b3f220213ac00391b9009628ca021c0c9007900b601e92df002a00f404f8058802b005401e809f0085005600a803d0a324b6401e4015807a049c00a859500a200b4024804700ad0126028802d007a015c2b98049002a049c01e959307c5014602480150376014409386990c7201c42b982010c72492460087b280e3165436680192869005601e807b005a015c043857300f6049c01e80150e06147403884f6802b005401e408780f600b401e808f0016015c0438d2c811f01ec0168127008e2f3a043c03d0e0615bc0248087024d01ee03d808f00a208040938049007a0294adf800702da309cb348d30814b01240288201011e02940b68080814b1834697408f807a1c0c2b78051040218e4093851d011e029435993ac814b00f428e875502fa2f4c33f85b917aa3c04076839323fa0b8a047c071282901ee0288127137a0412015c4a501de00aa028c12700a201ec0478067008e027c0168bd0813f00f4a9e809d8c32001a048c4fb000d023e0288ad7009200f404784eb0a2a142c00381711591023e03d834f02fe2b540288049007a2b5ca9e800714ea082427d8061200a555c7b5407ba5fe00f2028c34f007a172c01680510e0601ec0ef81c5013e059203dc03d00a21c0c2b780490b9600b40938a8300f62b24043d3cb0a2201c203dc03d0e06148428e84a10759014602485cb005a049c01e807b15062b54028958d07c501ee2e5812700f6019c023407b805a015c01e4049824e01ec4e88a4b00920804b34808a8093012401e407b84a60cb4093807b146615d4075407b93a210bc52580671466049c3678a3b0ac218cc045832d00a70ccc01d40478032011c029807b0f2a3c9203dc3350d9a1a643c48809282647e404380ed036a01ec1a9826313a243c451986331495021e19a835500f71ecc3cb8f2480a70cd401e83e3223603bc3d887890016215c6964047866a25d401f8a47279603bc3c3878901ee42243d893c31c6a0d4c1aa829b03321164063804680a32a0c56489d102c62b52016c03d001600f401686c500f62b5c5248d5f2aca049c0298d050c66019c2888d2d04ce03bcab6803d1abe014c68286330e0615bc34c881506660142029c32d0ade1d1461b402d80f600b40438053007a1c0456b80670a6a00646968a4909da05da029c0530079021e005803c805b00f456a802d1aa901f6a9e803c80f700f40058d5f1b3a014203bc74509f100f607e8b6100ee35840ff8d6b00ee358403d803d1a12148c0338d3280f72b6c61e8b6100ee3584100807b007a0404684407b807a01ec03395bc80f72d8461e82d3007a56f4a49855500ee35844c58adb040201ec00381270a360b743c387890f261ec403e8bd70c1a3ff40928c930e16075c4888ea302a21214051407d8d560cdc176407b80ee18646b04077807a342403b86331ad501de61e8b6100ee00f407280a12926324c12e8333024d01de01e80e52926162461e8077024a4bf40fc858716c101de56d8c3d007a0394a498589131614f46998697024e24cc6b5403d9316049c61e803d1ac2039400981c507a20f646b58adb1a6600640928635047e18fc34b8c9c807b000c2e5857500f60cac38486f1179200f456d8097058e466423d847102661e6400890d300ee072a01ec07b1ad630f44c38b610b761c24100803d082248f4553407b987a049c649833300f62b6c12c8b6080f72d8461e8127137a324a038c3350f0e1e2484487b1153a38d2034c4ad000d01761cc800680b3002c647405780162f42029d53d000d01460058c36809707fc102404980162922021c00b16b500560058d548007000c376804900961a7410480431cc200543d3804e8097012c0018409002a014476d82331d0d01460e680030dd61bb434f805301c6005402840538092000c00a814300a3384c1198e168097000c89f80030092012c0a180511e9d012e025805180920524001404b80061bac376869f0165012600180490812012c001812b02b9012e001869f02ba0384993404980921a6c05480070006012c77583ed00a1012e024869b0152001c001804b1dd20fcc028c1391de5012e001869d0d3e3662024c69d0d361a7c241847f000e0f0477480fd13e1000e02586750ce2000c301869b009201646e44049809619d433880030c06005434d82371daa3a542f580888007012424184870006117c00a86eb0dca06c4622876c80970144025807c80a300543728655046e08d41178e6f20e23a52025c0150dca078c32a40498092001c1fc8049010e07346d2812d1b7901260258dcf00a2001c024869d0d3e012c6d180151b7208cc6d7404b802a012c048805189b2000a025c0070096014c00a8ed50462014473f405387e2001a001c003046e015a001c0530006001c02b801507f23b6a029c003013a1bac34e86ed0d361a7c03880530782111c23f92f30321014e001805700a60fdc0034053802a029a001c09d00ae0054001808f002a1b9432a840307fe121c1f2805d046e3b4476a8ecd06f611540cf83cf0f8a47148cd80530186) (q (ReplayFast.packedGroup 6 0x2f407dc0fb0046046404080df0666008c08c865709f102f608684f90102008c08c80df06660964096856104b9024e08680fd0126156434b8023023202040a780bd01f6213c8f984f901be0ccc2c38d2728b902f6040852f02a21564011811909f20f5c0a981770046046404081510d2e053c2c6888f26b204b40da80ed017a061c259929a8127020407e810b021a1564049815f02ca018c23d9374812713e404980fd02160434084800101be0b4c8e48013003a041e0838e9e82eb1aa478681af10c1024e04080fd021604340118119029613e400983d901be2a3c044833305a616dc354809281fb03f40ba80e502bd05d627c810d0ab203f40ba41778666037a0bac0fb01ca0094100858701bd03f606f810d0ab21a5c01181190102053c199832d0ade03f442786dd001e47cc3c881b514fe13e207ec08100460464199802704b213e2012c0fd0049010e07e804282e303f4542402781fa009a0b7c0fd04ad03d607e80f4806b03f401a416d81fa22ba0b5c0fd2911059607e925882c703f424b415f81fa3c4a0aec0fd14e1056607e958882a303f49c9414f81fa54720a5c0fd2965052607e895e828b03f446c414381fa271209fc0fd180504f607e8c9a827703f467f413981fa2f02099c0fd168d04b607e8d24825703f463d412981fa344a093c0fd1651049607e8b14823f03f4583411b81fa2d5208cc0fd1955043607e8d4e821703f46bf410981fa26ea081c0fd15a1040607e8ae481ff03f455540fb81fa2bda07bc0fd15f503ae07e8cae81cf03f469440e381fa3172070c0fd1aa5037e07e8c5881bb03f461140db81fa2a6206bc0fd1721035607e8c30818f03f448e40b181fa2e0204cc0fd14f5020607e8d94804703f462c8099002a02046ca870901420b1c0128695005a006c884807b1afe353ca4e8d2524b20e6c27c81f70a1e008c5bd8bec81330264040c0fd09f22bdc063802504023c4c62c8709010235fc05880150aae161a040c0fd018e009430c8080818f039407e8d7f18b213e416989bb018e1c2429e8d4f016200548e4810f0045031e07e8d7f17da03f427c869918b2365438480130162263400a94b30a1d02f607e86971afe3654a8e8015272602f2062cfa3002903066268635152502fe20680b78a960052051d223002901561ca8006803700b419586df0daa1b8400a801b058e375c13f8055039e2dec1b9837712ce3a149a784290316050c419405580360cac16382870f52006c19582c704fe497c2bd40518dc21f1cb0f818c80371b841958051039e028c36f8051039e046437086d5005a0cac1a78b7b06e6259c8a9801b269e025c13b8429016e176c42a86f30c821cfc39991eb051a01548c981be816f01440e7832b0dbe0dcc5bd837722aa3822028c6df0656014418182e70dc21b5436f832b0a720dcc3d4801a80a3055c36a80a100a2004425880b70656004437086d5009e0a0c9ef8e69162d02de370832b06ce028e13d81b303190146370832b06ba1d5a016c051058e02dc01690951f424774242847301460c6205bc527220101462b7802d0656211c02881d7058e1d5c84a40518ade055c028402d833a147c24180a1033600b4054c0fd160500b605084830a3e066c1e0809f0ebe44fc3894025804a02a465180c5018d00960168c4f16e60b4c01280c1004500b65b98c4f0152328c016948b1e260512012c10f189e363c5f283370d5635d45b982d30d3202a4651802d221e00540128d450126348c430879d1b5a18846c540a996e602dc627834f15f2363c05480d6816f0d3c57c8c4f0d3202fc00a856f016e03542ad85591a36351412c8eb301da29cc4d140b7989e0d3c57c80b7189e0d3c57c80d78cae2bb2060c0bf002a35d48e480c0817f15a40168ca31e5e2dcc06b80db1a36363c6278af9017e035403385611a89036e5b9802d1946363c6278af904b22bb40168ca3137a2dca06bcf13005a328c36a8d8f013e02a206ac2d30da651742c380c30dba223c8f98791036a0c8453f8255065a2bb2064c709009102663848098818b313c1a780c517ca2dcc16881d7065615bc9348d8f065e1aac5fd879505d90316651870b0192026406240c99946031e57680a5189e362c5398b73043a08246cb8e6d056a084484a40c583362d240eb819b0ade014471e875f061651a43d487328183019c6a240bf994603146ba8aed0da6346c56284af018202fc6a28693019651743d28b731a4e161a060cd751a36156c2b080151a8a141c06040bf817e3aca062cac51a36157c5b9821d0b0d02a662793850d9a0cb4033801901522dcc92c803a8153313c9c280a881871a6442740c19aea363c78f80ed16e603043c39229189d03065b991f30f5e1614627815312221d7465140bf81da4ed45b940bd891e157421840bb8daa027a05bc259004d02a612c8b7281330cb4054400380060262059c00304f902c60018ba2815f000c10f40a980062682053c0032b4902960018a96813f000c99b408f800623b2043c0030bf501f600185f480f7000c853407180063c4202cc00316bd015e001934080a3000c86d404b80063752024c0030de1011e001868e80872e041698c5c808307fc6be403d8ace0052016c0031b19005601e899d002a010403e8007005a00f4189861311f63242020c04100fa001c021803d2202142c00c8047005a) (ReplayFast.packedGroup 6 0x42a006c00d1bf6011c195801f010a2c1402c4085801a37ec195910f010a0cac423408582ae032202cc0750412187c064400d808e03e402c801f02be00942498393010a05a40498091001a0e94a8b8023029e04b42dd808e801b0244023801f02be03e402c8085001a024a048c047065603e402c8085098e443c00e84931b9a05b405780910e7a0322049c169036a007c263910f003a3cbc01280ed0146053c01185bb012637340b6809104861d44091409387260094047c1910125021600f832b008e131c07c8493011e045494c8085012a4fd405b8151090e4a8a042c01f221e0212047c32b0362023c05e80c8811f011c07c805902a24e2c0bb801f221e02ac8d980859b9a021202cc32b003e1a1408a851303ae04444c081510319011e0479585092613441c98eb3008e009402f810500af08040804047ab0a053c012808f0c72124c26883932b523acc4038eab003a1ae400f80bf1da611bc042805718e20804ad594eb2af2155c3d980bd008e16dc2eb881f0f221e6c09f81bb2491015e79786b9028a02c409294eb024e016405e81cb0226015a042c70900ea082404240bf829e009431c8f2f021202c4099855f26ba1c743ee85770af202fc21b4109829e009410095ab0abe0374080c2d301774b6c011408fab0a007c04c80db05a6124c2688393004a008c0ff92da808702640cb8022806f00dc0bc8575006e04ac07380fb011e15d406e8333021a15cc09d848f0ade04a40a486d90dc2004c0ba80890212052a01bc0bb021a1b442aa857326fe213c3fa8037008607540114043817615cc9bf8037021a035411380e10666010a05dc555021a1b442b9937f0dba1edc42791f30aea04cc06e812b01ce15542c382d30dde581c922805304aa4aca021c5550dfa197c0b040378ade04343688573008615e401f86970aaa15d4094810502f2213c8f9813d06661bbc02f803711c200ec2c382550201010e086857501c6039c0588043004a02ec87b92ec808715d4073804302f318cc0114043821a010c3688555009e058e0fc802e82c34274011408f8aea00940b18575021a15540ad808f0826008a047c56f029e009434a8555109e1fd42b98161011e046c058939d00bd05860718105273a0352047c555011d056e09980dd011f064c2c3402f805e004a00ac15b2a2e043400a406780be4c9408d406387360652030c55702f2018a025c699010238b2016c05d0049005e03388048023046c0fd8102800703b40eb856f0656062c01691dd153600440d6804b212a005c047800302c23a5c1568500802f06b489b80172d35012e8ee849c802315bc07681d70656062c0168a9b2d36082c00b8061009645fc008406183ae15bc0768a9b005a5a6c00b820b0656062c84a81ab02a20182085c0071ec502de08580b6832f00942dd863102e226420cac69503f9064e01281ff001e01d20c8c5570ab604a20c7c00f0132049c058881f0f6e06267fe812481a31b34058406181a202da003c061000d0606309800682ff0fa4003417d89ea001a0bdc3f9000d05e6276800682ef14bc2c9415b8a5e10aa0a8c52f226900562a68014825b154400a41218aa60052088c585002904362b480148217159400a40d18936005205ec6d500290146196805081771a54717400180160002057cdcd01a102b6005801280f312940574071a7d20132037c5591979019e2e584ee80b30ccc36680fb0aae02b2007c12500de008c07a808900ce01c400a80bb00e2005436a80791e5e02c4366804d01f6213c8f9880910c200942dd81270666017c196849b017a003c33086ab2c0e047c11d8059096a5172007c04d024e02c419980fb0d9a01e4797880910c21f543f280250f16206416a811f003e003c08d81bb0b32388400e810b000d02f6026812701620ccc32f866d0f160c8c2bb8b9480e303ec05886cd009a01e47978127066601c402f80ad8bca02b2038c32d00de18f403c802500e2380404e406780ce1b5405e801480df013409380791e5e009405880fb00de0054086805f024a008c088855b023311fc099411186661b34404884f14fa22ec43091f30cc21bfc29b8b86821b01bc00a804d024e01e479780b10d9a03ec11e8333024901be01186d5009a049c03c8f2f004a02c436680fb024a0ccc0338809109e22ec53e886123e61034037406784a6027c033801880df1bfc330857700de0c8a05ec5590179042e28b810f283a047c2bb86ab0b3504260f7811080f301e40a2812080f301e40e28133002a156c09280b10d9a03ec9bf811b091e01340728127015a017a07dc0230c6a18cc31880990266071401240df8c6a008a057c0190ab20cac057406780ce0262057c0af002902f6033811a814354f4380942f12d9026e38086b321f614d4723409380ea2642046c05f020a3d842c3408185a60b4406b406f82a648d2027d27501610136016806f06520b1c0508709009a006c03d8b7b039e14c40ad81f5019e33dc02780051cd20232026c7090652013403786450a5a026c39e8049003a001c050807b13ae02a40308f9a80df42d403782c70e1211d4b4c8077a4d20ca400d804904920604654940480df239c1638709216a121c23a8649017201bc124402381f6019c05e802302be21440a54023817a024c00a8023023202040848569065a04840b2807701bd03f605d8014817b))) (q (ReplayFast.packedGroup 6 0x541868011220213ac07791cf0fd61e449e68bbb00de2f0a012c011001a0102011c001002a0c340088bdb03062eea00ec00b0001006e96b8054802b494c00040138d9a00440068bbb177a2a040398bb68023000488084df022e46e496b800325be01acb2e8007013a06040058b6f0912029c000800b16ea00345a7910109b6135c288805f25ae3f041e08b43002a015409085791f39003e041805e801354f4000400380024b5c000867b24ee0c4437192df0012006c001871502fe1c4c4c0880318321ada004c0010e0a055403695570699000e00092df0dc219ec93b83cd02820c4437188470eb6117420690d3174211f2000c00d001e000402680030032008c004801101a90026011801301de007401180030012003c1858081029e00649bf804d00021f5487b803105b9008e001814f001e0064004937f000202c402f882d1022008c08f830b00ce016c007801f8656007a011c003024a017c08d800f009a026401180b08027000c004800f009a004c05880990236017c09280250616047c011d261004500969bf8001000600640a78013105a1fa402f811b001e0cac00e91d1003f02f408680c88027003c026814f000600649bf800102dd000e23f800f01ca013410480750006004c70a80a480270394007856f03ae0cac02680090026051c00e93d3016a13f424180e5001e013410480750152001c7b34013801e03940268009041201d42418b0501520f04814817b1ecd00260098009003e07e40078709009a000419582091cf601240a78025039e0dc41bb80cd01d23cc2012c00f009a007c104802301ca414c195800903f21c24000801d0606055c2fc81dd056a0094081841101a900960a7802a8027007c007804d02e60062004c00f023601e400f800f009a05cc00f800903f2004c01a4009824a003c0268099003e4dfc01182090162002492d811e803f009c00c8025005e003c026801e804b0094007804d006100960078e77004a0cac2ba80c8804b39d40138019005e003c02680010b0e056c06a802501b5009e00780e5032639dc0524025804a05c40314013823600049a68068801f00a40168013001e0264058937f0002006436688090f620622009c02d004e004c00c80010b0e00c60fc802f00e9009e014802d0032009c9bf8001006e0352009c029005a0064013937f000200c40098037806e053c07186dd044a035a01bc1f7021e0072009c0010052009c0168019006207dc00e814f05a60cb401b8143009e00ec60f8193020e004a01bc33304b900c601b8028805b00a4016811b0062040c01bc04701a900c601680e1023600a406a81590cad00b6013802d0232034400780e50ac2010a016c0e5004a009c9bf8001005a1e343c8881b006e038c01880db040238dc011403781ca009436980cb0dba156405e809f00ae00da016c0e5004a4bb401480e5004a009c00080e30062036c100802d05ba207c1e5403181ca1b34012809f004602f42dd855903fe2642016c7810f6e039436680250b2a0804a06819501de03c42b082b703d500a6093813f05a6089c013802901ca00940168559017a027c07f8201017500b601480eb0d9a4dfc00086dd0f220394012813f25da049a014c13f01d61b34093937f0002006436e879100524bb40124029a6fe000407586cd00321b743c8813f024e058c3cd40278052012c07f80eb0d9a049c113937f000200c401680190256213c3f98026809700a407586cd024e089c9bf8001027e59443c880cb0dba04ac23f8018805300a406a80e102360b4c19980470d22040a023c0e1066600040f0825d027600642ad80fc8053053c9bf800100520494058800f06660264023804b0ac251ba025c47b0265011e02e803580260092014c14f000200a419680310032030c3f9802d006a009e1c9839b004a4a742f080891aba008c0ae80c700fe009a016c1c508f600b201ac14f01ce014c06e403181ca0094241805c805300040148031004a01742418034806f11fc959403580020064046403181ca00d2014c14f12aa00742ae839300522bac2c3810f01ad00a60fc85e100e90006023814b008e000401181650c660524013c031018a23a2000c04d008e00040bc80dc8003011c000817901cd00060238029004e0b9400081648053011c0bc813a804f011c0148179004e04a2014c0fb00960594014833302f204aa014c2d32392007424786d902ea022497e85bf253a086c01181f9072618cc01b801310720c5c0a4847502a603b4014404b82f204e2023c047004a18c40114047808e01261d88bcb21d5011e07d804b0092011c0e280df01ed012e0e280df01fd01260e280df01b5011e1d883d90046178404481f90309004600885868067003400c402186560434024401f823603ec0128075003e017423d816a803f008c0a7812e801b564400f8025001a027200fc131001b564400684931b9a00842848033196a0ecc7088f07058241fc11480ed0b6e07e4044814b029e012c00f40338066003417d4033ab22022401080752b22008401285b90a1200342498dfb2b720e4c07680232872007e011811f013202c409280f500650036006800b001a007c1d98012803f00346fd80ac801b15cc006850b224900360068047003e03b402c8dfb0726008c01280752872063c71b4059801a443c023801f063a007403a82092552) (q (ReplayFast.packedGroup 5 0x64036400b80d600440134007801a01ac0138031005e00dc011800501de00b42b081f0800b002400f8005003601ac038801d16de0104021804f0026001c0058651112d002e03388f70425001e0358071003a2dbc00d8065000e013c0108b750086002c02e8b11066600047a84013803a01c40358b6f0042018c300400580360194003802100d601c400e8b6f0082010c5ba800f09aa136402f804f0002176c7ac8005002a1bdc2bc863d112e1dbc7a88013008a00f49fa8120800b01ac0388b6f0086002c2ed8f5b00fa005402d80051b01006e0358071003a006c5b7407180120272005c0090015012e05e804a80db083c3328667239501ae00481808027007401a8209026e004a029c0350ca90056029801480d3053400a406785760052031c2fd002900ee01d801480bb0bdc00a405b85e20052021c04300810046008804080b3036406781868037006c0204017802e017402a81da809704340254057801a0f02029c2f3010d000604d80008007000c56f404f80063232026c0031381012e6cf800080933c240004047933a0002022c00324a1010e001813480831d54000403b861e000201cc529000100de3578000806b1c04000403180063282017c003044d00b60018c748057000c64b40298006285a013c003193d00960018ca4804713ac36080008017000c00580008043000c010400b813a002c59140218626005200fc00f00bd006e28c8000802b4ba40004013a1860002008c5110001003e97f8000800b0ccc588400380024bfc00080031f82000400680190022440427580130016009c0028015007e003ca3b80230036059a00ac01f0022009c07780130306000400880ef0016440400a8003061a13ac38280212a2a01bc3f5938317cd007e000800d000a002c31d80250032005418680111842161c546804517090016000800b002a0c4400f800523f6000416390b50e0a01da013c0010016004c0068019002a0c440088027147e07fc31b85870115009e000800b0026440400184eb004e1e343c7881b0fd200a4038810d00364cb2014c001001a006400a830d0622004488084eb00721374125818307364ff2013c001001600541888011004e00e40694027800200541888011023a007e00082c7002a02841868d1706e9004e0098001002a0c440058a3525ae0272009c027003e000400980110016091488084eb0da200a40778fad239d00a6000800b001a0064008863b008a2aea009c0010016005418680131785009e000800b2202000c00884eb216a01c431e810d005203bc748802703fe3072014c001001a006400a830d220213ac01f8bb71a021aac07940278002) (ReplayFast.packedGroup 4 0x4801d000a001c00b8001008213ac04e800b001a011c019800f01de01b40dc80c105a60ccc10b89a32ac23d94001400f94ba29644ea96590115003600880168017027400b80410002010c01b80050096003c02b800b0072027c10c871300aa00340148c1c801f0cb42ba8027012e01a401680508017011c00b8021001e191c324800b2a8a06a2007c053164a018c5d3400baa8a005c3248647006a07e4000804b0ab20cb4903809d008213ac00280b900b2054c00580552a9e4e5c2098a5880173474686827100dd0006000809d002500060158007000a027400d8001004600bc15b84110015000600b8007000a003c025801b008213ac0218699006600c42bc9201002a00ec000801f037654d42ed80270049005e0358017013a006200bc09d008e00140358a5702fa03bc00b804b1d22312a00bc00500d636240038ae903f60adc35e8c4a801b003400b4035801a08e2018c00d007d00be0068d7c805b00d400680b280570034ae54029806a0122013c03500f50096006946a80470034566401f801a28fa00dc00d1a8500660068d40802b00345e34013801a351a005c00d1855001e0388025000e011c0144007800e11fc006802b000e002c017800900c2012a005c00d005e01ac013803700460014077804d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39708 : (runProg 6 (evenMask 217) (s39708,get4 s39708 0) p39708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h64 h75 h78 h84 h90 h93 h104 h107 h116 h117 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s39708 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,Z7398,(R u1 Z4 1)⟩,⟨Z882,(R Z4814 u93 93),Z882,Z882⟩,⟨(R u104 Z1851 104),(R (R Z5517 u93 93) u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2662 u116 116),Z6076,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z247,Z4031,Z247,Z247⟩,⟨(R Z1125 u118 118),Z5211,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5610,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2957 121),Z6376,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4379 u93 93),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u75 Z1379 75),(R Z5320 u90 90),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R Z2263 u43 43),(R Z5716 u127 127),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6576,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4633 u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1689 65),(R (R Z5417 u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2426 u43 43),(R (R Z5849 u117 117) u127 127),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3534,Z6826,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R Z7502 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z4839,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1902,(R (R Z5538 u93 93) u117 117),Z1902,Z1902⟩,⟨Z2726,Z6236,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z5239,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),(R Z5639 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,Z6420,Z3018,Z3018⟩⟩,⟨⟨Z564,(R (R Z4420 u93 93) u127 127),Z564,Z564⟩,⟨(R Z1469 u30 30),(R Z5345 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2282,Z5745,Z2282,Z2282⟩,⟨Z3337,Z6650,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z733 71),Z4675,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,(R Z5439 u117 117),Z1735,Z1735⟩,⟨(R (R Z2480 u40 40) u64 64),Z5954,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3594,Z6863,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R Z7596 u28 28),(R u65 Z63 65)⟩,⟨Z1034,Z4863,Z1034,Z1034⟩,⟨(R u104 Z1954 104),(R Z5566 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2839,Z6298,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z337 7),(R Z4272 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1212 120),Z5263,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2167,Z5665,Z2167,Z2167⟩,⟨(R Z3118 u116 116),Z6472,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z585,Z4473,Z585,Z585⟩,⟨Z1585,(R Z5366 u90 90),Z1585,Z1585⟩,⟨Z2320,Z5774,Z2320,Z2320⟩,⟨Z3385,Z6765,Z3385,Z3385⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4720 u117 117) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1759,Z5462,Z1759,Z1759⟩,⟨(R u121 Z2541 121),Z5994,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,Z6898,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3882,(R Z7693 u28 28),(R u20 Z161 20)⟩,⟨Z1088,(R Z4897 u127 127),Z1088,Z1088⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5590,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2941 57),Z6340,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4316 u93 93),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1312 u28 28),Z5293,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 (R u75 Z2225 75) 107),Z5693,(R u107 (R u75 Z2225 75) 107),(R u107 (R u75 Z2225 75) 107)⟩,⟨(R u126 Z3198 126),Z6524,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4552 u127 127),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1642,(R Z5395 u90 90),Z1642,Z1642⟩,⟨(R u62 Z2365 62),Z5826,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3469,Z6795,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z828 1),(R Z4786 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1808 107),Z5492,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6042,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3707,Z6979,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R Z7413 u28 28),(R u1 Z11 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4819 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1862 104),(R Z5522 u93 93),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u52 Z2668 52),Z6092,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4191 u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1129,(R Z5223 u93 93),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5615,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2961 121),Z6390,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z4391 u93 93),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1389,(R (R Z5326 u90 90) u127 127),Z1389,Z1389⟩,⟨(R u107 Z2270 107),Z5730,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6592,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z700 78),Z4643,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1698 65),(R Z5424 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2431,(R Z5856 u127 127),Z2431,Z2431⟩,⟨Z3564,Z6836,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3806,Z7542,(R (R u65 Z34 65) u67 67)⟩,⟨(R u52 (R u20 Z974 20) 52),Z4844,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R Z1921 u117 117),(R Z5544 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2741,Z6248,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z321 71),Z4236,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5243 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2141,(R Z5646 u127 127),Z2141,Z2141⟩,⟨(R u57 Z3029 57),Z6428,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u75 Z573 75),Z4437,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u126 Z1541 126),(R Z5350 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2287,(R Z5752 u127 127),Z2287,Z2287⟩,⟨Z3352,Z6672,Z3352,Z3352⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4691 u127 127),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1743,Z5446,Z1743,Z1743⟩,⟨(R u104 Z2489 104),Z5968,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3610,Z6885,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,Z7617,(R u65 Z67 65)⟩,⟨Z1049,Z4877,Z1049,Z1049⟩,⟨(R u104 Z1965 104),(R (R Z5571 u93 93) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 Z2858 120),Z6306,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4284 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1224 120),Z5269,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2180,Z5670,Z2180,Z2180⟩,⟨(R Z3123 u116 116),(R Z6494 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z589,Z4495,Z589,Z589⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5372 u90 90) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2339,(R Z5779 u117 117),Z2339,Z2339⟩,⟨Z3412,Z6779,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z788 78),(R Z4770 u93 93),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1763,Z5468,Z1763,Z1763⟩,⟨(R Z2556 u117 117),Z6002,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,Z6923,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3983,(R Z7737 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1097 u30 30),(R Z5193 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),(R Z5594 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z6352,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4332,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1359,Z5298,Z1359,Z1359⟩,⟨(R u107 Z2236 107),(R Z5698 u117 117),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3203 126),(R Z6538 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z679 78),Z4568,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1650,(R (R Z5399 u90 90) u117 117),Z1650,Z1650⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5831 u127 127),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3475,Z6799,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z845 65),(R Z4791 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1821 52),Z5501,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2620 52),Z6050,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3713,Z7003,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R Z7447 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4824 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1874,(R (R Z5528 u93 93) u117 117),Z1874,Z1874⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6110,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4199 u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1139 7),(R Z5228 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z5627,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2965,Z6402,Z2965,Z2965⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R Z4400 u93 93),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨Z1439,(R (R Z5334 u90 90) u93 93),Z1439,Z1439⟩,⟨(R u107 Z2274 107),(R Z5734 u117 117),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3320,Z6608,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z704 78),(R Z4648 u127 127),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1706,(R Z5429 u93 93),Z1706,Z1706⟩,⟨(R u107 Z2440 107),(R Z5864 u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3570,(R Z6847 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,Z7581,(R u1 Z38 1)⟩,⟨(R u20 Z982 20),Z4849,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1930,(R Z5549 u93 93),Z1930,Z1930⟩,⟨(R u62 Z2777 62),Z6260,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4251 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5252,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2149,Z5653,Z2149,Z2149⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6446,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u75 Z577 75),Z4448,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1554,(R Z5356 u90 90),Z1554,Z1554⟩,⟨Z2299,(R Z5764 u117 117),Z2299,Z2299⟩,⟨Z3372,Z6713,Z3372,Z3372⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4703,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1750,(R Z5450 u117 117),Z1750,Z1750⟩,⟨(R u104 Z2498 104),Z5976,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3615,Z6889,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,Z7637,(R u65 Z71 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4883,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6316,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4295 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z5275,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,(R Z5683 u117 117),Z2187,Z2187⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6502,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z598,Z4516,Z598,Z598⟩,⟨Z1614,(R Z5377 u90 90),Z1614,Z1614⟩,⟨Z2346,(R (R Z5785 u117 117) u127 127),Z2346,Z2346⟩,⟨Z3434,Z6784,Z3434,Z3434⟩⟩,⟨⟨(R u78 Z797 78),Z4776,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1788,Z5482,Z1788,Z1788⟩,⟨(R u52 Z2572 52),Z6016,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3663,Z6934,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3996 u93 93),(R Z7755 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z5197 u90 90),Z1103,Z1103⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5600,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2949 121),Z6360,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z460,(R Z4356 u117 117),Z460,Z460⟩,⟨Z1368,(R Z5303 u117 117),Z1368,Z1368⟩,⟨Z2255,(R (R Z5704 u117 117) u127 127),Z2255,Z2255⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6548 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4584,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1655,(R (R Z5404 u90 90) u117 117),Z1655,Z1655⟩,⟨(R u126 Z2391 126),Z5838,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z6807,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4795 u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1828 52),(R Z5508 u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2652,Z6058,Z2652,Z2652⟩,⟨Z3729,Z7301,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,Z7490,(R u65 Z22 65)⟩,⟨Z958,Z4833,Z958,Z958⟩,⟨Z1893,(R Z5534 u93 93),Z1893,Z1893⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6128,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨Z296,Z4208,Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5233 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z5634 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6410 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z546,(R (R Z4408 u93 93) u117 117),Z546,Z546⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5340 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2278 107),(R Z5739 u117 117),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3326,Z6632,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R Z4659 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,Z5435,Z1726,Z1726⟩,⟨Z2461,Z5903,Z2461,Z2461⟩,⟨Z3579,Z6857,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R Z7590 u28 28),(R u1 Z42 1)⟩,⟨(R (R u20 Z991 20) u28 28),Z4857,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1949,(R Z5561 u93 93),Z1949,Z1949⟩,⟨(R u62 Z2790 62),Z6280,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4263 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u20 Z1194 20),(R Z5257 u127 127),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2160,(R Z5659 u117 117),Z2160,Z2160⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6456 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u75 Z581 75),Z4463,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1574,(R Z5361 u90 90),Z1574,Z1574⟩,⟨Z2313,Z5769,Z2313,Z2313⟩,⟨Z3378,Z6724,Z3378,Z3378⟩⟩,⟨⟨Z776,(R Z4715 u117 117),Z776,Z776⟩,⟨Z1755,Z5456,Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z5986,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z6893,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3878,(R Z7648 u28 28),Z141⟩,⟨Z1080,(R Z4890 u117 117),Z1080,Z1080⟩,⟨(R u7 Z1997 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2935 57),Z6324,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4308 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1277 121),Z5287,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2220 107),Z5688,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u62 Z3188 62),Z6512,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z620 u14 14),Z4536,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1635,(R Z5390 u90 90),Z1635,Z1635⟩,⟨(R u62 Z2354 62),Z5821,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,Z6790,Z3445,Z3445⟩⟩,⟨⟨Z809,Z4782,Z809,Z809⟩,⟨Z1794,(R Z5487 u127 127),Z1794,Z1794⟩,⟨Z2596,Z6030,Z2596,Z2596⟩,⟨Z3670,(R Z6961 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4023,Z7799,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,(R (R Z5204 u90 90) u117 117),Z1113,Z1113⟩,⟨(R u104 Z2067 104),(R Z5604 u117 117),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2953 121),Z6366,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4371 u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u75 Z1373 75),(R (R Z5309 u117 117) u127 127),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2259,Z5711,Z2259,Z2259⟩,⟨(R Z3232 u64 64),(R Z6560 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4624,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1659,(R Z5410 u90 90),Z1659,Z1659⟩,⟨Z2404,(R Z5843 u117 117),Z2404,Z2404⟩,⟨Z3527,Z6815,Z3527,Z3527⟩⟩,⟨⟨Z864,Z4801,Z864,Z864⟩,⟨(R u52 Z1838 52),(R Z5513 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2658,Z6068,Z2658,Z2658⟩,⟨Z3737,(R Z7355 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,Z7400,(R u1 Z5 1)⟩,⟨Z897,(R Z4815 u93 93),Z897,Z897⟩,⟨(R u104 Z1855 104),(R Z5519 u93 93),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2663 u116 116),Z6078,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4035 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1126 u118 118),Z5214,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5611,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2958 121),Z6378,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4380 u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u75 Z1381 75),(R Z5321 u90 90),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R Z2264 u43 43),Z5725,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3302 126),Z6577,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4635 u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1692 65),(R Z5419 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2427 u43 43),(R Z5852 u127 127),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3546,(R Z6829 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R Z7512 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z4841,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1908,(R Z5540 u93 93),Z1908,Z1908⟩,⟨Z2732,Z6238,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z317 7),Z4228,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5240,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),Z5641,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),Z6422,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),Z4424,(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R Z1470 u30 30),(R Z5346 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2283,(R Z5746 u127 127),Z2283,Z2283⟩,⟨Z3339,Z6652,Z3339,Z3339⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z4680 u117 117),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1736,Z5441,Z1736,Z1736⟩,⟨(R u104 Z2482 104),Z5956,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3595,Z6865,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,Z7598,(R u65 Z64 65)⟩,⟨Z1044,(R Z4864 u117 117),Z1044,Z1044⟩,⟨Z1957,(R Z5567 u93 93),Z1957,Z1957⟩,⟨(R Z2848 u56 56),Z6300,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4275 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1217 120),(R Z5264 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2171,Z5666,Z2171,Z2171⟩,⟨(R Z3119 u116 116),Z6480,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z586,Z4484,Z586,Z586⟩,⟨(R Z1600 u93 93),(R Z5367 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2332,(R Z5775 u117 117),Z2332,Z2332⟩,⟨Z3386,Z6766,Z3386,Z3386⟩⟩,⟨⟨(R Z782 u14 14),(R Z4731 u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1760,(R Z5463 u127 127),Z1760,Z1760⟩,⟨(R u121 Z2542 121),Z5996,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z6900,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z163,Z3883,(R Z7733 u28 28),Z163⟩,⟨Z1089,(R Z4899 u117 117),Z1089,Z1089⟩,⟨(R u71 Z2016 71),Z5591,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2942 57),Z6346,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4319,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5294 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z5694 u117 117),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 Z3199 126),Z6532,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4559,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1643,(R (R Z5396 u90 90) u127 127),Z1643,Z1643⟩,⟨(R u126 Z2377 126),(R Z5827 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,(R Z6796 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z830 1),(R Z4787 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1814 u67 67),(R Z5495 u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2613,Z6044,Z2613,Z2613⟩,⟨Z3708,(R Z6992 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,Z7414,(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R Z4820 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1868 u116 116),(R Z5525 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2669 52),Z6098,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4192 u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1132 7),(R Z5224 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2078 104),(R Z5616 u127 127),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2962 121),Z6392,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u75 Z525 75),(R Z4392 u93 93),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1426,(R (R Z5328 u90 90) u93 93),Z1426,Z1426⟩,⟨(R u107 Z2271 107),(R Z5731 u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3306 126),Z6600,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z701 78),Z4644,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1701 65),(R Z5425 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2432 107),(R Z5858 u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3566,(R Z6839 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3809,(R Z7568 u28 28),Z35⟩,⟨(R u20 Z976 20),(R Z4845 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1922 u117 117),(R Z5545 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2743,Z6250,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z322 71),(R Z4240 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5245,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2143,(R Z5648 u117 117),Z2143,Z2143⟩,⟨(R u57 Z3031 57),Z6434,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u75 Z574 75),Z4439,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5351 u90 90) u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2288,Z5761,Z2288,Z2288⟩,⟨Z3353,Z6692,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),(R Z4692 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,Z5447,Z1744,Z1744⟩,⟨(R u104 Z2491 104),Z5970,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3611,Z6886,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7629,(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R Z4879 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1975 u118 118),(R Z5572 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6308,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4288 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1228 120),Z5270,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2183,(R Z5671 u127 127),Z2183,Z2183⟩,⟨Z3124,(R Z6496 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z590,Z4496,Z590,Z590⟩,⟨(R Z1604 u127 127),(R Z5374 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2342,Z5781,Z2342,Z2342⟩,⟨Z3413,Z6780,Z3413,Z3413⟩⟩,⟨⟨Z794,Z4772,Z794,Z794⟩,⟨Z1764,(R Z5469 u117 117),Z1764,Z1764⟩,⟨Z2560,Z6004,Z2560,Z2560⟩,⟨Z3649,Z6926,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z3984,(R Z7740 u28 28),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z5194 u90 90) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),Z5596,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z6354,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4340,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5299 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,Z5700,Z2242,Z2242⟩,⟨(R u126 Z3205 126),(R Z6542 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4571,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1652,(R Z5401 u90 90),Z1652,Z1652⟩,⟨(R u126 Z2386 126),(R Z5833 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,Z6802,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R Z4792 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5502 u127 127),Z1822,Z1822⟩,⟨(R u52 Z2623 52),Z6052,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3715,Z7096,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7455,(R u1 Z18 1)⟩,⟨Z917,(R (R Z4825 u93 93) u127 127),Z917,Z917⟩,⟨Z1879,(R Z5530 u93 93),Z1879,Z1879⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6114,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4200 u93 93),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1141 7),(R Z5229 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5630,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6404,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z4403 u93 93),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2275 107),Z5736,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3321,Z6614,Z3321,Z3321⟩⟩,⟨⟨Z705,Z4651,Z705,Z705⟩,⟨Z1712,(R (R Z5430 u93 93) u127 127),Z1712,Z1712⟩,⟨(R Z2451 u127 127),(R Z5868 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3572,Z6848,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7585,(R u1 Z39 1)⟩,⟨(R u52 (R u20 Z983 20) 52),Z4851,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1931,(R (R Z5550 u93 93) u127 127),Z1931,Z1931⟩,⟨(R u62 Z2780 62),Z6264,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4255 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,Z5253,Z1177,Z1177⟩,⟨Z2151,Z5655,Z2151,Z2151⟩,⟨(R u121 Z3048 121),Z6448,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u75 Z578 75),Z4452,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1557,(R Z5357 u90 90),Z1557,Z1557⟩,⟨Z2304,Z5766,Z2304,Z2304⟩,⟨Z3373,Z6718,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),Z4704,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1752,Z5452,Z1752,Z1752⟩,⟨(R u104 Z2500 104),Z5978,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3616,Z6890,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R Z7643 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z4884,Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6318,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4296 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z5276 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,Z5685,Z2188,Z2188⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6504,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z599,Z4523,Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5378 u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2347,(R Z5788 u127 127),Z2347,Z2347⟩,⟨Z3437,Z6785,Z3437,Z3437⟩⟩,⟨⟨(R u78 Z798 78),Z4777,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1789 u43 43),Z5483,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u52 Z2573 52),Z6018,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3665,Z6950,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4004,(R Z7763 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1104,(R Z5198 u90 90),Z1104,Z1104⟩,⟨(R u104 Z2061 104),Z5601,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2950 121),(R Z6362 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4364,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1369,Z5305,Z1369,Z1369⟩,⟨Z2256,(R Z5707 u127 127),Z2256,Z2256⟩,⟨Z3229,(R Z6554 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u78 Z684 78),(R Z4587 u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1656,(R Z5406 u90 90),Z1656,Z1656⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5839 u117 117),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3519,(R Z6808 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R Z4797 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1832 52),(R Z5509 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2655,Z6060,Z2655,Z2655⟩,⟨Z3732,Z7314,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R Z7491 u28 28),(R u65 Z23 65)⟩,⟨Z961,Z4836,Z961,Z961⟩,⟨Z1894,(R Z5535 u93 93),Z1894,Z1894⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z6130 u28 28),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4215,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R Z5234 u93 93) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5636,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6412 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z557,(R Z4415 u93 93),Z557,Z557⟩,⟨(R Z1445 u84 84),(R Z5341 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2279,Z5741,Z2279,Z2279⟩,⟨Z3328,Z6638,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),Z4667,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z5436,Z1729,Z1729⟩,⟨(R (R Z2475 u40 40) u64 64),Z5910,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3589,Z6859,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3841,(R Z7591 u28 28),(R u1 Z43 1)⟩,⟨Z1023,Z4860,Z1023,Z1023⟩,⟨(R Z1950 u40 40),(R (R Z5562 u93 93) u117 117),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 Z2792 62),Z6284,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z334,(R Z4264 u90 90),Z334,Z334⟩,⟨(R u20 Z1199 20),Z5258,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2161,Z5661,Z2161,Z2161⟩,⟨Z3071,Z6460,Z3071,Z3071⟩⟩,⟨⟨(R u75 Z582 75),Z4464,(R u75 Z582 75),(R u75 Z582 75)⟩,⟨Z1577,(R (R Z5362 u90 90) u127 127),Z1577,Z1577⟩,⟨Z2316,(R Z5770 u117 117),Z2316,Z2316⟩,⟨Z3380,Z6727,Z3380,Z3380⟩⟩,⟨⟨Z777,(R Z4716 u117 117),Z777,Z777⟩,⟨Z1756,Z5457,Z1756,Z1756⟩,⟨(R u57 Z2512 57),Z5988,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z6894,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3879,Z7654,(R u20 Z157 20)⟩,⟨Z1082,Z4892,Z1082,Z1082⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2938 57),Z6326,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4311 u90 90) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5290,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 (R u75 Z2222 75) 107),(R Z5689 u117 117),(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,⟨(R u62 Z3191 62),Z6518,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4540 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1637,(R Z5391 u90 90),Z1637,Z1637⟩,⟨(R u62 Z2356 62),(R Z5822 u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,Z6792,Z3446,Z3446⟩⟩,⟨⟨Z811,(R Z4783 u127 127),Z811,Z811⟩,⟨(R u107 Z1796 107),Z5488,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6032,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3671,Z6971,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4024,Z7831,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5206 u90 90),Z1114,Z1114⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5606,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2954 121),Z6368,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4372 u93 93),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1374,(R Z5312 u127 127),Z1374,Z1374⟩,⟨Z2260,Z5712,Z2260,Z2260⟩,⟨(R Z3233 u64 64),(R Z6566 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4628,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u1 Z1663 1),(R (R Z5411 u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,Z5845,Z2415,Z2415⟩,⟨Z3528,Z6817,Z3528,Z3528⟩⟩,⟨⟨(R u20 Z875 20),Z4807,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u104 Z1845 104),(R Z5514 u93 93),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2659,Z6070,Z2659,Z2659⟩,⟨Z3738,(R Z7356 u28 28),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,Z7407,(R u1 Z7 1)⟩,⟨Z909,(R Z4816 u93 93),Z909,Z909⟩,⟨(R u104 Z1857 104),(R (R Z5520 u93 93) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2664 u116 116),Z6080,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z269 u14 14),Z4041,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1127 u118 118),Z5216,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u104 Z2074 104),Z5612,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2959 121),Z6380,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u75 Z520 75),(R Z4383 u93 93),(R u75 Z520 75),(R u75 Z520 75)⟩,⟨(R u75 Z1384 75),(R (R Z5323 u90 90) u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R Z2266 u43 43),Z5726,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3303 126),Z6580,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4636 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1694 65),(R Z5421 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2428 107),(R Z5853 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3550,Z6830,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R Z7522 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z971 20),Z4842,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1919,(R (R Z5541 u93 93) u127 127),Z1919,Z1919⟩,⟨Z2735,Z6240,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),Z4232,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5241,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z5642 u127 127),Z2136,Z2136⟩,⟨(R u57 Z3020 57),Z6424,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),Z4428,(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨(R Z1471 u30 30),(R Z5347 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2284,(R Z5748 u117 117),Z2284,Z2284⟩,⟨Z3341,Z6660,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z739 71),Z4687,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,Z5443,Z1740,Z1740⟩,⟨(R u104 Z2485 104),Z5958,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3596,Z6866,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,Z7599,(R u65 Z65 65)⟩,⟨Z1046,Z4866,Z1046,Z1046⟩,⟨(R u104 Z1961 104),(R (R Z5568 u93 93) u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2850 u56 56),Z6302,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4276 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,Z5266,Z1222,Z1222⟩,⟨Z2173,Z5667,Z2173,Z2173⟩,⟨Z3120,Z6484,Z3120,Z3120⟩⟩,⟨⟨Z587,Z4488,Z587,Z587⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5369 u90 90) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2334,Z5777,Z2334,Z2334⟩,⟨Z3388,Z6767,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z785 78),(R Z4732 u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1761,Z5466,Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z5998,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z6917,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3885,(R Z7734 u28 28),(R (R Z188 u67 67) u84 84)⟩,⟨Z1092,(R (R Z4900 u117 117) u127 127),Z1092,Z1092⟩,⟨(R u71 Z2018 71),Z5592,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),Z6348,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4324,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨(R u107 (R u75 Z2230 75) 107),Z5696,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 Z3200 126),(R Z6534 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4560,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1646,(R Z5397 u90 90),Z1646,Z1646⟩,⟨(R u126 Z2380 126),(R Z5828 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,Z6797,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z840 65),(R Z4788 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z5497,Z1818,Z1818⟩,⟨(R u52 Z2616 52),Z6046,(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3710,(R Z6995 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,Z7416,(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4821 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,(R Z5526 u93 93),Z1871,Z1871⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6100,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u78 Z287 78),Z4195,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1135 7),(R Z5225 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z5625,Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6398,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z4396 u93 93),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1427,(R (R Z5330 u90 90) u93 93),Z1427,Z1427⟩,⟨(R u107 Z2272 107),Z5732,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3318,Z6602,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z702 78),(R Z4645 u127 127),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1703 65),(R Z5426 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2434 107),(R (R Z5859 u117 117) u127 127),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3568,(R Z6842 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3820,(R Z7578 u28 28),(R u1 Z36 1)⟩,⟨(R u52 (R u20 Z977 20) 52),Z4847,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R Z1923 u117 117),(R Z5546 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2744,Z6252,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z324 71),Z4247,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5247,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R (R Z5649 u117 117) u127 127),Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z6436,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u75 Z575 75),Z4443,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5353 u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2294,Z5762,Z2294,Z2294⟩,⟨Z3355,Z6700,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z746 71),(R Z4695 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,Z5448,Z1746,Z1746⟩,⟨(R u104 Z2495 104),Z5972,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3613,Z6887,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7631,(R u65 Z69 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4881,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1977,(R (R Z5573 u93 93) u117 117),Z1977,Z1977⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6310 u28 28),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4291 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),Z5271,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2185,Z5681,Z2185,Z2185⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6498,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z591,(R Z4500 u117 117),Z591,Z591⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5375 u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2344,(R Z5782 u127 127),Z2344,Z2344⟩,⟨Z3415,Z6781,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z795 78),Z4773,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1765,Z5471,Z1765,Z1765⟩,⟨(R u52 Z2563 52),Z6008,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3651,Z6929,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z3988 u90 90),(R Z7750 u28 28),(R (R Z192 u67 67) u84 84)⟩,⟨(R Z1101 u30 30),(R Z5195 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5597 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6356,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4344,Z440,Z440⟩,⟨(R (R Z1364 u11 11) u28 28),Z5301,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2253,(R Z5701 u127 127),Z2253,Z2253⟩,⟨(R u126 Z3206 126),(R Z6544 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4576 u117 117),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1653,(R (R Z5402 u90 90) u127 127),Z1653,Z1653⟩,⟨(R u126 Z2388 126),(R (R Z5834 u117 117) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,Z6805,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R Z4793 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1826 52),(R Z5504 u117 117),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2632,Z6054,Z2632,Z2632⟩,⟨Z3725,(R Z7097 u28 28),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,Z7460,(R u65 Z20 65)⟩,⟨(R u20 Z926 20),Z4826,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1885,(R (R Z5531 u93 93) u127 127),Z1885,Z1885⟩,⟨(R u52 Z2680 52),Z6116,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z292,Z4203,Z292,Z292⟩,⟨(R u7 Z1143 7),(R Z5230 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),(R Z5631 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6406,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z4404 u93 93),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5338 u90 90) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2276 107),(R Z5737 u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3322,Z6620,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),Z4652,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,Z5431,Z1723,Z1723⟩,⟨Z2454,(R (R Z5871 u117 117) u127 127),Z2454,Z2454⟩,⟨Z3574,Z6849,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R Z7588 u28 28),(R u1 Z40 1)⟩,⟨(R u52 (R u20 Z986 20) 52),Z4853,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1934,(R Z5559 u93 93),Z1934,Z1934⟩,⟨(R u62 Z2781 62),Z6268,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4259 u90 90) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5254 u117 117),Z1182,Z1182⟩,⟨Z2157,Z5656,Z2157,Z2157⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6450,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u75 Z579 75),(R Z4455 u117 117),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨Z1560,(R Z5358 u90 90),Z1560,Z1560⟩,⟨Z2308,(R Z5767 u127 127),Z2308,Z2308⟩,⟨Z3375,Z6720,Z3375,Z3375⟩⟩,⟨⟨Z758,(R Z4707 u127 127),Z758,Z758⟩,⟨Z1753,(R Z5453 u127 127),Z1753,Z1753⟩,⟨Z2503,Z5980,Z2503,Z2503⟩,⟨Z3618,(R Z6891 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R Z7645 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z4887,Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z5579 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6320,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4300 u90 90) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1248 57),Z5285,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2217 107),(R Z5686 u127 127),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6506,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z615,Z4524,Z615,Z615⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5380 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2348,Z5817,Z2348,Z2348⟩,⟨Z3441,Z6786,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z799 78),Z4778,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1790 u43 43),(R Z5484 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u52 Z2576 52),Z6020,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3666,Z6951,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4019,(R Z7765 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5200 u90 90),Z1105,Z1105⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5602,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2951 121),(R Z6363 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4367 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u75 Z1370 75),(R Z5306 u127 127),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2257,Z5709,Z2257,Z2257⟩,⟨Z3230,(R Z6555 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u78 Z686 78),Z4621,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1657,(R (R Z5407 u90 90) u127 127),Z1657,Z1657⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5841,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3522,Z6809,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4798 u90 90) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,(R Z5510 u93 93),Z1833,Z1833⟩,⟨Z2656,(R Z6062 u28 28),Z2656,Z2656⟩,⟨Z3733,(R Z7322 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3782,Z7500,(R u65 Z28 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4837 u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1897,(R Z5536 u93 93),Z1897,Z1897⟩,⟨(R (R u52 Z2687 52) u56 56),Z6148,(R (R u52 Z2687 52) u56 56),(R (R u52 Z2687 52) u56 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4216,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z5235,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5637 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6416,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z559,(R Z4416 u93 93),Z559,Z559⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5342 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2280,(R Z5742 u127 127),Z2280,Z2280⟩,⟨Z3331,Z6640,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z720 7),Z4668,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1730,Z5437,Z1730,Z1730⟩,⟨(R Z2477 u64 64),Z5918,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3591,Z6860,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7593 u28 28),(R u1 Z44 1)⟩,⟨Z1025,Z4861,Z1025,Z1025⟩,⟨(R u104 Z1951 104),(R Z5564 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2825,Z6292,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),(R Z4267 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u56 56),Z5261,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2162,(R Z5662 u127 127),Z2162,Z2162⟩,⟨(R (R Z3094 u28 28) u64 64),Z6464,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z583,(R Z4467 u127 127),Z583,Z583⟩,⟨Z1579,(R Z5363 u90 90),Z1579,Z1579⟩,⟨Z2318,Z5772,Z2318,Z2318⟩,⟨Z3382,Z6735,Z3382,Z3382⟩⟩,⟨⟨Z778,(R (R Z4717 u117 117) u127 127),Z778,Z778⟩,⟨Z1757,Z5458,Z1757,Z1757⟩,⟨(R u57 Z2518 57),(R Z5990 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,Z6895,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3880,(R Z7688 u28 28),(R u20 Z158 20)⟩,⟨Z1083,(R Z4893 u127 127),Z1083,Z1083⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5586 u93 93) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2939 57),Z6328,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,(R (R Z4312 u90 90) u127 127),Z387,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5291 u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2223 107),Z5691,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6520,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z623 u14 14),Z4547,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1638,(R Z5392 u90 90),Z1638,Z1638⟩,⟨(R u62 Z2360 62),Z5823,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3447,Z6793,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R Z4784 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1799 107),Z5489,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6038,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3675,(R Z6972 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4027,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R Z5207 u90 90) u127 127),Z1119,Z1119⟩,⟨(R u104 Z2069 104),(R Z5607 u127 127),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2955 121),Z6370,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4375 u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u75 Z1375 75),(R Z5315 u90 90),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2261,(R Z5713 u117 117),Z2261,Z2261⟩,⟨(R Z3234 u64 64),(R Z6568 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z691 78),Z4631,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u1 Z1666 1),(R (R Z5413 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2423 u43 43),(R Z5846 u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3530,Z6822,Z3530,Z3530⟩⟩,⟨⟨(R u20 Z877 20),Z4808,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1848,(R Z5515 u93 93),Z1848,Z1848⟩,⟨(R Z2660 u116 116),Z6072,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3739,(R Z7358 u28 28),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7412,(R u1 Z9 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4818 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1859,(R Z5521 u93 93),Z1859,Z1859⟩,⟨Z2665,Z6090,Z2665,Z2665⟩⟩,⟨⟨Z270,Z4044,Z270,Z270⟩,⟨(R Z1128 u118 118),(R Z5222 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5613 u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2960 121),Z6386,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u75 Z522 75),(R Z4384 u93 93),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u75 Z1386 75),(R Z5325 u90 90),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u107 Z2269 107),(R Z5728 u117 117),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6588,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z699 78),Z4641,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1695 65),(R Z5423 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2429,Z5855,Z2429,Z2429⟩,⟨Z3563,Z6832,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,(R Z7530 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z973 20),Z4843,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1920 u117 117),(R Z5543 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2740,Z6244,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z320 71),Z4235,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5242,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2140,Z5645,Z2140,Z2140⟩,⟨(R u57 Z3022 57),Z6426,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4432,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1472 u30 30),(R (R Z5348 u90 90) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2285,(R (R Z5749 u117 117) u127 127),Z2285,Z2285⟩,⟨Z3351,Z6664,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z740 71),Z4688,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,Z5444,Z1741,Z1741⟩,⟨(R u104 Z2488 104),Z5960,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3608,Z6868,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z7615,(R u65 Z66 65)⟩,⟨Z1047,Z4876,Z1047,Z1047⟩,⟨(R u104 Z1963 104),(R Z5570 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2857 120),Z6304,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4283 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1223 120),(R Z5267 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2177,(R Z5668 u117 117),Z2177,Z2177⟩,⟨(R Z3121 u116 116),Z6492,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z588,Z4492,Z588,Z588⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5371 u90 90),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2336,(R Z5778 u127 127),Z2336,Z2336⟩,⟨Z3390,Z6772,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z787 78),(R Z4768 u90 90),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1762,Z5467,Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z6000,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z6920,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3886,(R Z7735 u28 28),(R Z189 u67 67)⟩,⟨Z1095,(R Z4903 u127 127),Z1095,Z1095⟩,⟨(R u71 Z2019 71),Z5593,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2944 57),Z6350,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4328,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1352,(R Z5297 u127 127),Z1352,Z1352⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z5697 u127 127),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u126 Z3202 126),(R Z6536 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4564,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1649,(R Z5398 u90 90),Z1649,Z1649⟩,⟨(R u126 Z2382 126),Z5830,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,Z6798,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z843 65),(R Z4789 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R Z5498 u127 127),Z1820,Z1820⟩,⟨(R u52 Z2619 52),Z6048,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3712,(R Z6997 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,Z7422,(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R Z4822 u93 93) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1873,(R Z5527 u93 93),Z1873,Z1873⟩,⟨(R u52 Z2674 52),Z6108,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4197 u93 93),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1137 7),(R Z5227 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z5626,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),Z6400,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z4399 u93 93),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1430,(R (R Z5333 u90 90) u93 93),Z1430,Z1430⟩,⟨(R u107 Z2273 107),Z5733,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3319,Z6604,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z703 78),(R Z4647 u127 127),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1704 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2438 107),(R Z5862 u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3569,(R Z6844 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7579,(R u1 Z37 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4848 u127 127),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1924,(R (R Z5547 u93 93) u117 117),Z1924,Z1924⟩,⟨Z2745,(R Z6256 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z325 71),Z4248,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5248,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2147,(R Z5652 u127 127),Z2147,Z2147⟩,⟨(R u121 Z3046 121),Z6440,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u75 Z576 75),Z4444,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1553,(R Z5355 u90 90),Z1553,Z1553⟩,⟨Z2295,Z5763,Z2295,Z2295⟩,⟨Z3359,Z6708,Z3359,Z3359⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4696 u117 117),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1749,Z5449,Z1749,Z1749⟩,⟨(R u104 Z2497 104),Z5974,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3614,Z6888,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R Z7633 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4882 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R Z5575 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2913 120),(R Z6312 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4292 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1235,(R Z5273 u117 117),Z1235,Z1235⟩,⟨Z2186,Z5682,Z2186,Z2186⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6500,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z592,Z4508,Z592,Z592⟩,⟨Z1606,(R Z5376 u90 90),Z1606,Z1606⟩,⟨Z2345,(R Z5784 u117 117),Z2345,Z2345⟩,⟨Z3433,Z6782,Z3433,Z3433⟩⟩,⟨⟨(R u78 Z796 78),Z4774,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1787 u43 43),Z5481,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u52 Z2564 52),Z6014,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3661,Z6931,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,(R Z3995 u93 93),(R Z7753 u28 28),Z194⟩,⟨(R Z1102 u30 30),(R Z5196 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u104 Z2057 104),Z5598,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z2948 57),Z6358,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z456,Z4347,Z456,Z456⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5302 u127 127),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2254,(R Z5703 u117 117),Z2254,Z2254⟩,⟨(R u126 Z3209 126),(R Z6546 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z682 78),Z4583,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1654,(R Z5403 u90 90),Z1654,Z1654⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5837 u127 127),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3509,Z6806,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z851 65),(R Z4794 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R (R Z5505 u117 117) u127 127),Z1827,Z1827⟩,⟨Z2651,Z6056,Z2651,Z2651⟩,⟨Z3727,(R Z7133 u28 28),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,Z7461,(R u65 Z21 65)⟩,⟨Z943,Z4832,Z943,Z943⟩,⟨Z1888,(R Z5532 u93 93),Z1888,Z1888⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6126,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u78 Z293 78),Z4204,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1145 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z5632,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6408,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z4407 u93 93) u117 117),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R Z1443 u90 90),(R (R (R Z5339 u90 90) u93 93) u127 127),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2277 107),Z5738,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3324,Z6628,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z713 7),Z4655,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,Z5433,Z1724,Z1724⟩,⟨Z2458,Z5895,Z2458,Z2458⟩,⟨Z3575,Z6856,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R Z7589 u28 28),(R u1 Z41 1)⟩,⟨(R u52 (R u20 Z989 20) 52),Z4854,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R Z1945 u40 40),(R Z5560 u93 93),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2789 62),Z6272,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4260 u90 90) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1193 20),Z5256,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2159,Z5657,Z2159,Z2159⟩,⟨(R u121 Z3059 121),Z6452,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u75 Z580 75),(R Z4456 u117 117),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1566,(R (R Z5359 u90 90) u117 117),Z1566,Z1566⟩,⟨Z2310,Z5768,Z2310,Z2310⟩,⟨Z3376,Z6723,Z3376,Z3376⟩⟩,⟨⟨Z775,(R Z4708 u127 127),Z775,Z775⟩,⟨Z1754,Z5454,Z1754,Z1754⟩,⟨Z2507,Z5984,Z2507,Z2507⟩,⟨Z3619,Z6892,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R Z7646 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z4889,Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2933 57),Z6322,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4307 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z5286,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R u75 Z2219 75) 107),Z5687,(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,⟨(R u62 Z3181 62),Z6508,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z618,Z4528,Z618,Z618⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5381 u90 90) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2351 62),(R Z5819 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z6789,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z800 78),Z4779,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1791 u43 43),Z5486,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2585,Z6028,Z2585,Z2585⟩,⟨Z3668,Z6960,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4020,Z7769,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z5201 u90 90),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5603,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2952 121),(R Z6364 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4369 u93 93),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1372,(R Z5308 u117 117),Z1372,Z1372⟩,⟨Z2258,Z5710,Z2258,Z2258⟩,⟨Z3231,(R Z6556 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z687 78),Z4623,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1658,(R (R Z5408 u90 90) u117 117),Z1658,Z1658⟩,⟨Z2401,(R Z5842 u127 127),Z2401,Z2401⟩,⟨Z3524,Z6811,Z3524,Z3524⟩⟩,⟨⟨Z859,(R Z4799 u93 93),Z859,Z859⟩,⟨(R u52 Z1834 52),(R Z5511 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2657,Z6066,Z2657,Z2657⟩,⟨Z3735,Z7337,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3783,Z7501,(R u65 Z29 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z4838,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1899,(R Z5537 u93 93),Z1899,Z1899⟩,⟨Z2723,Z6160,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z306 7),Z4224,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z5237,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5638,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6418,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z561,(R (R Z4419 u93 93) u127 127),Z561,Z561⟩,⟨Z1461,(R Z5344 u90 90),Z1461,Z1461⟩,⟨Z2281,(R Z5743 u117 117),Z2281,Z2281⟩,⟨Z3333,Z6644,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),(R Z4671 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,Z5438,Z1734,Z1734⟩,⟨(R (R Z2478 u40 40) u64 64),Z5930,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3593,Z6862,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R Z7594 u28 28),(R u65 Z62 65)⟩,⟨Z1032,Z4862,Z1032,Z1032⟩,⟨(R u104 Z1952 104),(R (R Z5565 u93 93) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2836,Z6294,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z336 7),(R Z4268 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,Z5262,Z1210,Z1210⟩,⟨Z2166,Z5664,Z2166,Z2166⟩,⟨Z3107,Z6468,Z3107,Z3107⟩⟩,⟨⟨Z584,Z4472,Z584,Z584⟩,⟨Z1584,(R Z5365 u90 90),Z1584,Z1584⟩,⟨Z2319,(R Z5773 u127 127),Z2319,Z2319⟩,⟨Z3384,Z6737,Z3384,Z3384⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4719 u117 117) u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1758,Z5459,Z1758,Z1758⟩,⟨(R u121 Z2535 121),(R Z5992 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,Z6897,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3881,(R Z7691 u28 28),(R u20 Z160 20)⟩,⟨Z1086,Z4896,Z1086,Z1086⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5588,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2940 57),Z6334,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4315 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5292,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 (R u75 Z2224 75) 107),(R Z5692 u127 127),(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,⟨(R u126 Z3195 126),Z6522,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z625,Z4548,Z625,Z625⟩,⟨Z1640,(R (R Z5393 u90 90) u117 117),Z1640,Z1640⟩,⟨(R u62 Z2362 62),(R Z5824 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3449,Z6794,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4785 u90 90) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1805 107),(R Z5490 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2611 u118 118),Z6040,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3677,Z6973,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4028,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u118 118),Z5210,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5609,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2956 121),Z6374,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z481,(R Z4376 u93 93),Z481,Z481⟩,⟨Z1376,(R Z5317 u90 90),Z1376,Z1376⟩,⟨Z2262,Z5715,Z2262,Z2262⟩,⟨(R Z3235 u64 64),Z6572,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4632,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u1 Z1672 1),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2425,(R Z5848 u117 117),Z2425,Z2425⟩,⟨Z3531,Z6823,Z3531,Z3531⟩⟩,⟨⟨(R u20 Z879 20),(R Z4809 u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u104 Z1849 104),(R Z5516 u93 93),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2661 u116 116),Z6074,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3741,Z7364,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39708 ok39708)
