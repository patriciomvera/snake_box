import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s36817 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85771236016156) (lf 6272631657866327261206) (lf 155653)) (node (lf 32438613270563) (lf 85769423634460) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724082829) (lf 117656200593466) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211049) (lf 1130531060154433562) (lf 7584211049) (lf 7584211049))) (node (node (lf 1155085) (lf 1116992772206690358) (lf 747687701855387684) (lf 1155085)) (node (lf 12282405043) (lf 864785694911365164) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 1008916276150272072) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 1130531063778312272) (lf 2007261) (lf 2007261))) (node (node (lf 954862087519248516) (lf 963882476215304203) (lf 909823886718599216) (lf 954862087519248516)) (node (lf 69823350956087) (lf 8486457135990288580660) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 1008923971792142422) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 7674728314962298044424) (lf 3227943) (lf 3227943))) (node (node (lf 794653) (lf 125351842578443) (lf 794653) (lf 794653)) (node (lf 8412634141899923931268) (lf 8043735279319965663286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 1130480481410842632) (lf 7986864231) (lf 7986864231)) (node (lf 3490133) (lf 1044912086343680012) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 1008900883859898412) (lf 792716001547780118) (lf 1597575)) (node (lf 1351106279510458404) (lf 8486421093999130017820) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 136347495825466) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 1130507971215212582) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7527046286980775231620) (lf 126453166161978) (lf 7453340379872779288612) (lf 7527046286980775231620)) (node (lf 1098977826827436180) (lf 9150548925446248644652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832804037) (lf 8043744298613848326220) (lf 14832804037) (lf 14832804037)) (node (lf 925793) (lf 666607515399782408) (lf 925793) (lf 925793))) (node (node (lf 3825393673) (lf 1008922874092453972) (lf 1044939574134423608) (lf 3825393673)) (node (lf 4362592313) (lf 1026919678201331764) (lf 4362592313) (lf 4362592313)) (node (lf 105785658228184424395685918) (lf 8412724223781565628506) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244337) (lf 7231790286609372577804) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 9329049706) (lf 15235080355) (lf 15235080355)) (node (lf 4899512329) (lf 1008906380545622070) (lf 4899512329) (lf 4899512329)) (node (lf 62129454243941) (lf 1103463281961631756) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375461) (lf 8559964871516177481748) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483200005) (lf 954862082686615563) (lf 7674728322658879438870) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 981870487788011548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978771065200842) (lf 981890278997311552) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9224480056518695862450) (lf 138000520904752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940553) (lf 105562445316160) (lf 1071947978161717286) (lf 14026940553)) (node (lf 135802505322647) (lf 94565517049900) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711868629) (lf 1117004866230616140) (lf 16711868629) (lf 16711868629)) (node (lf 3211529) (lf 8559964864919107715080) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 1035945571099918422) (lf 1071984262045827128) (lf 120407060603027)) (node (lf 13624713411) (lf 918834384642457654) (lf 13624713411) (lf 13624713411)) (node (lf 15101305041) (lf 119855224062042) (lf 15101305041) (lf 15101305041)) (node (lf 3506491) (lf 6272586616372495335436) (lf 3506491) (lf 3506491))) (node (node (lf 15369412773) (lf 6715389547731715719196) (lf 15369412773) (lf 15369412773)) (node (lf 128107132035209) (lf 954868679756480570) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016103) (lf 1130494775867523092) (lf 16712016103) (lf 16712016103)) (node (lf 3285391) (lf 747678905762365460) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 864791193073483830) (lf 7453250302382673575962) (lf 1368199)) (node (lf 1369155863667154988) (lf 7822230229749414133804) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 123709085556937) (lf 1116998268758081600) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130775) (lf 138004682096696) (lf 16712130775) (lf 16712130775))) (node (node (lf 3557007381) (lf 1008916277022687304) (lf 909820588183715882) (lf 3557007381)) (node (lf 8120705081) (lf 98963160514612) (lf 8120705081) (lf 8120705081)) (node (lf 50033349713947) (lf 9150621005030519259220) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 6494019600652427411464) (lf 3227927) (lf 3227927))) (node (node (lf 990895282651873428) (lf 119856096591962) (lf 8781650089261079969866) (lf 990895282651873428)) (node (lf 97926681115941660810297348) (lf 8486367065097252634678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603336999258325028) (lf 1035953267077333092) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 765688906225369100) (lf 3342663) (lf 3342663))) (node (node (lf 11208532105) (lf 9150395794262824747036) (lf 11208532105) (lf 11208532105)) (node (lf 8043708269824413548682) (lf 109959619084346) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 137998776074262) (lf 1957999) (lf 1957999)) (node (lf 774704907143184412) (lf 8781505944386189901844) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 548875) (lf 819749699509993516) (lf 8191093041535610290198) (lf 548875)) (node (lf 10994736881380184383498) (lf 7896071240443822080028) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 130306155323589) (lf 119854284357690) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210993) (lf 1130500274499485732) (lf 7584210993) (lf 7584210993))) (node (node (lf 9887797112474035109892) (lf 105562444922938) (lf 7010528450110397169700) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 9150485875051465343020) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 1026930674659786824) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 1103512766159634536) (lf 1810621) (lf 1810621))) (node (node (lf 5838921751) (lf 1008918473160097803) (lf 1071953475719856176) (lf 5838921751)) (node (lf 11732417495893935570974) (lf 8043744285419708792884) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14832803997) (lf 1026938370301657174) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 8191291192222633558024) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 125353386295396) (lf 1335331) (lf 1335331)) (node (lf 5839069251) (lf 8043744286519220420662) (lf 5839069251) (lf 5839069251)) (node (lf 128108608643239) (lf 1130493675550572552) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424599) (lf 8191264172823892541452) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 94565516541963) (lf 855766396733685782) (lf 1335443)) (node (lf 97318390292645) (lf 8412670146501176623132) (lf 97318390292645) (lf 97318390292645)) (node (lf 647243) (lf 900825487046672448) (lf 647243) (lf 647243)) (node (lf 2007251) (lf 1130525563401519142) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 9329049658) (lf 7674611237864660615206) (lf 1433745)) (node (lf 31339772796967) (lf 1008900881645305900) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1008918475173527628) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 7674512142180183867400) (lf 3187075) (lf 3187075))) (node (node (lf 466953) (lf 116557293158484) (lf 999906875724562488) (lf 466953)) (node (lf 4362543153) (lf 1035926877456089140) (lf 4362543153) (lf 4362543153)) (node (lf 123710025162959) (lf 9150593986731289870426) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391797) (lf 8559955859918876213260) (lf 3391797) (lf 3391797))) (node (node (lf 55528894341157) (lf 8456585227) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 1026920779055136822) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243913) (lf 1130493675819008012) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506533) (lf 6272586620770541846548) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10000343173) (lf 981883680853491723) (lf 8560199059796312801302) (lf 10000343173)) (node (lf 12819243183) (lf 1008892086894460956) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 8412724209487914467392) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007221) (lf 1130517867491098672) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 105561572507659) (lf 8560145025396877279270) (lf 1812127763)) (node (lf 1107986125593821334) (lf 94566456623148) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101239497) (lf 981901274113589332) (lf 15101239497) (lf 15101239497)) (node (lf 3178765) (lf 7010456377123196321800) (lf 3178765) (lf 3178765))) (node (node (lf 981870491076804746) (lf 117657073336406) (lf 8781532989073698357310) (lf 981870491076804746)) (node (lf 15235375299) (lf 1008906378532044854) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 9150612004428334268512) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 7231817308207136849932) (lf 3277119) (lf 3277119))) (node (node (lf 8412526040113556504708) (lf 8412490002516081475612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50033081294923) (lf 1026926274868150330) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016073) (lf 137998641856532) (lf 16712016073) (lf 16712016073)) (node (lf 3473779) (lf 7453250299084138692628) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13490004101) (lf 954863185889493046) (lf 7231916395095520575514) (lf 13490004101)) (node (lf 11879702701) (lf 7084369473998944649260) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322191048) (lf 1116998269160849472) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577650871) (lf 1130525565012131902) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626131) (lf 109960223342664) (lf 1071950177184972842) (lf 99516339626131)) (node (lf 1414164371814629402) (lf 8043645206227906461748) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 1117009263874408532) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293467) (lf 7010555456314998652936) (lf 3293467) (lf 3293467))) (node (node (lf 253979) (lf 123152416636939) (lf 8781695136252470034526) (lf 253979)) (node (lf 125907840311491) (lf 864791192469504054) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 125352782200932) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293515) (lf 7674611223571009454092) (lf 3293515) (lf 3293515))) (node (node (lf 15637733513) (lf 7527091322972686172188) (lf 15637733513) (lf 15637733513)) (node (lf 981897982089117834) (lf 1035940071326974010) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856897103) (lf 1130525562327777302) (lf 62129856897103) (lf 62129856897103)) (node (lf 85771235573788) (lf 8781559987581718446100) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 9518817198302440800260) (lf 900814488306286603) (lf 8191102048734865047574) (lf 9518817198302440800260)) (node (lf 95669055742090) (lf 864776897476165660) (lf 95669055742090) (lf 95669055742090)) (node (lf 130305886822541) (lf 125351439925306) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 1130514568150859812) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552868493) (lf 116557561364538) (lf 792723698129174564) (lf 112711552868493)) (node (lf 1387139475112869924) (lf 8265060173910305767468) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 186922681647172) (lf 1035937873914544200) (lf 186922681647172) (lf 186922681647172)) (node (lf 69826438225983) (lf 6051162634893771505672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117657878806662) (lf 112157702848523) (lf 8560199074089963962416) (lf 117657878806662)) (node (lf 106115691372719) (lf 963869284760207412) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701915) (lf 1035945569556414550) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 5534689831825006821388) (lf 3309867) (lf 3309867))) (node (node (lf 3422871587) (lf 126452897808486) (lf 3422871587) (lf 3422871587)) (node (lf 6912925763) (lf 9150548930943806783542) (lf 6912925763) (lf 6912925763)) (node (lf 135805726941351) (lf 134699301666824) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 6272568606372032331796) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 94566456066059) (lf 999881586957025302) (lf 1089541)) (node (lf 97318390243469) (lf 954848891365916700) (lf 97318390243469) (lf 97318390243469)) (node (lf 909391) (lf 918839885556187200) (lf 909391) (lf 909391)) (node (lf 2023635) (lf 138000118251562) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 900825483422728203) (lf 7453277330577507614758) (lf 1433735)) (node (lf 65424767508503) (lf 1026915280154820652) (lf 65424767508503) (lf 65424767508503)) (node (lf 14967038163) (lf 1026932873683042380) (lf 14967038163) (lf 14967038163)) (node (lf 3252619) (lf 6124994647185017716744) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 1117009265149542484) (lf 999910174259494968) (lf 50031738724379)) (node (lf 12953567420) (lf 98963563561012) (lf 12953567420) (lf 12953567420)) (node (lf 123160269373646) (lf 1026940569324912730) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522869) (lf 6272568601973985820684) (lf 3522869) (lf 3522869))) (node (node (lf 11611185315) (lf 136348770959472) (lf 11611185315) (lf 11611185315)) (node (lf 14027399365) (lf 100063075188790) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 1130507969470382092) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309929) (lf 7231817312605183361044) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074117765) (lf 1035926879402246196) (lf 8781695096670051434518) (lf 11074117765)) (node (lf 16040452267) (lf 1035913683316555804) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 8486529200181396406336) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 134703328297016) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 954873081225707592) (lf 8781559997477323096102) (lf 14161191059)) (node (lf 3825655861) (lf 7896026217641687826484) (lf 3825655861) (lf 3825655861)) (node (lf 123159665344712) (lf 1008922872280514644) (lf 123159665344712) (lf 123159665344712)) (node (lf 3293453) (lf 6493992579054663139336) (lf 3293453) (lf 3293453))) (node (node (lf 1946378253) (lf 1035947770123173978) (lf 8560226103384309628990) (lf 1946378253)) (node (lf 46734412161093) (lf 100063074795574) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 123152819372128) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 8560027917512914272268) (lf 3195205) (lf 3195205))) (node (node (lf 161635054706722) (lf 774704906270769180) (lf 161635054706722) (lf 161635054706722)) (node (lf 58829979607107) (lf 1116998268757737530) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545429098538) (lf 1130525562193559572) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3449251) (lf 855765297222058004) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 1008906378532012043) (lf 936833390257569818) (lf 106507)) (node (lf 12953460881) (lf 819749698637578284) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322158224) (lf 8043744296414825070664) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988264484920) (lf 1130517868833275972) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 117108525670533) (lf 109960491827272) (lf 7453367404769078444074) (lf 117108525670533)) (node (lf 12953559213) (lf 864790092957876276) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675162) (lf 8486484176279750525014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 909801896486043656) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 123154631360608) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 7822338321638029361206) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003056068993060733092) (lf 126452293779558) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211601) (lf 7010555458514021908492) (lf 3211601) (lf 3211601))) (node (node (lf 15637815433) (lf 8412535038512355262492) (lf 15637815433) (lf 15637815433)) (node (lf 42336231399437) (lf 963886874261880890) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584177088541573198) (lf 1130496975293464602) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 954848892238331932) (lf 6272586621870053474326) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1335429) (lf 963864884028997643) (lf 7010528442413815775254) (lf 1335429)) (node (lf 26941055131685) (lf 9150485866255372320796) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 126452293746746) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 1130496976098770982) (lf 974899) (lf 974899))) (node (node (lf 6346382602072256233604) (lf 119852807700491) (lf 936838887815708708) (lf 6346382602072256233604)) (node (lf 99517816152213) (lf 954857686519414828) (lf 99517816152213) (lf 99517816152213)) (node (lf 186922681532436) (lf 1117002666804641864) (lf 186922681532436) (lf 186922681532436)) (node (lf 1040449) (lf 7010393326728413020168) (lf 1040449) (lf 1040449))) (node (node (lf 1543675913) (lf 963886877818667092) (lf 882809985133166648) (lf 1543675913)) (node (lf 105565935550638) (lf 1008905280094470196) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825364451407) (lf 117656200757334) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506477) (lf 6272559594774731063308) (lf 3506477) (lf 3506477))) (node (node (lf 12013838499) (lf 126452897923174) (lf 12013838499) (lf 12013838499)) (node (lf 1468229559387799618) (lf 981884781841825846) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 1108013067185963174) (lf 1130517864806744072) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3162463) (lf 7231799298206673846292) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630585349) (lf 98965375107124) (lf 7674701301061115166742) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 9150548916650155622428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 963875880890449984) (lf 16040730831) (lf 16040730831)) (node (lf 2056371) (lf 1130517867088445482) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 105560230330379) (lf 909818389160460326) (lf 9731940489)) (node (lf 105015642841255) (lf 1035922479409578028) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577650839) (lf 112157703094348) (lf 16577650839) (lf 16577650839)) (node (lf 3350935) (lf 7231799291609604079624) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 981902375839809622) (lf 1044949469739221048) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 98964503134260) (lf 1597507) (lf 1597507)) (node (lf 6510338129) (lf 1035947769519194202) (lf 6510338129) (lf 6510338129)) (node (lf 3359035) (lf 7453160222693544607756) (lf 3359035) (lf 3359035))) (node (node (lf 12148121765) (lf 136348502573176) (lf 12148121765) (lf 12148121765)) (node (lf 13490495625) (lf 100064014762038) (lf 13490495625) (lf 13490495625)) (node (lf 13282196226605860044872) (lf 1130534357749841932) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506539) (lf 8781343814799604269076) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13221798021) (lf 1116991672963498036) (lf 7010510430214329516058) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 85770363551772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078771784) (lf 1035933474525855808) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8523800631) (lf 138002668585016) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 963880280748900424) (lf 7010555475006696325162) (lf 12013756563)) (node (lf 8120639543) (lf 8486322028001467220020) (lf 8120639543) (lf 8120639543)) (node (lf 136354475966664) (lf 9150611997831264501844) (lf 136354475966664) (lf 136354475966664)) (node (lf 3244303) (lf 7010510420318724866056) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 119856096428122) (lf 8560289157077627813956) (lf 86322065875085)) (node (lf 46734412128261) (lf 7822284278442500816950) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 1117015861346893920) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 7453232280287582666764) (lf 3211591) (lf 3211591))) (node (node (lf 12282355879) (lf 7896017197248293535772) (lf 12282355879) (lf 12282355879)) (node (lf 120410416455883) (lf 1008916274136809530) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 1130494776001740822) (lf 15906676941) (lf 15906676941)) (node (lf 3416479) (lf 999880487445397524) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155211) (lf 1035927979182309430) (lf 7674728324857902694426) (lf 1155211)) (node (lf 3959857203) (lf 94565516656684) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 8265123239698251857992) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 1130525565817438282) (lf 2056429) (lf 2056429))) (node (node (lf 954848892909928580) (lf 109960223506504) (lf 8560199070791429079082) (lf 954848892909928580)) (node (lf 12684992669) (lf 8486421107193269551156) (lf 12684992669) (lf 12684992669)) (node (lf 15101305051) (lf 981902374967394390) (lf 15101305051) (lf 15101305051)) (node (lf 3195173) (lf 1071931485487300616) (lf 3195173) (lf 3195173))) (node (node (lf 6375596055) (lf 123154363039840) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 918834386655871030) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449944167) (lf 136347495825514) (lf 7449944167) (lf 7449944167)) (node (lf 3375445) (lf 882782497342423052) (lf 3375445) (lf 3375445))) (node (node (lf 127554490237064) (lf 900805692213379100) (lf 127554490237064) (lf 127554490237064)) (node (lf 1495237412451287052) (lf 116555749425210) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407076245678) (lf 1130511268944838682) (lf 131407076245678) (lf 131407076245678)) (node (lf 1008892087766876188) (lf 7453178242589612261398) (lf 1008892087766876188) (lf 1008892087766876188)))))) (node (node (node (node (node (lf 286725) (lf 1116978478823964700) (lf 6493992586751244533782) (lf 286725)) (node (lf 58827831877675) (lf 85770363158556) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 1008926169741606970) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 1130534358689366042) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 42334217674757) (lf 1116992772475125814) (lf 7453232293481722200100) (lf 42334217674757)) (node (lf 12148170915) (lf 7527172396562072010796) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 8486529204579442917448) (lf 14698602707) (lf 14698602707)) (node (lf 2007229) (lf 1130534362313244752) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 963882479772155980) (lf 936845484885475376) (lf 1237015)) (node (lf 69823350956063) (lf 954862084565925940) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 9150593984532266614870) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 8191237149027105013768) (lf 3260711) (lf 3260711))) (node (node (lf 6510092317) (lf 125353654616164) (lf 6510092317) (lf 6510092317)) (node (lf 8412670170696942895236) (lf 8486457137089800208438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1130484879457419272) (lf 7449927719) (lf 7449927719)) (node (lf 3539285) (lf 1071933684510556172) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204363) (lf 1035922481624170540) (lf 7010555464011580047382) (lf 1204363)) (node (lf 1351106279510458380) (lf 918820093004709916) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 663631) (lf 8456634426) (lf 663631) (lf 663631)) (node (lf 2023669) (lf 1130511269750145062) (lf 2023669) (lf 2023669))) (node (node (lf 148439304486922) (lf 7114014731) (lf 8781587017975575740452) (lf 148439304486922)) (node (lf 9002857884217955877012) (lf 963864886713696300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803989) (lf 8412679180088710447180) (lf 14832803989) (lf 14832803989)) (node (lf 925761) (lf 7010429355525432049672) (lf 925761) (lf 925761))) (node (node (lf 172041) (lf 1035944471588290644) (lf 1071961172301299768) (lf 172041)) (node (lf 4362592305) (lf 1026919678603984948) (lf 4362592305) (lf 4362592305)) (node (lf 105785658223678075989245982) (lf 8486511200076538052698) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309873) (lf 7453151215494289850380) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 136347495776267) (lf 12013887651) (lf 12013887651)) (node (lf 7047094345) (lf 8486529194683838267446) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1130484879725854732) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 8781325800401094754324) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 954862086377865268) (lf 8191237156723686408214) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 981870488190664732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 981890279399964736) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 1130507971886301232) (lf 2040053) (lf 2040053))) (node (node (lf 14027202705) (lf 1116998269764829248) (lf 7231979452087373643814) (lf 14027202705)) (node (lf 855784546461073558) (lf 1116987273641803820) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101255881) (lf 8043744303011894837332) (lf 15101255881) (lf 15101255881)) (node (lf 3227913) (lf 8781325793804024987656) (lf 3227913) (lf 3227913))) (node (node (lf 85772310036618) (lf 117656804786262) (lf 7453367415764194721854) (lf 85772310036618)) (node (lf 14161584323) (lf 954863182198292534) (lf 14161584323) (lf 14161584323)) (node (lf 123709958095056) (lf 1117012562812010586) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522875) (lf 6493947545257412608012) (lf 3522875) (lf 3522875))) (node (node (lf 15369281669) (lf 7822194192156302082076) (lf 15369281669) (lf 15369281669)) (node (lf 15638012041) (lf 963875879145439290) (lf 15638012041) (lf 15638012041)) (node (lf 15638257865) (lf 1130496974890811412) (lf 15638257865) (lf 15638257865)) (node (lf 3309935) (lf 7453232284685629177876) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122313) (lf 864791188308672523) (lf 8781415875692177211418) (lf 1122313)) (node (lf 167133284016172) (lf 810742498443296812) (lf 167133284016172) (lf 167133284016172)) (node (lf 114912724066449) (lf 105561572851776) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130743) (lf 1130511271360757822) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704491029) (lf 1026930675263766600) (lf 936842186350592042) (lf 5704491029)) (node (lf 34638576115739) (lf 98963563167796) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154224275530) (lf 1035944470984310868) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 7010528434717234380808) (lf 3162395) (lf 3162395))) (node (node (lf 990895282651873420) (lf 1026943869403299936) (lf 8781695125257353756746) (lf 990895282651873420)) (node (lf 112713432342723) (lf 864791191127326774) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603338648727093284) (lf 125351842627684) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408201) (lf 7010528436916257636364) (lf 3408201) (lf 3408201))) (node (node (lf 15637733541) (lf 810733703289798684) (lf 15637733541) (lf 15637733541)) (node (lf 927853687049044106) (lf 954875276826345530) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929895) (lf 1130507970141470742) (lf 62129856929895) (lf 62129856929895)) (node (lf 810733704162213916) (lf 7674728321559367811092) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 286739) (lf 94567328596012) (lf 747680005273993238) (lf 286739)) (node (lf 10994736881380117200906) (lf 8043645193033766928412) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912724033677) (lf 119855223881786) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 134701180715044) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887797121270128132100) (lf 109960223064122) (lf 7453250307880231714852) (lf 9887797121270128132100)) (node (lf 819754100241744018) (lf 900814491930394668) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14698569875) (lf 1035937872572366920) (lf 14698569875) (lf 14698569875)) (node (lf 1126034063100707004) (lf 1130534363923857512) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10256777044239291965458) (lf 1008918476045942860) (lf 7231979457584931782704) (lf 10256777044239291965458)) (node (lf 11732696719620923932702) (lf 8265105214304626065460) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 14832738461) (lf 9150611998930776129622) (lf 14832738461) (lf 14832738461)) (node (lf 3195179) (lf 8560226073697495678984) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 125352782102539) (lf 2617548835) (lf 2617548835)) (node (lf 5839118409) (lf 8412679167994082541622) (lf 5839118409) (lf 5839118409)) (node (lf 135805726957799) (lf 1130494775062216712) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490135) (lf 8781587004781436207116) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 94567329038380) (lf 882787994900561942) (lf 1597587)) (node (lf 97318390292621) (lf 8486457122796149047324) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 7822338327135587500096) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 1130531060959739942) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 136348770959418) (lf 8191120071929467584550) (lf 1695889)) (node (lf 34638441930791) (lf 1008900882047959084) (lf 34638441930791) (lf 34638441930791)) (node (lf 6376054867) (lf 8486529206778466173004) (lf 6376054867) (lf 6376054867)) (node (lf 3195139) (lf 8191020976244990836744) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 116555749425163) (lf 1044942872669356088) (lf 1269787)) (node (lf 532529) (lf 1035926877858742324) (lf 532529) (lf 532529)) (node (lf 122610245099727) (lf 1008926171754922074) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424565) (lf 8781316788803793485836) (lf 3424565) (lf 3424565))) (node (node (lf 10773132750418740527108) (lf 9329164394) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 1035927976967716918) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 1130494775330652172) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539301) (lf 6493947549655459119124) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074084997) (lf 1008905281637974068) (lf 8191291199919214952470) (lf 11074084997)) (node (lf 16040468655) (lf 8486529180390187106332) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 1008911877164236864) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 1130525564072607792) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 105562445430848) (lf 7674755353052736733222) (lf 10134659219)) (node (lf 1107989974220062870) (lf 1116987274044571692) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711950549) (lf 981901274516242516) (lf 16711950549) (lf 16711950549)) (node (lf 3195149) (lf 7453178234893030866952) (lf 3195149) (lf 3195149))) (node (node (lf 119857170497674) (lf 1008926169741606923) (lf 7674755366246876266558) (lf 119857170497674)) (node (lf 1017928978064244931) (lf 1026920777309962294) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7181492323) (lf 1026943868799320160) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 7453178237092054122508) (lf 3309887) (lf 3309887))) (node (node (lf 1368103) (lf 8486276978811053899804) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 1035933474257109050) (lf 50032947060803) (lf 50032947060803)) (node (lf 1117020816129425608) (lf 1130507970007253012) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506547) (lf 792714902036152340) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13490069641) (lf 963870384875814966) (lf 7453277323980437848090) (lf 13490069641)) (node (lf 12953460911) (lf 8486322023603420708908) (lf 12953460911) (lf 12953460911)) (node (lf 8265082710607389065360) (lf 8486421118188385828936) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2039929) (lf 1130531062570352702) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 109958276907019) (lf 7231979454286396899370) (lf 117108525670547)) (node (lf 1414164371814563866) (lf 8486367063997741006900) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245001371) (lf 116556689178708) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 7453277314084833198088) (lf 3440925) (lf 3440925))) (node (node (lf 253975) (lf 123154631311456) (lf 253975) (lf 253975)) (node (lf 125908377182403) (lf 900819988549009462) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 1117018060370149476) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457357) (lf 8560054939110678544396) (lf 3457357) (lf 3457357))) (node (node (lf 11879620745) (lf 7822239228152575868956) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 112157300195386) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 1130534358420930582) (lf 69826438324327) (lf 69826438324327)) (node (lf 900805696441352220) (lf 8560289130689348747284) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 1106053) (lf 918828891312324652) (lf 8560036930209727168534) (lf 1106053)) (node (lf 94569476931722) (lf 864776897878818844) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132676) (lf 125352782102586) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7583965233) (lf 1130517866685792292) (lf 7583965233) (lf 7583965233))) (node (node (lf 95118293049477) (lf 117653516009483) (lf 7453277329477995986980) (lf 95118293049477)) (node (lf 1387139475112869908) (lf 8486421102795223040044) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 186922681647124) (lf 109958679838792) (lf 186922681647124) (lf 186922681647124)) (node (lf 1040505) (lf 6272523563778688778248) (lf 1040505) (lf 1040505))) (node (node (lf 963870385950048390) (lf 112159515082828) (lf 8781560002974881234992) (lf 963870385950048390)) (node (lf 105565935550638) (lf 8265123228703135580212) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825498701911) (lf 9150621006130030886998) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375405) (lf 5682263784414951669772) (lf 3375405) (lf 3375405))) (node (node (lf 6644097059) (lf 126451354222603) (lf 6644097059) (lf 6644097059)) (node (lf 1468220762757857346) (lf 963870384271835190) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 1108016365787996386) (lf 137997836550152) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3473755) (lf 6493929535256949604372) (lf 3473755) (lf 3473755)))) (node (node (node (lf 872488965) (lf 94567329153068) (lf 1044917583901818902) (lf 872488965)) (node (lf 130304007577765) (lf 8043744272225569259548) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 954868681635692608) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 1130507971483648042) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 963875882702389312) (lf 8191147093527231856678) (lf 1695879)) (node (lf 34638307581975) (lf 1026915280557473836) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134423) (lf 1035940071998275660) (lf 14430134423) (lf 14430134423)) (node (lf 3293443) (lf 6272568599774962565128) (lf 3293443) (lf 3293443))) (node (node (lf 50029859659795) (lf 116557293273172) (lf 1044946171204288568) (lf 50029859659795)) (node (lf 106115624304816) (lf 1116991671688314932) (lf 106115624304816) (lf 106115624304816)) (node (lf 123160269340878) (lf 1026940570264436826) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359031) (lf 6493929530858903093260) (lf 3359031) (lf 3359031))) (node (node (lf 12148056227) (lf 9060728944) (lf 12148056227) (lf 12148056227)) (node (lf 128107132035269) (lf 1116992771199942710) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 1130514566540247052) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359083) (lf 7453178241490100633620) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221601413) (lf 98965107114036) (lf 738675005042491418) (lf 13221601413)) (node (lf 12819226791) (lf 1035913683719208988) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292552) (lf 1026926275271098432) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121147447) (lf 138001863180344) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 954873077803057163) (lf 8560289140584953397286) (lf 10403111059)) (node (lf 66524279136309) (lf 8043600170231632674868) (lf 66524279136309) (lf 66524279136309)) (node (lf 136354475983060) (lf 1008922873220038740) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326221) (lf 7010501413119470108680) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 1035947767908483083) (lf 8781650082664010203198) (lf 15944730714125)) (node (lf 55530505183301) (lf 1116992771199549494) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 123153758896224) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 6494001588452941152268) (lf 3227973) (lf 3227973))) (node (node (lf 161635054829607) (lf 6715425576528734748700) (lf 161635054829607) (lf 161635054829607)) (node (lf 99739700883462732043010058) (lf 105561572507706) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 1130534358286712852) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539321) (lf 882786895388934164) (lf 3539321) (lf 3539321)))) (node (node (node (lf 221195) (lf 1008906381418037302) (lf 999883785980280858) (lf 221195)) (node (lf 864788446912544912) (lf 864785690750566444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 8265105225299742343240) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130793) (lf 1130525565414785092) (lf 16712130793) (lf 16712130793))) (node (node (lf 117110136348821) (lf 1117002667811340360) (lf 7674728333653995716650) (lf 117110136348821)) (node (lf 12953559197) (lf 900818889037381684) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956933029609626) (lf 981902373625217110) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 936823494652919816) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 1117015861950873696) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 7896125297933001785398) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074083391570215076) (lf 1117019159479058534) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244369) (lf 7453277316283856453644) (lf 3244369) (lf 3244369))) (node (node (lf 96768164659336) (lf 819740901605031964) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 981901273039798330) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584177088541540430) (lf 1130500273828397082) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 963856091493089308) (lf 6493947550754970746902) (lf 963856091493089308) (lf 963856091493089308))))) (node (node (node (node (lf 1597573) (lf 963864887586111532) (lf 7453250300183650320406) (lf 1597573)) (node (lf 26941055131661) (lf 900805695837372444) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 7517061178) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 1130500274633703462) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 119856096297018) (lf 999889283538419748) (lf 7526974222789667537028)) (node (lf 103915996881045) (lf 9150539918246993887276) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916741) (lf 109959619412040) (lf 14295916741) (lf 14295916741)) (node (lf 991345) (lf 5534689829625983565832) (lf 991345) (lf 991345))) (node (node (lf 3825393685) (lf 981901273039798283) (lf 909831583300042808) (lf 3825393685)) (node (lf 12819284142) (lf 9150593965840568942644) (lf 12819284142) (lf 12819284142)) (node (lf 69825364418591) (lf 1117010363386036310) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522861) (lf 6493920523659648335884) (lf 3522861) (lf 3522861))) (node (node (lf 15235063971) (lf 126452293746699) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 981884782781349942) (lf 1646665) (lf 1646665)) (node (lf 1108016365787996326) (lf 1130525561388253192) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3277151) (lf 7453160227091591118868) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 864790093830291508) (lf 8191210135125922136086) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 8265123215508996046876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 963875881829974080) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 1130525563669954602) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 105562445267008) (lf 936839987327336486) (lf 11879456909)) (node (lf 105015642841239) (lf 1035922479812231212) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568553951382) (lf 112158642618444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3416479) (lf 7453160220494521352200) (lf 3416479) (lf 3416479))) (node (node (lf 85232590831888008332066826) (lf 1008923973335646294) (lf 1071971067906097208) (lf 85232590831888008332066826)) (node (lf 565315) (lf 1116991672091082804) (lf 565315) (lf 565315)) (node (lf 6510338129) (lf 119854284488794) (lf 6510338129) (lf 6510338129)) (node (lf 3391803) (lf 8191029985643268849676) (lf 3391803) (lf 3391803))) (node (node (lf 11611185285) (lf 136347898544139) (lf 11611185285) (lf 11611185285)) (node (lf 128106595131529) (lf 1116992771602710582) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835916005) (lf 1130485979774369812) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539307) (lf 6493992585651732906004) (lf 3539307) (lf 3539307)))) (node (node (node (lf 7231862348606289805445) (lf 98964502642699) (lf 7453232287984164061210) (lf 7231862348606289805445)) (node (lf 1450033) (lf 1116978477548830748) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 1035933474928508992) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798679) (lf 138003608223800) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 981894675969933323) (lf 7453277332776530870314) (lf 14161240211)) (node (lf 4362543157) (lf 819754095341912116) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 1026937271729553492) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7453232278088559411208) (lf 3260687) (lf 3260687))) (node (node (lf 103914386137229) (lf 119856096477274) (lf 8560226109981379395658) (lf 103914386137229)) (node (lf 55531042021381) (lf 7896071254737473241142) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731139018789) (lf 1035953265735155812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 7674593209172499939340) (lf 3227975) (lf 3227975))) (node (node (lf 15503646887) (lf 8412526031313100505116) (lf 15503646887) (lf 15503646887)) (node (lf 120410282221763) (lf 109958276907066) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 1130496975025029142) (lf 15906676909) (lf 15906676909)) (node (lf 3383707) (lf 1044916484390191124) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1269899) (lf 100064887128118) (lf 7674755346455666966554) (lf 1269899)) (node (lf 3959873587) (lf 94566456180780) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 981894678385999944) (lf 6107619411) (lf 6107619411)) (node (lf 2056413) (lf 1130531063375659082) (lf 2056413) (lf 2056413))) (node (node (lf 954862087519248530) (lf 109960491941960) (lf 8560289142783976652842) (lf 954862087519248530)) (node (lf 1564735) (lf 9150503893848021368884) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 8412724221582542372950) (lf 14832853205) (lf 14832853205)) (node (lf 3309861) (lf 7231979435594699227144) (lf 3309861) (lf 3309861))) (node (node (lf 6375858207) (lf 123153758814219) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 918834387058524214) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 8456634474) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 909804095509299212) (lf 3391829) (lf 3391829))) (node (node (lf 127555161342088) (lf 918820090991296540) (lf 127555161342088) (lf 127555161342088)) (node (lf 114912724082885) (lf 1117009263874179130) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040706222) (lf 1130514567479771162) (lf 16040706222) (lf 16040706222)) (node (lf 1026906486276390940) (lf 7674539171474529533974) (lf 1026906486276390940) (lf 1026906486276390940)))))) (node (node (node (node (node (lf 548869) (lf 85770362912779) (lf 738672806019235862) (lf 548869)) (node (lf 10994520700901422022666) (lf 7379562406379015110684) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130305886871693) (lf 1035947767908483130) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913457) (lf 1130494776941264932) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42334217805837) (lf 100064618856502) (lf 8191102056431446442020) (lf 42334217805837)) (node (lf 12148170899) (lf 7822320301741961707564) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1026930673720262728) (lf 14430134467) (lf 14430134467)) (node (lf 1941725) (lf 1130531064717836382) (lf 1941725) (lf 1941725))) (node (node (lf 3691175955) (lf 981896874993221643) (lf 999895880608186416) (lf 3691175955)) (node (lf 69823216705591) (lf 9150539922645040398388) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304989) (lf 1008923972731666518) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 8560172030501967134728) (lf 3309863) (lf 3309863))) (node (node (lf 794689) (lf 1117018059967332363) (lf 794689) (lf 794689)) (node (lf 8412670172895966150788) (lf 954863184077553718) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 1130485978969063432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359063) (lf 7453340366678639755276) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 94565113888779) (lf 7453277321781414592534) (lf 1335435)) (node (lf 1351104630041640972) (lf 918820093407363100) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376005711) (lf 136347898544186) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 1130514568285077542) (lf 2056437) (lf 2056437))) (node (node (lf 1187979) (lf 9329000506) (lf 765703199876530214) (lf 1187979)) (node (lf 1098981675319459988) (lf 981879284283686956) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14295802005) (lf 9150548943038434689100) (lf 14295802005) (lf 14295802005)) (node (lf 794689) (lf 7231790284410349322248) (lf 794689) (lf 794689))) (node (node (lf 466965) (lf 116555346771979) (lf 909834881834975288) (lf 466965)) (node (lf 4362592305) (lf 9150611980239078457396) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195735) (lf 1008926170412744794) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326257) (lf 7674512144379207122956) (lf 3326257) (lf 3326257))) (node (node (lf 15235113123) (lf 136348770959466) (lf 15235113123) (lf 15235113123)) (node (lf 5436416009) (lf 1026920777712959542) (lf 5436416009) (lf 5436416009)) (node (lf 57731273498697) (lf 1130485979237498892) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424613) (lf 6051225691885624573972) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 963869285364187188) (lf 8560172038198548529174) (lf 4630814725)) (node (lf 11879702699) (lf 981870489130188828) (lf 11879702699) (lf 11879702699)) (node (lf 44535523156041) (lf 9150566950839874437184) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007269) (lf 1130511270421233712) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 1116998270033264704) (lf 7453340380972290916390) (lf 1204243)) (node (lf 1107989974220161190) (lf 94566456573996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711950551) (lf 963886876006727764) (lf 16711950551) (lf 16711950551)) (node (lf 3293449) (lf 6493947543058389352456) (lf 3293449) (lf 3293449))) (node (node (lf 981870491076804746) (lf 117656804900950) (lf 7674728344649111994430) (lf 981870491076804746)) (node (lf 15235326147) (lf 963870381587251254) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 8486529217773582450784) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 693631312187310092) (lf 3211583) (lf 3211583))) (node (node (lf 125906229502117) (lf 7895981168451274506268) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249731208) (lf 981890277923356730) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712016101) (lf 1130500273425743892) (lf 16712016101) (lf 16712016101)) (node (lf 3482023) (lf 6494019607249497178132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 145140366778372) (lf 864791193341919286) (lf 792718200571035674) (lf 145140366778372)) (node (lf 1369155863667154988) (lf 9150395803058917769260) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 123709085556881) (lf 1116998268758130752) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781975) (lf 1130514569895690302) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704687637) (lf 1026930672914726923) (lf 999892582073303082) (lf 5704687637)) (node (lf 34638576050203) (lf 7379562419573154644020) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 116555749605460) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 7453250292487068925960) (lf 3195163) (lf 3195163))) (node (node (lf 8117414155484147122316) (lf 1026943867054456843) (lf 8560289163674697580624) (lf 8117414155484147122316)) (node (lf 125907571876035) (lf 864791191529979958) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474425541) (lf 125352782151780) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162443) (lf 7231889365801174908940) (lf 3162443) (lf 3162443))) (node (node (lf 11879637129) (lf 819740897981153308) (lf 11879637129) (lf 11879637129)) (node (lf 981897982156300426) (lf 981896874993221690) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826572574827) (lf 1130514567211335702) (lf 69826572574827) (lf 69826572574827)) (node (lf 819740903416971292) (lf 7674755343157132083220) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 548883) (lf 864785695783780396) (lf 7231871356900223533078) (lf 548883)) (node (lf 783720904639398026) (lf 8265006121918684200988) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301325) (lf 123152819290170) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161873) (lf 137999715598372) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887797121271134789642) (lf 109955995090955) (lf 8560054952304818077732) (lf 9887797121271134789642)) (node (lf 1482805) (lf 7822338316140471222316) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 1035937872975020104) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523735103) (lf 5460866824533992112136) (lf 8523735103) (lf 8523735103))) (node (node (lf 118209782145171) (lf 1026932874555457612) (lf 7453340386469849055280) (lf 118209782145171)) (node (lf 11732696719620923899934) (lf 963869283820683316) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1826911) (lf 1026938371241181270) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 8560289124092278980616) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 125353654730852) (lf 2885984291) (lf 2885984291)) (node (lf 6912860233) (lf 8486466144289054965814) (lf 6912860233) (lf 6912860233)) (node (lf 131407277777063) (lf 1130496974085505032) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359067) (lf 5682272796012252938260) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 1116987273641295883) (lf 909809593067438102) (lf 1597603)) (node (lf 103915460059301) (lf 954848890426392604) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 8265060184905422045248) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 1130534359494672422) (lf 2056439) (lf 2056439))) (node (node (lf 1433739) (lf 9329164346) (lf 8781415882289246978086) (lf 1433739)) (node (lf 34638441930775) (lf 9150593961442522431532) (lf 34638441930775) (lf 34638441930775)) (node (lf 6376054807) (lf 1026932872743518284) (lf 6376054807) (lf 6376054807)) (node (lf 3219847) (lf 8781316786604770230280) (lf 3219847) (lf 3219847))) (node (node (lf 32437673631771) (lf 116557561593940) (lf 1071964470836232248) (lf 32437673631771)) (node (lf 106115691421873) (lf 9150620987438333214772) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708973774) (lf 8486529214475047567450) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3473717) (lf 5682272791614206427148) (lf 3473717) (lf 3473717))) (node (node (lf 10773348923200854310916) (lf 136348502524016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 1035927977370370102) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 1130496974353940492) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424615) (lf 693635710233821204) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221568645) (lf 1026919680147488820) (lf 8560226081394077073430) (lf 13221568645)) (node (lf 11745452199) (lf 1026906484464451612) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 9150593972437638709312) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523817079) (lf 1130534360165761072) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 918844284206678088) (lf 8191264187117543702566) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 7379517383576880857140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711852233) (lf 981901275455766612) (lf 16711852233) (lf 16711852233)) (node (lf 3244301) (lf 8191047997842755108872) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 1008926172627337306) (lf 8191264200311683235902) (lf 1286173)) (node (lf 1613893) (lf 1035927976698921014) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1035951067114553440) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 738667308461096972) (lf 3350935) (lf 3350935))) (node (node (lf 56628540137507) (lf 774704904928591900) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979623499) (lf 105560230330426) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 1130514567077117972) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 7453277320681902964756) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900799099506311300) (lf 981884783653765174) (lf 882790193923817498) (lf 900799099506311300)) (node (lf 12953460909) (lf 819749697295401004) (lf 12953460909) (lf 12953460909)) (node (lf 941365585509941392) (lf 954873079682203720) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147497) (lf 1130534361105285182) (lf 8121147497) (lf 8121147497))) (node (node (lf 117110136283283) (lf 109960223391816) (lf 7453340383171314171946) (lf 117110136283283)) (node (lf 1414162721943142426) (lf 864790091615698996) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410684874907) (lf 1117009264277127252) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 855758700152291336) (lf 3490077) (lf 3490077))) (node (node (lf 516127) (lf 123154362925152) (lf 516127) (lf 516127)) (node (lf 117111747322053) (lf 9150485880549023481910) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041039229124) (lf 126451354255462) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490125) (lf 8781415867995595816972) (lf 3490125) (lf 3490125))) (node (node (lf 15637815461) (lf 7896026204447548293148) (lf 15637815461) (lf 15637815461)) (node (lf 44535388921925) (lf 1117004865827602490) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 1130493676758532122) (lf 69826438324303) (lf 69826438324303)) (node (lf 918820090991050763) (lf 8781695095570539806740) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 1138821) (lf 954857684640038923) (lf 6494019608349008805910) (lf 1138821)) (node (lf 95668988559498) (lf 864776898818342940) (lf 95668988559498) (lf 95668988559498)) (node (lf 8117504253868195217548) (lf 126450951569466) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 1130525563267301412) (lf 974947) (lf 974947))) (node (node (lf 112710479093893) (lf 117657073008698) (lf 8560081973902582349860) (lf 112710479093893)) (node (lf 1387137825643986964) (lf 918828889500385324) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531270608053633044) (lf 1117002666804592712) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040497) (lf 6493884492663606050824) (lf 1040497) (lf 1040497))) (node (node (lf 117659959222406) (lf 1117004865827602443) (lf 8191291214212866113584) (lf 117659959222406)) (node (lf 12886466742) (lf 981883682330198068) (lf 12886466742) (lf 12886466742)) (node (lf 69825498701903) (lf 1035945570495938646) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440941) (lf 6051198665889813790732) (lf 3440941) (lf 3440941))) (node (node (lf 11208532131) (lf 126453166243942) (lf 11208532131) (lf 11208532131)) (node (lf 1468229558850879554) (lf 8265123229802647207990) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 9076870068535266394278) (lf 1130507969201946632) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 675621311724306452) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 819754097288069172) (lf 1071939182068695062) (lf 1409359877)) (node (lf 103915728511117) (lf 8412679153700431380508) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 954868682575216704) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 1130511270018580522) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 1008911878707740736) (lf 855775192826708006) (lf 1695919)) (node (lf 93696104730989123407855654) (lf 9150611975841031946284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577716439) (lf 9150621000632472748108) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 675614714654539784) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 116556688949259) (lf 1071967769371164728) (lf 50031738740763)) (node (lf 12953567408) (lf 98964503085108) (lf 12953567408) (lf 12953567408)) (node (lf 122610177982670) (lf 1035947768177016922) (lf 122610177982670) (lf 122610177982670)) (node (lf 3408183) (lf 675616913677795340) (lf 3408183) (lf 3408183))) (node (node (lf 125905692565667) (lf 8456634379) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455598217) (lf 100064014712886) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960349040712) (lf 1130517865075179532) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3441003) (lf 7674539170375017906196) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074183301) (lf 98963563118603) (lf 7453223280784909303834) (lf 11074183301)) (node (lf 16040452263) (lf 1035913684658733084) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540220488) (lf 1026926275673751616) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8523800679) (lf 138002265882680) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 954873081494143048) (lf 8781650069469870669862) (lf 12013723795)) (node (lf 4362543159) (lf 8264961099116549947444) (lf 4362543159) (lf 4362543159)) (node (lf 136353804878024) (lf 8486529211176512684116) (lf 136353804878024) (lf 136353804878024)) (node (lf 3162383) (lf 6272640657369000624136) (lf 3162383) (lf 3162383))) (node (node (lf 1946329101) (lf 1035947770391609434) (lf 8781695118660283990078) (lf 1946329101)) (node (lf 55531042054213) (lf 7379562420672666271798) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 1117015860944175200) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 747674507715854348) (lf 3342661) (lf 3342661))) (node (node (lf 1324114369164140578) (lf 7084360458003596869660) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 99740291179273090748661770) (lf 954873077803057210) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 1130488178931875862) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3187075) (lf 909808493555810324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 352267) (lf 1026920779659116598) (lf 1044919782925074458) (lf 352267)) (node (lf 1466419) (lf 981879282807029804) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 963880278936961096) (lf 1728595) (lf 1728595)) (node (lf 136905708437736) (lf 1130534361507938372) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 117110136283269) (lf 1117002666804314123) (lf 7674755355251759988778) (lf 117110136283269)) (node (lf 12685058221) (lf 900818889976905780) (lf 12685058221) (lf 12685058221)) (node (lf 9224362949183415074970) (lf 981902374027870294) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277089) (lf 999873890375630856) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 1117015860944044043) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 8043699250522946633782) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 126452293828710) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293521) (lf 8560081960708442816524) (lf 3293521) (lf 3293521))) (node (node (lf 127555161342116) (lf 819740902544556060) (lf 127555161342116) (lf 127555161342116)) (node (lf 12248998395249496195084) (lf 1008922871206674490) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040902862) (lf 137999044509722) (lf 16040902862) (lf 16040902862)) (node (lf 981870486713761803) (lf 693636809745448982) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1204359) (lf 981879286095626284) (lf 7674611229068567592982) (lf 1204359)) (node (lf 24741897609229) (lf 8265060165114212745244) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 136347495776314) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 134701314932774) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 123154631229498) (lf 1044925280483213348) (lf 7527046280383705464964)) (node (lf 1098981675319574692) (lf 954857687458938924) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14295916693) (lf 1117002667207360584) (lf 14295916693) (lf 14295916693)) (node (lf 991329) (lf 5682263782215928414216) (lf 991329) (lf 991329))) (node (node (lf 188425) (lf 1008922873824018516) (lf 936853181466918968) (lf 188425)) (node (lf 1581121) (lf 1008905281033994292) (lf 1581121) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 117656200806486) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 666609714423037964) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 126453166358630) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 8486511180285328752694) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720846502) (lf 1130531058946473992) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3318163) (lf 7674521155976508391444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 900818890580885556) (lf 8560145016600784257046) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 8412697168098940895260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 8265123235300205346880) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 1130531061228175402) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 105562176880704) (lf 999890383050047526) (lf 14026940557)) (node (lf 105015642742935) (lf 9150620983040286703660) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101255893) (lf 1117004865827897420) (lf 15101255893) (lf 15101255893)) (node (lf 3514795) (lf 7674521149379438624776) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897477251082) (lf 1008923970718318603) (lf 1044957166320730168) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 864791188308705334) (lf 5033730115) (lf 5033730115)) (node (lf 794719) (lf 119855224012890) (lf 794719) (lf 794719)) (node (lf 3440955) (lf 6051225687487578062860) (lf 3440955) (lf 3440955))) (node (node (lf 15369347237) (lf 136348771008632) (lf 15369347237) (lf 15369347237)) (node (lf 15638077641) (lf 900825483422728250) (lf 15638077641) (lf 15638077641)) (node (lf 15638257893) (lf 1130488178797658132) (lf 15638257893) (lf 15638257893)) (node (lf 3162479) (lf 738671706507608084) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122439) (lf 98965375664180) (lf 8191102050933888303130) (lf 1122439)) (node (lf 62126769446957) (lf 85770363600924) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573325) (lf 1035933475868033088) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986667575) (lf 134705744511032) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 1008916276754251848) (lf 8560081977201117233194) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 819754095744565300) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232909905947) (lf 1035944469642133588) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 8191102041038283653128) (lf 3293455) (lf 3293455))) (node (node (lf 846763051944411276) (lf 1117012563684425818) (lf 8781587038866296668234) (lf 846763051944411276)) (node (lf 97926090784102505085681668) (lf 8043645207327418089526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727339076) (lf 1035953266137808996) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260743) (lf 8191102043237306908684) (lf 3260743) (lf 3260743))) (node (node (lf 8486322024707295297670) (lf 8486313007608072929308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439491) (lf 109958679560250) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906480301) (lf 1130500273559961622) (lf 15906480301) (lf 15906480301)) (node (lf 109960223064075) (lf 1071938082557067284) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 1400971) (lf 100064618741814) (lf 8191264180520473935898) (lf 1400971)) (node (lf 3691405331) (lf 864785693569187884) (lf 3691405331) (lf 3691405331)) (node (lf 14698586323) (lf 8412724213885960978504) (lf 14698586323) (lf 14698586323)) (node (lf 2056381) (lf 1130534361910591562) (lf 2056381) (lf 2056381))) (node (node (lf 954862087049461892) (lf 954875276826345483) (lf 8781695107665167712298) (lf 954862087049461892)) (node (lf 35738356244535) (lf 918833288486420532) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 8486511197877514797142) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 7453340364479616499720) (lf 3162407) (lf 3162407))) (node (node (lf 794655) (lf 123154631475296) (lf 794655) (lf 794655)) (node (lf 8412670172896167502018) (lf 9150503894947532996662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 136347898544234) (lf 7047274535) (lf 7047274535)) (node (lf 3424597) (lf 936825693676175372) (lf 3424597) (lf 3424597))) (node (node (lf 127555161325704) (lf 981870486714007580) (lf 127555161325704) (lf 127555161325704)) (node (lf 121510062301387) (lf 116556688949306) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407076245678) (lf 1130517866014703642) (lf 131407076245678) (lf 131407076245678)) (node (lf 1035913685531148316) (lf 8191048005539336503318) (lf 1035913685531148316) (lf 1035913685531148316)))))) (node (node (node (node (node (lf 286731) (lf 85771236130844) (lf 7453223278585886048278) (lf 286731)) (node (lf 10994736873683535806474) (lf 7822284264148849655836) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510062301381) (lf 119853881704506) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211025) (lf 1130496975964553252) (lf 7584211025) (lf 7584211025))) (node (node (lf 9887652997285959254020) (lf 100064887291958) (lf 765702100364902436) (lf 9887652997285959254020)) (node (lf 12282388643) (lf 900814490990870572) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 9150611991234194735176) (lf 14430134419) (lf 14430134419)) (node (lf 1941693) (lf 1130534363252768862) (lf 1941693) (lf 1941693))) (node (node (lf 3691241495) (lf 981896878281670732) (lf 1044931877552980016) (lf 3691241495)) (node (lf 69823216705567) (lf 954862085505450036) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832804045) (lf 8486529212276024311894) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 8191264170624869285896) (lf 3326247) (lf 3326247))) (node (node (lf 1297089473536049180) (lf 1117018061242564708) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8412670172896167501956) (lf 954863185017077814) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777123) (lf 1130488177992351752) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408215) (lf 7674728317161321299980) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 94567328989228) (lf 8191147084731138834454) (lf 1597579)) (node (lf 1351106279510409228) (lf 8043735265026314502172) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449747535) (lf 900825486107148352) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 1130517866820010022) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 7516667915) (lf 7453250308979743342630) (lf 1187975)) (node (lf 1499191) (lf 981879285223211052) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 981896877409255500) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 7453151213295266594824) (lf 3162371) (lf 3162371))) (node (node (lf 3825377289) (lf 116557561544788) (lf 936856480001851448) (lf 3825377289)) (node (lf 4362543153) (lf 1026919679543509044) (lf 4362543153) (lf 4362543153)) (node (lf 123710025195727) (lf 1008926170815397978) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375413) (lf 8191020978444014092300) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 9060728938) (lf 1351717) (lf 1351717)) (node (lf 7047028745) (lf 1026920778115612726) (lf 7047028745) (lf 7047028745)) (node (lf 66528037642343) (lf 1130488178260787212) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457381) (lf 6125012668180596998164) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9463472261) (lf 963869282075574283) (lf 7674755344256643710998) (lf 9463472261)) (node (lf 11879702695) (lf 1008892085954936860) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434573) (lf 981890280339488832) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007253) (lf 1130514568956166192) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 105562176995392) (lf 8191210143922015158310) (lf 1812111379)) (node (lf 1107989974220161174) (lf 1116987273641852972) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711868617) (lf 963886876946251860) (lf 16711868617) (lf 16711868617)) (node (lf 3326217) (lf 693629113164054536) (lf 3326217) (lf 3326217))) (node (node (lf 119857237680266) (lf 117656200593419) (lf 8560172060188781084734) (lf 119857237680266)) (node (lf 14161633475) (lf 981884780365168694) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 1026943867859796064) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 7010456379322219577356) (lf 3244351) (lf 3244351))) (node (node (lf 125906229436549) (lf 8264916049926136627228) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1008911876090232890) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 134700106973204) (lf 15638241481) (lf 15638241481)) (node (lf 3359091) (lf 765693304271880212) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9731907717) (lf 900819990092513334) (lf 7010555466210603302938) (lf 9731907717)) (node (lf 167133284139057) (lf 819749694074175532) (lf 167133284139057) (lf 167133284139057)) (node (lf 123709085524113) (lf 105561572900928) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 1130517868430622782) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 1035937874518523976) (lf 1044928579018096682) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 7896071253637961613364) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224209946) (lf 116556689129556) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277083) (lf 8781415865796572561416) (lf 3277083) (lf 3277083))) (node (node (lf 990895282651824268) (lf 1035951068658057312) (lf 8781695128555888640080) (lf 990895282651824268)) (node (lf 117111747289283) (lf 9150449851752004452406) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 1117018059967430756) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 7453250294686092181516) (lf 3195211) (lf 3195211))) (node (node (lf 15637815463) (lf 7084369465202851627036) (lf 15637815463) (lf 15637815463)) (node (lf 981896882577490058) (lf 1008918473160097850) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826572574823) (lf 1130517865746268182) (lf 69826572574823) (lf 69826572574823)) (node (lf 85765799510027) (lf 8191264177221939052564) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 548899) (lf 900814492534374444) (lf 7453232285785140805654) (lf 548899)) (node (lf 783720904639398026) (lf 8412580074508629049372) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 123153758814266) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584161841) (lf 1130507971080994852) (lf 7584161841) (lf 7584161841))) (node (node (lf 95118293082253) (lf 116553870163979) (lf 8781415881189735350308) (lf 95118293082253)) (node (lf 31339638464533) (lf 7896125292435443646508) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 9150620998433449492552) (lf 1744981) (lf 1744981)) (node (lf 8523604031) (lf 5682227753418909384712) (lf 8523604031) (lf 8523604031))) (node (node (lf 100065692762246) (lf 112157300195339) (lf 8191264192615101841456) (lf 100065692762246)) (node (lf 11732696719070832541726) (lf 9150548929844295155764) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 53332690034775) (lf 1035945569153761366) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 8781695088973470040072) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 126453166194790) (lf 2886000675) (lf 2886000675)) (node (lf 6912925769) (lf 963870383332311094) (lf 6912925769) (lf 6912925769)) (node (lf 131407143526567) (lf 1130500272620437512) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 6124994653782087483412) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 1116987274916986924) (lf 936831191234314262) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 9150539909450900865052) (lf 95119232770189) (lf 95119232770189)) (node (lf 778319) (lf 8412634137495366893632) (lf 778319) (lf 778319)) (node (lf 2023651) (lf 1130500274902138922) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 900825487650652224) (lf 792724797640802342) (lf 1695883)) (node (lf 31339772698647) (lf 1008900882987483180) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 9150611993433217990732) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227907) (lf 5682272789415183171592) (lf 3227907) (lf 3227907))) (node (node (lf 50029725442067) (lf 1117009263874179083) (lf 936859778536783928) (lf 50029725442067)) (node (lf 106115624304816) (lf 1035926878798266420) (lf 106115624304816) (lf 106115624304816)) (node (lf 123160269373654) (lf 1026940568922259546) (lf 123160269373654) (lf 123160269373654)) (node (lf 3506485) (lf 6051207673089068548108) (lf 3506485) (lf 3506485))) (node (node (lf 10773348927598900822020) (lf 136347495825419) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101532530700077006856) (lf 1035927978309894198) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129454227529) (lf 1130500272888872972) (lf 62129454227529) (lf 62129454227529)) (node (lf 3228009) (lf 7010456383720266088468) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10000375941) (lf 1026919677798285323) (lf 8560289131788860375062) (lf 10000375941)) (node (lf 12819226795) (lf 1026906485403975708) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 1008911878103760960) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 138001460478008) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 918844280247222283) (lf 8560199068592405823526) (lf 12013707411)) (node (lf 35737953558581) (lf 7822239241346715402292) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711950537) (lf 8412724220483030745172) (lf 16711950537) (lf 16711950537)) (node (lf 3260685) (lf 6272631650169745866760) (lf 3260685) (lf 3260685))) (node (node (lf 1946378261) (lf 1026940568519524363) (lf 8560199081786545356862) (lf 1946378261)) (node (lf 55531042021443) (lf 100062672142390) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789635) (lf 1035951068054077536) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 7453223273088327909388) (lf 3547567) (lf 3547567))) (node (node (lf 161631833481250) (lf 774704905331245084) (lf 161631833481250) (lf 161631833481250)) (node (lf 58829979639883) (lf 105560632983610) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098570) (lf 1130517865612050452) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408249) (lf 8781442893991406600212) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1138699) (lf 1008906381149601846) (lf 909811792090693658) (lf 1138699)) (node (lf 106114751766673) (lf 819749697698054188) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 954873080621727816) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121032761) (lf 1130514570298343492) (lf 8121032761) (lf 8121032761))) (node (node (lf 99516339626117) (lf 109958679560203) (lf 8781505956480817807402) (lf 99516339626117)) (node (lf 12953559221) (lf 864790092018352180) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956933029675210) (lf 8265123247394833252438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522845) (lf 882780298319167496) (lf 3522845) (lf 3522845))) (node (node (lf 778271) (lf 123152819290123) (lf 778271) (lf 778271)) (node (lf 125907840344261) (lf 900819989488533558) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 1117019159479009382) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178833) (lf 792710503989641228) (lf 3178833) (lf 3178833))) (node (node (lf 15637717129) (lf 8043600157037493141532) (lf 15637717129) (lf 15637717129)) (node (lf 44535388921869) (lf 112158642372666) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291535) (lf 1130494776270176282) (lf 69826438291535) (lf 69826438291535)) (node (lf 954848888546885643) (lf 6125012669280108625942) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 1204357) (lf 954857688331354156) (lf 765694403783507990) (lf 1204357)) (node (lf 1417261) (lf 8486403079600620503068) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 126451354222650) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 1130534359360454692) (lf 974931) (lf 974931))) (node (node (lf 112711552966797) (lf 119855827861562) (lf 909817289648832548) (lf 112711552966797)) (node (lf 1387139475112755220) (lf 8265096202707324796972) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531270608053633044) (lf 109959619362888) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040481) (lf 630578718380752904) (lf 1040481) (lf 1040481))) (node (node (lf 188437) (lf 112158642372619) (lf 8560289146082511536176) (lf 188437)) (node (lf 12886466734) (lf 981883683269722164) (lf 12886466734) (lf 12886466734)) (node (lf 69825364451415) (lf 117655261233238) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 6124985642184786214924) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 1117019160754192486) (lf 11476967587) (lf 11476967587)) (node (lf 1468229559387799624) (lf 8486484158687564480566) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 1071984270166999206) (lf 1130514566271811592) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539291) (lf 7010438369321756573716) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 819754097556504628) (lf 7453340372176197894166) (lf 2483101701)) (node (lf 130304007577741) (lf 963856089681149980) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 8043744292016778559552) (lf 14966989007) (lf 14966989007)) (node (lf 2056403) (lf 1130514568553513002) (lf 2056403) (lf 2056403))) (node (node (lf 927837190414745734) (lf 1035933476740448320) (lf 882796790993584166) (lf 927837190414745734)) (node (lf 93696104730989123407855638) (lf 1026915281496997932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038103) (lf 1035940072937799756) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 7010438362724686807048) (lf 3326211) (lf 3326211))) (node (node (lf 50031738707987) (lf 981902372551442443) (lf 999913472794427448) (lf 50031738707987)) (node (lf 12953551024) (lf 1116991671688364084) (lf 12953551024) (lf 12953551024)) (node (lf 1843297) (lf 1035947768579670106) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 7231799293808627335180) (lf 3424567) (lf 3424567))) (node (node (lf 125906229436579) (lf 9329164400) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 1116992771199991862) (lf 15638012101) (lf 15638012101)) (node (lf 13282196222757368004680) (lf 1130525561656688652) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457387) (lf 8191048004439824875540) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221666949) (lf 1116991672695062580) (lf 747682204297248794) (lf 13221666949)) (node (lf 16040583343) (lf 85769424027676) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473473078771788) (lf 1026926276613275712) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8523800663) (lf 134704133701688) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 963880280480464968) (lf 792726996664057898) (lf 14161207443)) (node (lf 66524816023607) (lf 8412535051706494795828) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354475983048) (lf 1026937270790029396) (lf 136354475983048) (lf 136354475983048)) (node (lf 3211535) (lf 747672308692598792) (lf 3211535) (lf 3211535))) (node (node (lf 1279038238836817932) (lf 119853881704459) (lf 8560226106682844512324) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 7527136373262611120182) (lf 55531042086981) (lf 55531042086981)) (node (lf 1035953273856082082) (lf 123153758945376) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162439) (lf 7231871351402665394188) (lf 3162439) (lf 3162439))) (node (node (lf 12282290339) (lf 7379508363183486566428) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385788735498) (lf 981894675969933370) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164155175485482) (lf 1130493676490096662) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3219847) (lf 936830091722686484) (lf 3219847) (lf 3219847)))) (node (node (node (lf 614411) (lf 1035927978913873974) (lf 7453340374375221149722) (lf 614411)) (node (lf 3691421747) (lf 94565114003500) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 963880279876485192) (lf 5839167571) (lf 5839167571)) (node (lf 2056411) (lf 1130517869235929162) (lf 2056411) (lf 2056411))) (node (node (lf 810733704834072708) (lf 1117002668079775816) (lf 8191264189316566958122) (lf 810733704834072708)) (node (lf 12685058205) (lf 7896125296833490157620) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956382669815962) (lf 9150566962934502342742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178789) (lf 1044909887320424456) (lf 3178789) (lf 3178789))) (node (node (lf 4228112407) (lf 1117015862219309152) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 8486421108292781178934) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1117019159881777254) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 8781442889593360089100) (lf 3342673) (lf 3342673))) (node (node (lf 1044931881714614408) (lf 864776894657544220) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1495239061920104460) (lf 1035944469373550650) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040902830) (lf 1130507970409906202) (lf 16040902830) (lf 16040902830)) (node (lf 981870490002604060) (lf 7010456384819777716246) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 1335431) (lf 1008900880973791243) (lf 8191120063133374562326) (lf 1335431)) (node (lf 26941055082509) (lf 8412634117704157593628) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 8456585274) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 137999849816102) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 126452897726522) (lf 1071946878650089508) (lf 7527046286980976582794)) (node (lf 1098981675319574676) (lf 963864885774172204) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 117112149942421) (lf 8486457149184428113996) (lf 117112149942421) (lf 117112149942421)) (node (lf 991297) (lf 6124985639985762959368) (lf 991297) (lf 991297))) (node (node (lf 466967) (lf 1008922871206674443) (lf 999903577189630008) (lf 466967)) (node (lf 35738356228145) (lf 8486529193584326639668) (lf 35738356228145) (lf 35738356228145)) (node (lf 105785658228184424664121374) (lf 1117010363788755030) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211569) (lf 7010429357724455305228) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 7517061131) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 1008906379606097974) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 1130534357481406472) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 8191029990041315360788) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 954862086109429812) (lf 8781505945485701529622) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 8486484144393913319452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 8486484164185122619456) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 1130534359763107882) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 105560632983563) (lf 1044926379994841126) (lf 11879456905)) (node (lf 135802505322663) (lf 1035922480751755308) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430150857) (lf 112158642667596) (lf 14430150857) (lf 14430150857)) (node (lf 3178761) (lf 8191029983444245594120) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 1008923973604081750) (lf 1071978764487606328) (lf 85232590957989897410068490)) (node (lf 614467) (lf 900819985864540214) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 1117012562409291866) (lf 15101321425) (lf 15101321425)) (node (lf 3473723) (lf 6125012663782550487052) (lf 3473723) (lf 3473723))) (node (node (lf 12148056197) (lf 6641602571436743295004) (lf 12148056197) (lf 12148056197)) (node (lf 14027399305) (lf 918839882200645690) (lf 14027399305) (lf 14027399305)) (node (lf 136904835915977) (lf 1130493676355878932) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244399) (lf 7453223277486374420500) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1237127) (lf 100064886734902) (lf 765696602806763546) (lf 1237127)) (node (lf 167130062790700) (lf 1116978477951549468) (lf 167130062790700) (lf 167130062790700)) (node (lf 123709085573321) (lf 105560633327680) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130791) (lf 138004279394360) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1008916274136809483) (lf 8781442906086034505770) (lf 1220629)) (node (lf 8120639541) (lf 819754096684089396) (lf 8120639541) (lf 8120639541)) (node (lf 52232909840411) (lf 1035944470044786772) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 8781397851398063046664) (lf 3326223) (lf 3326223))) (node (node (lf 990878240020267148) (lf 119855828156506) (lf 8560289160376162697290) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 8412580088802280210486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339044) (lf 9150621013826612281444) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3293511) (lf 8781397853597086302220) (lf 3293511) (lf 3293511))) (node (node (lf 11879637157) (lf 810733702350274588) (lf 11879637157) (lf 11879637157)) (node (lf 981897982156300482) (lf 1117002666804314170) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 130307430383788) (lf 134700241190934) (lf 130307430383788) (lf 130307430383788)) (node (lf 774704900767711243) (lf 7453340371076686266388) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1663115) (lf 100064887177270) (lf 8560199061995336056858) (lf 1663115)) (node (lf 3959840803) (lf 864785693971841068) (lf 3959840803) (lf 3959840803)) (node (lf 14295916739) (lf 1008916275210747976) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 1130525566220091472) (lf 2007277) (lf 2007277))) (node (node (lf 7822230220957683957892) (lf 954875280517398604) (lf 855780690384846896) (lf 7822230220957683957892)) (node (lf 69823350956091) (lf 8412670159695316156468) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853149) (lf 1008923971389489238) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 7674701293364533772296) (lf 3211559) (lf 3211559))) (node (node (lf 532509) (lf 125353386180708) (lf 532509) (lf 532509)) (node (lf 7822338331541218279556) (lf 918834387998048310) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927779) (lf 136347898544240) (lf 7449927779) (lf 7449927779)) (node (lf 3473749) (lf 999876089398886412) (lf 3473749) (lf 3473749))) (node (node (lf 1400875) (lf 85769020981276) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 981902372551442490) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407076245678) (lf 1130525562596212762) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235967004) (lf 8781343815899115896854) (lf 85771235967004) (lf 85771235967004)))))))
set_option maxRecDepth 524288 in
private def p36817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6435486b10d7e1d6c920d24100c93a061cd92250c5a18d42ce925923e247a433b9279077e3a044c98d6d1a6e305c6ba85ed077249cc1278df11c6a04d419d928181460e5436c927f8f9a1d6a93ec24f0c5a189433a8d731c620b641708bad0622493a939d259062e0c6c18e82a704ce1c7435486d50dfa028c0e99272a4f708bc1084e818c1618141e18e80a4f30e6c1df9270a4eb1c143ce875ea4e301d431686350b3a49c493a926b0dfa1c0435486b10e3a1b6493b860b1bfa39fc2188175014549de6b68c170406098a93ac0751c4e37bc71484270c1605d46b68c170146080c36e872304c549c603a867724e2109c3058d6d1a6e305c10182630e3a1aa436a86fd014649ac939c1351bdd49c633b8e2724d610c438286b50ebe0e541cb833f095239dc937c43b0a6949b60c48214a4d7063c0e85269867e0e52933c5350952160c932c33f073147ee03c867723f549869129260a4c7080c60b52618cfa18e431682c9066e0c52904c33f095a0e628f4d20900f2489470d91f124c2498c717818f24ba10c438086b10db247a40515263849e48a2930c07300ea37cc71791c5049e00a410a525f839e47b40c48e2f049e0852904d1f10862489470d826f1b5e47cc0388e2f2412497c051831b015a47a60b4816b1be647a46ee525f831e1b64358870124bb160c0e8525b809a01b2904d22523e2386c13791f31c5e063c15381cf0e021ac436c8daf00e210c4051920924b205a46f9525980f647a2922d245084e366292bc5cd1ca94956043825f0d96494e3eb871ea4a301fc21a80b694df2d4453782031761493e6338c5f0bd6316a926c32723cd492e1938e5aa4931b84923c7cd0db149166cc80a30c161b7413287238d6a1c8a0bcd2431bfe05e46ea524382e205d46f45241800a0e5291ec5cd1bc948ae03980751be148961299228a4031f0437351f18cfa19e4900922500f248ac048825323e208ec90ac19d042947c6900923d0122398415e9214812347c4048523f854e0c7491751a1a342097a048d201012248ec726523d84da0c5291dc249247309b418b4091a456385c716818b244a01e490082170cfa19e412d823b049e085401491c51c0601cc91a824f244a01e410a801f012248de20f80b6a46b028c8f386d9063a1ac418a8701054e073a918c11f1cc148ae9158253246238b2919c32704bd48c69129201045e38fc0c782311c9a085c730920f064e0a9c917c25f2342073a916c7d50df948ae9129201046248a633e91cca44f1f5c3725225a40209bc1248317240209b4137c67d0cf208fc121807d049e4882048d2010cfa19e405280a9062e09bc048823f2447090c910c1970429024690080a9062e09bc726831d0156029410b8677012202f41f28e831cfa47c403b91dea30f0fac33b8403080239d4741842306760e7490e8e87087614c429a85370952461a90fc7d50ead4876211817501461b5436c86a90d621dbc3ad84530a1e0e4a90dc0a324331b9490bc7d70dad48068f98e3f241e485c15e8e2d031e0a9c8f891d71cc201d40928dd30196044425b92011d0d478605191e10de1485e7309215823e37aa909c677242301ec0a351d9a3b2054403c8db8a41f19f418a920d8636092419b51d78c7218b402f80610592475a905c0cb021d48062179200a41318e431682c8a40f1f6c3e352058cfa0cda8f9c07d23e5480e0c79201a3ea073a8ffc6b123fb1b6405151fb88020f928fcc28f008206aa8fbc6b50e0947d638280a30d6a1b728f4c67723d147ce1278210a3e319dc0b4816b1c0637ac8f7c07b23d147b60c781cea3d712dc29a51e981a6052a8f3c25f23cb028c8f1c71d23c31f5436a51df84be477638e86a90daa108c05151db83da0cda8ecc14d029e05446e98db9009e02628ebc0b106354756054831aa3a718b431285c50ce9474625280fca39f46fc8e551cd866e0c5a8dfc693237d472e56591c98d2a2b1a8e3c1c11969471633b91c380f6052a8dfc69b159106868df8738833f067c0d086408e531f6439451c18c920a0414f47338fb61cca8dfc7db0e4d46f623c8492a377042415b478f8dd61df63e8877c8d770424272878f0d761e1c257479585d21e543cf8740a3731de43c6c7db0f191e163bc87db0f0946de14986bd8e5e1af43c08492a36b46bc32051b385261bac395c7d10e5546c62628534a35f00a40158556a35b197408484aea2eb18d43139174a3570bcc345420d849e0832239c24d041d11a623480ab08e546a623b8490a34f005c015837e845b065c116820ca34b0a6406780f6996b1924177829c995f32bc8d285a10b5a32d28d2ccbd0b4632ca657ccaf195a169c65551a384c6468637e919f8faa1c728cec2f10d15066e05780b3005d06660cc819b0c81466e1df806ca33310fc05b519781a212328cac5030831464e2108456a32301748c7c3b900d91e663ea8798a31b032c07c518b8a0610728c4c43708e1461e1c98453230b1d5c8c1c7d50edd460612585fca2ff365c26f8d9aa2f701fc1a0917aa2fb10dc29843b580ba03041da806ca2f70fec21a83e0a2f3071c0db802ea2ef142c17c868a8c5318dc314917585e645ce285868a8f471f643d144678a061a2a22fc45f08ce02da0a2c0db028945c623f8481005d45be13d82fd05cd454e8a98583218d45b60ce824d03b945ae287847b09c5) (ReplayFast.packedGroup 6 0x1d4036839b25da375418d80b7057a107c22d8def1bfa47b4382879d0dba1dd4051817d08a54bb608f8df4a5d737dc6ca92591bc64bac6d892e7022e372a975c21d0436383c0f58e42a5cb4b94974cdf724b204746f152e780f619dc066815902914b9690292e3825237d2902d2e1240a0c5a970c257049204b2902d259258219f431286390c5a4814135831b053e0b240ed8b310bee2ca496fc5e723e14b1e92c86390c5a096c096825706364b1c16452dd84f60c1417452db84ae4b6621c85faa5af37c42e68dfaa2ff45fc6c352d5887e17ea966c0c924914b2612d812d04ae0c6c8f992c904b604b412b86390c5a0a9c1648317063a4b32969c439016d4b3692c92cca5a338640e981cf0afa062c71e81ef1c0d4b3612f87210f9a1c0491592cd03a64b3e2bb85f6a59b37bc2fd841f087e479c0ba8e28a59710fc29852c984b64892963c1db0bed4b1619f8010a58702e494952c1819a471295fd2bf1b46053c6d352bf82aa05446de4dbf9b7e045c6eb52bd82d6379294ec27925394aee0b581691ba94ae60b4816b1be249646ed52ad8146485c38546a9a55a1aa46d652b780fa093c1088215042e062491a52b5831e160c0ea52b38b06074a958c7cd0e014abe6ed8dc302323632956c21f0436381a361c7cd0d854a8e2e68e24a493028c924810aa53b0a440d082e8a4c31f6c39c4d0f8b0612b4687525b98b2493c2f38c62a3d31c2c92982628d5308646d4412d825a4982117c6390c5a0b2418d412da44a04b403e824f0422085411781b103ea0f0c92d42618b063892096c12d24b247c48f4922524564a7413083292546389421886a90bc617ac95352ab8fae1b2a953c6771a82308c10181352543479413146a9a44a47a48f885791c564aac8f892250cee10c48f492a104c61c7435492a71a754a8633b8219043638146d581ef23f6362c70f8e271a76306c1d2820119264a842e486a91af21c741708266a557182c2f38e2723f609bc6d5821b15894aa615391ec84c34964096922523e20984194c5831bdd09868f8929d23d248949519259245618242e686771a7618242e6842d06524a9c354871d04c21a646bd52a78daa1c2410492a5826a028a194c6090b9a10b470f832904ce1c7435492a10402306a951d1f10b0604b2950c6d50e12028c09a820aa40f188490387a0a53b04b48f892252537160c70c52998bce178c69e5289817a49de0288098a4b709bc02f804724b549ce03a818f24d649c610386ff248f1f5c38546ada48e1c02096d1f123d2489431a862d0b3a04b435692710cfa4a3c12e8203066e3162938d2631ad91ab6944812d00ea489431686350b3a49648f891e924e237bc0c7926b0dfa1bfc35486ad0e3a1c2c10385cd1bf647ec6fe860b24ed49c60969271251201d4912862d0c6a16748f891e90cee4a6494d929d24e6182c9478e27031e49ac21886ff0d5a48d43858135040e4a7e2f28d38a4e701e433b928d1ada34dc60b8d75012e17b41f280b524e54a7603a86771cee10c4712860b031e48d469b8135182d4a66096928900ea489431686350b3a47c48f491fb08624a6c712818f24d61bfc356870b040e081494c86770bca34e409a9234a53717343048d6ca53338948d1926aa4e3489431686350b3a49c48f85289825a489431686350b3a49648f891e904de10c494480751b56369c9358e8182d247d2096d2250c5a18d42ce925923e219dc096822f1c3236342188e811b5a00cc93c83a5074238e471a917b1c6e36b46f8922b0cfa19ec33b816302a24a5c52883cd147d4a5e0b48151252b028c04492878daa1f543644e819d0204b4912822f1b1a01e494383a5074238e471a80bd0816014c04e4e81825a48941178d8d1d02496433e867b0cf209bc11d81bd00f24a1c02883a5074238e471a80bd08160e1c04d84a502c108be03e824f042208bc137412d9d02017c096807d049e084410a826f0032496e05c806c825b3a04912862d0c6a167492c91f123d248ac70c8df10862496c060928b025a4a32949c079008e0262358c9cb13ba06a4525412d8c0a38f40f78e070316074438086b10db24a3c0968a512523179452a412d825a028a947cc190bca3052946c6771a6e305c0988a52a517017c036927d8cfa19ec934c0470092059292dd1f1086249649158e81244a18b431a859d00be47a433b8e390c1634dc60b8c8d24e60e74054925b1c693a06912862d0c6a167492c91f123d219dc1cd8e8104de47cc91592691b5a386421892791b1a0efc71c860b1a6e305c1e1927d24e549e6019924100ca074435f800f0d521d5c1ca5269a4b23a04137839b244a18b431a859d23e247a493c92692513086c938cab9157e179455d52699b563604935843124813a061cd92250c5a18d42ce925923d247c4740822f24564a1c938926923f710d48fd526988621ad6944926b0e0a490435a8d970ebe49a2944c6771bde38942e6833f182a34d41ca81350d731d8405186b90dbd490637e87050d521ad435f875f24814a1e912822f00f218b431a859d24b247c48f48e191b1a10c494280bd250e02d48fd8e37067e0e543ab875f0d521ad435f870500ca000c0e85287a4b237c4915805f063602dc153843703a638ec380817523fd08be03c824f042208bc0f952858cee48ac6f88e391b1a10c43058d37182e04d4941c0a30daa)) (q (ReplayFast.packedGroup 6 0x1c8420f87cd0e02074c2fd85ef1c051da63b488a382fa18e431688a325c2269c5369259241e0c5c164826d03b62b042fb92df157129b60be88a325c20c6c0be89a711464b84312862d14da09b48f98ac11be22ac40f381db0cea380455c85a715852ac66f792730aee179c2fb809094db05f445192e1062d269e45192e124722b12451c8a30c4a18e431a862d0cf2269c6fb8a6d04da2b6c55882ff1af60b140ef81e703b638042b78d710b423592558c8a3134e37dc536826d15b609a431c862d1562076c1624ab18bee496c7014a6d934e37dc45186250c7218d43168679158a0c145368ac1058a077c0f381db1c0215bc55c85a115612b6e56d82fd060a318a56dcbb505fe2d8a537c6990d4635ea4d3d25900f6228c33b86390c5a0b1c4d3826d158a29b4182814b1bc6393c066811b1b95269e31c862d058e228c31286350cf2269c5b18c5f18c60c146f18e4f055e38840ef81e70cea15bc7358c610b5a314a4d3c6390c5a0b1c45189a705fe0bf45da49a78c7218b416386251bc6269c5368a6f03da06f433a8e6b174a2ecc2d68bb094df393c33e86250c720a7416d8ada934f393c33e86250c7218b415782cf05ae38840ef81e7053a29ba451c67d0c4a18e43168c1f14ee09b41348bcd062e228c92c82c7169e0c046f18e4f055e0b3c7108ae103be0a72451cdf7183a37d20bec6390c5a05f460f8b2125c2228c92c920f0592076c60d8c150bee4b7a451cb2125c2085c8f989a702fa228c6f88c111bde063c105831b0e1a0a9c902c7cd0e0247b2608c67d0c4a18e431a867903be079c6f6829d0ade30445704b21934e05f49028b209b7b0c045a74b219bee229410b867d0c4a18e46fa8c1d179a09ac1088df116424bbc1558ded053a37bc6de92f515c12c8610b88a51bee37d460e8bcd04d608446f886390c5a2d3c59081df0589307660f867d0c4a18e43168301169e0b140ef81e7053a19d457082dd1839481660f867d0c4a18e43169259058e2d3c9758bcd0602378c72782cf05ae0abc5708c1d1c420a740f18674934f05f43b49205134d30460d48c10a40b496460f867d0c7218b419782c7179a2d3c1808e43064e393a4d3c17d0ed219f46fb8df31bea0cbc18f8bcc8e73082c38687cd0e020ac6935827f8aee17d20bec67d0c4a18e4316817d0e721f6c389872704fe4b844d39259241e4b04164829f03b60ac403d8677028e483c0ed92e1258e4b0492c867d0cf6189431a867903be079c0b3856f0bee02048f892f1240a4bcc0d48d5b0bce358a979c2791bae0a4408d8294a5e32cd46b281a9044d4bb625f80fca39b1a6c6bd4dbd8c4a18d433c81a7043215bc0f38df2934f085c13f91f31be237d48eb867d0c4a18e44d381a70432087414e8df31b4e02ec6de8df5023e37526dec129024a361c6de9293008e032c07e928b097e04424d3c27f1bea37b43b481eb0252361a3b4d2e124510ac62fb812c851f09e4148427f851e09fc6fb8217056a4734719428f84fe05f439e87d10e6e0a9c13d876924b2483c6f192ed1c9e0ac44d3828ea5db0a9c90792591bc62cce1578e4e95db39942168e6c856b01ec976428fa4b20a9c9078de31c420ad41478e0f03c204846ca428fa38a18e433e8625034e0a74153920f00f6085c3168029019a084c6e58e33051e08645768e4305ae079c537c6751665269e153920f25d51da6153827f241e37da13fc21714de09fc15383051356269c3b48df1042600a40ce8def0566043c6ea47699356085c92c876925db084c972c02923891da66ed82eb855a38c213fca6f05f6085c33e86770c7218b417582ff04fe01ec92c82c716c60cbc135814b042203346ed83079c62046c6e1427f842e37c4183807d04fd0bae53782fb042e26ac17592591be20c1c13fc189042505f60be82fb14de0bb413f827b04f20c1c92c807b0cfa189433b86390c5a0b1c56d829f019a052a183c2170cee37c403e8213042200640168197033a02a405a824504a20fa46f68def1be6380c6fd821f039e01dc2168da70e0a02743ce83eb0dba1da41ea833d1bf2102c6fe860b01460c1c6bd4a6f85f64b9497692f105fe2c8410b86250c7218b46fa8a6f25e6077c0f682c50cea0b7c5d952f3964219f431286390c5a0cbc5b182c503b6078c62c86751c0231842d38c5e94df19f431286390c5a29bc1978aed16c607041628c5303b6078c62c86751c022ca62d18c6094df189431c862d03be07b416286751c022b6c5d981c114de16b45d24b218cfa189431c86350c5a19e46f682191be60a7497982c503b6079c33a8e010ade4bd45908b290b462cca97ac67d03520cc462952f38cfa0cc45b152f185f62ed49788ded043237cc33e86250c7218d43168679058a0a740f38b350ade06a46b252f185f619f431c862d058a37d40ef8df3065e0c7c63152eda5ca0c1417e8c6325da4bbe17d867d065e37d40ef82ab1bdd4bb631286390c6a19e46f68cb5166a06a46b2856f0b8a37d41698d7ca5cb0bec972830505fa318c975c67d06614b9617d91cda4b20bac10b86390c5a0b1c34a8a6e85d718e431682c7176905f633e86250c720ba4175827b04f205f459a829f053a4b046fb91cd25c74b8c6c351cda5c219f40f591cc82fb085c97292eb240a361c0be8da7043a086c6f681eb1be505f603c8047017202741f5805d25c2) (q (ReplayFast.packedGroup 6 0x1dbc35f805f015e02ac1d29333040a4dcc09c80c5001a4e1e1c99385895204429b9c14d0cf619e410b93730132027c0298412a6e739dc212867b0cf210646d9808517de1444229521d82ea4dca09bc137243a4dfe08e8de8a6f3107c2fd521d826204d40399379243a110c9bf824b04ae094499a8e33085e390c019821b27074a1c0435295804202da90ed37900e619ec33b8679252a01fc21e83e507d20fac19c8341083a02049bf8257243a4cd29bfd381252b04dc914c11d26c104de09b813524524a54734825706360af471492d904ae0c6c1538317258a4e0473c52c59cfe01cc21092c5240638ea962ce7f084201cc03e8211256e09b4725529580e60b9471d807d04a24dec10a8e790312065c70a8037252a4b6473f52958842028c36b87d70d564b12914d37909be04c409a80730cee10bc914844308724b6c99a92951cc948a609a84df26f210bc91480730cf619dc33c937f00fe10f41f283e907d60ce41a0841d01024e0c12b937126694e0e039813509be10bc9bf9381887a17ea9bfce6504ae0c6c15382bd24063892914d22908724ddc719923584ae17ea914c05f0cf619dc33c923500fe10f41f2937b07d238cc1a08257083a02dc05d9228a46b01cc71b8e6500fa093c5948211062e08547128217031248d41368e46a6fb02f4121537b80fa094410a802d0cee10f41f4537985ca04d49b9529580fe0f9401983eb25294dce21784df00e619dc9b9844308724ddc71b936700fe0f9401983eb252d4dde21c937584a217ea9b9c42f09be01cc33d86770cf24dbc03f843d07ca0fa41f5802d06720d0420e808126e24d9c1288214a6e301cc90ec3a524394dbe71b8e7700fa094410a83a5032e38449acc0a3006e4d629b6ce87095a37aa9b5c6370c5a12ec33b8e331bb638ec71f84ad0d2233e29b4cdb923f63a0a99ace691cce36c426f9334a6cf38ec6d68e3909be47ec71b536585ca04fa9b1c6df01454cfe172933ea6c337a426f8de48d5f1f34357535f8bca30229aec3e9268a0d047314b21a45619dc9ae8c0b027e0324590535da5f20b946ed8e3b0d2212b4291535b81464d6636a87d50d7e01929abc3eb07c94d560a78dc2a6a70fac2295351874e079c0948e5e806300c4032534f895a37929a6c14725ae380a9a5cdb31b72137c9a4c5cd07ad291633b869109be29129a3c0a3268b1b543ea86bf268700e41d08064a68314ec8c149f982a227e299fc5cd0d1a307a1e8c2e5001a003c09f83d104154cf61d39282a67712b49245339886210a473e53378daa028a99ad1fb1cc94cce0018064a6630c8c1728a72a65f028c95086d50faa1c749878e330432383a996d22b1be24cae0c791f4a3c7478c133532985ca300a993c6771c6638dc34884df1a714c960398e231b5600e40a88088a647160c93551f5a3ea0742990c79d0e0a074298fc421014530460438c110e094c1e33b930705fa0c04605531d8cee2d74623830517894c6e1728308a63314fc7335317895214dc29753158aee17fa989ce3f0452385a988c67b0c5a18dc03a807100ee36b471b91fb095a12ec2a18e390a7624f2175c2eb1c654c3e1918266a61b39941568e54a61714ec22c53098d5a074a983c67717360bfc5a353058f821d22981c42b01454c06124831aa42f004405192170d554bfe3ce8710a4433824717807d24414bf606592faa5f34be47014229832e08a297dc05f096e044297cc2e51c7d4bc60b9807325e11d4e3e68752a5ef091470c47618e9a1d8297ac07904560842979c24b0bf54bc618481390e961e743745287a50e028a977c6d70145486617280a3243204e28c1c0a308b2460c36a52df9c5e0b9472152c780fa2ca2114c07d0452084a938c6931ad1496e36186cca4730b94102521588f6143c27251e184920c5a8cfc0750409380656180a29b7b471406681668fb3091410a473b8fb21cea67fc7c10e1d318e8e280cd24b204740918dba98c31ddc3a686d2983b1c44608c79d0da12ece34a8c62974b01e405d823124ed2ca60ce824d04292c866f486911bd52b8600b804702ce052256dd1e1030d2b0e3e086da94db1b7405149a79bee49646f1477b9bc249646fa47698fb21dea2f7c279052505f613c82e8828f05f445187690bde49645368de302d6390c4d3867d0cf619dc0a58147005200ac066816715c238cc56d8b211cda2b0c20f842d07d23992561c07515852c866f1867b0c5a18dc2fd8439087e399c7348543097614ec2568cfe95b738cc4d38677016a0fa47328adb04aa388413f927295b7390c719807515b639b2570d2591bc605ac33b82b5042a025c05a825107ca39b4732807715b710b4561d24d1c9d29b692c867d158629b431c862d058d2b0e31c862d058e2b6a2f7c7691bee17bc5618adb863a2b6c6de8c1e95871da46fb85ef114619f4536c32f14d91c26384919f04bd17be2f787690c7218b40ec82c4956349c48f645ef8ed2228c0be8ab10bde37ba558cdf7134e19f490a8ab103b62b0c53b8ac505fe0cbc53e4ac39be637dc33e86250c5a19e411d81e3037a37d419786751c020c7c6298b2918b12ac66f98df70cfa37d4197831f14db2b6c5e645ef91461da433e81cb065e17ba4d3c67d0cf201f403c823f104d22e68f681cf24da37c22f7c7691bde228c6f98df702fa05b41918bcd1172318c12f91e7060a) (ReplayFast.packedGroup 6 0x1ce40398e1b0c164a9c6bd53958e021d6c03f86770a22137494a917b086a0f941f48021067202dc9cc84650bd6179c6a85371826610bc039817508ae398c39c80a30db21f34380875b0daa1f543b783250b024a5426e807302ea028c9b893938252387a9b8c6dd0f3a1f0c2c193b0a68b0a9c18d458180fe19dc2c052959c4e399c0c7858306360a9c0ea4e63826618b419286350b3a115c0ba807305ca398c946c691276d47fe9da8c1e9cdb0d0405d841c9cc738b40c7867700fe10bc05186d50dae1b6436d87d50fae1f343e086bf0ede1c2c3ad8749040a398c726857f04360d046dc840307cd398e33b807f085e146426e8e830b0310d4061929507d113761d284dc8a330c3c1558e6089bb01fc33b85170a220e4c229833907d60f9a22bc42f02ea01cc26e8457258e38cc129831b054e0af49be8dda88af04cc26e8739064a01fc217817500e619dc28c8457016a093c1f48e210682160c9c98e6288af146409984dd0e720c9433b807f042a00b41f383eb07d210d410882170c5a18d42ce842f02ea01cc05186d50faa1b243b793b3275a100c04b85810a221f2494684570b06389a3e4c5e50bce4a3c0988a508e7347c4736451989ba04cc217817500e638fc70c8e330e7247fc28c4739864a01fc33b80b507ca0fa41f5833906824dc49ca45198e020c6c15392b289bb0c9403f842f02ea01cc33b84dd016a0fa41a08519258e4d1c71a4519864a01fc33b84dd016a0fa40168519048a084c10b81330c5a19dc19286350b3a01fc1f4834107ca10bc0ba807301461b543ea86bf0afe1a442c091fb276e01cc05186d50faa1b2403f867707ca0fac098808d1b5636bc2c193a68b0319ec33c841d012e4ee49d7457fa68639d228cc133274638fa26ec325026610bc0ba80730cee146496380a309ba45ec9a28e3489bb137426f82e3a58e38e471f869105c64e9439c8e2e85c74b1c71c842f00e605d405186dd0f3a1f0c71f869105c64ec42bf85810af2188471e87c90f8a1edc0f38e2f0c1617546bd53b18c0e17ca28cc1330c5a19dc19286350b3a01fc217817500e6028c36a87d50d92146434893a30422085401683e907ce10d49d893b982624ede60f8c19276b178c61153b38066022a9d8c3eb042e028c36a87d50d9218b431a859d011a4eb404b93af94ba29642f18a54a75b36d46d583a52753160c94153a38d2204cc217807302ea028c36e879d0f861b543ea86c90c5a19dc19286350b3a01fc70c8583183217cc09886071c724d9c21a803326ae022228cc07f00e619dc71f8211042a085c016819707ce385c1f59187006e022c6dc432589be14649d184df275238dc28c81331cfa10bc0ba807305ca1a449d682471c8e028c36d87c10e920c9418553ad8266137c73e8691275238dc17293a0a75712a408a53a9826610bc03981750a32137c1228e47015a2ca473e824f1cca1a4413093a781461b743ce87c30c1217ca28cc42f02ea01cc28c80a2a453079c2c945198266137c28c8e370db21f3438093a71cca0c6c15391ed245238929d3c6db0f821d2473e817505ca1a4418593a70646391a9d3d3a11cfa4e9660f86350c5a308c0f385e30b2630629d0d3a11cf9146609984df1cfa10bc0ba80730a314e8e9708e64a74318d4316859d04c23062914c2bd24511ce63058c228a3301f459482151c4a062413091f4826f079c73d413380e619dc09b8519026601fc21e937b07d238ec1a08e7300720e8439c8e7f23f636dc9c0824b04aa392c714821b031e081403286c30e191ce603984230bf6095c734817326b504ce28c813700e639e409984392742095412b82511c5239a471d818f02e64e8c1e78738a74710e49c453a1a5b204ce28c8e7900e639fc2108133016a095412b82511c5239a471d818f02e64e22099c1330bf54e76210833f26670e941ca41338a3239e473f8421015e0cfc1d2939d1cd20c6c15381331c764ccc92182bd1c524e7e8f692cf24814cce1d285191cf20cfc21093331cf2108403986b882670c6c153831700e62ca410a8e290312065c70a803700ca1afc3ea86a7002204cc962539d874a0cfc210807302e6028c36c87cd0eb64cce9678394a43b08540cb93591c291466039867702ea137c99980ad016a095412b8251243a14647198e6507ca0fec1f483392739146690e84432666094412a80b5015a137c0ba813700e619dc28c83e507f60fa419c9395273b17d42bb939b885e47fc9ccc75b0e020e541d0926b1c454e560ba807326ce38d4019842f273114661288255049602d471b8e470a3238929c8c42f0afa4cf228cc18f0bea15dc0e891f50e0214643e68c230e1a1d1c102825d061548769998255016a02b426f817500e619dc90e939107ca0fa41f58339068209fc9ca539987424d6a9cbc76f08a94e560ba807326e239c4217939387424a0a9c8ce771c4a10940c7938984fe47d29bec0c926754cce96c9332a6e701f410a801f26f94cce9c0921d2712137c0ba813700e64d8473b80c9084a028c36a86d70faa1f5c35f876f0dca1c2c09c85fb1cee02bc05583a526664dcc1025389a5b24e229c7cdb3047e4e3610d9330a6fb19f433c807d0422085405b819726f94e2609b921d27024e242fd538b884a0e9422c850f072d4e2603984df1cee05d421280a30db21f343ad86d70fae1c2c37286d50faa)))) (q (q (ReplayFast.packedGroup 6 0x1d6c36b87d70e161b9436a87d50ede0b940ff82fb026619dc1e893b124b64e6c29a8259095209fc1cc53b582664ed4123803125aa39f2018ce2300e605cc05186d90f9a1d6c36b87d70e161b9436a87d50ede1afc17281330cee0f449cd83a523a20e4c1f583cd07de12a401888a5041214d410b80ab087e02746dc53b582664ed49ca8e7ca76b388c039817301461b643e6875b0dae1f5c38586e50daa1f543b782e5026619dc1e893b124b64e6c298824b262d4ec633b83a523a20e4c1e684a9041614d40c7843f1c594e6e33b925b0a6a14c425483990aee17fc98bc53f1d05496e21b843f1d05474633b83a507264c5c2294e2382e604cc039867723a201fc21d83e507d20fac01683411c464e649bd8213042e10c42118e7526d215fc01c925b01154e6603f867708760fa41a0853107ca0bec095867d0cf638d42188423074238fc71c91fb270211846d6816304960ccc0a88e2f140b0c8c5024e238cee10ec29a84a900fe0fa41a0833927322ca49bd80a30daa1b643ea87cd0d7e1d6c2bf839307320e842c18e22a73319dc21d807f07d20ce435c9398a3a304cc9cd9339276205cc099807301461b5436c87d50f9a1dbc3ad91d1258e4eae71b92c70cee0cfc9cc8437275638e4717860b074a116498b8392a73319dc29a853109520e4c1d29398a7574b1c21b8e39273a15e40f38e3ca3a34ec409993b500fa01cc0b980a30db21f34380875b1b52389413081d103a6062400782a7056608541cc8de501624eaa6d4c07301461b643e6875b0cee0cfc6d486f7016a14d429884a907260e94708c53f1c4d1bde03e86d70fae1aac36a87d50dee1afc0398211042a085c00c80290312065c7028037002206ac03280c7051a0e846e091d11c4536a619f807d01461b643e6875b0cee160c1cc84a90a6a02d410a830b831247d2097c07d048a08a494a8211042a085c0c4807301461b5c3eb86ab0daa1f54364830b006e39cc7128dab067e04ba185c6d70fae1aac36a87d50d9201cc708830b1b5104be0978086a76b01cc0b980a30db21f343ad8e371c324ece33b833f0b060e649ce84a91c7210dc29a53b182664e6c73e93391c7e05cc03980a30daa1b643ea87cd0d7e1d6c93d52498952492293dc677067e49ec1d28e83275f10dc9d6c53f0a6149ee03e8677072601942548033006e14d46dc8e17016a49ea9d3c6d90f9a1c0471f807d165238b49898245031608540e7801f00520a9c159810f1bd54e9612a85faa7374e6c9d1c429084638dc9bb8e76a73705cc03980a30db21f343ad8677087e14d4254853126de0cfc1cc83930aee0e942ff8251273314fc71c536f9c6e4ddc9b75395887e4bca9c5c2b3249139ce2c191f4913f01cc0b982e51d0e39cc33b843100fe028c36a87d50d92227c725928326e239fc8fd84350be236da9b8c60b184617ac60d489f9ce63a1c21880a30daa1f5436c87cd0eb61c0444f86d70fae1c2c3b782470b0239fc9b893330af2079c742537180fe19dc19c800f07ce082c1f593a50bca115244fce87086218d43168e290b3a063c2c181d5113e0e5c15382b3095204546f44e738cee0e841d28e7322f639fa9a9c5e718354cd67148e8725eb18d431692a78b3a160c60a5295848a4bd2099c13323ff04a472d4e8180e6092418d82a702d2480a28cc07300fa2ca41278e29042a0c6c0c482a71d02073a22bc16901450f2e105800b02710c9618285e703a50c2e01993b3010e0f2c097c12f002104ce22b8133064a1464185873900fe10bc0ba80730cee028c36a86d90dba1f543e6879d0d921dbc3ad87c323fe489472184dd1cce4a9c99a45f184364a5226ec4dd0c160c3c2f851ff826610bc22b83250a320c2c8ff8738861f01fc33b83a52686178c1875343874a01fc33b9342a3ff091c2c0807302ea47fc992c1291cb147fe05186d50faa1dbc36c87cd0eb601fc33b83a50c0e0c3e22c84550a1e0fac1c9833907cd0c2e0ba807305ca01fc33b830f016a0fa41a08339048e07fc217867d0cf2028c99286d50db21b6c36e86910faa1f343e0879d0ede1d6c3a487c326a60c2c9b891fb047e29ec8ff85f3072a09741d08e44861f01840ff867700fe10bc33e867901461b5436c86db0faa1f343e0876f0eb61d2418793250d220c2c9a9937123f645ec21a823f07ca02dc6118a7b08c6097472283a117c14dc6724831f1cb14d4e60f867700fe10bc61185e3074a4d0e99983970672143c9a983e6a64b10bc05186db0f821d2436c87cd0eb61b543ea876f0d92393499284dd06160c7c730532580fe19dc9b48e83254f086c21a9295a6ae4eca187c30f0d224e92187c581085e028c36d87c10e921b643e6875b0daa1f543b786bf00c23a0c26e83a5061e0a9c731857703ba065470b928d806e0192731c3a525051466099832508ae398c28c873900fe19dc05a83e906820ce4217817500e6028c36a87d50d7e4e6c2c193431c45146603f8677016a0fa41a08339085e05d403982e5014618b431a859d02ea4a3436d87c10e921b643e6875b085e38b473a85190742145c1c94e6388ae04cc73187390cee0c9403f842f02ea01cc05186d50db21f543e686c90ede1c049b89395254e4a548fd917b086a0f941f483eb06724e642c19324a54f10bc03981750e72028c36c87cd0eb61b543ea876f254e160c303938aa54f) (ReplayFast.packedGroup 6 0x1b7c7348e2102ea4b3439c859d0b06028c69c8d350daa1b642f287d50f9a1dbc3ad84590a260e5a966c0b5084601cc21e8e65251f1ae490ed2cf27392c866d892951c651b7e1d28423088601cc0b986df0882028c96684a9251e01cc0b980a30db61f043cd86d70fae1b9405a80af006204ac590936d243a085425681891ce63762966c6d90f9a1d6c36b87d70dca1b543ea876f02e602bc1d28423006201cc33b8393067200341f3813b07d6060422946df82e6108c03986df01454a3e05986390c5a2f6e16281148dbf10f405a84230dae1b643eb87cd0dca1d6c1ef92cf2665115e059811102e602d40578073005203140658215027e04ec172935487bf05cc0188073001a0cfc09f82e526dd04ce33b93ac825f19dc29a86390c5a092418d84b7059100c60998677025e14c40188bdb07be115c912931888af0f7c0978031026601cc36f87390862115a36fc3df026619dc0978531006248d498c43df97b619dc099812f0a6214dc29a84a9006201cc21183a507be4e9439c92251c86182c22c87730eee1f343a6875b0dbe0e5c051813526e10f7e1d2842317b619dc099812f0a6214dc29a84a9006201cc9528739251e04d405186b507bd4a3e31686350b3a4ecc94752a5874a108c2fd825704a238cc710818f254a0e4c19c833f278a3992952c75f0f3a1c1413f81d097b719dc099812f0a6214d403992a5277e2f6c09b933902d2028c96693b0a6a30af418d52cd867e12a436c87cd0eb64d441c94bdba54a091c33b8133025e14c49df8535095200c4039842317b6399418d82a7057a05a49668de497b704bc09986770a6a12a42988537074a108c039833f07261d5c3ad87d50f9a1dbc36c8453079a028c09a84c317b54ed62bb93b4a54b04bc018813300e64bcc39c8431254a115e708875b0f9a1b6422b4e11886219dc29a84a90a62384419c833f278a09849dc8396a78b19dc9dec07f07d1384621886770a6a12a429883990b063842952c031025e4bcc39c84310cee04cc29885370a6a12a403983a5254a0f7c22b528f88624a3c9dac397230a11621efc4310cee1b5436c87d50f9a1dbc3ad845307260e5c1f5833907be0982952c3a5006204bc9798739086218b431a859d0cee04cc29885370a6a12a4039833f07261d5c3ad87d50f9a1dbc36c845908a60f349529325983e179c5f5412f826610dc0979324a6a71a5c22c46b58db21f343ad86d50faa1dbc1d28677067e4e741c985830952386c297860b276904be0188133087602d435a93c5277a00c4099843f0e7204bc2e68c1f26a60e945ed86350c5a170c2c953bd8d6a04cc21d80b500624ef49e2ce6506360af49e1c11d1bc94ef620f8073006204cc21f8739026a028c36c87cd0eb61b543ea876f074a19dc19f8393095214bc29b860708b11ad60188133087e1ce409783a50876107c039812b00c618d4316859d277a4f0c13086b4a78704cc21f862d0c6a167401887390b9a4f0660f9353a6a630529dec031026610fc39c812f0876107c05a8073026a028c36c87cd0eb61c049c9818f0b064e740ea93451cc904be018812f277a4b1c9128e32a77b04cc21f8437025e0e9401887390876107c05a80af025618d4316859d250a084410b8da9026a2fac9d9c58326e2386a6d4c0731b52391c9b4c60b25414a160318e2f1c32160c942412f816a00c409792c71c660c6c15e86cb9c6204846ed412f806204cc21f8739087610dc20f80730c6a18b42ce86cb182e2fa409792951c324ecc95c86b8825f05a40974be98cf619e404083ef08322fa260bc26117d74a3c60b4be997d62fbc2f58be88d9704cc20f8073026a04c49b486cb025e4a540948e30825f00c4099843f0e7210ec20f812f1b594da60188133087e1ce421d841f025e38da365c033067e0fbc04486cd0d961f343eb875b0ee247428c3c2b30b9a2d3a738c061048e02da4fcce771d0617344fc4e239c7e4a546dc49f98c6a18b49538e2680634ef409980310876388c1728431084627e49d286a780fe19dc21d83e906820ce401580210a6214fc0398e271ce2063c01c83a100ca1afc3ea86a70dfa00448f680c9054e043c6f349f980fe19dc099843b07d20d0429883e500e604ac33e867b1cea461c9b48e83074211840b189f8a77b19dc0998031087614c429a84a900fe0fa41a0833907ca0fac0b9807301461b5436c87d50f9a1dbc3ad93bca77f01fc33b83e9068200841f28679048e160405b80bb23154ef68e88393074214fc7384031826639bc01853bba5e64ce273dc323179939be33b841f0a6210a421193b0826f091c2fd40319c4601cc0b980a30db21f343ad86d70fae1c2c36a87d50ede0b94099867700624cfc09b85350a6212a429b93b907260e5c007833b0af2082c737868d1cf6178c5f08459076639da9dcc3a5276314fc73b41379c4600c499f93b105ca04cc21b8e77026e391c305868d184504de1d2807302e6028c36c87cd0eb61b543ea86bf276e4ccc2bc8136a76f001403253b58a6e11629d8c0311c4601cc0b9933f1c4a0984995403182664ec40188e7d07a310fc9d240319c4601cc0b980a30db21f343ad86d70fae1c2c37281330cee0f4401880b504aa14d429884a907260e9498b53b1a76a388c039817301461b643e6870102664ec473e8e25087e0ac29d8ce2300e605cc05186d90f9a)) (q (ReplayFast.packedGroup 6 0x17ec0518061006219dc36582e51816226c34880b701863a0a171c13700e60b8c0518cf31cce10dc7344cf38dae1f5c3b381370dbe04bc963803100e633cc44f84370876496c73a8e768dbf10fc21c8e7e85c704dc0978247258e00c403982e301461b5c3eb87670dbe2f6e7198e670e72160473a8e648dbf01cc05180310cee2f6c365c6db0f821e6c0188677274e1a4428f86a11a810b8e33b84391cce2f6c71c413782d204dc097824706360af4365413785c604bc963803100e619dc1d286df026e028c36b87d70ece349471987391cd239d429893bf1cc9349636c87cd0eb61b5c3eb87670dca04bc963803100e619dc44f85350a6212a49df839317ae00349b2489f806201cc7438e3b113e39d473c46df85c604bc963803100e619dc36f80a30dae1f5c3b38d251c661ce473a8e6500fe4d72692c6db0f821e6c286803126aa1a4429c46df85c604de09b812e8d97047473142e385c604bc123831b057a05a401880731a4a47c436f91ff08761b2c05186d70fae1d9c9e18e75867e4d22085c393001a0cfc0858de48d9704bc123831b057a4b1c36546df874a00c4039862d0c6e143425d80a30db21f343ad86df095a398e0948de08dbf19dc36f4d2582d201cc69280a297ff19dc6058c030a262ffa692c43d05c604bc123831b057a4f0c36c87cd0eb604bc123921c8eaf301c9af8c0a85c705a43ab803100e6028c17186d70fae1d9c6928e690e7210ec732833f27613496097875700e6028c36b87d70dca1b543ea86bf05c60e9401893c919e74b1c71d843b17af1b643e6875b0daa1f543b792c727564e9a171c757025e01cc17187391cc615e40f38e6a8dbf33cc1cb85eb19f10b8e03980a30dae1f5c37284430a1a11041d280af006219dc17182e518164d1c5eb813d027e1a4473a814d018a031c1a08dd307ce015c1b680f885c71b6c3e0879b078e110c0978031274e1b7c25582e28eaf10fc3ab895582e605d4734475780e6028c21e812f048e146696783918db21f343ad86d70fae1b949ce933307be3992097c391025e107c979843123e104be1c8824923ae00c433b8757025e146471380c30b024bcc05b8e2523e201f44ac85cd1c3114660978757072209248eb80310cee18d431692f323e2167409485831cb2255406180b6825f1d5c1c88249006219ec33b8443025e150c28c8e290a7634ac69285fb1a4e17948f8451982d2092417d85190bf61ce228cc44304920c6c153867b0a864c2474085191c754c2603980310cee14ec6958d250bd647423abc1690eae0e448f893930722092418d82a700e6160c8e847578722092418d82a700e610e40b487571c4e4b3c8e8d30901451d5e0b49393072201cc124831b054e028c36c87cd0eb61c043ab9333001e07523abc249259d0e463ab803107224bcc4afc7391c4219dc31a862d12bd0e461c887571cce388401886770c6a18b421c859d24121ce23abc3910eae107c8e892f30cee107c2988431262d47468e8842f08623a1a8e8c41f25e51d5e3ab839123a205cc03992f301461b643e6875b1c224bde33b93170a61474601886770c6a18b421b843f24b6389c4afc59d24111d5e1c880310cee1d5c97991d11c52389c71686910186302c4af8961016e0b9497b51d182e601cc3ab92f323a2028a9e5ce7f1c76030c9e54a4582a229128e8c0310cee18d4316859d23a248262c18d351a72179469b475787221d5c0b9807301461b6c3e0879b006219dc31a862d0b3a48247148e271c5a49b634886df1a720e3c2bc8c7b077a38aa904c17300e6028c36c87cd0e0202d405780310cee48242c18c051a720b9418286911c7649b40ea520982e601cc05191d1806219dc74393a717b70b943478c0a8eaf02d40598173072201cc31c862d087a10e473b8e7f067e028c36c87cd0eb64b3c90483991bce12a45ed4391884647447108391006219dc9e785350a624bcc25485370e7219dc31a862d074a4b342c1859d0eae34e469a87d50bca1dbc22c53cf806201cc21f843b0e7239942c1833f273a4ec49e6c75927531f5c3b351d188460e448e893a8a79701f412280b6a75319dc29a84a925e601cc0b980a30db21f343ad92cca6e301fc1f252cd874a4b328e8c173072200c4039843f0876028c36a86d70db21f543eb87cd0ede1d9c3ad93a91c4a38b419f937123a14ea61d2862d087e18d42ce80b300e605cc05186d90f9a1d6c36b87d70dca00c433b93a905ca04fc60280c5001a03242c18393270a37aa9d4c07302e6028c9d493a6a7930b949e3c13f000201929d9c0a30daa1f5435f8065000647d29d8d34907a638cc1f792951b6114e629c851e8dbf1a442914391806201cc33b86350c5a108c1d286df25e616741c88e691c421ce40ba8583014634e469a86d50db217943ea87cd0ede1d6c22c851325990e4636f842300e605cc1c880a2a6e34d241f792999c324a546d543d78d2234e21c8c423074a4bcc36c87cd0eb64b3436b87d70ece1b9436a87d50ede05cc31686350b3a00c433b9355072201fc1f283e907d60ce422a929926650e46221867b0a860e94211803100e60e4499982610b060f5c71485e326154d56221867b0a8600c433b8e87274e4ca629d9328872300c40398677001a0e4409d81811a454b361c9839706720cfc9e282611cf91b7e1d28423006201cc33b86350c5a) (q (ReplayFast.packedGroup 6 0x167401880730cee301c605889b027e04f4602800b018e05342f582051ba615fc10b821b00ae36e41d9c0bd0131042e31681370c6a16740b48391006201cc33b810b1c4238cc39c807d0b0634d48fa8d390312179410982172541042e0188005026e0f7c31686350b3a05a403980a30db61f043cd86d90f9a1d6c33b810b1c5a38641d98e1124da38a21d9c0b5086a1bdc19f8e24821700c40978005026e0f7c31686350b3a05a403980a30db21f34380810b0a324dcc054862d0c6a167401886770766160c35a8c16876700c400283df00e6028c36b87d70ece1b543ea86bf0cee4bdc2bf8e8722f64e4473e8e8b067e0ecc36545198cee38fc9598583180a0c1469c410b8062001409b83df0c5a18d42ce816900e6028c36b87d70ece0e4405780b5086e10d428c82150216084228cce3f113e160c99343df8c5a18d42ce86771c4e4824741413782d204dc1ef8391006201cc33b80a30dae1f5c372870b0a323884172889b027e04f4005814d040a085c10d82191b564a2470245198db21f34380843905610f7e0978005006219f433b86390c5a399c17282c5065e4c1c5e24137806201cc33b851908724ddc7198173014604dc36b839b07421f5c71a86e50ece45ec1ef85fb26de02a4365c3d307d611b228cc391000a389c71c8e6700fa094410a821102e6042e0c4821702150e460978391025a0e44002812f25b639221c8c12f1c8605cc039839101461b643e6875b0dae1f5c3b380051c9200c433b8519258e38bc69293af113d14667268e490a3210dc7084391825e390c0b9807301461b5c3eb86e5025e390c0b980051c9200c403993771c5e4b7c1c8813f027a0e8406280c7029a39146e28057094a03e2002c4230009042e03980a30db21f34380803123ce073c1539306812319dc30586911a81001609780310cee18d4316800502164894048859d0eae305c70d85830d6b4a7c69a410b825e001408583a5006219dc37092c70d6a1b2c0b989550e7214d4298860b0eae12a429b93b48d97001437092c7006204bc35a810b074a01cc33b80a30daa1b5c3ea87d70ede1d9c36587391c66182c73a895b08aa4d5c73246cb800a1b84963807301461b5c3eb86e50daa1f543b786bf006204bc35a810b074a225c17286ca912f19dc71f860b1a82116434885370a6238ea370c12f000a042c01880730c6a18b42ce86e1014605cc39c87571c851b8631686350b3a0e9433b86d50db21f543e686bf0eb61c0496684a90a6a14643ab936d00be1b823abc60b182d1b862548e2d26da019400181cf054e045228cc62d0c6a167433b8e431c363934725827f8d22160c69c4005821648d408593a50cee00140b989550a6a12a4952400582160e94039827f01461b5436b86d90faa1f5c3e686bf0dca1d6c38086cb05ca38849d991ed00ca15dc15380050bfe0e4c05884a9021204546f1439180e604bc05186d90f9a1d6c36b87d70dca07fc018867725be225c09f80c5001a03241c993851bb909fe08583a500e6028c09b937b04a24c541c8413780e6386413f93b2821704bc0188677026e4b1c08592250d6a14640b989550e7238cc21d860b1cca173469d4519806204bc09b92c70216489435a83a500e619dc05186d50dae1b643ea87d70f9a1afc3b786e50eb6146436582e50e72182c9a98d408d9700c403993c68d6b19dc96f87571c99146633b8e331c5e38fc3058d411a761a442f58e3b273a10ec71b410b826e02d421f810b12aa4d44921410b887a10fc09b80b50a320c6c15382bd074a01cc05186d90f9a1d6c370810b26fe2f5c9a74137874a04bc01886350c5a04dc2ce86b502e61ce460b860b0d96390a60bc6771a8234ec2f58d368d97386c365858324811ad60978137025a04bc09b8cf303fe01cc051862d0c6a16741d28e631b5238a47108e2d08760b9435a8c169cc707fc0188da91c420b8c7164da980e6028c36b87d70dca1b543ea86bf006204ac9d980650b06000439c92f9027d349672182e31c9933ce33c867d025e02d4057812b08860e9409b8d25042208540cb8243042e00b403980a30daa1b643ea87cd0d7e1dbc3ad8cf31cc611046d4927b1cf9398e1d2867707ce0fac20184550c1615fa692c62d0c6a16749428e3e99e7386c9108e4d031639ca09bc0b5074a04bc21f813702ea25547148e4b062e0c6c18e82a719e64e7c71d4cf3816a02bc10a821117b7062410b922e826f04dc05a851906360a9c21e807301461b643e6870117ae47b47124bd780e64a3a09bc519025e01cc05a80af074a0c5c18e81370422085c05186d90f9a1c048f386cb816a0c6c15380af24be386a28cc43d016a01cc28c80a2826f386496793b2825f04bc09b8423083e091c214842f0d9616049dd46cb8cee39fc73b93bf0a6104de0b4813685c719dc1728691181504de097824700e619dc171831b054e04dc2fd91f119e603245eb91ff249214d209bc2e3025e091c18d82bd054e04dc963803100e61b2c8f88cf317ae47fc21b843b1c722f6c73b4cf385c604bc123831b057a04dc963803100e6379c6ed85811bca2f6e0518e7527521b5a5ebc07326f91b2e03984390dbe4df46f342e3826e04bc12392c7006201cc33b82e30bf6028c36b86d90fae1f343b3875b17b61b2c692889f0a624efc5eb93b9067e39d49cd46cb80e604bc123813705c6) (ReplayFast.packedGroup 6 0x146405a839087cb001421f85190872107c05a8dfb072237f21ebc0050cee0f5c6fb889f134d0f5e3b3867b0cee19e41eb86b9258e091c37085811b62110c03f83e507d239b473847d98db6028a35cc76707ae001433b86b90a6a12a45ed807f07d200b40158339238a380c6f7832908620e643af879d0e0a1f64002926b1be12f6e1eb86770d7214d4254876718c64ce40028e031bde37ec6d88583067e08a41cc8ded16531d7c0c593208d7318b43b386350b3a0f5c00286770a322ca403f83e900560ce41a091c51bf2380c6ff8329074210c4348839513361ae2594c62d0ece18d42ce83d7000a051c31c863726722ca46e792590dc20b3425d824517b601d467985cd04c239e46f286911b6933ce33b807b0296031492c80050a3237ac9b68cf29b9f18b431a859d000a37f47018def1bfe36c406186910b0601f41228999016d2ca63b39339000a14641eb81470cee18e43168dcf00f649640a586e1059a03341228bdb165201d405186d90f9a1d6c9668d25095a48f26e7d339000a380c6f78dfb0b0604ba370c67d0cf619dc3704db1800a4d321ebc3d71b6202d40598767258e160492c8677015e052c0148a750c6a18b49144581800a051c6fe8e030b024b5a6d8c3d71b62372e05a80af000a051c33b843724b610ec6fe8e770296173401482151c7136c631687670c6a16741eb80b5000a18dc6d885811d0637f47138e7f0b0649643488de7097636d62568d149b63001428c8767016a02bc33b8db124b2052c01480cd042a34ea5edc62d0c6a167471d8c0717b536c620f80b5015e00140a38e031bde37ec96b80771b5308540c48e729a7700140a383df1a4a173422043df80c64aba1ebc62d0ece0f5c92c830f016619dc057814b005218d405a922914e90c3e05a80af0cee052c0148215019a49640028147061e10ec1ef81771bd637943abc5cd1bb50f7e00281470eae301c1ef85831a4b37ac08c8dd28eaf107c09784418eae3792187d2590c7218b416680b5015e19dc0a58029042a0334062802b074a110c20f80050a3211041f383eb16520c3c9b5807501461b543ea876f0a76114a594cde902323742187c3a5000a051c5948c0700ea028c36a86d90faa1f343b7875b08a60c3c2878deb19e74e2c7164c07a53638fa594c62d0c6a16745ed807516512f6e71f8e191bb614e634882b3175d0f5e20f8005028e380c1eb92c724564b5c21d85191bfe028c34886d50db21b6c3ea87cd0f821dbc3ad879b061e14e21ebc0051c060e9420f81470cee18d4316859d1bde160c5ed92d7087637fc5eb83d697b7001494a92791b4d2f5e0028e031bde160c31686350b3a110c20f8519088237fc348899b1653028c36a86d90faa1f343b7875b268529d631c862d058e07723b3c76712a30014974489f80f6052c06681191b951b8603d92130296007406686e1016d1d9e12585fb000a10fc28c843d083e02bc35a824b0cee1d9c6fe92590296379c06688978232373a3b3c0050cee0e446fd92590296379406687578232373237bc2b326751b8605d81668dbf0e4c365d21f0d7d1ad621c92f28a3305dc0bd8de924b237fa1c8d2cf025f01dc35c939c8063388439c86770c6a18b42ce85831a69003633b86350c5a160c2ce89511a721a449e54005825e00140968005001a107c91a4005801a04bc018867d0cee0e4400283b30a320b9419986a786462f1228cc00d000a10c439c4005801a001412a9378800b1ad428c8391001a107c33b842f000a4eb47344005801a10bc2148005025e00c417286cb0d4e39ba365c1ff0cfa19dc33c8e7923f608fc6db821b14e91ad61c8800d083e4e940028429085e39dc3538e7e8a33003420f93a50a320e422bfd307263914660068005025e10a42178e470d4e392a1c8c00d083e0e442178519086215fa2f8c323263915fe33b93ad1d0d1466006800508623a0a1d9c4311c990e46006810b1c6610bc9d193991c75042e20f9374801b04bc006812d001a095c002831b02164b6415380731c4e0af49d28de70dbe03240b8933a8217042c006825706360a9c002807323da1c143ce86dd014605d436f85fa82170e44002800d04ae4b6c18d82a7062e0c7471c807d165247cc10a8bdb1c4d00362bf8519000a05a4039839101461b5c3eb87670daa1f5436480310cee003473387391cea399403f91fb086a17c46d8400d8afe1464002816900e60e4408592c701461b643e6875b0dae1f5c3b3870b0dca00c433b82e5180e302c44d813f027a003400580c7029a081410b821b04321ad436583b305c617ac44f8399095214d21d9cdd31b72385c02a83b28d9719dc01882e51136302c03980ab086e10d444f934b0d2202646e980551c2d1ad633b8c0b180e4d7c741457f8a3205a40398391025e042c96380a30daa1f5438e80311c7e38cc33e8677065e38c418f8c41188e17941334519800a05a403983910216028c36b87d70e161b9412a85190afe399c21c85ff0aee163499e8e6a8aff0954002803100e619dc172889b027e04f400580c7029a081410b821b04324b646e78db51c264e9402a80ab0131146612a92c71c7210e42ff85770b1a4cf471e43dfa54638b209bc21704bd042e002816900e604dc05186d90f9a1c0436b87d70e161b9436a87d50d7e0e4401883df021614641728e2126461ce228cc62d0c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x3416686350b3a16047328e210e72378c2c185cd16662eaa2c0c62d012218d42ce8523269a18e400682cd05ca16047128de51cfa09841598b4c8b03148c048934d0c7218b400682cd0b011ae64f2830113ed160617285810d721b8437bd33f1c591b861598deb0eae4bd235cc62d0c6a16745a78b4d0b9a38b42be81f11d1516060028d8b1b0a461c6cf4523812218e4316800d059a38cc70c8ddb056638fc31a862d0b3a301c1f4c68d175d024631c862d001a0b340488df71bde3754159862d0c6e4e5425d8dff095a1a3c5c94091801a024431c862d059a48ac33b8637272a12ec1f48e651c4239a46f184ad09be2ccc5c443e9a72a4bcc35a82e50c6e18b425d841f0cf6150c291936107d2032471286f71cf1148e33b8b4717fe38a41598de887d3107c26f93611c5203241598b4901461b5c3eb86e5030204e2048c6390c5a0b347198e371c32376c1598ddb0cee18b431b9395097638ec25684df171100360068091269a148c1f444dd9d0e19ec26e444184d602da1f4c3e90cee1104732895f09be47ac73444418c5a18d42ce82e50882389473e858317d5110633b91eb05ca11042e68c1f0d224cd2220c62d0c6a167474384df03e2110226ec54309ba3a0a291c00d0122148c7328e7d05ca1a349d045238c5a024431a922b001a0fa42ce841f0156148c7108739067e160c05185cd0db200c460a87cd02621d6c528839507364a2a291c2e5267e107c055805f0c7218b4716818f01461b5c3eb86e50e16081410b91d90272031428ec2c5021d137633b932888af14ec60144418cee0b941718c051c5a15f474543e9800a18d43168d8b1b2a365c6cf82e50b9a4a9a081d2050e8d024608192f2801b38dc1f48e3f085a37c49158091014638fc21686770db21f343ad800d0a6a12a419f8c070731003636d87c10f3638fc2168e191c6638ec34884df0a3e14ec00640919c6e38fc21680a31c7e10b40028d8d0db21f343ad80911c7610dc19f8c071c720e541d181f11c79024636d87c10f361b5c3eb86e5085a38cc34884df0122148a1f4c24b000a36341f2c6350c5a07c40bcc5990bed040e21f841f0d6a48ac051810325d605e41f28df7088237ba1f2c41f01461b643e68701087e00141f28d951c4207c4935857d1cd50f96153857f0652137c71483d78556396a194ce25055639520bcc41f01461b643e68701015e092c0bc88b91bdd05e620f80a30db21f34380843f0c7218b416291ed1c42389471484df0afd040e36d87c10f361b5c3eb86e5083e38cc71b8df11c7238ec26f853b0a3a02462548456800b0244194810304a60c6c15e800502f24aec1f2843b0dc105e61f480058206024491281790122040c129831b057a4b1c370800507ca10fc8f841798122040c129831b057a4b1c194817907a236c2081c10307ae0fa6048812d0122095c9c043d787ae040c04883e9025900161948005028e4ae42e692bc87d3024492c8257045d0f9692c8329023a05bc6f443d7820602440028def1be60f5c03e91f3049e085410b83170636062491f43d7800a37ec0488db11be2095c18d82a723da1c142fd85f70f3a10e42bb875f273a37f2194cc6301220f5c194810301221ae4096432998c6024419483d784a60c6c15e80051bea04846ea439185924c02194c09106524b8492c822f01210ca608180051be637ec6f783290267107c21584211bfe04cc6fe4329800a37ec03b809101464adc36c8db11be21f3412b8701061f4aa418d41038122001431c862d04920c6c164810302521dea048c95107ae0e441878061258e0ca40b6867700fe0f94048814b005603341f483e7083e10d421d83eb09ba34942c080a300ea376c9888e3a8b031b543ea876f0b020e943b3c60b08a913766ee81191b89024600286771baa48ac701843101461b5436c86dd0faa1f343ce876f0eb61f0c04893c506720d046fc83a1072612a425685351bfd0f9600292592456380c21880a30daa1b6436e87d50f9a1e743b7875b0f8602449e2802b06720d046fc83a1270d02460028e03086237cc21a843b1bfa37fc26e8090865310f49d2430f82da0e4435c867700fe18e43168637065249640a582cd00560fa418784350876379c7138e831cfe12ec1598691095a2e4a194c6b9000a380c6f7832908624cb41f293c5068237e41d093b324821bf600381d087cb00147018431065237bc33b862d0c6a167421a843b07ca37f45eb89528d73001421e937b278a00ac1a091c51bf237bc6f880390742019435f87d50dfa0ac21c8c3910d724b1c6d8867700f6052c06692591a751d5e3ab8dea8d730e446319339000a380c6fd8def02da160c03b800523a211061558df487cb01f400280b5042a06248fa81d10a3249041d28dca87bf0ccc2bf439187224e941c883e524b205b433b807b029603342fd825108820cfc21480770cee01ec0a580cd24b2028c36b86d90fae1f34355870107be1ae46ec81191b811ae633b807b029603340629259031e004401a8dbb056647b21efc67700f6052c066925907bd0f961c880051bf64e941eb80051be619f433b86390c5a37bc1f285350a6212dc29f84c31baa0b346fe833305660e941918b5487cb00146f785fb04a237c40c7842900ee14649c44391815e19dc1f2814b019a496421c8581072211022c0c8971bcd0e4620f8005087e) (ReplayFast.packedGroup 6 0x3a2a2f8ce3f1c720c8c28cc60b249d0fa600681830cfa0ccc44b867b0cf208fc0b183e90ef604f433e800d066619dc28c84370a6214dc3534519801a060c33e8333112e19ec0b183e9031e0b940b980730a321f5c36b931f13f1146617280730e164cfc102821b1b710fa66d6832302a217c434b8a1487af00146cf8d8d0b9a0b9473d413d801a060c33e83330e9204f41eb8518827b1b342c0813d07d238a244bce2f267e39320bcc6350c5a05e20c1c18304a201f41088217001a05cc03988971c8e0c8c08591e6912f00340c186790cfa01f41288211042a065c121801f042e05cc03980050216227c21f80b70172225c6c7489f8cfa0ccc0b980730f86225e19191e68f87001433d86771b1e392c05c84df016e10e42a18e490a7630f460182ff1a551dee9c68daa8e9319f400683331c320f5c1304183801a19f431c862d0306391c71b82e5058a0cbc72a8329063e2cf229cc5310a6a017429c47478cee2f145e980051b2e017473c85170a222f0c29c8bc68db738dc723867d0cf24e3a0c1c183087200340b98073000a19f433b83330db6362c70c8e1b00ba03041728323179a2f141e683cf09be2efc0518e290daa14c43ea853708c21bc40c3814f02a237046d5804f00d91b6e0c184390cee4eb41eb46a78cfa19ec33c823f02c617c436d874705ca1a9c33d867906464cc45e686a9079a012c5df83b508351d1e002938d1b011b6e1728daf02a227dc1908e408be305cc03986771c5e36b40a8832307bf061c5088a0b0dea0f3c70043d78cfa0034199817300e6160436685f105ca1d1c1ef84df06462f341e780a30db61f043a483d726351d1e3708e4a8be3020433e8333088605cc0398e2f1c764d9c2f8842b01460a9c36c87cd0e024b42366c67d0cf619e411f81630d9a0b943a386a709be4e346db46a78cee1a9a3a3c6771b5e392c0a884df13f91b3633b8e2f1b5a38ec0a8832309be282a2c0c0050cee36346c7917f05ca1a9a28cc6e11c51060e3668e1905ca003470d851900ba19f433b8333030602e40238323178a137c2c08e288dc3137c1efc67d0c7218b416283de8d9b003428c805d0cfa19dc19981830172011c09e8581887e14c429a8539898601b209ec0b902e601cc13082e5031e14e436b87d70dca1c2c1028217252614740a6813d027203249b04539a63e4c0c73f451d808e02e403c867b0cf24a4c04e928b04ff0ee420942618cf6150c33b8e2f1c7638e419184df0a7630f20c1c67d001a0ccc33d86770c7218b433c841902c6060c21f8535096e0b3413041838cf619dc2a1851d05ca09fc26f89fd1806060c5e2451d8cf6150c7178dad1c7638e41f783230a7630b228cc17300e600146c58d991b1a363c21080a30db61f043a482e502e6001433b81ff064610fc29a931b056612dc6c244dd9d0636e474583ef195d0b8e002867d0cf6367c8bf8d9b05c6363494a8163148a36021f4c4df05c61372130c67d0cf619e420c816307d20b9404885190566389c1308daa8a33379c1308da487d338e470c8dad1bb60fbc0a882b313d109fe6db8e7f04c305441f789fa83ff19ec2a180050cee45fc6cd84571b31024633b8b4f168e0f345a0400d801a01f41228215003e00140488d87017e02dc28c8e031bde37ec6fb92950cf618e431a862d0cf216742c1851d059a3754159827f175e106434884371bfd024600681ff01222c841148e0f007a14645768e6500e601f4122821503120cfc28e8de3026b03240b8921681231464006807d048a085400f86390c6a18b42ce851d059a024429181351c4a379473e826105660fa209ac6790cf64a5420c807d048a084410b82150c5a18d42ce818903fe04d429c85811bb20ab470f45818cf219ec20c82b31bce36941f78be90b060c1465b453983fe09fc2c192990a72389a13fc67704fe2e5a29cc3ef16f217ac5bf427f97560f345bb413580e637ac7418e23262603242c040918c7218b428e82cd0a3218d42ce80911c4a379473e82610a7239e2048c00d00fa091410a801f04524a5410882170a3201cc0b981350c5a07c428e8639059a09fc04886cc8d5f1a6c6a0427f8c5a18d42ce867704fe38b47148e2b09be15e45cb427f8c6e18b425d867704fe2e5c5c4858326d909fe26f8e870b060fa209ad339000a365c09a827f0a47030c21b80b68a3b003403e82450a3a085213fc62d0c6a167400286771b16367c8bf827f1b351466006807d048a085494a867b0c7218b433c86370d6a1064291843f0a3237fc6fb8dfb1bde37f46d3851d07de0b346ea84bb056612b45b94519801a148c21f86790cf64a5435a841900fa091410a81ff0cee18b431b85191cca399c5908e690a3a0fbc26f8de3097612b46504523848a17ea28cc0730a32003403e8245042a07fc9ca93a30a3a148c7128de51cf20acc9be4523a72a18b431c82cd00e64a5435a807d048a08540c48211042e08a429180c90d5e137c366c26d0afd1abe73f8e151b6e160619f803d07de022c00886af0d99148e33c867b083219dc9b08de71b4a0fbc5f28ca7060a2dd228ec029003e18e4316851c826b00146cc8d891b0200f41f78031a50e022a006c6350c5a003428c934d02e639947108e330e7217342ce80310b0604d460a45198a4637dc9ca85188a474e544aa409189be4d841598e28801b148c04886390c5a)) (q (ReplayFast.packedGroup 6 0x24419280bf07ae0ed602e919a812319f4198800d0256496431c862d059a051c33c809104824b9c1da8e551bca046c6e643b580ee1d5c1da842d0b9a48c21ebc04900f619f433d867715c10ca6006832504960f92048c67d0662003409592590c7218b41668147012238dc72a83290642115a048c57f24b204ac0a3867b0cf201dc1e783cd085a13740bb83d70122106497392031b82046c70f44dd9bb2378419082ab08af2cf41018a68885b18d431286790ade18b433a8e192572376c7188e071c7a0acc190818b23ea2d9c2d18b5e87a30f341e8809107af0ab41598e1e812302445ab43d19bb2378419082ab16ad0c96095814724b201ec0028d8b1b2e36140b682b30266367c2e68d8d05c709149728214826701dc002824b0d6a366421080a30db21f34380813303aa06240c782151b1904ce12592ce801b001433e8679001a4b1c0998df71b0e37c49a6825505c637cc0f092d5065e37d46f6823b1bfe0c7c10c868f15010b8e099800d000a07946c342618432383209ec2470b1a17da099c00d258e04cc09e8e651c66098439c85cd0e724b1c7198e43000a365433e867903d207847358e0f0476181410c8ac084c3095496c867d066619ec33b8e67274a10fc2a18e6909be14ec102cd2b0d3230f209ec67d02660ccc00692c7000a04f46cb8e471c6e1b6c19182e5008e02e45e98bcd0e8e0f441028e7c83ff078411d413d801a04cc33e833305c609841df867d001a04cc19982e3027a098419282e503fe0304030806c864b05cc963922b1c5e38fc21681e903c238f4302932e84c304f400681330cfa0ccc1718173258e018419282e503d2078413043b5884210b474142618cfa189433c823b0c5a19d40ff922b0c6a4ce42c98261017201e433d8679013a463c20942618c6a189433c856f0cf6106426e82610b9a4c92192ce2f1c7e38e4191860b0d1a319a09ec00d04aa4b6409e426181461b543ea86c904c238246d78151007a087404342618d524a820ffc67b0cee19e4024804724fa013495f841b13fa27fc1e689fa827b003412a81330cfa0ccc17192c7245601849d280af087e1b3413087c30bee19ec2a192c7085205cc0ed81e10afe07fc09e84df0432492c8f342e3a58e00146c7858107a20f5a099c00d000a0c94006800505c604cc00681e5258e00146cf933f1b1904ce006824725aa04ca195c0051b323674210833f07464a02099c00d000a04cc192c1e51b2904ce006800502660b8e0f28d968267003409981e505c50c2e956820a8267003496386b503ca04ca0ffc6771cfe38e472c84df05ca0c845e2413d8cee381c70a82e509be115a099c0051b1a0b940ff400d827a37bc6fd8077001a37dc6f9814702da0c8c1928133269a380c03e842d01461b543ea871d23ce4c3c10b85e30616084a099cdf7026605b403b80a30db21f343ad832a864b003409e8df31bee0c8c0b6867d066637bc6fd80770c7218b46ff842f01461b5436c87d50f9a1c7438082c51bea0aac9878b3d16d2219445c91d1064a02d42bb85f51c050ac602683b4827b04f40068e431cca01cc33b816905621ce457680a30daa1f5438e85391c9e0c9c133860b0be2399a29cc16900e6390c7108aed01461b543ea871d0e7219f41998e65000a365433b8e6909be14e40f78e0f1c9e062c19391f504ce178c62045398e72390c31a862d0b2a39ac3028c16856338841588539088619dc2f8d31922f914e60b480731cce4c7c36c87cd0eb61084195c43f0cee17d42bb853509524992158c16900e639a4215832b26ee10e405186d90f9a1c041588e328657390c73484df0cfa0ccc33d86771cce150c29d832b1879024604882ff16fd0fa6051860b23c50f7e10f91e68767178c69c41838b9a3a1a09ec67d001a0ccc0c1817300e6001433b813d1b2e391c73e832307660f7c73c83e9008e02e429c841f0dc10fa6039867d0cf619dc6d9816307d2054405a8a15142214c42f685198a6e2b6a1efc0051b2e017473e817300e619f433d8677085e1a440518c4717a61b5409887d5142a1bc493e8163030e02e429d919b1ced0ece72383231cfa19f41998e3705ca2f345e982058bca2f3a09ec67d001a0ccc0c1813d076608141ef80050cee0c8c2f88d8b008e02e429c8e2d0c6a18b421b8e270b3a14622f8c32302e601cc33b85f1085a1a9c02380b90a721b8603e80b50422085c8f346a782e601cc21680a30db21f343ad83230cee499c03e8005016a10dc1088217248917c6191817300e6001433b8d9f008e02e429c807d016a496c108821723bd0f7e33e867b0cee058c1f480b50a6214d429b84a902e601cc19185f11b5605441ef45f182e601cc1ef81511b7210b405186d90f9a0cfc2c1875b07310f7e33b83de840b19f40068333030617c47168431040a38a22f8c5f10cfa0ccc19186350c5a16742c1868d18b917c63708e86876719f4199817300e6001433b8d8f1c360ecc72682051c9617c402380b90a7201f405a8da88be305cc039867701461b643e6875b07d202d493343e980fa19f433c9223042108160b980730cee137c3488c47030a147c0518ac30f3504f633e800d0666060c0b980730c6a18b412c8897027a0f5c02e83e900f202e405b84370b3a17c417289f9263e1b5c3eb870b040a063c37b4205840a082c10c85cd1c2e0c8c0f78bcf0c22) (q (ReplayFast.packedGroup 6 0x28e0af813d0146147677281231f92137606583d088af1cb409bc7c50e2d028e0af813d00be115c0518ecb0246482c7d940a380be04dc90580a2826f063c063814f02ed028e03a818f05ca082c38587d70e3e1b5c38687cd0e0205cc02f8323014649ac987841f0aee17a47f485fd015204dc087445780be3b6c091920b1f850e462ec868a826f031400b82e500ea01e410581770e1605343eb80990e3e04da0afc15f20d60e4485843cf87a201cc06280cb0272054c7e64391a1b601cc0c782e504161c2c3eb874502e6440415583212635057e09e8391079e115c870415d82be1a240ae445780be049408780cb1f910f3e03a818f079e115c7a5821b07670ecc1034457831e01d4172820b0e1a1f3438083b323da086c1558f7a885b0314065817707cb05440a78f22879f0f3c191906f066a0aac5b143cf831e01d4172820b079e05dc06283d180be043a1e7c0b9029a4a4c10b83b28797053c7ea43b38e161f5c38f832304bd05de03a817305ca05dc09c4391a14e416c03a817305ca0e147ac821b02a20824388879d0da21ba41e7438586460b940b9805f0172011c85c8385042e4a4c0a68391030e04940368fc3077e032c86592fb0a7643321c8c0750dea1bcc3e087d70e1e1b941e5438585ca0c8c03a87090411060e929870a827b060c09e90370657047c88d43298afa49ca09ec13d20d642c486d8391204904f61948385065601d40c783b3027a3fe21e7c087000204e21d9c2b3031e01d41c88f4b04362ac21c8c2b3059b063c03a82e505990e16853905b201e3d6403a817305ca032410d82090e221e74374815102710ca619283290657406c08f90e086530ca47fc811f20dd0ca60c78075027b0b94105870d0f9a1c0409e91ec864b416c80780c9214e0b94192814d027a42e418f92f0864b02e49498325042e1c2c3eb871f04be0bae18f90b88307060c77e811d206d060e0c182ea864b01d403c820b0412063410b92772105060e09e81831d9604747fc430785ca00cc10d82090e221e743688151010d0bae76d811d201d060e039818305ca063c166c20b03ff48143864183a0363b9409090e082ef05dc10541798a6214cc24184f482ef33fc373414b8f3a1d2a081c17302064c6a09ec133201e0ab485c413385660aac8164091801a18e4316809124b20e42048c00d04920c6c0068249062e04cc048800d0c5a19f433d86350296058c09e814702ee4e542ce91f10cee060c9e0813114b21f2452b4177828e092433b86350c5a07ac0f881790b2a47c40bb84df030734f460b85e71a6905de7148e3b1b6e3854742821d0af649ca0a5c0bf001a18b431c82c923ae092403c80b7029648ec006414b808e01e404e92930a3a116c945413d801a18b48eb82490cfa19ec33b86350cf2058c09e93950b3a47c49a685cd1c3236b40a885830ffa28fc29183cd0832288209ec67b001a092418b8679027a37fc6f8934d1b4e1ad420c8dfd0a8614ec1f78be7040609b4548413d801a0244124862d054e19dc31a813d03e205e42ca91f1182e17941d9413d849205a418b84df1c52060c35a92c4812300341248317012204ce13691f2812300146c58d87001a05a412491d7054e01dc6c68091027a01e405d8133016e47c420f80a30d5a4ad209ec00d000a361c124867d0cf619e40b18d81027a05448bf87ff0a46366420c83ef144502460028d8d1b0e05a404885cd015e17ec6cf413d800a051c33e867b0cee058c6c081511481042e3ea86e2812300146c58d8d0b9a04cc6cf400d800a19f431c862d0cf20034095925901220cbc1638147027a365c7328e471caa3794986831f167a042c9638e37040607fc0a5410b827a02447238e250cfa0cbc31c862d001a49641638de5261a399472a831f16d22cf443181770256051c1668e37056a085c92685ed021639f2166d1ed04064682130d1ed043630420a5ca6914ce0bfc538413d80ee003409586390c5a496416380910cfa0cbc09e814b134e393c721816b04c2388496381e11c66383c10c842924990986193812b134e05ac03b81470cee0abc5ae8b3d079e493410b8203056a38ca0a5c00d012204f403b812b0c7218b492c82c7028e19f4197857f079e052c96381e1059a471409586390c5a496416381470cfa0cbc066832b02ee0c8c18391e7055a098417542cd80ee0ca20a5c00d0c7218b492c82c7012219f4197813d059a07bc0a543078646479c59e8203060d052e92c812b028e0c941eb805d00f619f433d86250cee18e431a86792426052c01480cd02ce0a7c05c8097039215b41b7806c866701c410f803d010d0b3633e833324b218e431682cd00ee04ac0a3857f079e0ca433b807b029603340bb925906560c8c8f38217056a045c6df82191b850cae08b8dc4865349646ee8dd702da0c8c8f3821704320ad46ed413da4b200146c292c1022e360a048c00d0256001404888a303ca365404892c7001a00146cb8d8d027a17346cf4183830638ea171c02b070904f60b68077048e018492c807b0cee1ad409e832b0aee29d4014814a812300340958147000a02444d38d951cca38840b5807703d607c47278e0f1cd60abc0c582e3048a05e439c8aed0af647d2171c0771c4238cc8f685cd0e0a1ce43ce86b50dba4c7c7334091801a01ec1718090864b0f442bf4091801a0c940f8832903d6) (ReplayFast.packedGroup 6 0x108c83e816f0f4d09fe03a813d02d209fc7bd811f024a3ce479180cb07a24bec153876b1f1109fe0b48075027a09fc3e08123025204747ea902d01960f4497d82a70ed644c23e0c16900ea1e2e778811f024a3aec75380cb07a24bec1538f070ed71dac8f6427f80f205a409e818f00ea028c02e80b9008e01b413f87770f160c9c1838217258602740a683eb0f82032c1e882a723da1c0c8fb922d0d6a29b438e8187083e099c22480b704ae0f0c1df915b0c0a45723e0c39b07860efc82490470c22108c3d3478b80ba01d481680cb07a20a9c8f691f714da107c05b8257086244d23bbc18f00ea047c1e183bf0f161ddc8974755843a1d521e7c033079d1ef613c82e68f6f0fcc04447b382a2086c1e7413da0b604f485347b181520c5a3d7c6430d151eb62bd8605234607423d3c709272d1e9601481c884ff011c03683bf008e01b40b4813d031e01d43d28a6d25fe081c10b827e8f4b017403c80a30eae0494211912e8f3f095c2fe4757883e3f9421387571fd11e7625b8114876b011c1da427fa58609fc04e42cd859a073a3b5d1f70ed51e6e283868a833306640e443458d86019213fc50b02c21a1c13f41ff831e08641a2820705aa07fa3c5c57d22651e2601481108f0344cc81681710ef715f43bbc42323e908f605a831a847308f434382388edb47a4103476b885e29b23b2c02901aa0a7c0e4475b86de17648ba856c8eaf095c05b46f58dea188209ec385014604f47ac81510e8e0c9c85c4747843601d43a38003060d1d5601e818d079f021c60e8206827b02e403c805d02d242e41938345210607bc867813d00ea0f3c8f28266868b01d410c818d060d0d0e217870885d7098c351825e859b0a9c18c42cb868a0d0c320420982ea1c220e9c7330e4d028e05182a704120b34175820901460a9c16590ed21c2074c3a7c1291dc9074e7b3832320c2054428a908b0e9e0544191817303a61c0c91686b50e3a061c350930e8a2b00f410f8746859708240c782eb01460a9c1658f4b043607fc10342cb831e0b2c105820705ca086c7c242eb8412028c15382cd05d614543a8cee50252438228ac20905d6028c15380750a2a3bf483b811d02d2048c8f690371fbe47dc53680cb25f610bc8a64515831e01d415391ed0dfe1c0c8fb92470d6a4c14105820705ca0864765905502460c8c08e816d1f660c347fc8a6d01961d440a681870a2a4bec83e475181961a3c3a4c1110cd20b12175c20901460a9c166820901460a9c17590ed20c20c8c02380b900da0c940f790f90e920efc87a474980e605a43a4474f83de15f487c42eb808e02e403a818f05d641dc191816d060e47b410b870323ee48b496186b514da1c740a68187261e112403683bf20f50bae0c791ed0dfe48b4923871d0416081c17282192142011c05c806d03de446c8a7832705d50b36886906b059a436a3a6c20b05971c3495881ce85870b0c31982ca8e9749d41ca47498c2247741334325878607d2175c2670c220efc8a5420981460a9c82d90c5214e42c417283251eb2086c104870f260a0bac1844325864a0e1676d812921710c9682d90c5214e42c41c283248e8f01c492a426180e209821efc07107bd00c603880308e8b01241da412f885204ba3a1c07524711ce6212930a8e6f108c999413980e604e2045c0710115081e03a8206827701cc09d413f80e604fa043c071010d0f5603b83d487a701dc1e9408980e20222046c0710119082e03a820a841301d410447318fa21eb238dc7d10f111c5e3e887368e231f443d2470b8f9a1eba384c7d5266d1c163ea87bc8e031f543b246fb8e9e1d0a37cc74f0e611bde3a7871a8ddf1d3c37746f58f3e1e2a376c79f0f011b9e3cf876c8dcb1e7c37646e38f8a1eda370c7c50ed51b763e287a68d571f6c35546db8fb61eca36cc74d0eed1b5e3a687548dab1e743d846cd8f3a1bea35bc7c10f351ad63e086f48d4f1f5c35346b38fae1d42356c7d70df118863e586208d571f1c31040118d6e0042354c6b300211a9e355801086130b940b9830888e701f4239420d80fa0832347c055234908b603e822c87c301fc1f040a180f2028204ec079013915be322856e8543192415042a38c920a8a1f1c07f07c50f9e03f83e683bb01840ee421580fa0852107c07d041d084603e8210842701f410944f18cee13c2279c67709e513d633b84f489df19dc277411580be0452036c05d00d9026e03c809a813301e404c409f80f2027a089c05f0225044602f81108adb19142b645758c8a15d22b8c6450ae115ce3228572894f191c253429f8c920a7a152c64905490a76324829c8ceb190c33a414580f605120a1c07b0285052603d814889ef19dc27b4091878e0242312c06122d917c60028d968bdb00146c945e9800a363a2c0c0051b1915fe0028d8a8a7300146c1451d800a3602216c0051b290f3e302861121a2432c0afc25725a504f602e841f016e095c21890d0814704f4051815e87670c9c183c709040d057e26e8fdf021f049488d40a3827a057c051810f20d642c486d8f7300e605cc172818f04161c443ce86e9079d043e087905b1e964184038821b031e0eca087c3070a3a017c0c7842d021d0c1e03990a71db60c1c7ac40a3827a028c83590b121b601cc0b982e5031e082c388879d0dd214e426e8fcc8a7301cc063814f0271)))) (q (q (ReplayFast.packedGroup 6 0x310634d88a8987b3ebc0aa8f46985b053c0a88f1e983f014c04e4c1d834606943204c17887e17f260ac07708561c220bdc17b23f9304605d822b0139301e8bd84f10942150426c4197832e083a602c04b00d92ffe3498bfe980716c42d68c8c97ff1a6c6ba4beb8b4e16ac2d18c8497d31a6c5f3c69319352f965ed8be50d2a1a646324be59afe1a8c6344bdb8d361a4c34f8c6697af15242b04bd387de0fb47904bcf8d4634fa5e6c69b18852f1e7e68fcf0b9a3f125e2c423074a0ed41cb4b9789be0f4a5bcc21b16f12e2602a80fc96f3021c60e919e96ef02a418c4b75a4021b3c0444b7380fa093c05b46c18d4e1b025b1c059005d2d3e33386408307097c0c1919e969310c42bc8394968f182c1334b3d81a6044a599c28105ee0a7a590c23715db02ec04e4ae1840617948774ac38a8e157a558c47709252a4624184f0820303340a140fb8202005c07d4a75817a11ba1c3c55d0e221ed21bec37d00360e1a522c0bd01392906317856e94471be4148499b8c7a15ca4c9c99b0d2a264a30dc7690f46157430d8490944311f42534a118cd212ea505c669058d27fe17781c1054927f6177868a93f70a0415049f985de0a7a4fbc3750ae527a60d085ee93cb17942e949a78efa1cf2273c51109cd257e03980770e9a11e44aac7910efa124a4a9c0f1094d25462a8854f005d22e623e84ee90c703cc151478b826e1cfa3c0c0e702ad1dee37b82248eef070414e476b84f20bb23aac07700e21d523a8c07700ea1d423abc26d065d1d5622783f68ea315242ea474d88f213a237ec75f24fe47dc37e91fc8e8b1a1c34484128e1b13f427a46cb80a6026a25fd2ab0eb10f9619f83a707970e541dac6cb00c90e160aa808686db14140b34329808e026a185c0d307a10b36295848309dd08d60698142840f03640a141d5890613e429284ee835f00fc1f9808a826744bc1579046821f050c90880db09dd0236046810f214e1d4405f81eb2116062c870811f024a406c7e480cb00924bec0f8806d21ee43e41cd83b9085e43c4022855b0afa0cec1ca87590ebe1ab48fb81af05a20752087c10f070a01d40468133046a04a4166820701960f4489882a702de1daa166c0050a7e10dc061853102f213f42374235825204cc03a8235040e032c0889131225e12a40b784250a761c243ec876f0d6e0e9429086950e7108d609992fd040f04a408e902c82ef136c29a4133824604a47ea410f870a01d40878ecb02d21e2a087c08d017e043c0998745079504ce05f874503d6081c05f83b4821f02341c2818f00ea043c0f8813320f641bc83f811f1ff2032c97d857d084641f40b791f48267023405f8385021e012403681eb02ee0b34099823501960f4408882bb11464bb2166c08d070a02fc08781f100f20b341248169009201b40c7807506161ddc824877b208d0c2e03a80cb0f860f4420f82a724050b360f8818f00ea05a4166830b22961dec8a7430b831e1d32166c18f223644bc211830a82ef02fc087804900da07ac0bb823501961f1407c423582d208d43bb8f390eaa401a11ac1690eee054479c413383e207ac0c7832905ca082c38692b123da0a9c26e813282ef02fc024806d03d608d4961809b027a08dc283836d0825043e05f83cb02ee043c0ae824900f2011c0f883e5097e04940c78075225e1e040b487c3083e0b3225fc05d0eae05a416643e582ba0bcc13681610a1602721e5cfb3024a41ba0bbc1eb017e043c1248177040f0f9410387551f7e049484b42079e4604947bd4177831e05a4103410f90c60f2c0bb810e86533e14850914f043a0ca21c2c4bf0709227e03a9218897f02340f59083031a02fc82d889f009201b485c8169023e403c1df80cb2196108c18590c507a2044415d84bf01fa03e4451c2f705390c2e03a82e50615227e7e181252171225e36686a890c7063c7ef874d1fa91ff621b87db877e11c23ebc0fd0e1f14240b14235846a056c9614177831e0b940bb820b018e1c3c7ea930506420aac18443cb831e1f5c172820b0e1a4ac48f682ab07951d3617282ab0e991f5e0a78fde8fab092413941ff83fe07523e8c28105391f3621287088f97008c1e847c98d4226c23e3c24b04e51f1625f8110859b063c03a91fd25620b32103c05d00ea01e49618217040e491c91b92ee8f87017c05b47c18556040a3d9c5470ac104f607c8101019e0a72051c33b07250236051808d20d6440409e81291dd504f685890db031e01cc880813d1ee605a4092811f02a23f34812875501964bec849910f03de44442be842f23e904f602e90db031e01cc03c80b9008e01b40b483c302791d3e065811282bf017c0af4447863a0c5a09ed1110afa47d420f80b704ae10c4889408d827a023487084470e9d1db61658382888f4384830807302d2049408f8fc92036032c1e892fb054e43dc2178a6d23a247dc2be81cf21f2062c0f7908a879f07440078394876710fc3cf430785820aec320427f84ae46620ffd275072d023609e8075031e07fc10d82070e1a4ac4046906f060e0b548f6408d827a063c0ff821b040e4bfc368807502d205443d98a6d079e023401f83b31de24494158912f088e1db20ffc13d031e01d413f8f4b20de0c9c094811f024a07fc1838ecb1ff23ecc82a82170172011c03681ef019602741cd83bf20fe4bec1f5907b0c22) (ReplayFast.packedGroup 6 0x17c0888023016d2086334864090370d5440bc5490ab9185e30b8619236d204e2828542900f120c25d4801a3e21ffe12b85f68ff317941c3c549070e173a3f9c28501da0a8a1b9c36506e600ba171c01705c51fc602980a08fd33b5c1d090b68fcb15242af87e194461eaa387c65f0b7e19d229ec07900fa176c0e28240871301e403e826d037208e2041c0830712310445544e5a04242bc15990fe88d7439c7c0821b220d0e260418389113a1a84454438990be1f2c03c8023002a01ec6cc84c50fd22254265889101f21392041c7cb0fca020c6cc8389098a11ac40d87e100f2008c00a807b099603e440b84e581c604246cb446b898a36643e5846b0fe61ffc10180a50046005403e84cb099e03e403681091f22405c0938eb288d713946cc84cb0046005407c87cb015a0c6c61e438b81c62ac21c4c7e51b7602bc056807d105e26c418d89bd0bf62b844d240839b761f2404182f3015a21b2099c0df09250236179807900f61c3a041c08d010613943f287cb0266210c26083890fe504ce09987f90d422002099c08309ca1f943e58023002a04cc07c88e10fe10e26057807b127214b4439413389ca1f2c03c8027002a21ec434881b123219d40b888d90712240c042835106fe04ca1c4c4fd071504ce79b8f79055e3d5a046c083015e029403f8079004e005403d850d011a210c43d886909e6201c40d893f0fe6246427e817106fe11ac48188d9010a0d442258f86811b020c3f287cb02660e24046894d03021fda046c4e500fe01ec03e808d0046005426f853d01f21fc46d287e08fe301ec03c8db91b0a349415781551f190e261c4853d898224fc0c087f28713361c1018023002a03e46c0853d0ff104ce27287e50f9602bc052807d0712142c23787f1026620744a6895b120e080c227901d21520abc8714133815e0294237807f10fe20844158813089e0f3409990ca90ff01fc03e820310fe406c87082af214d21fe1e6890b0d42244a3f8c96b0d4226821c4c2f301061fc433a807900f60e240b247f18cc224e449f851112910e266cd86430d1602bc052807f00f217242e285df08e20e2c25284148107020c1c4850d0fe2201e03f807b09fe13ca1c4c7e5095213943e580af015a0c6c299838889cb02b401281dd09ca1e5632f8674871301f403d879510fe0b94084901e810712a43f287cb015e02b4012807b010614b41c4865f03ba0c6c3f8879510fe0c144b08131100d21fe88f903b055e431a1c4c4a9015e020c29687e50f96029400a807b07121334036887f0212235447087f90a1e1fda470c1310302253246acff502523aba43fc109206204a475f487382621e568398ffd055e41721c4c7cb0fca020c1c4867509ca12a4057852d0f2a1fc63f8894d0a2e25f23f8c50f0d42256a3cac7cb00f201f43ca88730fe242ac10d821d216607b4842487380fa407c10d821d204e07b480447f180fa0abc872821b043a44140f6909a8f2b3dfc79d82af1eb9139605680250b8207721c4c4a9015e14b413d807b10421f8440b881d026211e4287907309ca3ff41568794810712a43f287cb00fe01ec4218869071213cc27a850d08ea020c41086a11055020e33a838b015e029403c807d02e211ac04187f1124223fc46a808508963da4101892681070e2c43986a101050e2e03f807907160ef41db8414871702bc052807f00f2009c00a838b015e029403f80790bb233ca439c4a91b1e1fe21c5c471070610521c4c4a910d2210c03c8027002a01f427e817106fe0e2447088210ff224844858351010a3d94101896a871313f442184a910d205c43e586a1105624b4041c083122505c62e48674810702bc052807900de009c00a807d00f611ac1bf88f106a2112c83c904121e63e1c0b880c904020e241c58083242d21a6057807f00f618c429984f68fcb1f94434887290f702b4657868910db0c6c19848698d4221fa404c5c909a11f966dd888310121f2c43684cb10d236643f2813110120294011801500f621ec26780f900da038c74e81211f1921b66cc87e500460054436884301f234d243dc07d00f6417c101887a9b7f3d1410e90529b771a4c34d89b695c30c145704db99e8a3cb41578f3e9b6f18846dac6ed092136ce37686209b63142c20c4daf9f5a054478e4d878fc206044104c3d9b0230f41728d869b5b1b743964dab837a08e26d4c27701c20a4a6d3c27705253666179807900f636626d2c07d00f61ffc1018ff1022e3ea26cfc1511e29361e03c807b1b0e30f26cec5490abd34d66c08203015a0c6c69a8c3c9b0336040a88d8100f201f40a78f189b3702b403f831b0019366628281629b13152410185d0908701fc03d84fb1b111f8e3f180e301c2210a3f1c7e301ca1fc26cbcf8d02a23c426cac65d2375363e6c7893e9b271cbc3768ab09b1f197408480e3095e1e142494d8d8526362e37c87828faf01e4011801500f61f5c0ae4d8988fa13d26c3cd8505663e340aa8f2c9b0b01e403d8fa702aa3cfa4bbc6e30e7d1f263e489769b071b742ae4d8180f201f403d8f4102aa3ea269dc305119534d643d8305135525864b0830510d90f9621483e4987b01e403d8c2d985a30f2692c07900f63d140aa8fac99ff07ac19b49fd8c9227f2679c471083132be03f807b090613d2653c65304f60b4c1498ca183a60ada631c689066d)) (q (ReplayFast.packedGroup 6 0x1a2a6e7c845071e2142002c00501be0732043c21f010d373627e84189b9705540444d9b80ea063c3534c418ada25ce31d84a692530024082c00f23e900160598005014e0e6c2388c4112520174777839d1de500166cd8c41125200141cd805d02de17b46c88ea11dde10bc1ce833b1de615044b98dcb020a3a5a6e5c07126c525ce02e805f1d6a12b421780b301621d841cc85770b0617f477c41059b961a2c4b981049b9702cc0538dc5881e11b26e1c6650b31370602f805d1d7236e61ce8ebc90a70e8c4294d9b9882018402e8ed69b0f087c0454d818a9a15b2620c92900be0e844454c17854e474257fc18b039d28a63c186f9052d24a60e6839b1252129402f8f9500ba0474750492980ba17b4494499b8d261a6c4d949918c6612ea4b9c01d00260bd417c80f6919b06a414b86ad9b5a158a0c9c2f904e5056e356871e820b029c009815a800b041402e8005032614fc77a4193832600141cd8973073a017401080130bda2334777497f812217c24b9c00500ba3bca002c3a1020a00140c949618042004c1c185d906fd233625288cc9253008400988cd87060dfc2ec88cc800b00141cd8021003a004c49484a507060dfc07e80f90c8a17644b0492980be0e94494811d208124a629f811d2085240e1cf8eee820b041400f88ff92e61a6c4b6419383260e6c48188ff074a3f5a481c193074a240c29f8fd69207017c08e8f9e8327017475041918326064435541058a6e0412429c39f1e010416429839b0166029c238810491d315342b748cd803a004c07e80f9116b19244b0410580ba041477948af80e64a5a2cdc6971371165e2cd862f0b2d214e082839b0166029c42984711fad214e082839b003e1364252885291170474815485391fe203e1d0912682b7056c04c410588a2007c08247eb831647d23c2c33f07a515fe2bf8e8d02a23a722bfc155029e3a3a1e5c1a90ac5041634e89ac803f017451487850796007c08283a5073a3bbc25281cc820b0e6c02e802100260e941ce8104803f0f2c00f8a290afe1fac16a835a901326441c789428fd728a400f83cb0afe249c16d885308a2212a1adc35b10dd15fe45a845111790f2e3c285c9003e22ba001c00f00060f2a296c5470ab904164818eee803f0074009801f124e0414227c0fd03990d3e1ce8ea4839b017c02e8d80820f1a844d94105945202cc26084cd0a66288c02f805d074a0e7477a8ebf1e06046c2528eaa803f28a408383a5020e001408284cd09821e1451486430166017c46e886711ae04242e288e3025240c429684fb039a0bcc345801f069e233422788ec869f20f402f899b0bba40140d4880e803f0734079801e839b23740c087ea803f02c402f801f054a06e4445880f041e23a41019016820f018402f805d1882041426684c10f0a017c02e810710ce235c0848eb50b8225fc4734107820a13043c28a29020e11444a1887d02121304059805f00ba14cc75f410792760e3c2e08966820b1e1402f805d0042004c2bf85c5101217241c1810510de237448e8aff12c504162e48021002628a42e2838300be01742e089290fba219c46888e311ce0734476844912fe3ad47778107020a0d3a4bfc0b100be01741578ebf182e160c761492988a2017c02e892910fa25fc57fc3551dde0abc75c435b88a221f21a7c35b069e485a404c785101228a426383a5144525060838105242d15fe3c28a290c86018402f805d00420074009857f128212a42638d870dbe366c09381211f1e403407e80f906fe2bfc4b04d9b80c200840098903216d1b7e01c83ab87560194211833b0dbd361e030805d00be310676b811f1d612bfe01080130ad20e0a4a0c8090f09248e22986a108a91e16514844300ba276c6cd84c7099a0f141a6805f0cea192c32f8d8718822bfc3c2857d209e048489e478590ee248c4a0847702121e1257fc05f00ba3bd475f8f0d055e2bfa6cdcd9b1452017433a8d87074a0e8c7864d9b80c2017c4338d9b0cea197c6c388e7202215f48274da58bb61a2a6cdc10911ae365e33086749b1f039424c49278cc6249a6c5c7e11585361e05986610a6530f62fd859a945328a461e4d81995e36046c2cea1023e3a6a6c0c05f00ba049469ac1171d69349600e801301f20bdc07e4caf825204740918f94987b02cc053847112312bfe2be8876945302cc263853315fe30f43ca8a289883018402f805d1dba404409090bc987b02cc05880610aee17f45bc90d30af243525bcc57d0b0645a257fc05f00ba0ef489b904b02423c22570c9450d2e24ea514c9990d2e259a511c8f90d2e23724edc6630ce9266e009801f0bb217740e4496b8e520a4a4b0c2f722e5253627f868a927f039447089399b1617ba3c2c4af0f0a1242496c5db038a266c14e492780c2017c14082c89233017c02e8919124340bc08e8ef29233017c02e8129023e3af2485c061120f15342cc49038b8a0e0a457c8dd0d4a22ba47fc0b3014e11c2470c0e51561236692081d091ab062c0e8434588a60d143b9489d808e02e4036474384a64d42374c0ab015217fa09cc34107c1002e172821b0dd204e4000800b16f11ba6374920125fe1b3c3a18003010d0c7e18f8266912b137c09f48918692190243fc2f902c60db406691c290f710f41a483e290e71b6c393486d90da03840728a2890db276c0718afe9057) (q (ReplayFast.packedGroup 6 0x33ca71fc11105852c265848b170a1e2c42584c5130a222c2271ec5110bd60f348b04e3b80f601e40b24dcb9b96106a479c1c30ae12206479888105a2001271cc34107c5165633381db0a9a16f42ca4e378b821e523c8d2c307891c6e3c8871b23591f8638d87908c3318643f04e35809e02ec04c4e338a2e14446814de982b2129a3dac27701c20b448d981568e63199c6f445858f6a1cc42c24e2f80b201542534db59b6a205a716c47706aa206c6dacdb50f5138ae344841c9c530d5c30d4e278daa1d7a701ce030f51389633182c491a300144684e2384ee0a42710cdad052d386e33382c89c33199c7034e1786aa12626c6cd8d11c1385613b82cf0521384e02880a09c2309dc169829091230d1c4484aad95961a5c5564e0f8b3e19d2397c2931c061cba2e7c54b0bd6173a706cd6b0d2e3522703c1db0b3108ee0de823a9c071bb424c4dfb8692155a58dcb3b0d2e2c6a6fac43507c537c61ab91a88b2719942c94def886a11c2643c2f1190d372e9de8435083916fe03f802f01ee16fa4a9c50706ee254a6c5c2f10f5d1c463da8711102d33b667686950d2633a2676cceb0d3633b26c0cd810d2a1a5c6684d8199d61a846694d559b02362c34a86931aa9362e6c08d570d3635626c0c6970d421a746bf48a79b02229a6c3c6951aa5360634b86a11af5313e6278b190d2a2c72627c6970d422ce2626cc4d0d3a1a7c3498c4e989b313434c86a51ab131366348697189934b6014802b042a02d49de4cfd8056006c07e4cdd8bd634b2649c0292385118e23180b6990f09b412141a183421ef262fc49718671bb43d44c038f9e1ca43b482930c3e124a5d9c695167529be0de8574945316ec6c049b984da06f412149a999ca179c66e49a38bca17ac646499f8bca17ac6a649858bca17ac66f4981890e1902248c4790e9a46e4248496f8a2e33f24b2c487021a2842497c6230d1524ae3b581a1051d247e48f8c350d2a30ca48fc6990d4633aa48ac5e319c5244658386951605243e13c8db28baf152c2f585d69193243c35186a51191243e48786970d2a312a487cc670d42313a484c355235123d653788f491fb321c64948f59766317a477c8ef0d2a1a4c6bc48efa39a35f2475c8eb0d2a1a6c4dc48eb93661a4c4d648e591ca1a543518af091cb2ce434c8aee91bf1a4c34d8b3891a721fc34a869b1675233e6a586951a8d23266ab86991895229e6a986951aa1227e5148498912b1a5c578487f96721a4c59b48698b42362a429c50510fd20c60b9889e8ecb032c3b2482d886e14ca414c0791be9209601e8d86903f0e9c429481582ea2252408c5a318050e1601d83848f7700ec6e547b98cc221a23bdc5a115850fe603980771bf601d46f892c71bde4dec70186350c5a0fe2117c0b100be008433b80b3277a0184117800c8e33093c116453d85ea14f2304d37107c611f42dfc341094d000e2c18002844b25bc34b89b484472154111899f0b7e0fac03980750c1220a42ef88a7044a09e439f82ec8c13267c30485be8e2b01cc03a876a8dcf10fc2eac251016d0fe62c1859d1325089603b807100ea04dc37086e3044a0fe42ea81a7069a15142a585710b7a264a309c6931369182603b80710bb626043a887b90dce0fe41ab8353125623bc26484cd12de1a744d7422390aa088c34a89a88ba71a5435188c887ef06a411242238b7e088c03b807507ee1d444f288310bb6262a1fbc5bf00ee01c43dc86e707ee11341fc869b0eaa088c2e9860911ea26144ba8357099224ba304c07700e21ee437383f7089a0fe43aa860912ca237c1ab84cd123d182626784cb11ca0d5c46945d38bb6204440f84cf1059088e03b807100ea18242e987bb0f721bdc37386130445182603880750e2a1824111471580ee01c438c86e70c0e0fda2dfc5bf0bb2244434a89168b7f16fc4c08695131516fe03880750b7e1c544cf88290ea206a43bd87ba8e2b177448845bf921216fc40a85dd121e233c3a887b50efa1c5434d89148e2b131c48084cd11c223f22dfc90900e201d40d482250e261b6c3a887150a8e264c34d89a30cbe19d42df88ea8e2b01d403881a9044a1c4c36d87510e2a1c442af859f0b4216b44c98795134520564848811104a1d443da877d102a1a6c4164815899a205426388e11031242670385af0d361a8470685dd121e242448a87510f6a1c4440d84cb11f93836412882d103e1d443da87111036132c40a4e078b5e01c403a81a9044a1c5438987110db6158c3a883550d361a844d18925099625a242ace0710a9184e30983f69c131a8442a4e078d2a216a702c63f0591380605e809e91b310f412885f88007000c46c4dff80aa03fa6fed133228217348734df98cb6194432b8d769bef16bc2d485b31abd323e6438c910bc6325a643c5e70bca322a641c5a10b5e16b46474beb990e2fac6414df580ba02e413f432981720ca26f9c049231937b627c8deb88fa13c26f4c6410596379e2aa802e88e703041e0806c833b0674239435f808a0ea42ad835e925b0bd449645f7832a07722fac5f5016a17da6f2cfcb1d4207ac7de4de38c22460a6eec053013104d6039813482b747e40ad825e877701341dd806c9bb7142c0b3408782aa021a6e0c05f1b820e841d290409bb3141c2534dd788f212426eac6ff039d374e37f81d09ba313ac0a445418a82) (ReplayFast.packedGroup 6 0x291a508ce370b8a276c31281f492f3100453a496d88520cfc1c94967818e05a409d4963846a3b147d59069094a37ca49dc4fb1bd524763b4876290c30b4416d886091ff364c6d3469d8b92276a083c0210d3a041a2cdc5c30b2d041e57080210b360084289810691bb04ac0be486fa062047477a484b8b06448a3bbc43103161d2a360c3a122ad1aae28491aa8b37007c2cd4021804223fa255c63d0c5e0b2223ac2790d550aa6360806480430084030805f0552017475881292015008601085c913b612ac43740218552007c286806100be017400e801311ba0014010884b1276198426084bb123a11d431f811b02423a7c24980fd1a4a03e43bf88a30eee19d471b86dd034e258c2cf8ac312cd0086154806100be017475883a70042404a425c4ad003d0aa600f850d00c2017c154886f0cc6276c16485c10b9218fc4b388dd14220e3c49d42a985520abc00288dd0957131c084893a85530aa4010c0b3014e172423888dd0b82259c2e28021002637041c78383098224ea154c01f00c201744ed886f2092212c0fc81a7038225e44b1865920960aa433a8e370cc2259c4b6893b0a8e1dec2559206a097017c819857d0f2a259a824c28d2096412400284cd11b94126425801d0026247407e80e52091412e16889db10dd412602f8fa10afa38dc4b3409b8136090a2ddc54d00c216ea4dcc2f11371021e01d80869d5f170c75749f78bb227da7f2c4f91fc93d9e27f8f66836b176c0da4c078196044220bc2f306610ec61d88c06882b105c3428414a08f0aac57f474b8b061d2c92e504380ae469c07c503b809201b2813c2f503720a72812c2f50d15242e02b837e91e70a24143866712161534757837311e634aa80fc07b00f2058a80ec07900fe106a6a9c10d059134f668c8d530a1e34f280dc8c505b62162808c0b901390b3627f82cc9a27193468945918b221902807c2f306d940362938542859b0b3405b4bd186f62f427e6c47d0902470a0dac551036a15ba719c16702c603345c44d2980ae03f267bce3319ee34a2634cfcd18d137e6242834a8c9f37e4327500585ee059c0b180e92009088610182209fcb14945484d35995e34d4750487390e617426dbc54b04f236da2f4c5e91fca1472804c6f90fa619c2803c36b08fe129a802c07b005d3d3e7a790930436422a7b0d0d7210e087c7b04c939926083a7efc07f1fbd299e18082ff14cd3d9e0a08f669ffb09141084821890620827fccdbd0d1505e60bc84f29fe309141074fe984060b9a7f2d1f32592086c2c047b7807e1eda6decdbd02c53f7e1a0802e87cf0f9c2a783410ae53f3e12782149cdb4f140064195894e12f4318863f090245c40ca8b6782220b224c0c64516ce19144c08e6c9a2737e46894e419c8213d27e1cfc315953f3661282fd17752d9e14088208e931d241614b5396a62d9a59fc2ff167d1b6e36d85d09f930b247e2c0d70c813f0e6be82031849260633489809f7f03a40174fb385060a140174bd185ee0dac5e84d2b850e34aa7d7c4b909661902553caaf154e143c5514d2b851200ba5e8c0f31a552d9e5e8830516cd33de2898cf69a571fcc1518283005d32a665483cd1a553e2607982a4890f19a424382890c813ce631f82c49d773e2479c8ebb16753e2663482df15e13ce616e8f38968b0bfc1808b4497e70bfc5f94bc180ae0dfc07e828105952d665e0830516b12d4e18082ff16a52fce5f8851717e53e1e3318f729f0b14143d74f7f819e034432045bb8b76197c2cc4f7385120b127b4c4ff09dd3d9e24584f095d32ba428b8ae68c9f193c68a4f658d26308a7aec695150d3c0e0118f0294ff3d7434c869514fd3d7656486a3150131d663a869518ed1ab635682909eb341041d28eb89eaf132c4694f4b8c9a194468e4f478c9a194c5dc4f3b8b4616b45954f3985c22bc2689c6551a253cde16d8c649e5b07ec60281f49e1b16946b94f099d660a72781c01501fa38ea780c6951629375e64d8699184d2f5e57486a316292a7664e8695193112be2578d42935b2f5c6eb48c3953a2a623c3c8c30d4626b235dc1e3059112be34a8d3e826711dc32e81090d7612bc095878702c21da40994e7d9cfa089a775ce4d15e9311e0d48b38988b02ac29a4c4398861a643518d409887311c34a8c42979f2f3c6224ee588ca117405b4de785be0b6456b46198c32157a2a9c5531bcd3b761b384a69d770b6c6344eb3836606fc0174eaf8cce076c753c5530b31318663084529d2f1c0436447118e2239fa35dc65d0d75233e46786970d4235a25d0cba10d2a2e7a747cccd1c9b09dc1688d8c97af30cc5eb4db39b66125a4cfc99f1c9a355a745c12b02c13a1e2cf87949d0b069c14e4e838a22144c67a4e819a82485468e4e7f8a92174273ec6f70f551f960d487e488c7006401480fc88b7116c2314e7b8b4a2b0a73cc1a91c451c6e23d850f0e3648522b1cc330ac539de34a8d269ceb05840b18e71809e03f244fc0e5113d36de23b8db69cdf02ac2994e6d890a45e23f0c7e122d539ae00288ec9cd310ec9b84e67886a4dc2732c6750cc2134254ec6951539398e23d850f2359396e28684ba9c9f18cc33a4d8d81ca3632726c5e31a9d392e21d83e29c9315342b84e478cce1662722c7cf0ce1390e00c802d06fd2d3e322854d169d390621d853299e701e403f80a5015e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe0a0d5ce8703551b3605791b10a611aa61208272835726f403f807900de01f403d859f1f6a21644558fa911061f2c1828eb71d323bf47648ee31dda0324157833f1db23ba4769803d031a087435486cd03553ba603e8ee300f23a640ef81b91dd2086c4174fa98b3e3ea27dacfb51f53199c7d44fb591063ed47d888c49f6b0c041678eec9f631d5c0414fa983b6166431e82c49f4f2314770c6a313613b3e35188c49d273a4c767821f1dc13e6e4c385a113613e4e2ec856c8fe70bbc3f949738a0e0dd44b989f69f230f6429384ee9e7710f43cf4f3583b6172a703c6931671338631386231c0d187679d8b1f0b4e2c8a148c61d0521334634a8cd08803100405e8f3494eb481c2ae4a4994ea2922365c40b0d9528be51780e513c1336666c8ce90b42338266ac5a70b5a33527c7ccd70b46337a176c27904060bb27c6d0bf20660acc8904f8b9efe00ba050c04f01413dde0de856f8bb615ba7afc53b030d3d6e342868702c53d4e323867709f61a2a7a4c047202129160288a449cdb39b41a0800c9e8b0c1413d82e69e8710fc91a4f418d4a1162175c21f25621c841754f3f8bb215d279cc509094d161e0aa85869e0f15f485a4ecd8c920a7c33e86409d9718c479c4eab8afa1bf25e5cc5d17960c145b040038862000a6f6c251042930560ed81f4969f0d4c2ae4adb95b6433c2c1916295b715f42bc90d09433053c0aa8f488f3307940ad46f182a23ec22c3c14f1e8914864c3882f0352216206cc4a501b1146601480f6888b1a4c34d8a5c87933dfc07b43b185e6058a1a1cc1d041d03661a1812501b2161c01d8537063a111425e83b10a7e0f248248ec702d2061c37992272556259c04484db07d604e477983ef1de10f260928d3487630d0c06c85870a6e0c7408b844500e20ec47a08ebe876312f4280854309360d0c06c8587007614dc18e8445099601c482483b10a3205a40c386f30de2489c955896701121c241e4842f1e0d146606c84bd209211142c3831d0a6e3b34765816f030e3054378444582460d0e06c84bd0b0e0c7429b83430992132c2908799006628640c386f32556022450c81290a3211147eb4a1982d205ac5a79049074a3e7228cc071063a14623ccc0d90b0e12f41a184c90996148429b8a190f323a6a50ccea9084601c418e9049169e05a456d479981b2161c1a18ea9084601c418e853702d62b6a290c081201e148450c4139887604e2290c69314350d0e06c8081201e12f42c3831d0a6e37b482484cb0a7e3cfc0c383430de23a6c7558799085e12b4290869314710d0e8248071063a061c378811d06863e7a6f6c5871e8614fc18e85870a6e05a40c386f100e237b48bd8f531fce10a43844f53863a05a40c386f100e20d0a7a1c071063a14dc29f8fb71e8305bc2178ada9e7f05bc0b58f9e9c9f15ac7274f35886a11b274ec16d1fed373690992e29b0b10d471c4587894a12f40aa815101b2161a398c0170e612d3e7da83a51d39258e13d82e88e8f298c2f78a788b0f1d1c2c390491f591d1e094858720923a7238fc1250b0f32bc6c2415b857a0cd206cc31d069a140429b864700c6415406080b9017e150c25e849b094a403c06c9049022a044415382890052031419b83350cfa0bbc17882c1057a08346228fc909b613d43a381f50aca37ec2bb858712c6056c6e68b4f0e3e3cd26e6c1691b9a3cd682f81251f5137360b4871f8436097c390871f25624aac93583851f4d056e7398dcd02d23d1479e8f411e263cfc0c5821902b539ce03a80731e8137366e68f5f1f16108c8e84dcd886247441f48f5a92c7258c7a18f771ea601cc0b4843123a1258e4b18169169f05440c3813b244e1bca4b1c963024a41923a3c5671c9d060e0c6821903051cc6015838084c300b4015826081b3415405c84a51e6a415405f833501524d1406c426185160b2a06cc04d20aa030405c80bf0a02150c26484bd0936129406c83370cfa0cd405480a500ba191c3a3834104c20c6c69580dd0e620eca130c50120aa030405c80bf097a126c252804d0a86132406c874700e20cdc17883350152029402e8261041a06740c48b4f1ce604947fa9035205e37348054e739f3a3e347d18f8f1b9b108c0b48e72969f01c40b58117023e3f5c7ee8fc1084639ca130c34100e20c6c69580dd1fbe075c130816b022e047c7e58fc71fae3f7410d8a9588464da2130c07104c23e747c98f8d1f223e8c211816904364da2130c15500760494810901704c2402a3a3c54309ea311206cc33705e219f43438335201e02a418e9211028613ac014802b01b20c6c6e6820f07022d3c3748f3500e21d1c0b58117023e3f2c7e38fd71faa3f7410d842126d11d1e54a8155024a40848169017206a17343a34a959f3a3e6c7c98f911f460fbc305821b15293cd682e8f11024a3cd282ec117023e3c7282dc0750432479a82ac04d2321414e36b86d2a097172444e4a17942e16bc529504981a60442494c04901f91bf637e89290729374e1a484f509e215c41a08e4a9b2715346c94d9b9b36374a3abc2f10ead40c644e81f292d703944b546198c2a18627d5c27705a63632762c42108a9393e02c81c894830704727829d0d0e290274fc0f316650d2631d84f109ea0d247254deb88760f82520ca410ce9370617787d09b2716f42b74ae185de07043e84a758d2a) (ReplayFast.packedGroup 6 0x2d241cb85f30ece116419c833f0a260fac7918e4b1e4d0c7e78d860b074a24c47948f1d0d8a1c8c133831f088e3c7a362c75f0d8a4edc5a4444780063c5c129844692630e940018f170c16108c0f18f15006e019436286c70e461b647a082669227182c0f481ef1e3a3c5c78a858311aa4ac4390832704cd232e0ba84b71e4d23062c1833b08620e6245dc29d2382015407c45878b0e36ba45bcbcb18320bf45d748b39752315c17e8c12915b22b45af8305179122b618082ff169522a65e5830105fe2d32450c8a114d229cc1828a809143299c53882fd14f517de2fb81fc91172d4c63448899112087410c8f3291133cbc10d9002910f221c4e180e5137d221e07080e314c1220e094888a90f31a0432186470a8613621eac3ed10ca17343b893a907a903fe02b80fe90cb0fb4762485f86820e0a41dca2b01ca2772271c0e501c6278a23cc47912aa138a0bcc53102f202da417c0c12075208e1808b3e903b2e1c5fe82fd186920366008b9305fa30ea38fc9fd05e603ea389c71f1a691b6e1d2839d1e091b3689c811f20991af600c802d0705151607985448d531af414a465983b607ea2a2c2f70a1238ea29ec5d90a790f9623c80e3092504d609a869b07c914f6283837520390f9609a8693136d0c4e2ed89b884830b7c170883a840302b445d41798cee02bc03f807b02f1074e10e821b1f7506ae2ee9176826b080476981ab03a6080409a8997118a2b847cd41ab83a606ac09a8201063a3b4c031859f0626070412081fc862704d47cd8996840304d40e980ad004a07741c483130402222442f88a1115a196415bc2d51e0d08060e98389026a06ac0318201118a0adc45b43898712020a100c13503a606ac031831d04023b8415bc0ad062600940ee80af00fe01f403d859f03f20f940dc82b70cea198436685350bfe2b6c29e915309be1aa440e4201815a074c18e8313026a00940ee81ab00c6167c43c82fd03f208040dc88230406263a09ac59f0f2a04d21f2c3e51a7621921f2c65905fa221a100c07900fa3d8c019807f00fa0f9487641358b3e06ac03181d30a8a04d41c48fa6826b1f2c44188ab015a029403f807900fa01ec041882f130e231417e89b104e6097483390d91ee24434811820108520cfc01981348a8b22ac14081db204e165c72381fb03f220bc2f0854504b6069c4d2822104061b6c38941d38356074c4064837823a40a232cc2ff0602217a15bc57d20b1074e2cf88c100f2008c00a807b1152057406f80fd13b613040e982b70d32221c42e8949115a09ec17e85ef0cba042465042b792b60b5441b41d39076219444488cb12b609e42f781d30cb20c1415b84c1021222ca460c0ad13b622ee18d8fb09153005401180f70b3e008c4ed83d1195d115e6cf8fa4847f115c11041ab847e167c4ed81aa8d53226c10189588a7b15e445d41ab835614f4354882f1152265c4d280af015a01f44558203118215e42fc8ee6918306ac29e86a9105e269445582031152265c05780ad00f201f446081e10bf226c42f190df1eda087c84748c1835614f4354882f134a22ac10188a9132e269405780ad00fa17e44d885e3117514f6454823f015e02b403e859f0a7a276c13689a5132e22ac2fc89b1105e080c2f18ee703ca22ee2be90ac8a7b22a411f81ab0483167c4ed8997134a02bc05680a500f2008c00a807d00f617e413989b10a7a176c7bb81bd0b52178c42c88ab048215d447b868905f20dbc1b88349100603fc498895d01ce04c47dc48a9847e06ac41cc59f0a9a386211fc1ab0b3e08fc41c854d11523ddc04148a98a9a3ddc05680a504e520e60d5823f00f2167c454853d0bb626e47bb862f107122a605680a5010609ca41cc675015a0c4c01281dd1106231442c88ab132e0b3c17e8f06847f02b418d823e901b26c434a89bc901718f42b844e59d26139474882191d29139610d821d1da108fe0d58c3d047e139434c888710161aa4419480b85fa26ac03c807d040645bc7b190d90e7a087c39590891c2a070442e44e58d5208fc2cf880b1152097442f87cb148220e416780ad004a19d4272865f03b908fe11f8889047e22ec43286a9101a080c4608d3b00fa183c86c423f80f201f404185db05e208fa354c07900fa36aa0d5c1ab12261aa44d08c3d93623ec476749a1815a0c6a4c3c0ad01060c4a3dccf150ab63c82366c07f00f618c448687b88d5302bc03f807b1c1e18c433086a90d9a14cc486c4f909e91aa6707807f0c6201ec27b80ad004a197c0ee86330636029400a8fb10d52133c03646a9815a02940118015004a167c48686a90d0a1a1c2ee827303ea072414f806d203e133407c46a980f2008c00a807d004a30f434485070a161aa40f5823f039203e414f46a9815a029403c807d0d5207d2486c5f51219256e16d82d110c9244e7698986921b26544ad890d0b42244a4adc07f1d3226dc4b889a11c7a256a74cc5a1131b1a544c64995932a1a544ce4c3d80fe01e420c83bf19e5261e2cf8987136216844cb866703b630f20d5ce9903563b247cd8ed38b3e276a764c59f13b6265a74cc1ab1d3215f44ce857d0d2a265274cc0ad015e17f4056802503ba01fc76d807d1d323b7c2bc898e9d333b542e68ede835702b40d58e990cce0c6a74cc59f187a06ac0568e98987b02bc0568c3c9d33076c18d4e87894a)) (q (ReplayFast.packedGroup 6 0x57e06081751e5204d402e857d0af23c5c795825525a5041608281831e2e05d47948611001e057c1e882bd1e3e4c3c39286d90846244a0c1c1751e52060c788815f0313108c1d1857d072e1dcc93f92b1079d060e0ba8f2902d6108c1d18eaa82eb04142cf81890952060c79281ef02ea3c5479582b103d23c842f98f168307003c0c1816f02d23c9c78983030e0a3c8a105c43d04961efa0c4c00f0221060e2da8f1d06063c8c00781831e4201740268fdf0846368c6d0832703de044478a84b90966416c60e8f1882bf003c29d815e8307108c007839d06760f0c0f7811107a23c5425482a707261d7c93f8f1d23ee47f41938aff11621e6478b41759e520ef478e8f29063e3c7421c84710a7e3c9c217816f03063c5c0ba85770bf2095c1288f1f1e320aac902870a830709542c685f882eb012c0948f190baa3a320afd2fb1e4d052e0618996827f136c622400f801e041682e8f1081a70acc0e7400f820a003c79582551e2e034c1288f1904ae3c7c8f682ab1e39034e082800f1e56034c78982571e3e094478c82e5029602d403980c500561bfc95892270b2247f2007c13f0dfe04140078f1b048e3c5c122815e827f034c7898105001e3c6c1248f1f048a3c6417282471e2e063c0a580b5018a00ac9239227041604fc2e6858e801f003c78b80d31e2604141298f1f049a3c64172814b00e610c453687230646060c4a489a0801f05d479384330296034c789807323fa49fc53691f70b0649748e8800f054e0e64254811482eb10c40a580d31e2601cc2c1818882bf4c8c78c414b81a605a4789410582be3cac0828f1f02963c5c0698f1300e6160c218816902e9057e0af85fa83134744153879c82eb4d148e8415f82be3c940a58f17061a3c6420f81051e3e034c789807303123cac21f8f2702ea29b48fb830e8313063c20f80d31e26005c92e85830e0e012c3b0817503123c9c19f843b1e45057e1868f19083e02ac0828f1f02963c5c0698f130046057c21b8f2b1e4e160c0ba804a8313107c05583950e6e0624746430d80520852082c0d31e2603140148105088e48042c4843f087a3c9c791881505ca0c322c4c4472402034c789814b1e2e00a42c48577061a05cc062802b05ca012c2c8c13f0852163e26d93bd1e4516262fe81048a3f4ef41f184fd09e1111e08280d31e2605cc039814b1e2e1f6420f8703005217f42bb926b061b085478c41059e56034c789817302963c5c039843123fa49fc18684a90b0604141cc430d886204540a58f170b06034c789807302e6305a184c4310095052e0698f130b120af478f81731e3a0a9c039830d1e56111c792842314da052c1908029061237b478c444781a63c4c2c482a7057a3c7c78e830d1e5600740118439016e0c7e06081291d190c360b98073003a008c014843114da1f640a587230d6e0c7c792830d016e030c78d92330642085c184820f1e310c36792843102e610d421b8f231e4e137c348830d0d4a147a18fc431088e3a3418f83a503ce4a0c2bc8f288b13035c06a802903ba034c7898da11b46163c2c885891d191646795843100e6261c0f48f1b1e3a3ca40b4832714da1c8c4a445899b42368c2c78f2b086215dc03981150cca19042c48f29074e232c941458f8b1e16423f5c16f0fd5268678a81e31e51265e12592d2930f07c40f2859692bb1a8c39c495b873a028a4accc1d0429255628084a684cf1c8c13349498c0a099a498ce8d02523c72131cf210676098a223c1e503d23c6c2238f2892270e8c1cb48658c2221922dcce270b71175602e807d0ba9230606a8fc48fd710949a047bf80ba02fc05b474b82da1c22385c07523f91b161658b628607108403b86c50e163c9c0f88f1b0e960c0c8fe474b82d605a43a546c5884201dc0f88f1b0d8a1ee68fe816f02d605a4793874b9e223c4c38ec0d325f51b16210833f24fe0e542bb80770e3a3c9c0b7853b0e121dbc39c86c50c1602a405585fd1e551c7693f896d09524ac4181816d02d605a478f8f111e262cf415382bd1e2e2bfc38e430386061c760f78f14860701dc21092b103d20c0c78e8f171e56411c3f58f1f0aee0eca385c07707463ca41ce8f21084605bc53691f70e1602ac1dd470b82de01dc1d18f2903e23c6c21181ef03d20c0c78a8f1d1e2e3cac0c5904723ea3c7c2bb879e8d8b108c22983bb17a517ce4608583165116d60f88f1a872f184422c430392261b12131c5791e421ee41cf8b491c4e16d2025c0752655001e02580c1000e06261cd806c800f07bc79486050862160c1cb87bf0be61c84060805d04b61bf413383031e3e098c0c48f270e9610dc19f8b73000e3c8a1cbc583086249fc9588395001e4972003c0071d1a000c1d08f2107f63612003c4351e363c642f081cb00fe017406081ef1e52001c12c80b6800f10c41cb8f2702de001a1cbc70b0afa01d430284310e39098e2bd818903a21c1c3b086050866001c2f9851b072d06263028189001e063c78c824f041e085c13187ad8e4249fc5a440078c0a15ec38e8075000e3c643d6824f042e084238ed1f5254206240c78217041a3c62385c16b02d23c4478980d30e0b13ac8e146c592623a32223c447168e182c2bc83a308461b143b987bf08b21a5c2f946c58c1615e41d1870b0d3e16e2223c5790746182c21187210e3a1c9493f87050db2) (q (ReplayFast.packedGroup 6 0x142c343841c88af115c0aa814f1e79002e0a8800a884f2c245858b1287d3109c1f44d2f8d060cda10cc2191e99349e1c1837f0bb223a2678c9bd0d2a26c66dd89b0937b36ec4de464d8ca21932670d171094d1ace6b586951acd0c9e3ac86b306c10c86193832106464082193d029064e408a66ec6930d3632fa657c6770c82122e2458489005d3286213860b08b1327e178833685db0bb40064c839bfe03fc2b94c7982d205ac7f74c7182d605a474e411982323bb408d8ea2823304640908fd0824f3e5c81481271d6d31ae4cf8d5090cb06748f982c4897f10f41f143a9875221920d7c95b097e06ba373c07d0dcd08260398208963b0f0c7ed4a03806e0d124facc6b193e0d5465546b98d7227d45014b0b963a145c5854c698a22143c63b479b8c8e1e6a5bcc2af20792b1e02e80491f152af65bc90d294b7297c34a8a5a83a7074c0034ab5957a2b1c2d08ab498cb0a7c14283d0987b0bd40dc82a494db030c2384a6994da29a24b6c429279a25b22e7c3571c06173a209c4191bba104a60bc58d0c112d3e2d28547169d125e53d84968b1f1a24343858e982740242f74c0190462f82582c0790471138e2718a3101c22c1a50ac02301ed037631e863b021a037235cc6b913eb27d45828a1497fb469c07f4b05860a279a517ca2f01c6038458249f585fe0bf44fa4beb898a23225e9d11d21fe182c8914bcb840e46d40a14bc986aa0af25e0cfd1022e40a2069c18b05d6034a548c1431fc922ce25b8235152122b645688b2972f03540894b75828613d2326c6530c9a2e4a3ecccf71a8517860e085e08db70e8c36d47858b8633823b3c0750fb105ce2138766801705cc005442988521e121d6c3ad251929be2ee8a6e92b7108c4ad420b80fe082a3e3c0c30f8d17a62838edc84df09bc2f44b7389f23e425b2c03300c92d8e3328ea692f310d44bc4967829e259a327c66b0c9d22e627d88b896a70efc4174b4d80e239ca520c5c514812d2e31686350b3217d2365c0bd0d9506562808194968f469c5e04b3f85123f2259ec67d1b791d9600b8764904319dc41042418482406a327c64d0c9d144e6388c7b0a2631e259ac32d0d15154e3188e0481e303c40758552966309ec6ca4b2994f62422581c0df1d1529be1b785c714dd20ee2e3883a9603076c1614adb96621a5459a4a8186ae37c453dcd830efd08ee2ed82f104da08ea2afc55f1b5a0a52539cd410262297216ed0e91f06086c88442d785ba2bbc59b82d715b90b765398b6505ba2eda539c2cf05a63192536ca6d1ae617ac6bc4a6d8bca179c6b74a699aee35fc2f18d7c906f20dc7764a67a06a047477c4a61887211c2515c4a51029222602b8e86902320444448f30940f015c25291a701f90a5613c82948ef738843bd49b98b8a276a4d0d00b023a3b5a4cbc1f31303094c0ee418f831e366a4a4c2811301232e211845486bb00fc1ae905301110a460d487a30e520a442af44ff8b5e16b464e43b3876613fc465893985e624c61388336922719ac6aa48d5898e35521d9c8eb1c6e0eca465c257062d13fe12b827f00f60c5c1d88d9909fe4b2a458c0e101ca281a437c58d0aae46bc00c80f68d5b09e4356486385de0cc241dc36f1e7d205602b8cfd0705204604088892002087c80a480b8102086c7b047db803200a407c47c18b82276a3dfc83b01c6038458047b985fa0c14614442b88562e5a2e8c163009e0582173c5d112ee0b9a3d6c0cd02911e665a28b5a8e0f33dc6ac4105820a37dc38385b10b563572383cdf70e0e359a3b0c5c303f91c1e2ac8df71e191c1601682128e0700fc0a88b7502751bf673e855e8d6f25442b845f39a66337469745e1a38e171c40545d58ae215d431e86870545173e1ab855c86ef0ddc6ec45b585de370402a91c08b370be40b0459783b6166a2c8c2f503721f422c7c41d08320d049de458d8056006c07b45898b12038c07289de8b1328b40708b0282eb05d47ba8f5104323daa2c2ca5b01c22cda2bdc4612315111e2238f9d205e049c75e4447888e3aa40908fd6888f046c08c8ef2886710cc8b28605222910ce301860b222d0fde2878d1c879f33c42898d228733349c7418d40872b1a24198431f90de04a408f8ebe858f18c431f82c6861f19146d2430d8b9e152c2c243099eba2a2a181c5dd08d90bb67a191f085cb030c8c4415384f206a4176820307ee054c14a42bd81ce24e424c42b38c924092131c2f710c509561018f4484a302f404c424d8c7a18bc162424b8bb606f46c9418381f634d20bac17521ba087484a4175843e086c846415f85de4702082cbeb1022320c64c400f82de1c22003c93102ea3ca409a80071e36003c3df841f03ca3c5c02e81051e56052c21f8f251e4e0e8c2be816f0df904160ba8f29026a001c78d800f0f7e107c0f28f1703d63c542bd88d525621ee47948f170af617842cb8992801f001c78d81e51e2e05d4794824b049209147958f1f1e3215ec0b68308800f041479280c102ea3ca409a805d001e057c0c180071e5610e405b825504a2095c78b8f191e3e01d40c7926b064605b48fa8703085210bc35a8f231e4e061c0a68dd11e261f0478e4007820a3c940ba8f290c0a001c1588262800f041479281e1000e3c5a0c1c1051e4a05d4794818505623c841cf833b03063cac3d68948830714dc06084390fb5) (ReplayFast.packedGroup 6 0xd447c98cbe983b2fa45f385b30b3e39241a6819b0cd6234c349866f177209dc072872e8d5309e43544c178d3231525f3c69317cd30061a88cb097cf2f9c64485b31ad12f9e2d685b119352116322856710890c3e17c830e97b30d2c4044bd18cd613525decf7f01f12de6028805502cd2d8e33584d892870dd47c94551838215420cdc69b1286066c53ac66b107313246aa419b94ea252441c819a928719ac0cd8ae10d36250a44fc2df113d250e4a18a238cd633b24a1ca230d26347416f8942965314148d54aef840604c48314ae191a62b845f24a238d36288a54ec26d0041288e489819b144625242d586930986326a53ac5ab17cd288e334859f120f076c48345d5971234a42b84551826a167c2b885d50a9f153c2a884fe8123024472a4845893619023eec7dd0a9e2112510d1af1efd121e8d784868ac330cc2b049b389f21a2a4d3c017013921be49d843b13310f2643783c88ba3174404e83b09337399c006499988fa13ec4c4cb75019a13d2475c8eb0591258e3c3864092c30b7c21349518c8e19dc23e86409267012425348eb85020444065829e89ff03d4499419b9232168c2d689490cd623ac48c85b1033613fa475c9190b5a168c47589498d2635d24a2d04902c123ae48c85b10cd613fc09a8bdb128a076c333866b1d5e23ac4694945923216b44a286931a39251648c85b10cd613fc48c891309920b7c2d6869319d6250e49f8c2285c30b8416f8aee926703b4017492784e20cd248cc69b24e1155629384ef16e6204c1ee8df48337167c0ed8b630cce04d43c28e190b2e18d431e8555049a3d0c91a843912ca066c03481f90d8a0f12475c28102be23ac47cc0cb059123b659f8b668d5311dc07386a891d7201c6e0471f84f604246ca8ca70e6a037c38f48e78a26144428b8c7291c709b48188c8689ff1a4c27f42b38a060aca411cbe9153913fe64484ff19351ee64118b5510461ee45de482398020bf44118b6e91bb305c72548d7983a084a468c0e118251aae32386aa8c0f40d4303902e91830b6c16a8acc917b014c59043f187e222f41f783ed1ef122f689283f31ef50fc67be912f07e2449a0b2d1c302c922168e183b085970b2c00246ad83521ab2440c261070121f60fc887503e921de0fc81f5009a21d605f806c90d73cd40fe42a38fb60a8a220c271088121a605d809e800b001467046e7800a1b9a433c005195d122e002848a81e3001407846b7800a1ada430c00524a11b1600286c4829700140a54857800a25420bcc00502f111060028440859b00141664851800a3f7a0cac005032921360029004908b00144a4483f800a3eca41ec00517a120d60028ee490130014695445b800a116a403c0051d6516fe00285be86e700141b9427f800a09fa291c0050a451f760029178816f001405b445f800a117a017c005005d1e1e00291708567177415947798352157a3bbce291c891c7e39d88dd02c11c462ee8d8a87cb04c41f289a712c51bde3508bd88b9f0bbc1368336889f06a443442a9800a3c2213ec6870e3d098e2ec918a845f00140778fbe839b049408f8ea5180e3ae20c8c8c1022102c60948ec080bf047c761405d86761dda010c2f3066d007e07982630c7e3ce200ec0e30b9d001600286f711d5001600280210d421a5c4d9401384061c42002c99b00be017400e8013000a23ac00f8927099603f4389401f81622212002c00511d6007c2628191039a38dc40441cd8d2a38dc5208999131216a403084cb126506464a18695128901861aa854716510016153801f000a01841688e37098a373a030c88110ad007e47c869511d900164758005003e13142638a22803f1bdc3c388d1000a235c23b87dd003e018402f805d003a004c227892710ce042432e900b1d6a13440e680df01f208bc558841712c21de417d902b0e66064419d80391b2a09f4154444f803a004c2274787899a00142658a228b7713ec5104525819214921f0c4db07c1149626d813a86b718fc25342b78a4a201a157c7a3102d090e17c80970bba090a156c5a10a8e360a00fc8bd0d3e007c3c342ab81e60bdc79c81078c7e0a7a053c8831ddd007e45e80a7124e198c02f80610aa6276c1648275003e172435188ec803f167c002801f098a132c2e285c1020e0b6c4284107800a0b6c422884d107e02ce23b865b0a8e0d5453a40b18d2a21f2053c2ab01621704156886710ee029c2628106814f219c05980a708e20d6c48c42ad855a0b5445e42ad917a0aac3518e6a845f08bc00e801301f234947c242ab8b9202c645e80b1099e061401040b181620c6445e85bb000a0adc1558b79074e018402f805d1db20abc75b42ab800a018402f805d1a6a0ab415583a71d610ade45e80b1063216ec00282b710ea290443088348b770adc030886711f2238c18085bb16f2239c78382cf148220f215bc06110d6219c47c830116f219d432f82b711cd21ae00286750cbe198443582d510ed21ae2d2886b1a6a041a435cb79020f0e3c435401f80be041c72d801e918f220c08f8eb8917b22f434a88c69a7742042c1909e9a6b0bec030805f1f1a310615682ab20252de6030805f1f1a1eae5bc90c88def131c26781068db7151c2d0855c82a71e843d592610dee1be40a946c18db61b047854b1394d2455256ac27b04f22b52585c5d906ea141c6204b099bb6)))) (q (q (ReplayFast.packedGroup 6 0x177a083c92d1206132c40f810718d107360588d0f217d041e2e7881f120624b426582ef0a02041c0768649066e0cc4061824910c204440e081df12fe15040e688f10d3623da6d4cba5066d2dbe6d4811f1b7124b649684d693470ffc1a548e791ce2dba47ec9a311f913fe41f84fe820f041c2534e058a0e106a6f0c501233933fe1778cfe920737dc13589031b8237826d7ce3709a915e62be85792181240e7028dae910715f42bc8ede839b220c48180b1073e0732441c3a11105240e4818ef69c0b07b44ed84d49c0738dc6d24dfd874a42ea6fbc2ef066d343e6fe90332282343c89e4df5996a0a0c6d24deda1023d5410e90a48163047c0584de18636218a6eec41d26e1373e015801b01f1372e09e82a49b7b47542364c81847a475423845418a8220d42ef4bdf9512080c5ef4c698d82208a475c2ef0502199c47548e78d2a2daa12bc2570635144e473851318d23202647c6950d42320201ac0350066001a4d1cc8f134536be9808862903f0bbc8ed46c1903e1b026d5c12107423d626d4c11f1eb136964cb832e84df09bc1974da380ae01641524d25874a459a49dc69519811fce602806d01ea0a9213dc2ef1a4a14fc19b81ed0fe632d43e8863f0c7a0a0c103838904f624ec1a583ff1ccd349617784a50ad247042ef80831b41203e692880f1de5368625281c786ce071a0e8c18b05d607426cfc5d90f3533866708c7e9a0b1a846824d9b8bca178c68a492d925a0fde43182ef24190e661fb83989b27340434b8d1c973b1a845ce4d8b8c7a0d2a27fc4ff053d361e9318aba9b0b1a545dd4d838d2a2dba6b7c695170d35b634a8ba89ab3038c40dc3551c06206a4d1c9a3193534d62f19290873334046ab8517073134ae3508ce087ef3a0c1fb83989a4f1a546404d25874a0e747774ce18d2e326a667c6971ad12fd611e8532952f2a5c667801317e90a7614e829f00aa4632484d0c10afa45022b1c3550ac624224b7c057111200ac07c492d93b6198c1408dc105de078c47541c5925a07144b782a499af380c36d4c978d42361a47ec8fd192d24761a880e3075e247424c494d8cee2532658c141005d32be2f285eb175925362ed86451299225e33b894c835b225c0d64c3184ea3a125f7c4eb24dd071e0e3829e97cf05fc1f14be382261c4a5cbca2101f12e2e2618be896c704b40064ab9905e0e8477b49d781c603944eb4a47848e077200fc1c1003d153e4fb853d0a9e25ca12ecd6d04ba2ae21f1ca13030a291a0e3c63f038d09f633e827c803f0f8c2a2801e967b0b446d44aed8cf62cf22f4c2bb172d108623f85e887af0f5c93e43d588420f52186c5eb061922ee14088ba9017096c40547cd82de1f32511c16f1ebd23ce2e188f293ff013c6e549f9a2560e7489c496f80ae04f2437c74f02260a144fc483d8b7a39221f1c545107904064cc83e3020221ba134c26903e919be21c846c8cdb18fc240847f100e0a822f0c35506a62f8a2a8c8350a85143617b8f8886e702b418b436588220db213dc4ff100e0a920e3c28309fe0ddc41f41b7837a09b40fe41338a0a403c06683b080a71a6c02940ef84e61442029c0531225007e079801f1e72071c0db405380a613244898a2300a6130c1b2827b01de014c09a866b0d2619b41b9846117ca0bdc2828021082e204c12482710a1a02dc2938d41026634721b9c6930cda19bc0cd866b17ca1414010826d022a34742ef81091bc227f2077c91301de014c26183658cd633b40cd86930cd6234c68e8fab177103be13d813500a62f6c4ff91c70bc203bc1b2423184622bb213dc05316c609ec2a8827b16c6014c09a837317b515461b8855086e727fc8e385e10fb60a141b9466d83362ee213dc96f04f5188668485a31a2109ee349866b14ba33b4349819b1772244c07186930cda014c2618d690d2619ac68e8ab108ee1bb413d88ef0a92188213dc27b18450d961b2883e96c7237c489805309921a6c02989130986066c36bc693177233ac7d58d1c86c32e9c66b8fab1a11004600886d706c129d60cd8ba70b462eb24b7ca7500a519463288653171522de2f28d60915309dc5a841b1a37a2ac467c409b803206c404d45f7915222da288c5f703f50f3e1e7851112dd2b8e1038101053d298e61882fd17dd1cbe4a481bf03661cba4a4c2f711460a94077883e8e5f0bdc117883f053d0a8e14182a28b6706a40428f4c8b57039c397405397d216ac2d98053129106de0db878680a72fa4029824b14c523762ee879a8e3f21dc724405380a62f6a0eacc450a85014e2d980530b6249c446e85b30d262ce402985b312260754571866f097a1a4c17985011846347438f82fb06612b8e2d9819b0f6b1a4c5dc41d580a6298c46e80530b66244c571819b0cd61a4c4698bb914ba2b2465f80850f6a04ac0ea8a7394e6308a571c59f00a6298c2a6894294c716cc2d8927091d30b7c56e48dd826a15444ff91c7113f0dac14184fe84ab2b6c5318ae304aa2ce20eac50108fa24ec27a852711b9014e5118bdb17ce227c6578b63038219ac2cf8e4911d217648d3805300360d040108b2109aa3d6c0ea91c2995f2f9c44f81c10b3e23a42ec8e49234e0bbc152805701f1329e09580810761014e693890b00a6403a639c0fb000d30762c4872e913f2fa460e81a717ce1534335859f0b66234c349889f069a) (ReplayFast.packedGroup 6 0x73438384c51c6e1d3c15982fc8133073404c829f050a1c1c2628be281331c3c3838a4112de073438384c50e9e057c18a8363039a1c1c2ae85031c6e13143a7870f02be0c545b7853f08ca0cbc520874f02be1ae4456854505de0c7c3398099002e006c15482990c7e04f457184f08533356447a413d903a2fcc5ac40998c9204f407c8099053203448d7851d0c81157638381cd1c6e13143a78a4101be057c387831505fb0bf42ae45e18cee26ca2aec31506c50bf619788ad0bee0bbc3b085470aba2d3c1aa85e116e20bf461547618f521bb470b891e8e1f0734265870782be2f922dac7cb0e25147618a842d1b9a14740a886b88a8b0bbc05843f787ee4472152c22f054a0e8c1fbc11f20710f9605481dc86c71ee4197c8370252047c75b401f8c92071c44e80bf0152007a177c5f70b4a22b2152c3a3223908ce5e9811f1022408c81f8a95207108be81e811f22410736464815f845e0bbc0e682a502be004c261886f04650b8e11e833084670cdc0f58712845f0bbc0e689310026192411981b303720a641fb82e301d2105c0108d99045e130c18881df03da07ac08880b708be0b24409862d078a0d8c2938b29183e470c7ad42e385de0fdc2a288bb00460734498823305320a741978311016e03441718b730a06004c22f869d038236a40d380df098620fc1f28707082a0d342da470785de22ec01180130622117c21d854287cb066c34d869319da06c461983e485c70bbc19b82330382151417781cd07ee0a6414e832f002622ec17180230622117c38345458a8a0732383c1ed03d60f12197c32f03be0b0a2dac8ef0b6a33b434a8d43135a35aa2dacce91a7e26b46b345458992004a119c1cd05de004c3248cb50fa218e4319863d099220f45de80690a8a0bbc3e880130ec228620e6c01305de0734119829e839b004c0e6851f8d3a3552173c2030bd60b9a287c5e3116d14361dc83b703f513fe72084f0839b07346fb445b86ae33a21f2cd75158635a21e7cbb90d2e2e7a0e6c89f03990d8e1b1845b078902c60588ef7023a40ca0e6c2ef0b6a07345fa833087130f3c69c850f1a290a8e1e78d4e839b0a8c0f682ef036606fc1c4850d09fe16d426980130e1e201c06680d1037207043b281df03d608a44c091810a3e13dc0e681df03d60cc417d831f07ca220c094857887cb0f3c60c8ce3175e34e41f28a548b6b2354009450d854606fc01580f9002612162668d54855733dc38387d90a1e347a151ccb5002608ce31981711aa9071e602806d00920a9200fc9590471004e0098cff003d01661ce9044803f0bbc19b801305de0a9402488748027016417786490546004c6e085b5003e36642828021082e0c440e386791ff202ec11880b7106a14a440941c7882e0c440108d9902be03a46e082ef0c922ca43ee8233126202dc29485411025007e00982a31d3e370426c881f13b5004e15180130042105c12480591b320bbc3978931003e00ac24280b7238e0f442948990803f0a8c0098021082e092402c84bd1b320bbc39789310056121405b83d10a52204c25d883510c218bc1be8df880270e2400982a305de1cbc0dc826d005a14340e34013802629041518013003e1362009c0131bed071e70184d8810713046aa40138106004c0e3805903da365c26c41c785460164177850901e60aac14f8da3038e0e041a0826b04e20a1411882cd02c90d2e1a983551519004e15188a30c660bbc02c80830a1a252415284d90cea09c41358e370b3e18f431f80df09ba02dc25d843b06960d344538d2b1a4e004a453c8a70d422a5c34a8d4a952f325c4cf881b152d229e0098ccf114e206c6c040139a8e31ac6068aab00263542151cdf707ee0a8c02c84bd0cd20a046e082ef053a077c1644b6f901e218e6d58b6e8a8b1514431467b8cf619dc33c800d1cda377237bc6f717b931963508c0e94330bbc6fa49fd9a4a3c3a151c05905de0a8c6e082810cd2355426086bb93b60a7435d42a38546355402c8661103e19d2151cd5500b2130417782a5027a00541518e0304d609c405b8981847a218a496c4dd18c923c6252904284f723c41d0827a91e345141d28efa820f041c4788117069d1bc650c86f1000d240e1d283a11fc50d3e1a78ea891e3048c08e83a11f3122d60158382913f4c0420b45459b824c0202cc0590a8a008444f8dc103da276a44fc059107b105c3f9d3010041151602c8021082e135474f9300838f151407981c68b9f102445a454f8a6a150a13dc39d1dfd016648182ef00b224c43f9405992060bbc2e7892d0a0201646e08cb5054a020c31c828301ea27f427f827b06ce227c2ef427b80b220f40f9826b11e24e0449685cf00b2370404182ef12060a9407a8cb5050613fc498883d03e609ac13d88f1130214040fc84cb0c7a18cc2ce85cb0a9e39a42a1498187ba02da47bc69b0d260b645dc48f180b2240c65a82ef0b9e0a9407a863f1b82020c1418d8b09fd09ee41e8059125a240c2808cb50c7227f40fc85cf04f520f6481892d00b2132c1778dc1107a23c41978253063523c60f38c68907b24b402c8cb50c72173c1418dc101060bbc32483370662091c4c0883d0a8123ae6c28bb686d737f476b41079eb20e846dc40599206041c2e7892d00b20daa41fc1db11d50dae28082ef094a057c14f80830c7220fc6d089fd06d6)) (q (ReplayFast.packedGroup 6 0xa8433b801f0e0e198c14081b3020229040af825d03ae07646e785570c820c5c0c882c68367007c331828102be47044fd8689036606fc4ed81e3053a0b24766823506910b9e32b86551a0d0706324801f050220842418677238227ec34481b30382121c6fd8b74854b007c33482a10cee0a0432488430202046400f429d89160dcc765429b803e0a0412e82c905360a72150c81d0541046614091c113f619f434481b3038206fc08c42a18e1e007c38382a1053f198c52082810c921f6c6e791970aae190433e829f0fa10a8600f828102be47044fd867d0d1206cc0e081bf0e0e1a7433189db03c60b143d8837302320c5c05a846d016a153c268429f8cc60a0435d429983c619d2142c45b1979094612886a30d4a351a128cc490d423152080c1011122266207ac64901ea03b41284283a35e23b213dc43f0a85097614088a305020b140af89fb23c20b246f981f284a31a2433e868704a2155c0178641093e407208cc66d000a3b348d7811884a31a1c1b388911c0a09443a24259974e169c5d1423389922fa2117cc011911073668f8109177506e642f91948233192436282a0822740ec1b140b3809a01b200fc2a5003d02665e081250531007e0af801f0057375c34a86a31851007e36681cd02be007c17a82f70d121a1c04c829b038206fc11780b303720df41c1802b0682131413d83150226046496182b1083106e60af86cd0132070411781cd0166131413d8315037208cc0608c048467057c18a80990d9a070411781cd17ca131413d8115065d08be04c81c10d9a07340af84cb016717d45ed8315016502660e6801f05ea0bdc34387071482026411782a10c660a0c14284cb0cea0df411992c3009a11cc42891948467057c366870714820734262822f0542132c13d8315050a044c08c422f839a1c1c04c8a41003e0bdc0eac4cb12dd02660e68707098a2904366815f003e0bd417b86890cfa192411782a10c7e18cc33a88d70b3e0a7c0f481f125860a84142811303aa09ec2fa83150466030412c809904ba2f040718299823e3e5a12cc2a1050a044c0ea827b04ea0c5414c820704b109762fa8561224640fc08d8fe084b317d412c8c2d10c20cac12e4233822609ec18a8143185a0d6c6388b4d04650a6618a82e705320d6a14fc22f05420a140e68707098a007c089815f0d9a290434481d504f60c5408c422f839a1c1c262801f05ea0bdc344868709960a7c9618b53045e0bfa14fc15f062a1b340e68707098a2904265829e8133283c04c89f086b727cc04c8a1286570d5434a8a3085ff01242a180f900da03444c48c4485df35741c78d08853f09ec3a7832e84f722b42fb82ef07ba01843b0422f883a150c6e78e4a83ab0d6c15041c7838e0c141808bbe838f2d0417f8b56837309ec15441278d121a1c20e841b01822182079cdef083502ce445855c81330b545e0405f94ce04a402f401f81320734282801f0e5e009400a80791099007e0af81cd0a3a073404c8649103e290409385e1003e30f414f85df07b60d94159401f81321b340e6881f098a049c24486490bc200ac0898a41003600b40af831501be03cc059801f07ca19d40dc862f0bbe20dc2fa822f07ee07541d188fc803f057c366881f14820734262812701be026407980b3091200ac0898677062a071c81381b90c66007c19740b3915a17dc3dc85a50165071e0af86cd103e29040e684c50c92049c2f080df013203cc2cf80b30056122408984db0672006c01685f5062a14dc10985df07d60f6c4868159065e07c423981ef07ee108c0ea81c706560f4c380876f2326047c5e941c7a06e406440885cd064229f2059c495186202ca093c1cd103e290401580990a0a071c61e829f02ca18e47c285df080a104415941198232049a41bc4091345071e04c81cd103e20dc0af83150a0a13140e386cd1482037c07988a3034e12540158113065d20de0e680990a0a207c26281c701e600ac0898a410d9a057c18a82750c6619d42cf832f01670f7445685f70ec202cc3dc481f8d9a17d40af8bdb14d22f6c445831503ab448c08f892d207d071e0e3882f03a912561ee88ad0f720d5424a43e586c621f41f281c68d9b057c366481d839a057c406c4c517c9201e828811f22811f7634a83988fb302d418c47cb9d02355a304c3990546178c34a8d3c8ac318244c289a885cf339466f8ceb17f22a642a482e684bb452487591432216430c2e6858304ba3162159c63f1b150aa615482b322a1125645683dd0bee1d8423b85470ac2125213dc1ef04f51d863b0880c8f33006c016807f10ce4dc23b0c799060a2d145e146cd9c6e2f9235ccd1d1b363462304cceb122a339a1c4ccaf17550a8e1c482a28b6b030c139455d8b96041458945458d2a305a28ec4cf17c911967c78ce887bb20745ac82ff06022d0a1b1c1fd148e07e217ec42109f62dd41ee860881330264152c1cd099e1c1a0e2c67509a5026604c81c700ce1c3c6e581b90132071c0af80670e1e372c0f781c1018202ac5bb80a9038a2f9471b86750c660a7c6e7888905490ace1ce914685530e8c1cf9144854b17f415287b911fa448c08f903e854b0a9417786cd13f2047c02c41c58eca0f4209ec5010a8502660e68099002a008c2da80f9099602640af8bdb118a05fc40140998e1e026461e80df204e18e40e2815f062a) (q (ReplayFast.packedGroup 6 0x311a1b0c50b06c205821f3c50b082237a21b0cfcd1bb10a4656d8291182629da1adc62d125d0c2612e832b0a160c2404b85dd05e638cc643430991be0c243e78291237d0c2634986710ca60c2453843538bde2c0c0be432b8cd63554195826d00420972195c35b0ab2177c12e82f306561aac7a983531cd200348ea82cc86a7204c1a9899a86b71324195434988fa0d221a9c23d1b7a204a1a5c58321910c260d4861882a7054c6ce42d980aa1e9407b429f84f222a212cd0091c4508ce0cd8258803b244c1198dc1003a0a6e16f88de803b00741a9415f96023dcc088401d803a08cc023866b02be132414f415f803a08cc6e080a111be1a4c34d8cdd237e16cc52e401d853608cc0cd8dc1003a09b4261815f0b8630520afc64f02bd0076184801c853708cc0cd8dc1008e19ac14d829f85e209b43ab8931053e21ac0f9429f84da0ca4036823900323f3a14dc01d008e0df407d869309c63ef47e9829b03520d2c542401d8d262c1c57e801d13c508ce00f829f05b20d4c2d8823285b30b6402383e706b61a6c1b043e7853e0b641eec5ad0dae16b470342d985b20d4e023891885b30a7c2d88b8a853f011c14f84bd003e0b6434d8de70ca240241ee42d9853e1a6c00f83e705b23d1c33887cf0f461ca41fb8817080a13241a9440596f62cf451243f794ae2cf45d843e7803e381a1a9c35317d10f9600f88de86131a6c3498ceb197e2974564835706110a7e00f8257053d0b6616c88e887bb29345918b3d174d0a7e023801f06560a7a13ec68904f90f569098bca8333007c0cc43d3856a0d0a1e6c33d07a901862d7806086e705a4381429f8d260a7c66d4365902e14b46b8435b8d362c8a1a4cd990a0a155405b432b8d363d1c0af40a18fe23804050809f0b760ada184c0e711990bde6d683ca853f293c14f8b26859b0bdc17f42558d36162211ac47708e9011e5ed804704aa171c11a8283850608ea11ac047046a0bcc12a801f0cd60b34188830904e21f5c6aa830d816e0bfc22f88130a4e0bda184c02104690b3620b8234858b29cc3e54235846a244a125c5e714b108d602384c9058908c623e84fb04622542023c66b1aaa08d41668509008e3664125827104d60bfc7e680b70aaa0bde8e189a702650b36023826d04aa0bd43358235008e0954138826b1aaa366405b82ff05ee14a44098435059a25948e142ff8a0a0bcc2e842f78c9e19ac349869b15c223bc676882319ba35d468e8c2306a236da173cf7f190508d612a82e704690bd633385bd120d0b9e2de81db0e3d08d63358d55046a0b1612a801f00a619ac34d8ae119da162416f829a856f14042a184bd188909be33e826e808f095402385bd18290a0e963856f036a3f3c1264047804219ac6aa8047046b007c02984bd0c9e1a6c3498a5d1672308c16f88d0808f011c489415b9ee638fa023c021008d04ce28281331109011e023810d8d0e0cda06ec6691522043415b40478cd6135412a82830ae608d400f80fb01ba36ec42b82c5008e07cc0ad8712858b0a0c2b982550aea18f43178235003e03ec06e80531b76215c02d806300ce07a416282c906221f0c29483370d12150c221866b0d261a6c676882319ba247452e4235850619ac2b9862f09f20d2411a82b709a9037690880dc8507008464f8bd10fe2390c02982830ad2084c17342838bea1fc400f8bfd234e390c335821315220f9c349869b11de46fc66e8589050635041e68bc7043e3d3a173c175237d0b4e1798896858f09b464f42a58cd61a6c4698ced0b120a6a12ac01f04aa095e16c869b11d1095612a869b0f6909563358d5504ba141432282550bb60a945ed83e7233a003412b826d02590a96152825580a6007c329867104ba2f6c17985050f9e1a6c39d82550e761ca46d380df02c204ac7b292dd0ed635ec1018ac8854b097417c894c853f039c14dc617180619c2125c26d0496176c17886451bc217841f385f516c50a0e07d8589000d0976029801f0d363d1c335869311a629745dc82d30ce21f3c3948b3c8463081c27f41d58ec21ee40e5c38f0bed06fe66f8cc5071e31b20d9ca8f071e2a0a00ec01d0c2a1dda0afc6930d3633ac3bb8cdc82534b0c09341018cba0402028c051046104663508d4882031bd473140f58a02401a076caa1010a329200fc6cd003d03a63028220803f1c1c00f815f17d5007e38380ed05ee007c140866316661f4407481b281db007c08c80ed02521c1c34e84d081db1c1c33182810b22290408080ed16ce075c07a825d0fa104660948707003e198c08091c10d0e1a2434e8cf302321342094c707003e1644331828110ca2904080815f0c92140c26786750b3e132c2fa81bf01be0a7c0ea829b0cee079c0f481e3172e1f44027868708360f1c0e588fd0612139409482dc8397072c48f881b11e9072e0e5828318ae314c62882e706190a0e2a286a31ad106fe38386630cea0a045208649238227ec33e81e3050606fa150c78f07150a7624583db0e1a3da40ac882d1b610a668958ab913f1040608082f702be007c1408b330fa203a43838beb037d09760f189da8383029403641bf8cc606ce33a81e316cd0406150801f0502057c383866302020a940e0829b03b206cc14c87d083671a2418b88b31415040600f87070cc629041508677050219240d9810104ba06fc5cb425d8c92) (ReplayFast.packedGroup 6 0x200c07b80e1004a09b41ee81a706562692012c079002a009403d85210392115a0a9c48900be1f24090c153099e048400f87c10996131420a41539192048602f80af015a02940118015003e38dc34e806d02a6366426284cb01ee20ac3f182c7015a02bc2fc813502fa048447e881b0ac104867d181211d5905f609a898f104e22942d88ada82a70b1c02f80ad015e38dc2fc869d014a11c400a8025003e15640e48153136e25f442e899d106623ec4d584510bc606a4851415380be1a5434b8970812b190c04a405f892e017c00f8489069e054c0108417058e096c17d82f30a0a234c8e583b1035209e40be829501be403c0b080810256089c3c582e882fb1cb4393813724c2089c653817c82a7125c163834f003e1224469836711a6472c0d488ef02a60ec414a82030e5a1c9c09b86e324c2088473f87bd0c1e1a346bf43b1876230920a9c8d3239606a4477854902a6157c1d8c69518410d9e2c2869501c2297a1a7c05f092e1564321834f012b14141d88094869f125c163805f0996007c23a84cb13b6167c262869d1c6e007c1a7836715b6206c1e5c3cb15e90d9e1a78367084211f424a8c771036346223ec6950a5a151c2af8a01183635645ee442183522b6c40d855507971a54579436786ce2a2c5628e2d15450d9e34a89cf150e3564560434f918624440d4834f0abe151c66f869519c50d3e5ea8bf7071e2fc202fc05f058e125a02fc05f1aa903ae0ed801f093e2e2449481f880bf017c71b869d13b60d3c2cf801f189e360407584990efe1b741b2881707961a5c55440eb81d60d542a4854719150d3e00f8c4f01ca36020b2c2891aa50496481834e81d7313c6c083550dee157c2aa81a91eb9017e24b85590c8e355471b86630982017c075847d09f20f5416985df04da0432075c05f092e3554260866313b6156407582f3066e09b40f385df09fe0b2431c86aa81d7017c6aa8e370b6617d4260866306c2276c34e8647003e156407581f103d204b431d84ab024a163456341258a5e1814092811f1f3d03ae26085590cc61a7471b8647003e13ec2e68111180e46bc29c405f9aaa130433183611c6e191c2ac850700be11f414e83d509f1017e28384971aaa198c260836113b61a7402f82f3127205944a9806d066e09b40f38367180e18643ee80eb154d017e24b8d551c6e16cc2fa84c10cc60d844ed8647003e156421085570c9a07c429c8c070c320a8c1cc805f0bc6325a29cc7130322049429c464d8ab238dc33184c106c2007c21085570a0e17d418889db0c8e04b408683370322193438984a51efe27fc07b464d8cc6412c0f48127009a2cfc01745b39aaa16cc24b463b822246bc0c8442793b60cd40f384268c3314bc18f46058a260a8c1cc838f0d2a34122e8cc0d0d2a303a2e6c52f08d20c7c431851289f71cc4503834982221c4a118c4fb069208c22d9c9db0b66079c19a45b38982109a293c69518c910862c6842089ff142422ed1ef180e0582213cf871c7d0256262866313b638dc3218021082e24e413681e703e2110409982cd08ba0254409843b12fe2ca41f38411084e12ac5ec82c8884f190c08891af060d0ec633b802105e609b41358541201a11021a4c63b0956412427f4153959635f452f8b3b02a63092078c021082e24e4136826b1ffa13241a481330b2220d444e88131e8603c453481050b9627f487e8bdf192903c633381db0b3a18ec8ba80f1082225520b2c481093612740b240eb92721a7403684c10a5e276c2cf8e37003e096c0f3836701d6301c8e183b1063e020415184270a8e149a1b3c2f30982198c2108809128a0b2214ec47d12a60a7427f836719610596002809502c91396010826b09ca11022d8c5470ef11646010893904d60d2416644158b221a542e882db082916462d885cd0b2216cc03086191621174630285d1071e309a20ac6050ba20e3c57943e78cc6190c1edc63b0c7e23b214ec5bb08fa13ec4a980eb005e0f6c14e88b909ea0f9c41684148c0b2c3416d8c38892f2f945f584968b9b30a416d8af4892f2f94331801f0b9a232426786750f82167c30284970d2a186457a80611621186616d80e5185230ec1aa861588ee317c36d44978a8e239416d80e5184e30e41aa8477092d18162c886950ba3316c16d8b2a8b9b2f9446484cb123d16ce61a82db160d16c659c82db18cd164659782db18b9127e14480cb093d15be79b8b3682a706a40a9455d966e1684596452d95763444646852d1655155654581a915e914b60d485628a4f06a437e44f989f613e228ec5c30cb113e623e84fe87ef1a4c1fb44e58a0a155429384831026117c26a449f83b6386a24ac56317c21aa450d448b80aa0722244c01f053511d6271845b8d2a1622202c87703f221f4024895484d3076413443f785be2172121c1f103de090a0afc1db0cce057a013c015004e0e0c80e43dd80fa2c121b0c029050e075c5b3432b8a92157a184c7290e760d4a157ca2b0531095e00f80979226025c2d88be9098613241ee409784ae025a148d20d0661025e12e832b0612191c14880970bba244c5768de085230c24323825d0656142c179855912261324148834d06ce12f4444864d201e0584338841102561f3c59482af028d0a46184825d06560bcc1b08309122612f432680df0ce21f3c3d187290522367434d87470d26))))) (q (q (q (ReplayFast.packedGroup 6 0x6d402a80dd0222025419680d72092301c03e805f09aa191c2808955166a058439884110b0e08c62228a5a80ab0b1c333836103b607cc0e4801700aa0d220dac0dd00fa017c11881b504e207c4082806d002e01240888fdb03eb045c81941b5846206d4163805f066e22742e581051e5a42fc0fa91070dd2030438c91412272439c23585830c16361c9394231836a017c15382310882172c082841f217e07e411490e700ea47b495891fd02d605a4819904920e908c62e581fa836b0c4418e805f0e8608c444e81e503d207840828f81036a441c819909d02d60f7a118c7430b960414058422d83e604440afc029002e072206ec09500fa057c06e4221885e42f206ec33504d60cc426a8757124e017c2e58105036a037460281e51d96101206ec05f224209ac18e82a701ba0b0c0fc90bf209208b483a810321cd06d620f85fd0862450206ec19d21ce01d477b81df213a00dc0b6935b02460abc7ed409589ae01f616386630c8638dc21383611f9e17d4335807d012a132c07d89db063a017c06e904b03e207bc0f483e707aa06d47e58fad1f7a001c0a88514836b221c0be82dc81bb198c3218e370c7619ac06e807c82fb162427185e70f7d037604a84cb015b03ec389407d8cc638dc32180ad07ce01f431d82c70cc638dc2fa89db09a2142449c815306c2190c02f817d0a5e0c7c15185130732299c2f385e3044101f605686630c8638dc31d85f509a208c429789db00be01f40f8831f0c12299a03ec0ad07ce13444ed80dd066e1a240a980ab00f9054e03683bb126501f621383370d1204344ed904b015a198c3218e370c760b24144836109a208c41f383110b3e02dc03380c1101216fc0a9807d0565037633186431c6e18ec16481f30d1e1c4a056c9db03ce008433186431c6e109c15c89db03ce07a43a184d106c20cdc34480ad0036163416540ad8aae190424e871280fb0d34467836906ca1e843c682c5192e1a84654899f070d017e00f807d01ba017c4dc824080fb01f406e805f0b2a02bc05685fa80fb007c06e807b00be01f411d89b9036a10847f28d9907ee01f403d829a85df26e46aa41b581ba02bc02f89b9026a02b401180150bfe06d406e805f00fa08ec177863f13720f3402f89b909aa037405782ef0c7e0d3a177c0dd015e017c4dc8135015a008c00a85ff05de06d607e80f7108636644ca81b50a5e135c2e3830715790bbe02f89b901ba01f411d82ef0c620e441e6c5c7079a13246cc8dbb09290f3605680a5015e20ac09a807f00f614cc27b81b5209e046c7f5439180be26e426a80dd015e0bbc318834f80f601fc02f89b909ae243429a80a50a7a1404236854285df017c06e80af015a17fc4dc813500462d9c17785c7069e13246cc87e31fda0fdc534434f815e14cc26983078b8e0e6c09a80af014a01fc03e853d10860dc423781b5078a45a48af916521f645640f2843307990bbe06e805f1372135c26a80a5015e14f4421850108da153a02fc0dd00be26344c140dd803e037214dca690bea472c52d83b111de2bbc257428385f60032134c64506f1094612a8a2e837b1a5c52e41b592c20aaa06ec1b504d2131406e81bd153a2f920dec1bd036a203413441bd836a09a426280dd00be06f414d869b04a106f60de809a84a306d427c8268837b06f441d85db04a109a606e830704d20d3c626426984d206f42e3828284d3176c0de825191c6075c11d826d1f9e0cd20b2c66902c9085663e838f1a8906d606e825105de133c1c881bd0b8e06d4134821517c90e4612882ef099e017c1c8409b8bb60bc4136823b0eae24c404d8fce85df0bbc06e845713720b8617086951d750b86170856e88af176c0de823b258e238a177c2ef058e03721c8c4570535085610a823a85370e446b3425184a20a6c4dc8c4c84a30a6c02f825089f7314416d8b1e8537147c06e826d060e06f411d8a1109ad037614d80dc87230b7c59140dd81ba0e444dc8be487230374177c05f0a8a0e4206ec42105de037427f4131927632f206ec4fb05ea12f407d84c5145e037453485f524223ee42578a5b02620ec227fc42109f20bba27dc4c5004224e425e826b0882139429482cd106a204a27cc4c509f503c61798417137213e204ac0f1012a1352177c42105de13fc23ec5c7099211f424a802112721d6c135830c88fb171c322847c892b1a7451780fb0b8e0dbc24a8acb14be33040428007258621a470981fc892b1a7468986951a362cdc6b98ce9184212546bc436f88c217641b78791231513fe177869d00be359c34e805f08af1a5422b44fb80be1aca27cc59114d220046cf42ef85de10564dc82f5082a1a5464e8d1f071e35da20acc991a360e3c6b942ef80be0bbc5918695164d0bbe02f841500be38dc1778497991234341c78d6085df1a541778c84892b238423b854b121d10566b38695082903c626580f088fb199c47981db0a9a16545a588ec88af10545934421869e355220ac2df1ad50f7659182db18a90e4659382db18ad0de6285839086d31a5c34a8c7f1a9a0e3c680436786d20de4404434f80be26e4467432b8bce3592183c05f119d0ba64288418853b301c161429586aa29ea079c0f308d108861c78d1882fb1424169829d0bbd054e2c7879a824312cc183405f8912156400f805f002a008c09a812110b2090445581531b32) (ReplayFast.packedGroup 6 0x3d602f8279098a363463a40f18b8a19d206ec20310e617ba06cc015038102862c1843123e9026e0b38163019a24a204ac3e303022f9c625407f80f201fc20c407d9de23bd426f8ec680d706a43d9404b8c8a012a034c39d1195017695087a7042e0fac7a4405b990a1a546444055862a07542164051802e22d2025c5d908cd01062c680f7101223e200ec4390bf90016464800380be000c002801d0736171c17784c9008211f40cd804b00a207ac01080fb0459014641d80468097017c85f8645054e07ec0fc8ef70452439c8f6922d0d7e2d947c08ba500a20bcc1bc4041953a29bc04d401d800626e426a801d000614dc02d819b000a017c17a804b00ba010444e8c0503d63e0406086e9031203644fc88fc8083017c002805b0336000c00e850108ae0bd4025805d217e070c15381fb1dee08a487391ed245a1afc020859101423e045b280d905320652020c6450bb201044a1404b8a02012c0238055105e0dd444e826280bb193c0cd89b900be069c0e1856b032a037c33887cf0e520a5c57040558c8a07cc02385d913ee010659a824c803b007400140058006075c0ed804103ca07a40f0805500d220ec023800500ba008404d8494800b20ec02389b900be13241b8878718c6001435b807d019a374a02ac1e903c207940ed89b9113a0c4c0ce84d5062626e402f80dd0bea29a487482dd23923f0a020c00313721914020806b0b8e06dc02a80fb04fa134c272893106f20b32035c00313721354001805b03360104035809481bb011c1ba8f3e812b301c058406b80be26e40ed84d703b2078c0238c0706ea20d42fa880f11fa299a02dc415000501060ec80031372017c02085c7036e016c035819b1fb6134c04a875b12720c3204ac05f1372171c0cd84d303b2221c1b7804703be065c709846a80d711f402ec9b909a5016e001804100ab26e441c4041800626e426a81d70006007407a85010082012c0e181df000a202442282bf0669012e4b980468083000c00e845703b603c4001801d0a02115c0ce81db03ae26e402f8041066a0ae415f804b03fa070c42280048097140432281e312e60284025856506f6258a025c05b000901060f381df161602842fa8a691df2450484f8f8321d20e9c10e8a88803b26e426b400380be01541cd869d012a06d40e9800301be03ec13e829d153a1394010850512720b34188845d0266110422f8e71009e204c8f98029018a0a2424f827f08760724164864b06b6104400e81f1008229a40cd909d217e01748954041a182450484f9135225a43a42bc833d008a063a00ec3c50b3e04f434986710f9e1da453381b10ac1000e0e981b5012a015434e805f000601ac00e831108be02dc0c1826d03d607c4196804b09ca1414409845d02c2415413f843b2386324c2cb80c5008229a40cd81f5163901068608fdd2282427c89a912d21d215e4020833d031d012e00e8055012a06d40e980030622117c03580b7030609b434e805f047607c412d806b016e107c031839b00be0a9c5178dc71f8237947ed80dd031609442bb86670686261c7e3827f03fe012c7e1851b1fb109467e083b91fa6156c2be8d5e8307107c29b869d0736017c01081830477066c116c2551639060e18e805f054e28bc7e08fcb1fae060c10b825f0e421c9495886d915fe0e5c7de81ef1fb5060e02f8fcb1f820c7496180070476017c15381ef02073ef41758afe803b000c0e981b500aa1a7418e84170eae007412882c32092040c3c48ff0803b01a43ab82c3022200a40e483248007074c0da809500aa1a741168003065a0074272850508ba1c4a00ec055012a06d40e9822d0006110420f832d04da0c4422f85370d3a0e6c02f8183033609547508fd71fb607b47de801d07d6280a0c1c41f0736017c5178ea10306017c82481110eca3eb47de807302d24d62001c055012a06d40e9822d0622117c29b805f0a3a008423a8ea11fae3f041cd850d1fa600e400184231fba0d1479d83ed1fa908b634e831d082e0b0c824822d04ce0944081c05f054e3f047e88fad02063f1a133c7571fe200a41438748845b1d5c11682c283a706d404a80550d3a017c0ed81d301f633f413e84e50042141420b919703ca117415c82bf026639c48d78641023b364408e8dde83a7076429b869d07360c7402f81d300d607940f4802108be02dc20f825104773f2c7eb8fdb0c220e5c133877483a7074c3a1871283a7074c0cd841700be0a920e9c757082e249c0ec869d00be28bc750833503ce077c7ed8fbd006e14dc1cd845f08823f5c20f83ad068a1b1c1f586d9013e1164003860307de3f7421e8fd4836b02542648054831344248609141031244ea09eca6914cd037631883da80fb17d429782ab00f9025628f805480fb29a489f4055836a076c02a807d04e207c40368017022212ac70c407d80aa03740da866706c20254163820d03b601f419b8689027a386c2a984d50042074c0a98f2c83a70a2403380c1056e202407b82fc827b0cdc3448021113a0b1c333836103b6017c15390490222301c2c3801701ae01b40e480c1182a150c2cf84d5188a255426d890d069a0f1c09e8ded1ec236fc0e991ed0dfe489c4b3413d939e27244e887f91399015606e81b50cce025416381db062201f402a832d088208ec70d84ab0c56090426a85410279090621f859c8477)) (q (ReplayFast.packedGroup 6 0x400b806d078642fc00f8033216e3f040f590810ab6013c1948dd9107621b2027c01700da0f0c79c87d50b3614140e2404380e6378c41890af214a0914115820e8073000401990b720ae3f0497d90bd00720efc85d811100830e6c0a784a912b61d7493f86b50ee625745114039a5f642f47e080010066415c0a78c05113a007c8408f5502ba00e485f81f1215e0ccc3648221041100e684092fb216e156c08880430952088419d839f0146275c193403387760ee4026887d03d63cb2017c0091dae000402480cb003e01b43e289288013018c07c822102463f044d080cb022212a400f81b7216e1fa401c83b50145000605280010c66015c7aa80b91dae00240a6812304523f04140804f0081002600080571eaa02e476b802f2176002485e842502de019435a8767214a068c01980d50152048c1148fc10502013c107808f01ed019602b8f55006602ec85780b9001242f401790bb0002288c19190b5057608a202bc009217a00bc85d853b084a0194038808a80770fcc63087b6806702e44d04009810e00ec00080b91eaa048401990b7005e42ec05c8f550076000400480cf0f6e1b2408580570bd2081c622900b0a4a415a02bc0bf215e00ec00080090c7a18cc70e8e1f216a0cd41918a090322056c805810913cd00ee01990b7005e42ec01d9057010e02e47aa803f07e6108c457403b810e053401990b7000200240678065005e42ec05f80b9215e3d5401f83f30f6e01a436786d10da61ad439186d902e643040cb90b50646061c1328449006100ce0008009019e00bc85d80891dae02fc05c90af1eaa01c4211812f00ae00cc7e0815d007601a49c1405781123b5c05c8f55025e0ee405f80090002019409c85e900ad04e685790b5066a2812097c001029a04860a8820720ad033e0b6816b216a17a4805408980c6021e00480010c7a18cc70e8e1f03222682034c0010c6618fc0548e1d042e086c0434009811201a485b80b91eaa00fc01790bb07e612a44ad875927524aac0044089895201a485b802f21761b7c76b408787a64292034c4b700af402c00081171f8200ce00f80cf036d002605c8f550f763f040448087029a054426d87ad20ad0006004802f217604847aa812f017e42bc01990b707e600fc00083c3217e184403487730ee249fc9d492ab12b6021c254813e800300bc85d80bf215e019400090c10c1603d2000c02f2176108c1f9806500024b2c62285370952114c8c2895a800300bc85d83f30846019426d805720ae13ac85c896d0952000202bc03f005e42ec1f988ae806704bc0908f5500e200bc85d8423001201341dc803307d60fbc85c83410272070c1bf84db20ae12940b48fc12436259a019c12f077202fc85781211eaa00bc85d842300ca00cc84088250da61b640b984552182184402b90be806704bc0908f550012019470e8e1f034a000601790bb084601947378c450a6e136c2298771244e4ea4955808708521eec00090b91f8213ac0198c0720ae31e409d41a58772013425a84b10c82159c3b684c1104504be07c8008810f1eec0448429010d048600480b901f308fc76b4009801200bc85d853b2179002685e80091eaa01c401790bb084a0194045c0ab0f9a1dbc22983eb07de0fcc09090b8801342f4032802f217602ec8578009217201dc04590c10c161faa045d0bd217205bc05c8ed7005e42ec045812e801305bc05d90af005e42ec2128065015638740048453072e32841f590bf218208b4852870b034a49fc07c422d90f612fc46c858b0f310696055833b024338e485b40f980ca00bc85d80bb215e328486080b91dae1cdc045c5770dd1002605c802f2176109403287730ede49fc3e682090012268482b839309524122043cfc1006642e2032c39b005e42ec1b580bf0172108c1ce83a3215e3d5485b90bf00e2019436492ab25de1f3411d4057817e42bc01790bb084602e47aa807100ca1b243a590b500ae3d0c85e405782de015a032c04d010e0fac1f790b9068201941bf84a51f81021e41281ef2101015e01790bb0846015a032c22d010e15ac840405781723d5403880bf215e07bc840803d043e1c24364808b070a0ccc1f58fc1029a23c2019c14d02a2415c0668dd0805f030476b80bd1eaa00cc03880a51c3a387c4d0812304523f0460380cb095212dc11090bd02de03e403286bf0d86487c3a5870b01460e4c85a90a5216e0ce409081a500ae00ba07cc0c11dae26840918fc1180e12e406582291c3a387c1cd87e900ae12945a380f90b9e34a211fc9a1024612dc6038fc0847705a40b590bd20ae1c74805422d870222241f587bb1f8108a676b89a1024613747e041ff847e0a3a0fdcdad051d07e632f866509a907d66bb86951ae50786263801283b30fec23484cb06f9074e32285730cf219020e1c4eb1bd50706019842b1d2e02220dbc4a51a5101660db8059209906de1cf83a3208106d62d785a5165506c62ae8b248343006428c419d9f1a31043d5419790520eca0cac4db0a5d063e0a5827a8313427c884821f1f05060e16f805f05a22db209ec13d01ea017c1688d82827b04f400983ca827b03d400f813d00be1a8c1688b54827b1a8c5724133834217ba07ac82302662f7464d827919c203d42628b6b18ea0b441828d950e6a25ac09e40f581ea04f62658c6c81eb03d4099c01f15e5) (q (ReplayFast.packedGroup 6 0x274a0a7c40908d105360308b86828b1ba433741418b8a33ea09fc695165d04e634a8d108203007c00140c7803e010c0728105018e04e2043c71b010e1384080413b827e16b409d8a74827f04fc11981091a0d04fe2d185a7046604ee08486208273119466a8cd8825f1da430d91a91469029e46380a68243007c2608004823f017c2f6411b8a0a0c3a085c1fb1cf503f613b844e80730f0c01c407b8cd601ea07cc69501e903de330817081df09e40d4828f0e5a1c9c37192611b121a347f440ed81da285c52540ed8b4a16a452640d781da28e2067ca6501ca2a6a064c8b113a9031e2648484810f1f84731407b80f6021a05dcab11b1e0d4463a40a58cae11dc6d940a3803e234a04bc01f1635023e04582d10052007c627408b80520196032805f1741022600f8adc80f7017c12b8de680cb017c34b86a1177100a602f88f7003e00a403284c511a5019601484c505a2019202bca2f18e500a600f84890052015c1688b370052122402b82d11765019602f8bb700bb017c6c2405780be122447580298052017c02b8b8f00b31a545c9405780be1e540148057175a1a545d74057899e0e3c09e404181c603845674029899e04f41688041099e004c0148b110d2a2c32014c1090052132c02084cf002603ec3ca805f071e1efc08a8fa107460e7c1d38f9d1f320ac474d4041810e133c33a865f003e017c020805711822d5202bc05f00ae0b6c56c838f15a1015e02f8b5b071e2d82020c2d105aa2b94573838f15d500a60328087099e01ec0548041180a131402f811500b200a429f84cb0e260c7c00f805700be2e247b3805d05aa2ba4578405d95a22b7c28b8ad280af017c14682d105b62e245ad8b691ece145c5ae404180ca021c33a86331146131402f807b022a02a402c84cf0cbe18bc01480411e5a07f43128253113a40ec15882390ae204f402b817511420262020c065010e19d431988a3098a017c03d811500b2133c32f862f005214fc1249181048e04f443b857100ae0674403804107122af4348834a80af017c02b805c80f70194043867500b200a432f84cf00f60be42da805f01160304036801903ba3cb203dc05f00b2019404380290cea197c03d80c30182144203dc05f0a0a01640328087099e00a433a835b0cbe0c0c6e2816716a603ba032c0211b32110402cc05f016a016418d841680b3016421b8505086a021c33a863109de197c02f87d9001a019405580b50a2209cc17c87af046e214a032c059086e02d4057845f086a02ac282889d00da40ec00b900f010e19d40ae863109de470a02cc065011219d432f862f00f6017c2628115099e02ac05a813d0116415402c408b80be144202cc4170d82301481d857100b1019604486750cbe18b403d841700be131408a84cb099e190c282801f01161a1c0348064811702ac05a81930d15022602f883d010f007c170407b80be08f2034c89d013500a602f80290fe60c52014c4c500be045426284cf099619d40fc802900cb105c02f81d5065d00a633a84cf099607e42628505029a14dc02f889d022a019481d8813015202fc6228939003e17f418c84db1252026c01480c502820be41078c71169a047c19081870de6489c09d8fff1fe60fa47fd4065898a017c2678115113a19d426581f9201e04f402f83150132072c3b0405980be0164154811b0bee22b42d2811f1f41015e2d281b50b5e015c1678c5a80bb0f742d484fa80af16942d78bac809f13b40a2404596721a5c58c402d8cd6017c04b82d6803700b400d81c8808718740d8404197722ebc2f18bb4807733446694039894a007c40a85c509b100ce5ff81f4805f00042c189088047136c9de4011803e000c08a400f87862272004c0cb036d000600080091dae003c80581171f8200cc0248b53216e01b485d833b073a108c1e1801f217e00bc82b80c900223d540a883f300761edc0118373007214ec3698479215e1b641d44011801e402c08b8fc100123b5c0248001006642dc5a990bb06760e7400f802f20ae0324039806d0786108c0b58011008200e6007900b022e3f040048ed70092000401990b716a642ec19d839d00da0f0c85f842303d642041af87530ee6248a008d0bf00020fac04e8217007207ac6088011210242941ab8359031a06b2008c1eb1822420485280450ab60634008404180e600e602b90be805f033407b80fd029a05642478f5500470fcc1ae400f80123b5c011802f217e003c85d8001077642dc82484a9078607bc0f8889d210242bc7aa821f035d003e01790bf0046002476b83c103de20bc44e81f121023f047aa90af00e2055419986c90e3a42f4110800e805f008c82484a9061601ec0048ed70002167c0cd80330e3a00bc85b822121760e7c05183bf0ebe301479686d52102052c2ad85790b6d00be82484a9000200cc38e90b7217a08841cf895b0a7649fc3b983970e72114c857860307da430410590b88047002476b800120ae00bc7e0814f018e00cc85b80390046005c036839b077e0f0c85d90bf0676013c85e80410085013e21180010f3a066c027827f0dce42d441890a4809f43042bc8b490c0616e2021c0010072005c03683bf2176108c1e190bf003e0e6c06b8023005200cc85b90571f82031c0a7816900e6387c85e853b00763d5402190b5022a0b04001804f00af42bc308805c809f) (ReplayFast.packedGroup 6 0x2bc02180f4810306b4100844080f700b431381e503e2370a013c6810c8a191c33f80c3008602bc013846c8087189c311814b0b3900b63218043189a190c322802d0986172a021c02d0c8619140f881ed0b9612a4324804300f6382c6c88037077a0edc0404043805a07b413686450c86172c32480591c16130c70686430986010c0d48aac8103395c1d58e508087190c2618096805b096c32286430c8e19fc324802d03ea06940d681af020a010c13680c7156a06c414b872d0dba04dc113808102321684035834d050a15ec6aa4119835e00b408c41b18c92191432181af008600b40d6826d156a06a408cc6430c8a359c08284c3023106be0d28e5c835b190c5f241a58c92016207cc0f90bd6178c6b4419d833a356a016c0530bea3a240168bfe833b143c6ae402d80a61914324819d0bd6178c6b4802d1cb9067632188ee827b092c52b40f98656358a07acd91074a395a02dc657060a46ea015c0f9104638dc64880f5191e208c01589b91046131463a84cb003e03d434a819c8057007c01582c700b6208c07a813d0d2a323c57a855509961dec0728c6e833b31bc77588e6827704ec6ef407f8a06009c230807e832f2e4468d8aa101fa342a042cf61010a08647b741938b86370a0c8c69714a906360db8be2830f196c11a4139827234520c1ccc90bca332a0bdc7290bde037c285873b05e6012c807840305060d4a0bac7b10cf505ce3358d550d36066c02f81731e9619c20b9c19b00be1a4c34d8671003e237c0b984bd19d505ce072861682af191417340a182ae3752032c065014105c6032894082c701940bd415780ca1a9a0a6c257123104fe34b808881d31a5404440e781121a5c10240bb82fe28ca052ce4d1729023e5c08a2702b2330a044c01f162e022c5cd86af1a86022463d84c7099a3a3c67c408b803e2c5c3578d43011231ec02f84cd098e302c666893f19f102266a080890d36350a044c08919f238dc1c78d38811313040448d33003e2c5c66683551b1e38dc3bf8d41055a34e2044c66101e102167b0880b043a424203bc3fb121501d607480dc80e72bec4f0808514c901c634384111eb6059c06681b680df014c338406580de184c032406f8d36019603780650ba626d2037c69900ca22fc2e9806580ca01bc26784cb002601c4179850500d201dc03a808f0cee0fe42c085f11a5a4712038c06500de133c009808b10aa053404484cf0026131403882f1027e02ec073407180e601c43ef80a51031053690983f88177190c11185e100e601c4072895f01761fd43c186ef0f0104fe281871081cf01cc03887ed1202029615087808117019403784cb099e004c42087ef00b20292044c4cf0026132c044884100b2022c3f780a581c204fc447408b899e004c265821701150226267801310aa131426780130112085c265805901ca04fc3f3808b85e61414034808b011f088c7c2408b80ea0fe415a858081130224375872b0efa022c07384930c3e0164149408b8716211a044c07300e2038c0ab406f811626ba032c08f00ca022400f80a500de382403b8073029a45ac2738947098224d20a6c7970df61c5471b8993029a058c44984c1111d058e1c7888c829b1334447406f844601cc03b80750e9a12443c9834d0dc601bc56d875110b6213c2eb8a29132502964248059014a24dc260891b01ca226409fc9e90e29029602c884900e601d4052891b099a236c44c871512561cf439f81a70e561b8437185ef0302037c3fa813f12e6255c3a8894e827f142403b8071120a112c1fa8223069a1aac31b84a6814b24fc44c408f80ca25d44a5808f127a11ec0398077003e13a462787970df61c542e8408f83c21304627803b00df03944af406580ca007c1128527044a190c037822305a6313c03980710e2a1d0437287810d2a2012037c06f011e313c4bd803b10e22b5438a84c1060a1cf449e871700b23652037c225014a382402f807300ee01d438a892b0e7a1cfc0d3872b0dc21b8c2f7875501be01bc4f28751122e24d44b9898a80df19dc03789250982000a052c07700ea313c4bd89690e2a25dc4f2408f8d420892045c6951375022634b89ba80cb26ec34b897480bb475419a4015802a285202cc05905a2028c627808f00ba172409e84c500ca0e3c58640658d2a0e3c588405d811e016416880a30b8204fc5954059811601742e0805900be2eb45ce805900ba022416d814d00ca022c2cf805f098a132c05285c50b822e345d1856303520b1c535414d8116017c2e08b60814b17045c1406580b2022416f808b00ca07d42e1818280cb022c2e4813c80b3017404585c900ba0194052813d09961314045805f0b8a01646b68ba680b3022c2cf805f0a8e01645c78b85052a0e2a02cc05f00b2017c0308d6e814b017404480650116017c2e280a51752022c2e4813d02c6131402f84cb029a2e4a0b1c05f1771029604585c9027a171426282db00be058c2a38695053e2e3c2658b8501ca0d54052416380be2d7c41e89f080bb017c04482df176e022416f805c8113022c02f816315b2022456685c90145058e71b80a28113017c0458c4f01461714262808915ae132c5688061159d02e603680b902c505b60708c4e82d31a142534083897a020a0adcdc71b921a2a0acc1811c9a00ea0aacb3106121cd20a8c2f71cf1010602089eb01ca)))) (q (q (ReplayFast.packedGroup 6 0x304059400d803e11d2001c22b003e11d406f900f153a14140018543017a0bcc0b0800d0296012c20784c31e920274200801705e6058438981f5096606aa006c12b0c5a051c8fd800d241e0c4402f819725b2495c730404b9b32040441e400381be141417981610256012c001841680972a746cc805f0042110421d8529020218b40a382ed24ae065a001c2fb003e037c28282f302c22a74807822b241e0c2c0a5808100963d2429f84470006130c03780e519d901be43f808b02e5000e06f8505241e052c0408a9d201e0bec0258107045613541798f4901d20bec00f91d50636000c04e825316f207dc2cf85c70b86071401980e70a8e2a04676404b81be052c04080e9003e2a7411580cf0a0a0bcc0b0812b0096071446981a901ca4a7403741079b3208f42204081803e2a7480784cf098a24e4040853f113a027460f81068457037c264822b097a140480782f3113a05848248712845708ac07084cb046108ae00f8f568453045c81741938d32060a035c1931b5a01aa113c219227107e626a81f90ce908962c1913e8447140c2a8402b875e00aa110c38d0055087e1ce802a843b0e8c015421b874200aa10cc3a50055082e1d3802a84130e7c015420788a200aa102c38f0055080626d848c83fb136c29841fb89b648420fac4db2385052626d814880b713c402d41e189e6016a0efc4f500b507761ec805a83a714ac02d419b8906016a0a0c141033501de1a08076839b2a7417f4037878200da0e5c80f0055063e057818e82a70f0c0a941c99396292c4ee87e514a10556145855701e9000e0018154838b000c3594075800601d2073c00301cd070e00188ea80e7000c03940d78006035a067c003019d015e00180568263000c0984025800600920dcc003076106d600181cc8363000c53441a78006200a0cec0031a35066e0018d0282e7000c57d40f9800635fa037c00317f5014e0018e4d11d5000e0018bda808f3d9c02d402d81f20672001c913005a007c02984bd0992011c6dd8002808f00b4280819b091218dc33e8e5f0bda24c40a9402d8d261a6c0168047034e0f942448f471772384437c87d300dd00b61f2848902e61f3c394869b184600b42f741af8d4634220bac0ab02e906b62dd805a835713bc02d4125854e071c531408180561a1c3428679099636640408417004201a40928249106906961a8802a82ab32945f68b7d02aa2bea0cfc17b1251065e31c805f10ca38c2092c4cb032e204c00f80fb02490666894912509be41b20cbcb6f0f3a017c407412588ea0492033c89d00ce06e420e419383520a5a076c0ed0055041e267802b002e044408340fd946a27b407e89c4830730e434a8c3a804f009c1e4417b804e28820b1c0271101056e0138fae829b009c243414b804e2ca209fc02707a904ee0138b34826f009c130411d804e06aa08cc0271efd042e013819e820b009c34540f5804e1902074c01f00b101d66bf8c25167635ac56580751af9039e0cb8b0e80eb15242f7872d026e09e40d480750fc902ee60381110902129a029c01f11ee011c02981a70cd61a4c34d88d31e8e09645dc404797b602ec12e88f7003e0bcc023850b0bb2014c33586930d36234c6aa826906b645d43148f47184618e40e9867102f61f3a063c4fd00b502ee0a68bda814b009c71781988103009c0388b2880b7310c02d80811079022617991d304d102060408e37014a022434a8d36814b02240408c431372007c02f805b0d2a34c458a8c09153a02940158aa50352042a052c0890102133c34b8e76812f2bfc9588162811f16a40154081810212ba045c44d005501861aa802a80b7016c015808f099e022a02dc05b00c22f3c34f805b1799018604784c5014a132c05d817f144e025c72689ef13721f045218a3d00c228fa05dc08f098a0294265809700b6247c7268b5d0f820e3c61f40a580b602ec61b4097803e016c5eb408f81ce016e02d808b8102022a02dc05b00be025c04789b90d3a00ac0748c091486332c5e48d30811f016c266802b0982023c3e0813f19de0e3c6914097803e313c047c01f01123c0402d805f0996133c015808913721f042fa801f01f613140478dc91fba000c2f981830fee2f2444d408f81c20394513408b9a7e016c34a808a80b703a402d80811a7d016e00f80e9162a03a402d84c519ea023c0748e4d1731023e074805b0996332a02dc08f0056007c02d84c10cc204fc6278a3b172a00ec13b80590b560d54052405b812e016c04440a581e2348204bccef0d4233d202dc697003e313c51d8b9504ee016459e87270e66016c2e8408f899a133c2638097011e022405280c6812f007c04b40c78d2e33ba052c6970149025e2678c4e81031a4c044407b818214fc3fe404380760394627403781822982013c0271a5e06b2016c0e519d5009e0d28037004e07c46c8402780c60694013802c806f190c32480591cba009c01b802d03ca0004021857d03e9010e013864900b2397401b86450336045409d40378c920164013802d0c4e188c0f28598805b1a04341867f1b2204740918c0702b5009e0d2807b008600b425b8037004e21e201bc0370f0a00b203dc043006e188c31582c8808700dc0ed802c806f06b4016826b00f6010c0ef81e71c16364401b85770952189c2c98bc525b2395a021c07b005a189c0c9802b0102) (q (ReplayFast.packedGroup 6 0x53c2348cf300221c4a00ac015008a00cc03584cb155606044e74045802a01140198005094a133400984cb010601640408207022a0232022c01500d6024402280e1004f1a544e84015806600141a6806b099a004c2658083004e017c33189db13720d842cf8e4f012201cc00a808e812300cc02f8083099a00142528fd71b92040410c80d91d41023e52689df0d5a2802039c0331372276c04184cd000a38dc252834d00d6004c265804500e6023c1038a48811f00cc4dc805f000a129403580831cb23f5c84c810101c206a43fd40458066133400984cb189d009e0198e37000a129403584cd0026132c02c80270b8a012c0228c4f01c229241039139011e0642022c04501c2021e0de8a48804f00cc266801300b2020c0028e37069a01ac26580270b3e021c048809d16560814586409d813a0604526409d82a2233407089f28123313c5cf81511a8d02361148fd6810f00cc0138673099a004c02c8083000a38dc25084a509360d3403584cb00e629241038e59014a4264358820501fa2762039c59f00b2313c0708fd7119a081c10a8140804f00cc266801300b238dc00284a5069a01ac265804b004e05b40768a49040e44e2013c059002a03b452689f302a2277a00ac0e100890016019806b099a004c03986730b820054046867d012200140d68049004d00160198073011a19f426584cd002a0364009809101060014178806b03e2318c2e081ef013a129c23f848102920cd402c889d0b0e021c042824f041a049c00c846900da02ac1f083f1143a1a845124087939227044df89c51396271c13b8547010d0276019808d0cfa133400980150106132c06c8005207602a418d8926812300cc039867301e10236039801503e20cda00ac033099a132c0418015011a11a428380bb0e25023601984cd002601c200ac033099a004c03580150106023408f8100811b00cc266801300d601cc16385c505b2170425181a1099602341388e3501220cc434380f300e102460198073058e01ac2e084cd002606842e282d9260202364cb833480e700cc03584cd0026276c71b86750c6218bc1638073021a0cd4631856d094e475416c81a1022501ce01986750c6238dc4ed806b099a004c265808304e2023443a811503d640ec1bb8073035a11a40ca8059009608a462780e101da292429d913c811b00cc04689db2601023601982c70cea18bc3188e3713b601ac266801306620e5434384a70ada068416c836280e301640e5406b806601ac17989db052101ae019850905e6133449c806b02a601b47e6926880d700cc49c82f3099a132c038806b05c611c2045c08b033101ae01984cd00d602440e5407180e2020c04681008123017c41e4071806601ac28484cd002618dc2538939207601c2035c0330a120bcc266801300d61ebc49c80b300e301642f6406b806601ac26684cb127202cc0a7807900661334009805880d700cc2e080830ce619e428482f3094a38ec24d84cd002624e408080b3012201ac0b380711179024601980830cf2142417984a51c7604042b486730936133400980a5037623740b1406b80d63692045c21b00f9020634a8aae80ff1704019407980f2082c10e8ef280f3089c77b407580de3f4a02dc1df1c96016a039c1690ae901ae08581f280af21940d1821280a7039403540339aaa000c5f2402583a605e2010c13d14a1000e0108025003e016400182c7066a0bec46991cf037204cc10188ee804b007c01088d300420094136803304d6096c00f80590006014c13b8da70e4e1ccc15380250042007c02c80570d2a26c42208529087e067408a81091b2a1a3481a4057804a09ac00f802100b226f407c8523088214a421f8115036a181a029d1cf038606e447792d503fe16540d481c4804b014c25e802119da0094010813100060084029801f0986015c3c186f900b201fc4694057834a1262029c025006609c4136801f00420164001805300ae14042a1846d015e063c4c385ed0202004411e82910e260cbc533831f0d0e281c34880750a9a16f42b6405780421352029c033003e016400184c90b86014c0758dc91fb604d40804053804a09c41368021003e20f404f805719da01cc02980d6804b00cc135801f00b202040128d990882088c04593010876076c0488100804b0204135831b0066007c010805903b600940b28143011601e40d380150b0d022e13584410a52088a012c0330cce076c135826d0042007c17a80250882088c0808635048100960d3801500490206281826b004233c441a8543003e008467884410a0609ac138826d0006148c21d841700b2104c2ec81c500ea234c47791cf01de06e2033cef9043644b2019c021036223bc019854b00ce09b400f802100b2000c8e780dd037101fe00185ef0371019e0518021803e016426784cb003e000c01080f10b8a18bc02580fb0baa24e404480cd0399012e0258fda8043131426784cb003e019c28282f31b3201a401084170bda0404980406f84363a82033c4cf0996007c001831d01f6012c7ed80671fa6087c7eb853f1fb20b1c217816f04363a8496181f103de001c7e583df1f79019e265801f01f6000c267804b1fb60df4281806f1fae086475081f101660434033406f899e132c028837d0006007c07d8dc9098a0ac4204807f02020632025c2091fa6082c10e8ea11fae) (ReplayFast.packedGroup 6 0x141400e8011003e022481d892919fa02ac06680d11026026c0bb803900b50226009889d16120222048c21f22310226009889d006e0044409815d01322fbc1f8808880f3004c03c40458122179c2f286a30089024665c8cbf0bd632ca026c04d001e0ba202ecdb500b901263518048811302440448b7e812b2acc08e8cac807f01840d2803e8007000c0644093800605d2048c0030249023e00181d480670764019405580060152046c9db0065022e00185448113000c0e34087937200ca041c7c10065020600185f680f7000c450407380061f1a031c00314fd017600188f480af198c019404f8cc200ca024c003141901160018c588087000c0c1403f800630ba01ec675006500ee17c811d02ce04140498b2080731a1c715403780060c52015cb091bb6013402886bd0d0e21446d84015805a01842b0400b836e28ac01986730aca0462004c015003e01640058ef3024624847eb80090395005601985c9003e01640058ef3078a048c49080091fad002e01980030016133c464400b8066000c00f8059002a08a47eb80492076227443a80a91efa440c01584cb1252118c07d80cd0a0a41c405c82f9062e083c88e800b21c500ae00f8059002a08a47eb804910ea440c44e8f7d005640bc26884a5224e00fc01b81e903de000484c818b03a20bac19d822102e2073a01bc01f00b200541148fd7005613442529127041244e2015c033010613142638e650066007c02c801504523f5c02484c710ea440c44e8f7d010624a406284c5205e07a40f7803900024264893818b03a200f419d822102e2028200ac033003e01640138fd70056020c33084c5098e010c44e8181030a3df433a81ef03e20052015c0330006007c02c80271fae00ac01b84cf0086061448f80e5112900de015801f00b2009c7eb9049113a057423a402b8066007c02c8e590996133406c81210229009e06589290106301a011c0031191008600188e4803b132c019401b8006064a009c4cf006500462628032801b000c04a4005923e000e01980730036039401085c90026007c00280fb00b23f6c00180110c1e18043068fcb1fba3f5c135801c8007000c0098005001a00ec0c08a2c801b003400183cf0066008c010800500e603dc00181591b25008e0198013003e008402c807301ca03dc00689f311fe28da010c0030026008404380330006001473285c5119e00140018d8100c2001400f80130042162424c87830df201cc0068059167a0af45a840218d2a00cc00d8003000a39942e28013003e138c0108089119d008600180110d42353a00dc00500063602006c033003e004c00280fb0d3a006c02f800d1fae0084103800309a212a44dc818101190086019805f002600144dc869d000601cc01d8a490ba20af403088ce801b0014009800c8037000c0198013000a11a400d840707f600841488c810cfa0cd4172810f03c239940198e37066a004c00f80050ce607c42e2813700a21af42ab828b02aa08040ad80ac804300cc234801b029e101c679840b0026017c33189db0042047c388802b14da0cd4013856506ce03d48f9802301b6050a013c3350026001402886bd02860834013402b8066007c00984690036101c010811f0e22276c2cf866300be0a9c1fd840b029e001405a841f086e10e4108810f004604ec0f68e371372079c02880011c4a03fc13a8587039234ec11280971095008e009801f000a009c2b58565010a055c2c38022804f004c00f800500a21af407f8e4f0b0e021401140218066276c2cf805f08d2006c1fd840b080e053c1a680050886004c03181f100f62d4c0268045006e00ac64f810f1c6e26e40f483830ec6161c0008705004204bc4e1401b806611a4009801b018211c405a8027066e0a440f889da804f0bc4094401b806638dc0198091004e006c33182910d0e03cc061805c8037006c013c46900261a241fe80c718c60a440fd82e500be022a00dc4690026006c343810d07fe0a44172805f021e022c0f0401b8066004c1638469010219d40488005083603cc21a804f0152030c374892704de0c6c02f801b00ae009c0f982b903ae37ec07a819b09a1009e1638013003e00140f1815f000237fc04780210047009c4e7402185ba00842c18d3514a5006e163801f03fa027404f801b0045027e00281f30e8612ec268409d868e008a048c4690026007c2068979017a462408781e100b2022a027c04f027d023e378821b0afd02360198073003e00145008a4d145a28dc13c80f700c23072044c06119ad01c62e48032804b1714019401385e60cdc1368033004a004c1798337000a01c47a480bf20760db40f88e6480e300cc01280130006001473285c506fa11a4034c01f00e100961798331066e0924012401385e60cc419b824900260096019869d0635004e28582f30662007c0028069002600cc04489391c6e001400184d10cc2007c179850b1e060cc419b82490122023404781f50049024628582f3003e00140b0817b1ce9023e1988337049202dc04681f5033607740d5408d829a0a42040c03301e217143178f9280e7007c0018c4e80d7086475040458066198433a81f101ee227426282b10182318c0794015a13214548814005858e0012009c11f241d001601984cd0026016400240119c6e00ca002c033000a005415880830bda128425284cd0996))) (q (ReplayFast.packedGroup 5 0xcfc2c381c11f59009610b8023003a007c01280370bba116c0118005000600dc00980110a0600e400e808707d6007c07d805706c2023402f8fd300a200ec750806b001214fc3658fd9006a001c217816f006100ee158804c8073007c001801d01f6021c046801300be0184436806f113a07c40f781e90032000201bc023000600140438013006e01840d2803f02fe287a01bc0230026000c043801d06fa007c07d805f08b63f4a012c0050006008c0438083011a167c008801300be17d40128061005200dc729811d008a00e42a385eb0bce2a0468b4039827211dc02e403780060074009805f00560df4017c5ed023900a6001801d0026017c730912d023a0df2012c0230006020c2fa8005010e0074008801300be00b4730811d06fa44b40d2801b99560814651400580460074002400b8006017c2f680130022023400f800b180e086c05340178006007c046801300be22740f881ef03d202140008017004e0066001805f054e3f2c0818006802f000c8f982c2801f000c02f902b022e3f4a006c00300be40d408b8fdc800700a400780030036003403f83d101aa03a42f691af02b5003e00d804f004a00f2006c003022a0064001830b003e009c0078071022a00440ae800d002e002402c82070b0e012200bc473002e0f42014c019003704540014019809e00f2001c023005e03a400e801f0032000c271801100261efc102801a8007000c00f801d003203ec0098fd100963e5411e816b005207bc0f48fbd00021e7c0c580651fb900a600f801d003202b2001c01f003a006400180fb002603a40258f950e26227400381ef03e207a47de8fcb01a60002001c4e300820c0400180e30009006601780110026006402a80370052007c00587128053006401b802900f214fc0098011003a007c389818d016201dc0668047041601f201bc02f0022004c00c80550a0a007400f8037005200f40e5862f007200ec389846309160d8a01dcf930ae215b452286871c6500e608d8039014d00de0178019004a00dc29f80110026007407480a7063e086c75a84ad007601846638695037d00ee0d780428073007400985f5002a299a01bc01300d1006600f8059003100ae009889d003a007c1588a2b0055006601b80190026227400e801f056202cc004809323aa0874890800b004a00ae015837c806f004c008808f005f007400880131b5d0066009801d002200dc00c81f103f200bc004808f012100be0098875002200740f881f907ae02fc81d81e5006e141401d8073005e020404c4019806e004c44e8505003a007c01c8b530182026c0368c0505f2006404c807b0426021201cc013113a) (q (ReplayFast.packedGroup 4 0x1c041808d0026017c44e81f103de07a40008019110e05f40c4400d8006008c0438083011a00940f4802b001e0b0c3ff800c801f004c44e8011003e009c824815c801b000c011801d0106021c04681e903e2015c00f82c3025a067c0018023010e020c00e8013001e0054006402580460014009802500c20d340018023010e020c009805f0bea00b403340258006017c2f680250d2a008c0018083000e0014043801f00420fac008800300be007c0148095153e2aec2a380e514f21d1c0c387268053000c046859f00be039401488cd1ab900a6001805f00a6022a012c007000a000c043808300be007c0128d751ad22b240298b38804b001c00280030106009407280230006020c0128087002200a455f8aa30c2a2ada014c0030046021c041808d0b3e0044009805f119a125a012c0230022004c00f8b2f040a2c42003c003011a017c0038025048600ba012c0230006020c00385f5004a0014043808d0b3e00440098031005200b41b287a90dda00cc6f886b8806732dc65f85e31975001e01280050006008c043801d0026017c00f80fb09c6001c1be8fd30063018411740078006008c00e8025003e138c07d80050022015c1b08087011a004c02f83eb0a06177401c8fd300a200ec750806b001214fc36580331fb21c4c0038fd52092) (ReplayFast.packedGroup 3 0xc01180110026020c002800700020034004800b00c2003c0d98a92801f004c0018083011a167c008805f003e233457b820515f1002e00480230006020c0098011010e000400d40098006008c0438007001a00240008013003a0df4002805f034a018c00b800b1ddd0036002801f01ca0082004c0230026000c043801d00020df4002808300be3f4c03081a513ea00c410f8cad0bce00240a28fdc8003000c04185f50006017c0068001003e008c00e80fb001e11d47ee400f803e008c001801d01f6021c04180110026017c0be807500a204440564001803e008c001801d01f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36817 : (runProg 6 (evenMask 217) (s36817,get4 s36817 0) p36817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h23 h35 h64 h76 h79 h80 h84 h92 h93 h99 h108 h117 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s36817 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4112 u120 120),Z7203,(R u1 Z5 1)⟩,⟨Z1028,(R (R Z4976 u93 93) u120 120),Z1028,Z1028⟩,⟨Z1954,(R (R Z5558 u93 93) u127 127),Z1954,Z1954⟩,⟨(R u64 Z2883 64),Z6288,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z247,Z4362,(R Z7491 u92 92),Z247⟩,⟨(R u121 Z1265 121),(R Z5246 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2119 121),(R Z5692 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),Z6684,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z492 u76 76),Z4519,(R Z7691 u92 92),(R Z492 u76 76)⟩,⟨Z1560,Z5377,Z1560,Z1560⟩,⟨(R u126 Z2386 126),(R Z5799 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,Z6858,Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z4683 u120 120),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1761,Z5465,Z1761,Z1761⟩,⟨(R u35 Z2630 35),Z5956,(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3713,(R Z6999 u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4228,(R Z7238 u92 92),(R u65 Z27 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5007,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R (R Z5584 u93 93) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6416,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z298,(R Z4404 u93 93),Z7533,Z298⟩,⟨(R Z1338 u92 92),Z5283,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u108 Z2173 108),Z5717,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6738 u92 92),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z554 12),Z4564,(R Z7739 u92 92),(R u12 Z554 12)⟩,⟨(R u16 Z1612 16),(R Z5404 u117 117),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2426,Z5817,Z2426,Z2426⟩,⟨Z3547,Z6893,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4712 u117 117) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u35 Z1822 35),(R Z5493 u127 127),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2667,Z6030,Z2667,Z2667⟩,⟨Z3775,Z7051,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4275,Z7267,(R u1 Z43 1)⟩,⟨Z1127,(R Z5032 u117 117),Z1127,Z1127⟩,⟨(R Z2024 u99 99),(R Z5628 u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2964 121),(R Z6496 u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4460 u120 120),(R Z7596 u92 92),(R u71 Z367 71)⟩,⟨Z1386,(R (R Z5307 u117 117) u120 120),Z1386,Z1386⟩,⟨(R u108 Z2271 108),(R Z5752 u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3352,Z6762,Z3352,Z3352⟩⟩,⟨⟨Z632,Z4602,(R Z7768 u92 92),Z632⟩,⟨(R u65 Z1692 65),(R Z5420 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2491 108),(R (R Z5836 u120 120) u127 127),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3595,Z6920,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z905 84),Z4922,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1863,(R Z5511 u93 93),Z1863,Z1863⟩,⟨(R u84 Z2701 84),Z6120,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3823,(R Z7097 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4318,Z7337,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1204 u20 20) u23 23),Z5198,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2067,(R Z5648 u117 117),Z2067,Z2067⟩,⟨(R u121 Z3047 121),(R Z6568 u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4488,(R Z7646 u92 92),(R u12 Z452 12)⟩,⟨(R u12 Z1413 12),(R (R Z5336 u93 93) u117 117),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2313,Z5781,Z2313,Z2313⟩,⟨Z3425,Z6818,Z3425,Z3425⟩⟩,⟨⟨(R Z701 u80 80),(R Z4648 u127 127),Z7841,(R Z701 u80 80)⟩,⟨Z1736,Z5438,Z1736,Z1736⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5856 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3651,(R Z6972 u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u84 Z999 84),Z4950,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1919,(R (R Z5531 u93 93) u127 127),Z1919,Z1919⟩,⟨Z2825,(R Z6196 u92 92),Z2825,Z2825⟩,⟨Z4056,Z7144,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4196,Z7212,(R u1 Z14 1)⟩,⟨(R Z1047 u23 23),Z4982,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1962,(R (R Z5563 u93 93) u120 120),Z1962,Z1962⟩,⟨(R u64 Z2887 64),Z6360,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4372 u93 93),Z7503,(R Z269 u8 8)⟩,⟨(R u121 Z1277 121),Z5256,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z5697 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),Z6710,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z503 12),Z4527,(R Z7696 u92 92),(R u12 Z503 12)⟩,⟨(R Z1574 u23 23),Z5382,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u126 Z2393 126),(R Z5804 u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3517,Z6875,Z3517,Z3517⟩⟩,⟨⟨Z811,(R Z4690 u127 127),Z811,Z811⟩,⟨(R u35 Z1767 35),Z5473,(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨Z2643,Z5976,Z2643,Z2643⟩,⟨Z3719,Z7024,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4243 u120 120),(R Z7248 u92 92),(R u65 Z31 65)⟩,⟨Z1103,Z5015,Z1103,Z1103⟩,⟨(R u35 (R u7 Z1990 7) 35),(R Z5597 u127 127),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u121 Z2952 121),Z6440,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4412 u93 93) u120 120),Z7573,(R u71 Z321 71)⟩,⟨Z1343,(R Z5294 u117 117),Z1343,Z1343⟩,⟨Z2189,(R Z5737 u127 127),Z2189,Z2189⟩,⟨Z3318,Z6743,Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u12 Z563 12) 16),(R Z4578 u120 120),(R Z7745 u92 92),(R u16 (R u12 Z563 12) 16)⟩,⟨(R u64 Z1624 64),(R Z5408 u117 117),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2432,Z5821,Z2432,Z2432⟩,⟨Z3564,Z6899,Z3564,Z3564⟩⟩,⟨⟨Z882,(R (R Z4719 u117 117) u127 127),Z882,Z882⟩,⟨Z1830,(R Z5498 u127 127),Z1830,Z1830⟩,⟨Z2672,Z6048,Z2672,Z2672⟩,⟨Z3782,Z7056,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4283,Z7281,(R u65 Z63 65)⟩,⟨(R u71 Z1163 71),(R Z5041 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,Z5632,Z2038,Z2038⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6516,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4467 u127 127),Z7603,(R u1 Z398 1)⟩,⟨(R Z1391 u92 92),(R (R Z5311 u120 120) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u108 Z2279 108),(R Z5764 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3372,Z6770,Z3372,Z3372⟩⟩,⟨⟨(R Z650 u93 93),(R Z4620 u127 127),Z7775,(R Z650 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5424 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z5841,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,Z6924,Z3610,Z3610⟩⟩,⟨⟨Z915,Z4931,Z915,Z915⟩,⟨Z1873,(R Z5515 u93 93),Z1873,Z1873⟩,⟨(R u84 Z2712 84),(R Z6132 u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3839,Z7112,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4332,Z7345,(R u84 Z183 84)⟩,⟨(R u84 Z1209 84),Z5209,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2077 u120 120),(R Z5652 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3060 121),Z6592,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z472,(R Z4498 u117 117),(R Z7651 u92 92),Z472⟩,⟨(R (R Z1470 u30 30) u61 61),Z5344,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5786 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3447,Z6830,Z3447,Z3447⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4659 u117 117),Z7852,(R u16 (R u7 Z707 7) 16)⟩,⟨Z1744,(R Z5442 u127 127),Z1744,Z1744⟩,⟨Z2598,(R (R Z5861 u120 120) u127 127),Z2598,Z2598⟩,⟨Z3668,Z6977,Z3668,Z3668⟩⟩,⟨⟨(R u84 Z1006 84),Z4955,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1923 u117 117),(R Z5537 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2831,Z6224,Z2831,Z2831⟩,⟨(R Z4068 u93 93),Z7162,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4207,Z7224,(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4987 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1969,(R (R Z5573 u93 93) u117 117),Z1969,Z1969⟩,⟨Z2897,Z6380,Z2897,Z2897⟩⟩,⟨⟨Z289,(R Z4384 u93 93),(R Z7512 u92 92),Z289⟩,⟨(R (R Z1310 u30 30) u58 58),Z5261,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5701 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3231,Z6717,Z3231,Z3231⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4543 u120 120),Z7721,(R (R Z541 u76 76) u79 79)⟩,⟨Z1584,(R Z5389 u127 127),Z1584,Z1584⟩,⟨Z2404,(R Z5808 u120 120),Z2404,Z2404⟩,⟨Z3524,Z6884,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z825 1),(R Z4698 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u35 Z1779 35),Z5479,(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨Z2657,(R Z5990 u92 92),Z2657,Z2657⟩,⟨Z3737,Z7041,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,(R Z4251 u127 127),(R Z7254 u92 92),Z35⟩,⟨Z1114,(R Z5020 u127 127),Z1114,Z1114⟩,⟨(R u35 (R u7 Z1996 7) 35),(R Z5607 u127 127),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u121 Z2956 121),(R Z6456 u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4423,Z7582,(R u71 Z328 71)⟩,⟨Z1351,(R Z5299 u117 117),Z1351,Z1351⟩,⟨(R u108 Z2216 108),(R Z5742 u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3322,Z6751,Z3322,Z3322⟩⟩,⟨⟨Z609,Z4584,(R Z7756 u92 92),Z609⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R Z5412 u117 117) u120 120),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5825 u120 120),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3570,Z6905,Z3570,Z3570⟩⟩,⟨⟨(R u84 Z891 84),(R Z4724 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1855 108),(R (R Z5503 u117 117) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2680,Z6068,Z2680,Z2680⟩,⟨Z3799,Z7060,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4294,Z7292,(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),(R Z5047 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,Z5638,Z2047,Z2047⟩,⟨(R u57 Z3021 57),(R Z6538 u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4474,Z7622,(R u65 Z422 65)⟩,⟨(R u12 Z1397 12),Z5318,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5771 u120 120),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3378,Z6795,Z3378,Z3378⟩⟩,⟨⟨(R u16 Z654 16),Z4630,Z7789,(R u16 Z654 16)⟩,⟨Z1723,(R (R Z5428 u93 93) u120 120),Z1723,Z1723⟩,⟨(R u121 Z2542 121),(R (R Z5847 u117 117) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z6957,Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z4936 u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1888,(R Z5519 u93 93),Z1888,Z1888⟩,⟨(R (R Z2741 u54 54) u61 61),Z6160,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3861,(R Z7128 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4343,(R Z7357 u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1225 84),(R Z5221 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2081 u120 120),Z5672,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6612,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z484,(R Z4504 u120 120),Z7661,Z484⟩,⟨(R u126 Z1541 126),(R Z5351 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2344,Z5791,Z2344,Z2344⟩,⟨Z3469,(R Z6842 u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),(R Z4664 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,Z5454,Z1752,Z1752⟩,⟨Z2610,(R (R Z5865 u117 117) u127 127),Z2610,Z2610⟩,⟨Z3690,Z6983,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z1015 84),Z4960,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1931,(R Z5542 u93 93),Z1931,Z1931⟩,⟨(R Z2849 u23 23),Z6248,(R Z2849 u23 23),(R Z2849 u23 23)⟩,⟨Z4084,Z7176,Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4219,Z7229,(R u65 Z22 65)⟩,⟨Z1077,Z5000,Z1077,Z1077⟩,⟨Z1974,(R (R Z5580 u93 93) u127 127),Z1974,Z1974⟩,⟨(R u57 Z2941 57),Z6404,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z294,(R Z4391 u93 93),(R Z7526 u92 92),Z294⟩,⟨Z1322,(R Z5274 u120 120),Z1322,Z1322⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5705 u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6722,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4556,(R Z7733 u92 92),(R u12 Z548 12)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5400 u120 120),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2415,(R (R Z5813 u117 117) u127 127),Z2415,Z2415⟩,⟨Z3533,Z6889,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z845 65),(R Z4706 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R Z5485 u120 120),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R Z2663 u99 99),Z6012,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3750,Z7045,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4260 u93 93),Z7260,(R u1 Z39 1)⟩,⟨Z1123,Z5027,Z1123,Z1123⟩,⟨(R u71 Z2013 71),(R Z5622 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2960 121),Z6476,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4455 u117 117),(R Z7591 u92 92),(R u71 Z361 71)⟩,⟨Z1378,(R Z5303 u117 117),Z1378,Z1378⟩,⟨(R u108 Z2225 108),(R (R Z5747 u117 117) u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3328,Z6756,Z3328,Z3328⟩⟩,⟨⟨Z620,Z4592,(R Z7761 u92 92),Z620⟩,⟨Z1659,(R (R Z5416 u120 120) u127 127),Z1659,Z1659⟩,⟨(R u64 Z2462 64),(R Z5831 u127 127),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3589,Z6911,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z901 84),(R Z4730 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 Z1859 108),(R (R Z5507 u120 120) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2691 u20 20),Z6100,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3808,Z7067,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4308,Z7323,(R u65 Z71 65)⟩,⟨Z1177,(R (R Z5053 u117 117) u127 127),Z1177,Z1177⟩,⟨(R Z2055 u8 8),(R Z5643 u117 117),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u57 Z3031 57),(R Z6552 u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4480,Z7634,(R u65 Z430 65)⟩,⟨(R u12 Z1404 12),Z5322,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5777,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3385,Z6809,Z3385,Z3385⟩⟩,⟨⟨Z683,(R Z4636 u117 117),Z7815,Z683⟩,⟨Z1730,Z5433,Z1730,Z1730⟩,⟨Z2560,(R Z5852 u127 127),Z2560,Z2560⟩,⟨Z3644,Z6965,Z3644,Z3644⟩⟩,⟨⟨(R u84 Z948 84),Z4943,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1899,(R Z5525 u93 93),Z1899,Z1899⟩,⟨(R u126 Z2815 126),Z6184,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3875,(R Z7134 u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4352,Z7372,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5232 u93 93) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z5680,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),Z6664,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4510 u127 127),Z7676,(R Z488 u76 76)⟩,⟨(R u126 Z1546 126),Z5368,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2377 126),(R Z5795 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3489,(R Z6847 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z723 7),(R Z4670 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z5460 u117 117),Z1757,Z1757⟩,⟨(R u35 Z2619 35),(R (R Z5869 u117 117) u120 120),(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3707,(R Z6993 u92 92),Z3707,Z3707⟩⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R Z4967 u93 93),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5548 u93 93) u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6264,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z4096,Z7182,Z4096,Z4096⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,Z7204,(R u1 Z6 1)⟩,⟨Z1032,(R (R Z4978 u93 93) u127 127),Z1032,Z1032⟩,⟨Z1957,(R Z5559 u93 93),Z1957,Z1957⟩,⟨Z2884,Z6292,Z2884,Z2884⟩⟩,⟨⟨Z266,Z4364,Z7495,Z266⟩,⟨(R u121 Z1270 121),Z5247,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z5693,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3206 126),Z6688,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,Z4520,(R Z7692 u92 92),Z493⟩,⟨Z1563,(R Z5379 u120 120),Z1563,Z1563⟩,⟨(R u126 Z2388 126),Z5800,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,Z6860,Z3503,Z3503⟩⟩,⟨⟨(R u16 Z774 16),(R Z4684 u120 120),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1762,Z5468,Z1762,Z1762⟩,⟨(R u35 Z2632 35),Z5960,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3715,(R Z7000 u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4236,Z7239,(R u65 Z28 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5008 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u121 Z2949 121),Z6420,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23),(R (R Z4407 u93 93) u117 117),Z7560,(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23)⟩,⟨Z1339,(R Z5284 u127 127),Z1339,Z1339⟩,⟨(R u108 Z2175 108),Z5719,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6739,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z4570,(R Z7740 u92 92),(R u16 (R u12 Z557 12) 16)⟩,⟨(R u16 Z1614 16),(R Z5405 u120 120),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2427,Z5818,Z2427,Z2427⟩,⟨Z3550,Z6895,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R Z4715 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u35 Z1824 35),Z5494,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2668,Z6032,Z2668,Z2668⟩,⟨Z3776,Z7052,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4276,Z7269,(R u1 Z44 1)⟩,⟨Z1128,(R Z5033 u120 120),Z1128,Z1128⟩,⟨Z2030,(R Z5629 u120 120),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6500,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4462,Z7597,(R u71 Z370 71)⟩,⟨(R Z1388 u92 92),(R Z5308 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 Z2273 108),Z5753,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3353,Z6763,Z3353,Z3353⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4610 u120 120),Z7770,(R (R Z646 u79 79) u93 93)⟩,⟨(R u65 Z1694 65),(R Z5421 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5837 u127 127),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3596,Z6921,Z3596,Z3596⟩⟩,⟨⟨(R u84 Z906 84),Z4927,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1864 108),(R Z5512 u93 93),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u84 Z2702 84),Z6124,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3824,Z7101,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z141,Z4319,Z7342,Z141⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5205 u120 120),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2069,(R (R Z5649 u117 117) u127 127),Z2069,Z2069⟩,⟨(R u121 Z3048 121),Z6572,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4490,(R Z7647 u92 92),(R u12 Z453 12)⟩,⟨Z1459,(R (R Z5337 u93 93) u120 120),Z1459,Z1459⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5782 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,Z6820,Z3441,Z3441⟩⟩,⟨⟨(R Z702 u80 80),Z4650,Z7842,(R Z702 u80 80)⟩,⟨Z1739,(R Z5439 u117 117),Z1739,Z1739⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5857 u117 117) u120 120),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3653,Z6973,Z3653,Z3653⟩⟩,⟨⟨(R u84 Z1000 84),(R Z4951 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1920 u117 117),(R Z5532 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2826,Z6200,Z2826,Z2826⟩,⟨Z4060,Z7147,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4200 u93 93),(R Z7217 u92 92),(R u1 Z15 1)⟩,⟨(R Z1049 u23 23),Z4983,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1963,(R (R Z5565 u93 93) u127 127),Z1963,Z1963⟩,⟨Z2888,(R Z6362 u92 92),Z2888,Z2888⟩⟩,⟨⟨(R Z270 u8 8),(R Z4374 u93 93),Z7506,(R Z270 u8 8)⟩,⟨(R Z1282 u93 93),(R Z5257 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2128 121),(R Z5698 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6712,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z519 u3 3),Z4528,Z7697,(R Z519 u3 3)⟩,⟨(R Z1577 u23 23),Z5383,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u126 Z2394 126),Z5805,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3519,Z6876,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),(R Z4691 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u35 Z1770 35),Z5475,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2644,Z5980,Z2644,Z2644⟩,⟨Z3722,Z7030,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4244 u120 120),(R Z7249 u92 92),(R u65 Z32 65)⟩,⟨Z1105,Z5016,Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5598,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z6444,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4416 u93 93),Z7575,(R u71 Z322 71)⟩,⟨Z1346,(R Z5295 u120 120),Z1346,Z1346⟩,⟨(R u35 Z2200 35),Z5738,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3319,Z6745,Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4579 u120 120),(R Z7746 u92 92),Z599⟩,⟨(R u64 (R u16 Z1626 16) 64),(R Z5409 u120 120),(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,⟨Z2438,(R Z5822 u127 127),Z2438,Z2438⟩,⟨Z3566,Z6900,Z3566,Z3566⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4720 u117 117) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1831,(R Z5499 u117 117),Z1831,Z1831⟩,⟨Z2674,Z6052,Z2674,Z2674⟩,⟨Z3783,Z7057,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4286,Z7284,(R u65 Z64 65)⟩,⟨(R u71 Z1165 71),Z5042,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z5635 u120 120),Z2041,Z2041⟩,⟨Z3018,Z6524,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4468 u127 127),Z7618,(R u65 Z415 65)⟩,⟨(R Z1392 u92 92),(R Z5312 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u108 Z2280 108),(R Z5765 u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3373,Z6773,Z3373,Z3373⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4623,Z7782,(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1706 u99 99),(R Z5425 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z2518 57),(R Z5842 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z6926,Z3611,Z3611⟩⟩,⟨⟨Z917,Z4932,Z917,Z917⟩,⟨Z1876,(R Z5516 u93 93),Z1876,Z1876⟩,⟨(R Z2713 u120 120),Z6136,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3840,(R Z7118 u92 92),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4334,Z7347,(R u84 Z186 84)⟩,⟨(R u84 Z1213 84),Z5217,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2078,Z5658,Z2078,Z2078⟩,⟨Z3071,Z6596,Z3071,Z3071⟩⟩,⟨⟨Z473,(R Z4499 u117 117),Z7652,Z473⟩,⟨(R (R Z1471 u30 30) u61 61),Z5347,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2336,(R (R Z5787 u120 120) u127 127),Z2336,Z2336⟩,⟨Z3454,Z6833,Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4660 u117 117),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1746,(R Z5451 u120 120),Z1746,Z1746⟩,⟨Z2602,(R Z5862 u127 127),Z2602,Z2602⟩,⟨Z3675,Z6980,Z3675,Z3675⟩⟩,⟨⟨(R u84 Z1008 84),Z4956,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,(R (R Z5538 u93 93) u117 117),Z1924,Z1924⟩,⟨Z2836,Z6232,Z2836,Z2836⟩,⟨Z4074,Z7170,Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4212,Z7225,(R u65 Z19 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4988 u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1971,(R (R Z5576 u93 93) u127 127),Z1971,Z1971⟩,⟨(R u64 Z2898 64),Z6384,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z290,(R Z4387 u93 93),Z7516,Z290⟩,⟨(R (R Z1311 u30 30) u58 58),Z5263,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5702 u117 117) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6719,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4544 u120 120),Z7722,(R Z543 u76 76)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5390,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2407,Z5809,Z2407,Z2407⟩,⟨Z3527,Z6885,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z827 1),(R Z4699 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5480 u127 127),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R Z2660 u99 99),(R Z5992 u92 92),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3738,Z7042,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4252 u127 127),(R Z7255 u92 92),(R u1 Z36 1)⟩,⟨Z1115,Z5021,Z1115,Z1115⟩,⟨(R u7 Z1997 7),(R Z5614 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z6460,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4436,Z7585,(R u71 Z329 71)⟩,⟨Z1358,(R Z5300 u120 120),Z1358,Z1358⟩,⟨(R u108 Z2219 108),(R Z5744 u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3325,Z6752,Z3325,Z3325⟩⟩,⟨⟨Z612,(R Z4586 u127 127),(R Z7757 u92 92),Z612⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5413 u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5827 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3572,Z6906,Z3572,Z3572⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4726 u120 120) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1856,(R Z5504 u117 117),Z1856,Z1856⟩,⟨Z2683,Z6080,Z2683,Z2683⟩,⟨Z3801,Z7062,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4302 u120 120),(R Z7310 u92 92),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),(R Z5048 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2052 u8 8),(R Z5639 u117 117),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z3022 57),(R Z6540 u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4475,Z7630,(R u65 Z424 65)⟩,⟨Z1398,Z5319,Z1398,Z1398⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5773 u127 127),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3380,Z6797,Z3380,Z3380⟩⟩,⟨⟨Z657,Z4631,Z7795,Z657⟩,⟨Z1724,(R Z5429 u93 93),Z1724,Z1724⟩,⟨(R u121 Z2547 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,Z6960,Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z4937,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1893,(R (R Z5520 u93 93) u127 127),Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),Z6168,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3864,(R Z7129 u92 92),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4344,(R Z7359 u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1232 u120 120),(R Z5222 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2082 u120 120),Z5673,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u108 Z3105 108),Z6620,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z485,Z4506,Z7662,Z485⟩,⟨(R u126 Z1542 126),(R Z5360 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2345,(R Z5792 u117 117),Z2345,Z2345⟩,⟨Z3470,(R Z6843 u92 92),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),Z4666,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,Z5455,Z1754,Z1754⟩,⟨Z2611,(R Z5866 u120 120),Z2611,Z2611⟩,⟨Z3691,Z6986,Z3691,Z3691⟩⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R Z4963 u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1937,(R Z5543 u93 93),Z1937,Z1937⟩,⟨(R Z2850 u23 23),Z6252,(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨Z4088,Z7177,Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4220,Z7232,(R u65 Z23 65)⟩,⟨Z1079,(R Z5001 u127 127),Z1079,Z1079⟩,⟨Z1975,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z6408,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,(R Z4392 u93 93),(R Z7528 u92 92),Z295⟩,⟨Z1331,Z5275,Z1331,Z1331⟩,⟨(R u108 Z2164 108),(R (R Z5706 u120 120) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6731,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z549 12),Z4559,(R Z7735 u92 92),(R u12 Z549 12)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5401,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2420,(R Z5814 u120 120),Z2420,Z2420⟩,⟨Z3534,Z6890,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z847 65),(R Z4707 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R Z5487 u127 127),Z1818,Z1818⟩,⟨(R Z2664 u99 99),Z6020,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3754,Z7047,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4264,Z7262,(R u1 Z40 1)⟩,⟨Z1124,Z5029,Z1124,Z1124⟩,⟨(R u71 Z2018 71),(R Z5624 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6484,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4456 u117 117),(R Z7592 u92 92),(R u71 Z363 71)⟩,⟨Z1379,(R Z5304 u120 120),Z1379,Z1379⟩,⟨(R Z2241 u99 99),(R (R Z5749 u117 117) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3331,Z6758,Z3331,Z3331⟩⟩,⟨⟨Z621,Z4594,(R Z7762 u92 92),Z621⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5417 u127 127),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u16 Z2463 16),(R (R Z5832 u117 117) u120 120),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3591,Z6914,Z3591,Z3591⟩⟩,⟨⟨(R u84 Z902 84),(R Z4731 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1860,(R Z5508 u127 127),Z1860,Z1860⟩,⟨Z2694,Z6104,Z2694,Z2694⟩,⟨Z3809,Z7084,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z87,(R Z4311 u127 127),Z7326,Z87⟩,⟨Z1182,(R Z5054 u120 120),Z1182,Z1182⟩,⟨Z2057,(R Z5644 u120 120),Z2057,Z2057⟩,⟨(R u57 Z3032 57),(R Z6560 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4483,Z7637,(R u65 Z431 65)⟩,⟨(R u12 Z1406 12),(R Z5323 u117 117),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2295,(R Z5778 u127 127),Z2295,Z2295⟩,⟨Z3386,Z6812,Z3386,Z3386⟩⟩,⟨⟨Z695,(R Z4640 u120 120),Z7835,Z695⟩,⟨Z1732,Z5434,Z1732,Z1732⟩,⟨Z2576,(R Z5853 u117 117),Z2576,Z2576⟩,⟨Z3645,Z6966,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z952 84),Z4946,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1902,(R (R Z5528 u93 93) u117 117),Z1902,Z1902⟩,⟨(R u126 Z2816 126),Z6188,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3881,(R Z7135 u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4356 u117 117),Z7383,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5234 u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z5686 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3198 126),Z6668,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4512 u127 127),Z7685,(R Z489 u76 76)⟩,⟨Z1553,Z5371,Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z5796,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3495,Z6848,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z725 7),(R Z4671 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z5461 u120 120),Z1758,Z1758⟩,⟨Z2620,(R (R (R Z5870 u117 117) u120 120) u127 127),Z2620,Z2620⟩,⟨Z3708,(R Z6995 u92 92),Z3708,Z3708⟩⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R Z4968 u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1951,(R Z5549 u93 93),Z1951,Z1951⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6272,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4100,Z7183,Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4119 u127 127),(R Z7205 u92 92),(R u1 Z7 1)⟩,⟨(R Z1044 u23 23),Z4979,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1960,(R Z5561 u93 93),Z1960,Z1960⟩,⟨Z2885,Z6352,Z2885,Z2885⟩⟩,⟨⟨Z267,(R Z4366 u127 127),Z7498,Z267⟩,⟨(R u121 Z1271 121),Z5248,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R Z5695 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3207 126),Z6704,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z496 12),Z4523,(R Z7694 u92 92),(R u12 Z496 12)⟩,⟨Z1566,Z5380,Z1566,Z1566⟩,⟨(R u126 Z2390 126),(R Z5801 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,Z6861,Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z4687,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1763,(R Z5470 u120 120),Z1763,Z1763⟩,⟨Z2635,Z5964,Z2635,Z2635⟩,⟨Z3716,Z7003,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4239 u117 117),Z7242,(R u65 Z29 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5009 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),Z6428,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4408 u93 93) u117 117),(R Z7568 u92 92),(R u71 Z318 71)⟩,⟨(R Z1340 u92 92),(R Z5289 u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u108 Z2177 108),Z5723,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6740,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u16 (R u12 Z558 12) 16),(R Z4575 u117 117),(R Z7742 u92 92),(R u16 (R u12 Z558 12) 16)⟩,⟨(R u64 Z1615 64),Z5406,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2428,(R Z5819 u117 117),Z2428,Z2428⟩,⟨Z3551,Z6896,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z856 65),(R Z4716 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u35 Z1825 35),(R Z5495 u117 117),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2669,Z6036,Z2669,Z2669⟩,⟨Z3778,Z7054,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4278,Z7270,(R u1 Z45 1)⟩,⟨(R u71 Z1158 71),(R Z5035 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2031,Z5630,Z2031,Z2031⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6504,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,Z4464,Z7599,Z387⟩,⟨(R Z1389 u92 92),(R (R Z5309 u117 117) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 Z2274 108),(R Z5758 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3357,Z6768,Z3357,Z3357⟩⟩,⟨⟨(R Z647 u79 79),(R Z4618 u127 127),Z7771,(R Z647 u79 79)⟩,⟨(R u65 Z1695 65),(R Z5422 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z5838,Z2507,Z2507⟩,⟨Z3608,(R Z6922 u92 92),Z3608,Z3608⟩⟩,⟨⟨Z908,Z4928,Z908,Z908⟩,⟨(R Z1867 u99 99),(R Z5513 u93 93),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u84 Z2707 84),Z6128,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3830,Z7107,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4320,(R Z7343 u92 92),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1206 u8 8) u23 23),Z5206,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨Z2071,(R Z5650 u120 120),Z2071,Z2071⟩,⟨(R u121 Z3058 121),Z6580,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z456 12),Z4491,(R Z7649 u92 92),(R u12 Z456 12)⟩,⟨Z1461,Z5340,Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5783 u117 117) u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,Z6823,Z3443,Z3443⟩⟩,⟨⟨Z703,Z4651,Z7846,Z703⟩,⟨Z1741,(R Z5440 u120 120),Z1741,Z1741⟩,⟨Z2589,(R (R Z5859 u117 117) u127 127),Z2589,Z2589⟩,⟨Z3661,Z6974,Z3661,Z3661⟩⟩,⟨⟨(R u84 Z1002 84),(R Z4952 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1921 u117 117),(R Z5534 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2827,Z6212,Z2827,Z2827⟩,⟨Z4064,Z7158,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4204,Z7219,(R u1 Z16 1)⟩,⟨(R Z1070 u93 93),Z4984,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1965,(R (R Z5569 u93 93) u120 120),Z1965,Z1965⟩,⟨(R u64 Z2895 64),(R Z6364 u92 92),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4375 u93 93),Z7510,(R Z271 u8 8)⟩,⟨Z1288,Z5258,Z1288,Z1288⟩,⟨Z2131,(R Z5699 u120 120),Z2131,Z2131⟩,⟨(R u64 Z3220 64),Z6713,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z535,Z4532,Z7699,Z535⟩,⟨(R Z1578 u23 23),(R Z5387 u120 120),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2401,(R Z5806 u127 127),Z2401,Z2401⟩,⟨Z3521,Z6881,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R Z4692 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u35 Z1771 35),Z5476,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2646,Z5984,Z2646,Z2646⟩,⟨Z3733,Z7037,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4247,(R Z7251 u92 92),(R u65 Z33 65)⟩,⟨Z1107,(R Z5018 u120 120),Z1107,Z1107⟩,⟨(R u7 Z1993 7),Z5601,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),Z6448,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4420 u93 93) u127 127),Z7577,(R u71 Z325 71)⟩,⟨Z1347,Z5296,Z1347,Z1347⟩,⟨(R u35 Z2207 35),(R Z5740 u120 120),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3320,Z6747,Z3320,Z3320⟩⟩,⟨⟨Z602,(R Z4580 u120 120),(R Z7747 u92 92),Z602⟩,⟨Z1634,Z5410,Z1634,Z1634⟩,⟨(R Z2449 u79 79),Z5823,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3568,Z6901,Z3568,Z3568⟩⟩,⟨⟨(R Z887 u20 20),(R Z4722 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1837,(R Z5500 u120 120),Z1837,Z1837⟩,⟨Z2677,Z6056,Z2677,Z2677⟩,⟨Z3787,(R Z7058 u92 92),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4290,Z7285,(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),(R Z5044 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,Z5636,Z2042,Z2042⟩,⟨(R u57 Z3019 57),Z6532,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4470,Z7620,(R u65 Z418 65)⟩,⟨Z1393,Z5315,Z1393,Z1393⟩,⟨(R u108 Z2282 108),(R Z5767 u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3375,Z6776,Z3375,Z3375⟩⟩,⟨⟨Z652,Z4624,Z7784,Z652⟩,⟨Z1712,(R Z5426 u93 93),Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z5844 u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z6949 u92 92),Z3613,Z3613⟩⟩,⟨⟨Z932,(R Z4933 u117 117),Z932,Z932⟩,⟨Z1879,(R (R Z5517 u93 93) u117 117),Z1879,Z1879⟩,⟨Z2735,Z6148,Z2735,Z2735⟩,⟨Z3854,Z7122,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4340,(R Z7354 u92 92),(R Z189 u76 76)⟩,⟨(R u84 Z1219 84),(R Z5218 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2079 u120 120),(R Z5669 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 Z3076 64),Z6600,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z476,(R Z4502 u120 120),Z7654,Z476⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5348 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2339,(R Z5788 u127 127),Z2339,Z2339⟩,⟨Z3456,(R Z6839 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4662 u120 120),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1749,Z5452,Z1749,Z1749⟩,⟨Z2607,(R (R Z5863 u117 117) u120 120),Z2607,Z2607⟩,⟨Z3677,Z6981,Z3677,Z3677⟩⟩,⟨⟨(R u84 Z1009 84),Z4957,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1925,(R Z5540 u93 93),Z1925,Z1925⟩,⟨Z2839,Z6240,Z2839,Z2839⟩,⟨Z4079,Z7172,Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4215,Z7227,(R u65 Z20 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4990 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1972,(R (R Z5577 u93 93) u117 117),Z1972,Z1972⟩,⟨(R u57 Z2939 57),Z6392,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z291,(R Z4388 u93 93),Z7520,Z291⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5265 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5703 u117 117),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6720,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4547,Z7724,(R (R Z544 u76 76) u79 79)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5394 u120 120),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2409,(R Z5810 u127 127),Z2409,Z2409⟩,⟨Z3530,Z6887,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z840 65),(R Z4700 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u35 (R Z1788 u3 3) 35),Z5481,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2661,Z5996,Z2661,Z2661⟩,⟨Z3739,(R Z7043 u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4254,(R Z7256 u92 92),(R u1 Z37 1)⟩,⟨Z1116,Z5023,Z1116,Z1116⟩,⟨(R u71 Z2007 71),(R Z5616 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),Z6464,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4442,(R Z7588 u92 92),(R u71 Z332 71)⟩,⟨Z1363,Z5301,Z1363,Z1363⟩,⟨(R u108 Z2221 108),Z5745,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3326,(R Z6754 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z615,(R Z4587 u127 127),(R Z7758 u92 92),Z615⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R Z5414 u117 117) u127 127),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5828 u117 117),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3574,(R Z6907 u92 92),Z3574,Z3574⟩⟩,⟨⟨Z897,(R (R Z4727 u120 120) u127 127),Z897,Z897⟩,⟨Z1857,(R (R Z5505 u117 117) u127 127),Z1857,Z1857⟩,⟨(R Z2689 u20 20),Z6084,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3805,Z7063,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4303 u120 120),Z7314,(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),(R Z5050 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u8 8),(R Z5640 u120 120),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u57 Z3029 57),(R Z6548 u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4476,Z7631,(R u65 Z427 65)⟩,⟨(R u12 Z1400 12),Z5320,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5774,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3382,Z6806,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z663 16),Z4632,Z7796,(R u16 Z663 16)⟩,⟨Z1726,Z5431,Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R Z5850 u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,(R Z6961 u92 92),Z3641,Z3641⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z4939,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1894,(R Z5522 u93 93),Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),Z6172,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3866,(R Z7131 u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4346,(R Z7360 u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,(R Z5227 u93 93),Z1235,Z1235⟩,⟨Z2083,(R Z5677 u120 120),Z2083,Z2083⟩,⟨(R (R Z3119 u92 92) u128 128),Z6628,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z486,Z4507,Z7673,Z486⟩,⟨(R u126 Z1544 126),(R Z5362 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2346,(R Z5793 u120 120),Z2346,Z2346⟩,⟨Z3472,(R Z6845 u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),Z4667,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,Z5456,Z1755,Z1755⟩,⟨Z2612,(R (R Z5867 u120 120) u127 127),Z2612,Z2612⟩,⟨Z3694,Z6990,Z3694,Z3694⟩⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z4965 u127 127),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1946 u46 46),(R Z5544 u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6256 u92 92),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4091,(R Z7178 u92 92),Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4224,Z7233,(R u65 Z25 65)⟩,⟨Z1082,Z5005,Z1082,Z1082⟩,⟨Z1976,(R (R Z5582 u93 93) u117 117),Z1976,Z1976⟩,⟨(R u57 Z2946 57),(R Z6410 u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,(R Z4396 u93 93),(R Z7529 u92 92),Z296⟩,⟨(R Z1336 u92 92),(R Z5276 u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u108 Z2166 108),(R Z5707 u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6732,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4562,(R Z7736 u92 92),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1606,(R Z5402 u127 127),Z1606,Z1606⟩,⟨Z2423,(R (R Z5815 u120 120) u127 127),Z2423,Z2423⟩,⟨Z3545,(R Z6891 u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),(R Z4708 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u35 Z1819 35),Z5489,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R Z2665 u99 99),Z6024,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3756,Z7048,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4266,Z7263,(R u1 Z41 1)⟩,⟨Z1125,Z5030,Z1125,Z1125⟩,⟨(R u71 Z2019 71),Z5625,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6488,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4458 u120 120),(R Z7594 u92 92),(R u71 Z364 71)⟩,⟨Z1384,Z5305,Z1384,Z1384⟩,⟨(R u108 Z2269 108),(R Z5750 u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3337,Z6759,Z3337,Z3337⟩⟩,⟨⟨Z623,Z4595,(R Z7766 u92 92),Z623⟩,⟨(R u1 Z1666 1),(R Z5418 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 (R u16 Z2464 16) 64),(R (R Z5834 u117 117) u127 127),(R u64 (R u16 Z2464 16) 64),(R u64 (R u16 Z2464 16) 64)⟩,⟨Z3593,Z6918,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z903 84),(R Z4732 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z1861 108),(R Z5509 u93 93),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u84 Z2696 84),Z6108,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3818,(R Z7085 u92 92),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4312 u127 127),Z7329,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1197,(R (R Z5055 u120 120) u127 127),Z1197,Z1197⟩,⟨Z2058,(R Z5646 u127 127),Z2058,Z2058⟩,⟨(R u57 Z3034 57),(R Z6562 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z436,Z4486,Z7641,Z436⟩,⟨Z1407,(R Z5324 u120 120),Z1407,Z1407⟩,⟨Z2308,(R Z5779 u117 117),Z2308,Z2308⟩,⟨Z3388,Z6815,Z3388,Z3388⟩⟩,⟨⟨(R Z699 u80 80),Z4644,Z7836,(R Z699 u80 80)⟩,⟨Z1734,Z5435,Z1734,Z1734⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5854 u120 120),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3647,Z6968,Z3647,Z3647⟩⟩,⟨⟨Z969,Z4947,Z969,Z969⟩,⟨Z1908,(R (R Z5529 u93 93) u120 120),Z1908,Z1908⟩,⟨(R u126 Z2818 126),Z6192,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3927,(R Z7136 u92 92),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4358 u120 120),Z7385,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1251 57),(R Z5243 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2115 121),Z5687,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3199 126),Z6672,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4515,Z7687,(R Z490 u76 76)⟩,⟨Z1554,(R Z5372 u127 127),Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z5797,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3498,Z6850,Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u12 Z765 12) 16),(R Z4672 u127 127),(R u16 (R u12 Z765 12) 16),(R u16 (R u12 Z765 12) 16)⟩,⟨Z1759,Z5462,Z1759,Z1759⟩,⟨(R u35 Z2623 35),(R (R Z5871 u117 117) u127 127),(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3710,(R Z6996 u92 92),Z3710,Z3710⟩⟩,⟨⟨(R (R u84 Z1022 84) u92 92),(R Z4971 u93 93),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1952,(R (R Z5550 u93 93) u127 127),Z1952,Z1952⟩,⟨(R (R Z2876 u120 120) u127 127),Z6276,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4104,Z7185,Z4104,Z4104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4120 u127 127),Z7209,(R u1 Z13 1)⟩,⟨(R Z1046 u23 23),Z4981,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1961,(R (R Z5562 u93 93) u117 117),Z1961,Z1961⟩,⟨(R u64 Z2886 64),Z6356,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4368 u127 127),(R Z7502 u92 92),(R Z268 u8 8)⟩,⟨(R u121 Z1276 121),(R Z5255 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z5696,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3208 126),Z6708,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z499 12),Z4524,(R Z7695 u92 92),(R u12 Z499 12)⟩,⟨Z1569,(R Z5381 u127 127),Z1569,Z1569⟩,⟨(R u126 Z2391 126),Z5802,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3506,Z6871,Z3506,Z3506⟩⟩,⟨⟨(R u16 (R Z782 u8 8) 16),Z4688,(R u16 (R Z782 u8 8) 16),(R u16 (R Z782 u8 8) 16)⟩,⟨Z1764,(R Z5472 u127 127),Z1764,Z1764⟩,⟨Z2640,Z5968,Z2640,Z2640⟩,⟨Z3718,Z7011,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4240 u117 117),Z7245,(R u65 Z30 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5013,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z5595 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z6432,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4411 u93 93) u120 120),Z7572,(R u71 Z319 71)⟩,⟨Z1341,(R Z5291 u127 127),Z1341,Z1341⟩,⟨Z2187,(R Z5731 u127 127),Z2187,Z2187⟩,⟨Z3317,Z6742,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z560 12),(R Z4576 u117 117),(R Z7743 u92 92),(R u12 Z560 12)⟩,⟨(R u16 Z1623 16),(R Z5407 u127 127),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2429,(R Z5820 u120 120),Z2429,Z2429⟩,⟨Z3563,Z6898,Z3563,Z3563⟩⟩,⟨⟨Z864,(R (R Z4718 u117 117) u127 127),Z864,Z864⟩,⟨(R u35 Z1828 35),(R Z5496 u120 120),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2671,Z6040,Z2671,Z2671⟩,⟨Z3780,Z7055,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4279,Z7278,(R u65 Z62 65)⟩,⟨(R u71 Z1161 71),(R Z5039 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2033,(R Z5631 u127 127),Z2033,Z2033⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6512,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4466 u127 127),Z7602,(R u1 Z392 1)⟩,⟨(R Z1390 u92 92),(R Z5310 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 Z2276 108),(R Z5760 u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3359,(R Z6769 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4619 u127 127),Z7774,(R (R Z649 u79 79) u93 93)⟩,⟨(R u65 Z1703 65),(R Z5423 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R Z5840 u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,Z6923,Z3609,Z3609⟩⟩,⟨⟨Z910,Z4930,Z910,Z910⟩,⟨Z1871,(R Z5514 u93 93),Z1871,Z1871⟩,⟨(R u84 Z2708 84),(R Z6130 u92 92),(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3833,(R Z7108 u92 92),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4322,Z7344,(R u84 Z179 84)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5208 u93 93),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z2074,(R (R Z5651 u120 120) u127 127),Z2074,Z2074⟩,⟨(R u121 Z3059 121),Z6584,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z459,Z4494,(R Z7650 u92 92),Z459⟩,⟨(R (R Z1469 u30 30) u61 61),Z5343,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5785 u117 117) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3446,Z6828,Z3446,Z3446⟩⟩,⟨⟨(R Z704 u80 80),Z4654,Z7848,(R Z704 u80 80)⟩,⟨Z1743,Z5441,Z1743,Z1743⟩,⟨Z2596,(R Z5860 u120 120),Z2596,Z2596⟩,⟨Z3663,Z6976,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z1003 84),Z4953,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1922 u117 117),(R Z5535 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2830,Z6216,Z2830,Z2830⟩,⟨(R Z4067 u93 93),Z7160,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4206,Z7221,(R u1 Z17 1)⟩,⟨(R Z1072 u117 117),Z4985,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1966,(R (R Z5571 u93 93) u127 127),Z1966,Z1966⟩,⟨(R u64 Z2896 64),Z6368,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z287,(R Z4383 u93 93),Z7511,Z287⟩,⟨Z1302,Z5259,Z1302,Z1302⟩,⟨Z2136,Z5700,Z2136,Z2136⟩,⟨(R u64 Z3221 64),Z6715,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4539 u117 117),Z7720,(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1579 u23 23),Z5388,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2402,(R Z5807 u117 117),Z2402,Z2402⟩,⟨Z3522,Z6883,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),(R Z4696 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u35 Z1773 35),(R Z5478 u120 120),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2652,Z5988,Z2652,Z2652⟩,⟨Z3735,Z7040,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4248,(R Z7252 u92 92),(R u65 Z34 65)⟩,⟨Z1108,Z5019,Z1108,Z1108⟩,⟨(R u35 (R u7 Z1995 7) 35),Z5602,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u121 Z2955 121),Z6452,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4422,(R Z7578 u92 92),(R u71 Z326 71)⟩,⟨Z1349,(R Z5297 u127 127),Z1349,Z1349⟩,⟨(R Z2212 u44 44),Z5741,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3321,Z6748,Z3321,Z3321⟩⟩,⟨⟨Z606,Z4583,(R Z7754 u92 92),Z606⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5411 u127 127),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5824 u117 117),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3569,Z6903,Z3569,Z3569⟩⟩,⟨⟨(R Z888 u20 20),(R Z4723 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1844 u44 44),(R Z5502 u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2678,Z6060,Z2678,Z2678⟩,⟨Z3795,Z7059,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4291,Z7290,(R u65 Z66 65)⟩,⟨(R u71 Z1169 71),(R Z5046 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z5637 u127 127),Z2044,Z2044⟩,⟨(R u57 Z3020 57),(R Z6536 u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4471,Z7621,(R u65 Z421 65)⟩,⟨Z1395,Z5317,Z1395,Z1395⟩,⟨(R u108 Z2285 108),Z5768,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3376,Z6794,Z3376,Z3376⟩⟩,⟨⟨(R u16 Z653 16),Z4627,Z7785,(R u16 Z653 16)⟩,⟨Z1720,(R (R Z5427 u93 93) u117 117),Z1720,Z1720⟩,⟨(R u121 Z2541 121),(R Z5846 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z6953,Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z4934 u120 120),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1885,(R (R Z5518 u93 93) u120 120),Z1885,Z1885⟩,⟨(R (R Z2740 u54 54) u61 61),Z6152,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3859,Z7127,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z194,Z4342,(R Z7356 u92 92),Z194⟩,⟨Z1222,(R Z5219 u120 120),Z1222,Z1222⟩,⟨(R Z2080 u120 120),(R Z5671 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u64 Z3089 64),Z6608,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z483,(R Z4503 u120 120),Z7659,Z483⟩,⟨(R u126 Z1539 126),(R Z5349 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2342,Z5789,Z2342,Z2342⟩,⟨Z3458,(R Z6840 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4663 u120 120),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1750,(R Z5453 u127 127),Z1750,Z1750⟩,⟨Z2608,(R Z5864 u117 117),Z2608,Z2608⟩,⟨Z3689,(R Z6982 u92 92),Z3689,Z3689⟩⟩,⟨⟨(R u84 Z1012 84),Z4958,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1928,(R (R Z5541 u93 93) u127 127),Z1928,Z1928⟩,⟨Z2842,Z6244,Z2842,Z2842⟩,⟨Z4083,Z7175,Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4216,(R Z7228 u92 92),(R u65 Z21 65)⟩,⟨Z1076,Z4997,Z1076,Z1076⟩,⟨Z1973,(R (R Z5578 u93 93) u120 120),Z1973,Z1973⟩,⟨(R u57 Z2940 57),Z6400,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z293,(R Z4390 u93 93),(R Z7525 u92 92),Z293⟩,⟨(R (R Z1314 u30 30) u58 58),Z5270,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5704 u117 117) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6721 u92 92),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z4551 u127 127),Z7730,(R u16 (R u12 Z547 12) 16)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5396 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2413,(R (R Z5811 u117 117) u120 120),Z2413,Z2413⟩,⟨Z3531,Z6888,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),Z4704,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u35 (R Z1790 u3 3) 35),Z5483,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R Z2662 u99 99),Z6008,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3741,Z7044,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4256,Z7259,(R u1 Z38 1)⟩,⟨Z1118,(R Z5026 u120 120),Z1118,Z1118⟩,⟨(R u71 Z2012 71),Z5617,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2959 121),Z6472,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4452,(R Z7589 u92 92),(R (R u71 Z333 71) u79 79)⟩,⟨Z1364,(R Z5302 u127 127),Z1364,Z1364⟩,⟨(R u108 Z2222 108),(R Z5746 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3327,Z6755,Z3327,Z3327⟩⟩,⟨⟨Z618,Z4591,(R Z7760 u92 92),Z618⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z5415 u120 120),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨Z2454,(R Z5829 u120 120),Z2454,Z2454⟩,⟨Z3575,Z6909,Z3575,Z3575⟩⟩,⟨⟨Z899,(R (R Z4728 u120 120) u127 127),Z899,Z899⟩,⟨(R u108 Z1858 108),(R Z5506 u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2690 u20 20),Z6092,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3806,Z7065,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4306,(R Z7322 u92 92),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),(R (R Z5051 u117 117) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u8 8),(R Z5642 u127 127),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u57 Z3030 57),(R Z6550 u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4478,(R Z7633 u92 92),(R u65 Z428 65)⟩,⟨Z1401,Z5321,Z1401,Z1401⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5776 u120 120),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3384,(R Z6808 u92 92),Z3384,Z3384⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4635 u117 117),Z7810,(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,Z5432,Z1729,Z1729⟩,⟨(R Z2556 u117 117),(R (R Z5851 u120 120) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3642,Z6963,Z3642,Z3642⟩⟩,⟨⟨(R u84 Z945 84),Z4940,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1897,(R Z5524 u93 93),Z1897,Z1897⟩,⟨(R Z2745 u61 61),Z6180,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3868,(R Z7132 u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4350,Z7364,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5231 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R Z5679 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6656,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4508,Z7675,(R Z487 u76 76)⟩,⟨(R u126 Z1545 126),Z5364,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2347,Z5794,Z2347,Z2347⟩,⟨Z3488,(R Z6846 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z722 7),Z4668,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,Z5459,Z1756,Z1756⟩,⟨Z2613,(R Z5868 u127 127),Z2613,Z2613⟩,⟨Z3696,Z6991,Z3696,Z3696⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4966 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5546 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6260,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4092,Z7179,Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4227,Z7235,(R u65 Z26 65)⟩,⟨Z1088,Z5006,Z1088,Z1088⟩,⟨Z1977,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6412 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,(R Z4402 u93 93),(R Z7530 u92 92),Z297⟩,⟨(R Z1337 u92 92),(R Z5282 u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2171,Z5712,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6735,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u16 (R u12 Z552 12) 16),Z4563,(R Z7738 u92 92),(R u16 (R u12 Z552 12) 16)⟩,⟨Z1611,Z5403,Z1611,Z1611⟩,⟨Z2425,(R Z5816 u127 127),Z2425,Z2425⟩,⟨Z3546,Z6892,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4711 u117 117) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u35 Z1821 35),(R Z5491 u120 120),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2666,Z6028,Z2666,Z2666⟩,⟨Z3763,Z7050,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4274,Z7264,(R u1 Z42 1)⟩,⟨Z1126,Z5031,Z1126,Z1126⟩,⟨(R u71 Z2023 71),Z5627,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z6492,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4459 u120 120),(R Z7595 u92 92),(R u71 Z366 71)⟩,⟨Z1385,(R Z5306 u127 127),Z1385,Z1385⟩,⟨(R u108 Z2270 108),(R (R Z5751 u120 120) u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3351,Z6761,Z3351,Z3351⟩⟩,⟨⟨Z625,Z4596,(R Z7767 u92 92),Z625⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5419 u93 93),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u108 Z2485 108),(R Z5835 u120 120),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3594,Z6919,Z3594,Z3594⟩⟩,⟨⟨(R u84 Z904 84),Z4921,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z1862 108),(R Z5510 u93 93),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2700,Z6116,Z2700,Z2700⟩,⟨Z3821,Z7089,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4316 u93 93),(R Z7333 u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5056 u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2061,(R (R Z5647 u117 117) u120 120),Z2061,Z2061⟩,⟨(R u121 Z3046 121),(R Z6564 u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z4487,Z7642,Z440⟩,⟨(R u12 Z1410 12),(R Z5326 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2310,(R Z5780 u120 120),Z2310,Z2310⟩,⟨Z3390,Z6817,Z3390,Z3390⟩⟩,⟨⟨(R Z700 u80 80),(R Z4646 u127 127),Z7840,(R Z700 u80 80)⟩,⟨Z1735,Z5437,Z1735,Z1735⟩,⟨(R (R Z2582 u54 54) u58 58),Z5855,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3649,Z6970,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z997 84),(R Z4949 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1918 u117 117),(R Z5530 u93 93),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6194 u92 92),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z4055,Z7139,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4360 u120 120),Z7386,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1253 57),(R Z5244 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2117 121),(R Z5690 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),Z6680,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z491,Z4516,(R Z7688 u92 92),Z491⟩,⟨Z1557,Z5376,Z1557,Z1557⟩,⟨(R u126 Z2384 126),(R Z5798 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,Z6851,Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z4682 u120 120),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1760,(R Z5463 u127 127),Z1760,Z1760⟩,⟨(R u35 Z2625 35),(R (R Z5872 u120 120) u127 127),(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3712,(R Z6998 u92 92),Z3712,Z3712⟩⟩,⟨⟨Z1023,(R (R Z4975 u93 93) u117 117),Z1023,Z1023⟩,⟨Z1953,(R Z5551 u93 93),Z1953,Z1953⟩,⟨(R (R Z2877 u117 117) u127 127),Z6284,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4108 u117 117),Z7187,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36817 ok36817)
