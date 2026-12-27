import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s35072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 8412697165899917639704) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 1144050653250650184) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857656139978) (lf 7969786154746709934100) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 9887652990688889487364) (lf 1008889888475185176) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068262641749675245580) (lf 1053962166686400552) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 679955) (lf 1103489670777962516) (lf 679955) (lf 679955)) (node (lf 2040053) (lf 7969876235535350530084) (lf 2040053) (lf 2040053))) (node (node (lf 10268876947) (lf 139646432870411) (lf 10268876947) (lf 10268876947)) (node (lf 169328347856932) (lf 9150620983040286703660) (lf 169328347856932) (lf 169328347856932)) (node (lf 999920078253867162) (lf 882787999464062998) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162371) (lf 8781587035567761784900) (lf 3162371) (lf 3162371))) (node (node (lf 14832328845) (lf 1117015862219309152) (lf 14832328845) (lf 14832328845)) (node (lf 17114325175) (lf 8265123229802647207990) (lf 17114325175) (lf 17114325175)) (node (lf 6778806339) (lf 1071971069651173456) (lf 6778806339) (lf 6778806339)) (lf 3522861))) (node (node (node (lf 1335431) (lf 3506539) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 9371981900930087698456) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053955576127045770) (lf 8486529217773582450784) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13503516619794991923246) (lf 7969732112650693017622) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695889) (lf 9060286504) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 1144042956669141032) (lf 3288719399) (lf 3288719399)) (node (lf 14564352151) (lf 1103473179177041956) (lf 14564352151) (lf 14564352151)) (node (lf 16577781943) (lf 936849888703545382) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 1008911876090232843) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505339063) (lf 1008911876090232884) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195727) (lf 891800696276959264) (lf 123710025195727) (lf 123710025195727)) (lf 3244301)) (node (node (lf 6375596059) (lf 1117021358502264843) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 9150639002936354357302) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442787) (lf 7969660049559096819724) (lf 15772442787) (lf 15772442787)) (lf 3162431))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 105557411659816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495254455284170764) (lf 9372063008604333998182) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 9372022478413690945710) (lf 7010501426313609642016) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5436088337) (lf 94567060275244) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 8633895976193365557292) (lf 12819226791) (lf 12819226791)) (node (lf 1108004269683425430) (lf 134702523875376) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2105589) (lf 882809992917844030) (lf 2105589) (lf 2105589))) (node (node (lf 119307280507017) (lf 126452897726536) (lf 119307280507017) (lf 119307280507017)) (node (lf 136352328261814) (lf 1053962166686400564) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018385) (lf 936839991085629478) (lf 53332690018385) (lf 53332690018385)) (lf 3408153)) (node (node (lf 53330676293663) (lf 8412490000317058220056) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161600707) (lf 8412724209487914467392) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 7674611223571009454092) (lf 61029808136231) (lf 61029808136231)) (lf 3408201))) (node (node (node (lf 684626317392527492) (lf 3441023) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994466657705893576714) (lf 105557948629032) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 134703328854084) (lf 13893198023) (lf 13893198023)) (node (lf 1007667) (lf 828753601907441700) (lf 1007667) (lf 1007667))) (node (node (lf 5570207763) (lf 119855827861556) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 8265123224305089069100) (lf 12953460909) (lf 12953460909)) (node (lf 16711884953) (lf 720657313366802452) (lf 16711884953) (lf 16711884953)) (node (lf 140203773386943) (lf 972891881070067792) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7969822190145161576584) (lf 1053962166686400523) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823216672815) (lf 1144042956669141044) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345490593) (lf 130854232850542) (lf 141302345490593) (lf 141302345490593)) (lf 3211559)) (node (node (lf 106113677861009) (lf 9150404799263056248856) (lf 106113677861009) (lf 106113677861009)) (node (lf 15302435010) (lf 1053962166686400584) (lf 15302435010) (lf 15302435010)) (node (lf 2040037) (lf 8191327223218675843084) (lf 2040037) (lf 2040037)) (lf 3490133)))) (node (node (node (node (lf 548875) (lf 3457381) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 9371927857734559154200) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460473106039095364) (lf 9150593986731289870426) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1071985919098699946) (lf 7674701299961603538964) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 139275) (lf 1053925882802143243) (lf 139275) (lf 139275)) (node (lf 11068532859376786243596) (lf 1035951066443415592) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569923) (lf 134702523662358) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 8191246171619522560036) (lf 8121147495) (lf 8121147495))) (node (node (lf 84022336846697872777953286) (lf 100060390408203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 9372062976718496792620) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 999881589775908886) (lf 15101305051) (lf 15101305051)) (node (lf 3252619) (lf 8191264204709729747014) (lf 3252619) (lf 3252619))) (node (node (lf 87971266199692) (lf 1053967664244621323) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200551833759) (lf 9371927874227233570870) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913024035) (lf 5682263784414951669772) (lf 6913024035) (lf 6913024035)) (lf 3309873))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 94561490010152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436432453) (lf 8634112177562782056544) (lf 5436432453) (lf 5436432453)) (node (lf 17114718443) (lf 891813891356016662) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302663) (lf 125351036780551) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 981879282806980652) (lf 4228243499) (lf 4228243499)) (node (lf 16577667271) (lf 1103486373316771876) (lf 16577667271) (lf 16577667271)) (node (lf 25233924214) (lf 7969849215037097885734) (lf 25233924214) (lf 25233924214))) (node (node (lf 48930482233367) (lf 1116998268757737483) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322647) (lf 1116998268757737524) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114603743) (lf 1071944681372106784) (lf 17114603743) (lf 17114603743)) (lf 3244303)) (node (node (lf 10805829787) (lf 83566373699608) (lf 10805829787) (lf 10805829787)) (node (lf 1153027620231119008) (lf 1008911876090298432) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 59930162274341) (lf 7453160222693544607756) (lf 59930162274341) (lf 59930162274341)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 125351036878888) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 134703328747588) (lf 6376005711) (lf 6376005711)) (node (lf 16040730801) (lf 7969732118148251156512) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879456909) (lf 1026915279751708683) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 8043645201829859950636) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510288969) (lf 134704134553680) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 972881985465417790) (lf 2089087) (lf 2089087))) (node (node (lf 119307817394325) (lf 136347495497735) (lf 119307817394325) (lf 119307817394325)) (node (lf 136352328261784) (lf 1035951066443415604) (lf 136352328261784) (lf 136352328261784)) (node (lf 1585320401457315920) (lf 101166882029616) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244315)) (node (node (lf 10625756950164884619280) (lf 83567715975192) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8338874188302428700867) (lf 8486529200181396406336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911075) (lf 882806691430170636) (lf 16040911075) (lf 16040911075)) (lf 3375437))) (node (node (node (lf 83572548509830) (lf 9060024331) (lf 83572548509830) (lf 83572548509830)) (node (lf 11611234467) (lf 1035933474257109032) (lf 11611234467) (lf 11611234467)) (node (lf 16040714439) (lf 134704671031384) (lf 16040714439) (lf 16040714439)) (node (lf 13651140118577370775602) (lf 828759099465662500) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10403094675) (lf 123154362794036) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9150566939844758159404) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 855765302188163092) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061708313116862) (lf 1071975470918910040) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1270064574753816586) (lf 1117012562409111563) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 96114251527134608588390430) (lf 8265006136212335362102) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 141302345441489) (lf 999903580008464446) (lf 141302345441489) (lf 141302345441489)) (lf 3326247)) (node (node (lf 8265006124671624741008) (lf 8265006119719660945432) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125357547602052) (lf 1035951066443415624) (lf 125357547602052) (lf 125357547602052)) (node (lf 59930565173323) (lf 7969714097152671875092) (lf 59930565173323) (lf 59930565173323)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 9150593950447406153752) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 9150612001129799385178) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 7674755343157132083220) (lf 893029) (lf 893029))) (node (node (lf 647179) (lf 1116976279800709144) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 1035953265466703912) (lf 97318390243469) (lf 97318390243469)) (node (lf 5570600981) (lf 1103475377529241626) (lf 5570600981) (lf 5570600981)) (node (lf 7986798647) (lf 8191327236412815376420) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632915856606773254) (lf 1026920779659116598) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 1008906378532012084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 792718205939744794) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326211) (lf 8781650092559614853200) (lf 3326211) (lf 3326211))) (node (node (lf 120957017686156) (lf 1117018061242564708) (lf 120957017686156) (lf 120957017686156)) (node (lf 175926223028272) (lf 9371954895824997842998) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 6272559594774731063308) (lf 15504023779) (lf 15504023779)) (lf 3473717))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 981879282806915112) (lf 1368103) (lf 1368103)) (node (lf 5033730061) (lf 9372063005305799114848) (lf 5033730061) (lf 5033730061)) (node (lf 16040911055) (lf 8781587010278994346006) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 126453166161960) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 1053936877918650412) (lf 7449600047) (lf 7449600047)) (node (lf 14967005335) (lf 1103512761596231716) (lf 14967005335) (lf 14967005335)) (node (lf 16712130745) (lf 8781623047872106397734) (lf 16712130745) (lf 16712130745))) (node (node (lf 88520954929301) (lf 119856096297032) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076626847213796245654) (lf 125351037042740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070927) (lf 891802895300214820) (lf 14967070927) (lf 14967070927)) (lf 3195157)) (node (node (lf 10671579287) (lf 1035911484024356888) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 1116998268757803072) (lf 4765294659) (lf 4765294659)) (node (lf 13134568224772871192612) (lf 7453205258689818394636) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3506497))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 139646432870440) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 134700510281754) (lf 7449731147) (lf 7449731147)) (node (lf 17248690353) (lf 7231871362397781671968) (lf 17248690353) (lf 17248690353))) (node (node (lf 14026940553) (lf 1116987274648551468) (lf 14026940553) (lf 14026940553)) (node (lf 91880723694654925561987088) (lf 9150449846254446313516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5973286937) (lf 1103500668712976446) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544902529086) (lf 936856486981271620) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715631349897) (lf 139647037456456) (lf 101715631349897) (lf 101715631349897)) (node (lf 12013887643) (lf 1035953265466703924) (lf 12013887643) (lf 12013887643)) (node (lf 123710025212121) (lf 972874285662797872) (lf 123710025212121) (lf 123710025212121)) (lf 3178785)) (node (node (lf 15100813471) (lf 1035911484024455192) (lf 15100813471) (lf 15100813471)) (node (lf 598085) (lf 8634112159970596012096) (lf 598085) (lf 598085)) (node (lf 16040911047) (lf 999900281742016524) (lf 16040911047) (lf 16040911047)) (lf 3178833))) (node (node (node (lf 352267) (lf 83571943735320) (lf 352267) (lf 352267)) (node (lf 15772016811) (lf 125351037042728) (lf 15772016811) (lf 15772016811)) (node (lf 6510223433) (lf 1103466580496564236) (lf 6510223433) (lf 6510223433)) (node (lf 2007219) (lf 882806693040783396) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 125353654517812) (lf 12013723795) (lf 12013723795)) (node (lf 3691405347) (lf 8634085127377715462188) (lf 3691405347) (lf 3691405347)) (node (lf 12765696389844702937114) (lf 972858892500008980) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249067233) (lf 7674737351848366751806) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269907) (lf 1026943867054456843) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 9150449851752004452406) (lf 17114341567) (lf 17114341567)) (node (lf 8302034753247350751392) (lf 999906878543347780) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522857)) (node (node (lf 6644080675) (lf 981868287690866712) (lf 6644080675) (lf 6644080675)) (node (lf 56630151028807) (lf 1035953265466703944) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609002) (lf 7674584206371291693076) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 29140078338053) (lf 9150611964845915668504) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206509461699) (lf 9371981937213971415130) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826438324327) (lf 8781370837496880168982) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 100064618266664) (lf 1187979) (lf 1187979)) (node (lf 95119165653132) (lf 1053968763756265512) (lf 95119165653132) (lf 95119165653132)) (node (lf 186922480205844) (lf 909811795379175450) (lf 186922480205844) (lf 186922480205844)) (node (lf 17114783975) (lf 855785095410728998) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671562903) (lf 1116992771199516683) (lf 10671562903) (lf 10671562903)) (node (lf 101717107957927) (lf 1116992771199516724) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451359) (lf 972862191034892314) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 4228128799) (lf 1117019159478976523) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 9371972910223507357750) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772475619) (lf 7231790286609372577804) (lf 15772475619) (lf 15772475619)) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 56628003282983) (lf 1053936877918584872) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495254455284219972) (lf 9371999957110039068772) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 131407411994831) (lf 828759098794573850) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731789) (lf 139646432772107) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 8043600165833586163756) (lf 16040468655) (lf 16040468655)) (node (lf 16577519767) (lf 1103500667102363686) (lf 16577519767) (lf 16577519767)) (node (lf 1007723) (lf 972878686393663536) (lf 1007723) (lf 1007723))) (node (node (lf 88520954929289) (lf 125351037042695) (lf 88520954929289) (lf 88520954929289)) (node (lf 136902151184567) (lf 139646433034292) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114587343) (lf 101166210940966) (lf 17114587343) (lf 17114587343)) (lf 3227927)) (node (node (lf 14966579351) (lf 774702702281457688) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 8486484164185122619456) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 828753600296828940) (lf 15369543845) (lf 15369543845)) (lf 3227975))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 162730472685604) (lf 1026920777309929512) (lf 162730472685604) (lf 162730472685604)) (node (lf 14027448523) (lf 134701584023594) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 7674701306558673305632) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252833928) (lf 105557411659787) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 1035922479140896812) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 891789701160681484) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304358887615) (lf 936857586492899398) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6789122479188201341064) (lf 1026940568519524359) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11946770586) (lf 1053968763756265524) (lf 11946770586) (lf 11946770586)) (node (lf 141302345490649) (lf 111063023550538) (lf 141302345490649) (lf 141302345490649)) (lf 3178789)) (node (node (lf 15100813465) (lf 819738699897421848) (lf 15100813465) (lf 15100813465)) (node (lf 55530236715013) (lf 9372062987713613070400) (lf 55530236715013) (lf 55530236715013)) (node (lf 9076870067985174806694) (lf 7674755338759085572108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375445))) (node (node (node (lf 1400971) (lf 83567715745803) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 139646433034280) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329751184) (lf 1103464382010146836) (lf 123159329751184) (lf 123159329751184)) (node (lf 1859795) (lf 7674701308757696561188) (lf 1859795) (lf 1859795))) (node (node (lf 3556941843) (lf 128652189450292) (lf 3556941843) (lf 3556941843)) (node (lf 12282388627) (lf 8634103141776224976940) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 738672811387944982) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018049) (lf 8191327250706466537534) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805797005) (lf 1053965467436007520) (lf 10805797005) (lf 10805797005)) (node (lf 140200686117039) (lf 1035927976699035702) (lf 140200686117039) (lf 140200686117039)) (node (lf 9445746396616225063072) (lf 972886380290703430) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3375405)) (node (node (lf 11476967587) (lf 1053925882802536472) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 1117019159478976584) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411962059) (lf 7674593213570546450452) (lf 131407411962059) (lf 131407411962059)) (lf 3408225))))) (node (node (node (node (node (lf 286727) (lf 3375461) (lf 286727) (lf 286727)) (node (lf 15235080355) (lf 8486484142194890063896) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 8412724223781565628506) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857656139946) (lf 882806691967041556) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 11611021453) (lf 1008889885857349643) (lf 11611021453) (lf 11611021453)) (node (lf 11068532859376786292772) (lf 1117012562409111592) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1794259) (lf 1103496267847827476) (lf 1794259) (lf 1794259)) (node (lf 2007269) (lf 8781532974780047196196) (lf 2007269) (lf 2007269))) (node (node (lf 10268876933) (lf 864791188308672523) (lf 10268876933) (lf 10268876933)) (node (lf 169328347856916) (lf 9371981911925203976236) (lf 169328347856916) (lf 169328347856916)) (node (lf 999920078253801626) (lf 891795198718820374) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3187075) (lf 8191327254005001420868) (lf 3187075) (lf 3187075))) (node (node (lf 10805747853) (lf 1035953267681312868) (lf 10805747853) (lf 10805747853)) (node (lf 17114325167) (lf 8412697182392592056374) (lf 17114325167) (lf 17114325167)) (node (lf 6778806307) (lf 999917873659625560) (lf 6778806307) (lf 6778806307)) (lf 3178801))) (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 9150638986443679940632) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173398212746) (lf 8634103170363527299168) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13503584176538449985582) (lf 828753600967917590) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302667) (lf 4832165899) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 1144050653250650152) (lf 4228259887) (lf 4228259887)) (node (lf 14967054535) (lf 1103475378200330276) (lf 14967054535) (lf 14967054535)) (node (lf 2023607) (lf 972878685722574886) (lf 2023607) (lf 2023607))) (node (node (lf 1253401) (lf 1026926274868150283) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 1026926274868150324) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862875) (lf 936836692550746144) (lf 140202833862875) (lf 140202833862875)) (lf 3293453)) (node (node (lf 4228112407) (lf 1144042956669141003) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 9371999931821271629878) (lf 106115288670369) (lf 106115288670369)) (node (lf 8634112179769926238370) (lf 8191020978444014092300) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277119))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 4832264232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 9372063010803357253738) (lf 1695823) (lf 1695823)) (node (lf 2105583) (lf 7231862355198526914592) (lf 2105583) (lf 2105583))) (node (node (lf 5436219409) (lf 981879285827190828) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 9150404810258172526636) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568620961942) (lf 134702926594110) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2105565) (lf 891817192172601406) (lf 2105565) (lf 2105565))) (node (node (lf 119309428007063) (lf 126450682888203) (lf 119309428007063) (lf 119309428007063)) (node (lf 1116998273120780440) (lf 1117012562409111604) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332690018337) (lf 972868788104658982) (lf 53332690018337) (lf 53332690018337)) (lf 3424537)) (node (node (lf 53330676293657) (lf 8633850929201975492632) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 8486511185782886891584) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 8191120057635816423436) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424585))) (node (node (node (lf 684626317392527492) (lf 3473791) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 981890277923356712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 134703463071814) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 7231871364596804927524) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 119852807651339) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 8412697176895033917484) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930329) (lf 747678911131074580) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153061708850118878) (lf 999913478834339920) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 7969822190145161560200) (lf 1053962168901124186) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 69823216672799) (lf 1144050653250650164) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709890961617) (lf 882809989696618558) (lf 123709890961617) (lf 123709890961617)) (lf 3227943)) (node (node (lf 123705863905425) (lf 9371765728147973521432) (lf 123705863905425) (lf 123705863905425)) (node (lf 13222035588) (lf 1117012562409111624) (lf 13222035588) (lf 13222035588)) (node (lf 16644882660) (lf 7674521155976508391444) (lf 16644882660) (lf 16644882660)) (lf 3539285)))) (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 8412724187497681911832) (lf 1351717) (lf 1351717)) (node (lf 1477229061188665412) (lf 9371954915616207143002) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7315742821) (lf 7453367392674450538516) (lf 7315742821) (lf 7315742821))) (node (node (lf 139271) (lf 1053925885017407512) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 1053965465221333032) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 1103496267982045206) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 7969930278730879074340) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256524826167014998022) (lf 981884783385329718) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638307581975) (lf 864791188308672564) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810651) (lf 1071939183813967894) (lf 1810651) (lf 1810651)) (node (lf 3260675) (lf 7969930297422576746566) (lf 3260675) (lf 3260675))) (node (node (lf 120957017735316) (lf 1053967666459263076) (lf 120957017735316) (lf 120957017735316)) (node (lf 9371810785588483047582) (lf 8412724203990356328502) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7181459523) (lf 5903624713299868942348) (lf 7181459523) (lf 7181459523)) (lf 3375413))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 819749693805658152) (lf 125355399856260) (lf 125355399856260)) (node (lf 7315529803) (lf 9150621011627589025888) (lf 7315529803) (lf 7315529803)) (node (lf 16040943823) (lf 909828289865531414) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433735) (lf 125353386082344) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 1008900880973856812) (lf 7449468971) (lf 7449468971)) (node (lf 14564253847) (lf 882795695173042212) (lf 14564253847) (lf 14564253847)) (node (lf 206716307161176) (lf 7674728331454972461094) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233365) (lf 1144019866924613643) (lf 48930482233365) (lf 48930482233365)) (node (lf 7010591510958326464662) (lf 1144019866924613684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321375) (lf 747687707224096804) (lf 15101321375) (lf 15101321375)) (lf 3260687)) (node (node (lf 10805829783) (lf 981868287690604568) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231053472) (lf 1026926274868215872) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1603340847750594628) (lf 6272586616372495335436) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 126450682724392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 134699570757644) (lf 7449747535) (lf 7449747535)) (node (lf 2105553) (lf 8191093047033168429088) (lf 2105553) (lf 2105553))) (node (node (lf 14026940557) (lf 1035922479140667403) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605737) (lf 8265006130714777223212) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967257) (lf 134704671424600) (lf 8120967257) (lf 8120967257)) (node (lf 69826975227999) (lf 999903583229689918) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 101715094446217) (lf 136348502523976) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819259563) (lf 1053965465221333044) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401457315872) (lf 882802293115224112) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277083)) (node (node (lf 10625756967207516225552) (lf 981868287690702872) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 8634103152771341254720) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 909828289194442764) (lf 15504007367) (lf 15504007367)) (lf 3391821))) (node (node (node (lf 1138699) (lf 9060286475) (lf 1138699) (lf 1138699)) (node (lf 129204227498147) (lf 1053947873035026472) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040845519) (lf 134705073684574) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 7231916400593078714404) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 123151745187851) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 9371927868729675431980) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 882786899952435220) (lf 50033349713947) (lf 50033349713947)) (node (lf 1148553160883421374) (lf 7305793463174249873470) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10404368998033136959498) (lf 1117012563684425818) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575607) (lf 8412580088802280210486) (lf 12953575607) (lf 12953575607)) (node (lf 123709622460577) (lf 891820487486259268) (lf 123709622460577) (lf 123709622460577)) (lf 3408169)) (node (node (lf 1335331) (lf 8412580072309605793816) (lf 1335331) (lf 1335331)) (node (lf 15302434948) (lf 1053965465221333064) (lf 15302434948) (lf 15302434948)) (node (lf 61030076801099) (lf 828752501322055700) (lf 61030076801099) (lf 61030076801099)) (lf 3473755)))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (node (lf 55528357437477) (lf 9371954879332323426328) (lf 55528357437477) (lf 55528357437477)) (node (lf 7181295691) (lf 9371972930014716657754) (lf 7181295691) (lf 7181295691)) (node (lf 7315693613) (lf 7969903248337021779988) (lf 7315693613) (lf 7315693613))) (node (node (lf 385055) (lf 94560953106443) (lf 385055) (lf 385055)) (node (lf 96768634470564) (lf 1053967664244621352) (lf 96768634470564) (lf 96768634470564)) (node (lf 5973254165) (lf 765696607303057434) (lf 5973254165) (lf 5973254165)) (node (lf 17114800375) (lf 8781650068370359042084) (lf 17114800375) (lf 17114800375))) (node (node (lf 100615582834835) (lf 1026920777309929483) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 1026920777309929524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034719) (lf 101165405634586) (lf 53332690034719) (lf 53332690034719)) (lf 3416479)) (node (node (lf 1302559) (lf 1144039658134208523) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 8486529194683838267446) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772459235) (lf 6493920523659648335884) (lf 15772459235) (lf 15772459235)) (lf 3506485))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 1008900880973791272) (lf 30239321546787) (lf 30239321546787)) (node (lf 7315529797) (lf 9150621013826612281444) (lf 7315529797) (lf 7315529797)) (node (lf 17114718415) (lf 7453205266386399789082) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695919) (lf 136348502523944) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 1116987273641361452) (lf 11879702699) (lf 11879702699)) (node (lf 14161600663) (lf 1103478676869480486) (lf 14161600663) (lf 14161600663)) (node (lf 16711884985) (lf 855785096081817648) (lf 16711884985) (lf 16711884985))) (node (node (lf 84122774184073) (lf 123151745351687) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 126450682888244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587355) (lf 936838891574001700) (lf 17114587355) (lf 17114587355)) (lf 3227925)) (node (node (lf 12819095707) (lf 1053925882802274328) (lf 12819095707) (lf 12819095707)) (node (lf 5570601027) (lf 1144019866924679232) (lf 5570601027) (lf 5570601027)) (node (lf 1603340847750348836) (lf 7231862344203410636812) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3522881))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 100060390408232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 134700912934944) (lf 6375989319) (lf 6375989319)) (node (lf 140753461969072) (lf 828759099197227040) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 11879587985) (lf 1116987273641295883) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 981879282807144492) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120901657) (lf 666609719791747084) (lf 8120901657) (lf 8120901657)) (node (lf 14093884496544902398014) (lf 972885284000301124) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119307817394313) (lf 139646433034251) (lf 119307817394313) (lf 119307817394313)) (node (lf 12752142506) (lf 1053967664244621364) (lf 12752142506) (lf 12752142506)) (node (lf 123710025212113) (lf 104465953783870) (lf 123710025212113) (lf 123710025212113)) (lf 3211553)) (node (node (lf 123705863954585) (lf 1053925882802372632) (lf 123705863954585) (lf 123705863954585)) (node (lf 6778593349) (lf 9150620994035402981440) (lf 6778593349) (lf 6778593349)) (node (lf 16040911015) (lf 7453340366678639755276) (lf 16040911015) (lf 16040911015)) (lf 3244369))) (node (node (node (lf 614411) (lf 83572212170776) (lf 614411) (lf 614411)) (node (lf 15771984035) (lf 126450682888232) (lf 15771984035) (lf 15771984035)) (node (lf 12396644407632502259728) (lf 134702523580428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 891813892295540772) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 126450682724359) (lf 14161207443) (lf 14161207443)) (node (lf 3691405331) (lf 9150593961442522431532) (lf 3691405331) (lf 3691405331)) (node (lf 12765696388194831515674) (lf 999880490264281108) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249067201) (lf 7969885257028256448574) (lf 17249067201) (lf 17249067201))) (node (node (lf 14698111123) (lf 1035951068658057312) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372719) (lf 981884780365283382) (lf 106115691372719) (lf 106115691372719)) (node (lf 9445746397716005191840) (lf 1071964472581406788) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195179)) (node (node (lf 2886000675) (lf 1008889885857742872) (lf 2886000675) (lf 2886000675)) (node (lf 12027628456416746422278) (lf 1053967664244621384) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 109412288176133265261412394) (lf 7969732111551181389844) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 9371972893730832941080) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314800843) (lf 9150639022727563657306) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324271) (lf 7231862349700968775702) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187975) (lf 105562176487464) (lf 1187975) (lf 1187975)) (node (lf 96768634421388) (lf 1117019159478976552) (lf 96768634421388) (lf 96768634421388)) (node (lf 186922882859028) (lf 1103472079396962336) (lf 186922882859028) (lf 186922882859028)) (node (lf 2089207) (lf 882806693175001126) (lf 2089207) (lf 2089207))) (node (node (lf 12282175639) (lf 1116992772475125814) (lf 12282175639) (lf 12282175639)) (node (lf 101717107957911) (lf 1144014369366392884) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913153249393756454942) (lf 999883788799164442) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3383707)) (node (node (lf 6375612447) (lf 1117019160754192486) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 8634112154473037873206) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 7305577262904345001996) (lf 15504007363) (lf 15504007363)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 1116987273641295912) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061718728716) (lf 9372063007504822370404) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 131407411994799) (lf 7453277323980437848090) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473613) (lf 94561490010123) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 8264961094718503436332) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568621060294) (lf 134702523826218) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1007707) (lf 999900284157935664) (lf 1007707) (lf 1007707))) (node (node (lf 101715631349911) (lf 125353386082376) (lf 101715631349911) (lf 101715631349911)) (node (lf 136901614297241) (lf 1008926169741606964) (lf 136901614297241) (lf 136901614297241)) (node (lf 17114587295) (lf 855775197792813094) (lf 17114587295) (lf 17114587295)) (lf 3277079)) (node (node (lf 14966841503) (lf 774702703623634968) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 8634058116775067467840) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 7231871351402665394188) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3260743))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 162730942472230) (lf 1035927976698888232) (lf 162730942472230) (lf 162730942472230)) (node (lf 14027448519) (lf 134701986676784) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 7969849211738563002400) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 105562444922932) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 1053936877918814252) (lf 11879702701) (lf 11879702701)) (node (lf 66526426767385) (lf 936825697434468364) (lf 66526426767385) (lf 66526426767385)) (node (lf 140204310388959) (lf 936859785516154954) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7969714099905612644488) (lf 1026940568519524363) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104465551409306) (lf 1117019159478976564) (lf 104465551409306) (lf 104465551409306)) (node (lf 123710025179297) (lf 114361558433872) (lf 123710025179297) (lf 123710025179297)) (lf 3227941)) (node (node (lf 12953329809) (lf 8043600154838469885976) (lf 12953329809) (lf 12953329809)) (node (lf 827461) (lf 1008926169741606984) (lf 827461) (lf 827461)) (node (lf 1892581) (lf 7969903243938975268876) (lf 1892581) (lf 1892581)) (lf 3391829))) (node (node (node (lf 1663115) (lf 981868287690473479) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 1008926169741606952) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1103469879568367636) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 8191210142822503530532) (lf 1859763) (lf 1859763))) (node (node (lf 3556974613) (lf 136347495333899) (lf 3556974613) (lf 3556974613)) (node (lf 1466531) (lf 9150611975841031946284) (lf 1466531) (lf 1466531)) (node (lf 122610245066955) (lf 747680010642702358) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105569) (lf 7674755369545411149892) (lf 2105569) (lf 2105569))) (node (node (lf 14832378011) (lf 1117015860944044039) (lf 14832378011) (lf 14832378011)) (node (lf 140200686117023) (lf 1053942375476953142) (lf 140200686117023) (lf 140200686117023)) (node (lf 1859683) (lf 999907978054975558) (lf 1859683) (lf 1859683)) (lf 3391789)) (node (node (lf 12013838499) (lf 1116976278525247512) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 1144040757645852744) (lf 13893165251) (lf 13893165251)) (node (lf 131407411962027) (lf 7969741118750436147220) (lf 131407411962027) (lf 131407411962027)) (lf 3440993))))) (node (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 8634058094784834912280) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 8486511200076538052698) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857655943338) (lf 891813891221798932) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11610988677) (lf 1026904284635267079) (lf 11610988677) (lf 11610988677)) (node (lf 11068532859376786292748) (lf 1144034160575987752) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728707) (lf 1103500665894404116) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 7674737337554715590692) (lf 2023543) (lf 2023543))) (node (node (lf 83572884127876) (lf 100060390408199) (lf 83572884127876) (lf 83572884127876)) (node (lf 1387137825643986964) (lf 9150638997438796218412) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990912328639266970) (lf 936831194992607254) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195139) (lf 8781623064364780814404) (lf 3195139) (lf 3195139))) (node (node (lf 14832377997) (lf 1035953265466703883) (lf 14832377997) (lf 14832377997)) (node (lf 17114325151) (lf 8634058111277509328950) (lf 17114325151) (lf 17114325151)) (node (lf 7181492323) (lf 1071975467697684568) (lf 7181492323) (lf 7181492323)) (lf 3211569))) (node (node (node (lf 1204363) (lf 3244399) (lf 1204363) (lf 1204363)) (node (lf 94569074278532) (lf 9371999915328597213208) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173196812426) (lf 9150612004428334268512) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13503584176538181550126) (lf 7231871356900223533078) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 119856096297000) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 819749693805723692) (lf 7449485359) (lf 7449485359)) (node (lf 16577716441) (lf 1103478676735262756) (lf 16577716441) (lf 16577716441)) (node (lf 2039929) (lf 999900283486847014) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 1026926277485690944) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669463) (lf 1035933474257109044) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195679) (lf 972865489569775648) (lf 123710025195679) (lf 123710025195679)) (lf 3162383)) (node (node (lf 6375596055) (lf 1144050653250650123) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 9372062982216054931510) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876069) (lf 8781316788803793485836) (lf 1876069) (lf 1876069)) (lf 3309887))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 119852807651368) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 134700510175258) (lf 5436465227) (lf 5436465227)) (node (lf 1958097) (lf 7305649331493499338784) (lf 1958097) (lf 1958097))) (node (node (lf 9731940489) (lf 981879282806915083) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 9371765739143089799212) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568218308758) (lf 134703329247300) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2007261) (lf 909831590682116158) (lf 2007261) (lf 2007261))) (node (node (lf 88520954912905) (lf 128651921014856) (lf 88520954912905) (lf 88520954912905)) (node (lf 136351858475160) (lf 1144034160575987764) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332689952801) (lf 882798994580340778) (lf 53332689952801) (lf 53332689952801)) (lf 3522841)) (node (node (lf 53330676293649) (lf 9150359763266782461976) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 8634085138372831739968) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 7453277316283856453644) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457353))) (node (node (node (lf 79174032212100) (lf 3506559) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 1008911876090232872) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714443) (lf 134703731507274) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 7674593222366639472676) (lf 811059) (lf 811059))) (node (node (lf 5570224147) (lf 119856096297012) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 8486484153190006341676) (lf 12953460881) (lf 12953460881)) (node (lf 136354476007576) (lf 792714907404861460) (lf 136354476007576) (lf 136354476007576)) (node (lf 1153061708850118846) (lf 1071971072872398928) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1269787) (lf 1117012562409111559) (lf 1269787) (lf 1269787)) (node (lf 11732417495893667069982) (lf 864791188845625398) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709890961569) (lf 891817188951375934) (lf 123709890961569) (lf 123709890961569)) (lf 3260711)) (node (node (lf 123708011454617) (lf 864774696171208728) (lf 123708011454617) (lf 123708011454617)) (node (lf 125357547602052) (lf 1144034160575987784) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 7010483405318030360596) (lf 1925227) (lf 1925227)) (lf 3359067)))) (node (node (node (node (lf 548883) (lf 3539301) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 8486511163792654336024) (lf 29139809902627) (lf 29139809902627)) (node (lf 1477229061658452038) (lf 8486529214475047567450) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 893035) (lf 7674728321559367811092) (lf 893035) (lf 893035))) (node (node (lf 253963) (lf 1116976279532273688) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 1117015860944044072) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973368901) (lf 1103500666028621846) (lf 5973368901) (lf 5973368901)) (node (lf 8523800679) (lf 8191291207615796346916) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632912558071889926) (lf 981884780365135883) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11437260579116744491030) (lf 100060390408244) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843421) (lf 738675010411200538) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 8191291228506517274698) (lf 3293443) (lf 3293443))) (node (node (lf 120957017735308) (lf 1117018060974129252) (lf 120957017735308) (lf 120957017735308)) (node (lf 1581121) (lf 8634085132875273601078) (lf 1581121) (lf 1581121)) (node (lf 7181459491) (lf 6051198665889813790732) (lf 7181459491) (lf 7181459491)) (lf 3391797))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 864785690750451752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436432397) (lf 9150639026026098540640) (lf 5436432397) (lf 5436432397)) (node (lf 16040943791) (lf 936849887629803542) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695879) (lf 126450682626055) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 1026915279751774252) (lf 4228243495) (lf 4228243495)) (node (lf 16577667223) (lf 1103496268921569316) (lf 16577667223) (lf 16577667223)) (node (lf 25233924184) (lf 7969876236634862157862) (lf 25233924184) (lf 25233924184))) (node (node (lf 10330573015638421454868) (lf 119855827861576) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653869361651925158) (lf 119852807815220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862863) (lf 101166076723236) (lf 140202833862863) (lf 140202833862863)) (lf 3293455)) (node (node (lf 12819112095) (lf 1008889885857480728) (lf 12819112095) (lf 12819112095)) (node (lf 1153027619828400288) (lf 1035933474257174592) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1603340847750594596) (lf 7453178237092054122508) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 128649974415400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 134700107628564) (lf 5302214727) (lf 5302214727)) (node (lf 2105521) (lf 8781388857392947822624) (lf 2105521) (lf 2105521))) (node (node (lf 10805715081) (lf 1053936877918584839) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 8412580083304722071596) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510288921) (lf 134705074077790) (lf 6510288921) (lf 6510288921)) (node (lf 69826438225983) (lf 891820490707484740) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119307280490633) (lf 136347495497739) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819259547) (lf 1117015860944044084) (lf 12819259547) (lf 12819259547)) (node (lf 12986944728738332016672) (lf 891809492369981488) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3293467)) (node (node (lf 10805829785) (lf 1008889885857579032) (lf 10805829785) (lf 10805829785)) (node (lf 4899512387) (lf 9150611986836148224064) (lf 4899512387) (lf 4899512387)) (node (lf 15504007335) (lf 936849886958714892) (lf 15504007335) (lf 15504007335)) (lf 3457357))) (node (node (node (lf 106507) (lf 123154362793995) (lf 106507) (lf 106507)) (node (lf 15772000427) (lf 119852807815208) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125297862) (lf 134706147426414) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007267) (lf 7674638258362913259556) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 125351036878855) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 8412724198492798189612) (lf 3557187619) (lf 3557187619)) (node (lf 12765696389844703002698) (lf 891794099207192596) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249067257) (lf 7674728344649111994430) (lf 17249067257) (lf 17249067257))) (node (node (lf 1302683) (lf 1144034160575987723) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 8486367065097252634678) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441441) (lf 936856483760046148) (lf 141302345441441) (lf 141302345441441)) (lf 3424553)) (node (node (lf 2617548835) (lf 8633941001194523066392) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1117015860944044104) (lf 1630279) (lf 1630279)) (node (lf 58830516477995) (lf 7231862348601457147924) (lf 58830516477995) (lf 58830516477995)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 8486529178191163850776) (lf 55528894308389) (lf 55528894308389)) (node (lf 7181393995) (lf 8634112174264247173210) (lf 7181393995) (lf 7181393995)) (node (lf 892973) (lf 7969930269934786052116) (lf 892973) (lf 892973))) (node (node (lf 647215) (lf 9060122664) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 1117018059967332392) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922882973764) (lf 101165405528090) (lf 186922882973764) (lf 186922882973764)) (node (lf 2040055) (lf 7231916401692590342182) (lf 2040055) (lf 2040055))) (node (node (lf 10268893331) (lf 1053942377423388726) (lf 10268893331) (lf 10268893331)) (node (lf 11437512784544503480342) (lf 1035927976698888244) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701903) (lf 891797397742075930) (lf 69825498701903) (lf 69825498701903)) (lf 3449251)) (node (node (lf 2214846491) (lf 1053968763756265483) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 8634103147273783115830) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789635) (lf 828743704692031500) (lf 15369789635) (lf 15369789635)) (lf 3522869))) (node (node (node (lf 1409392645) (lf 3424627) (lf 1409392645) (lf 1409392645)) (node (lf 56627600613411) (lf 1026915279751708712) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436383245) (lf 9371981942711529554020) (lf 5436383245) (lf 5436383245)) (node (lf 17114718383) (lf 7231862351899992031258) (lf 17114718383) (lf 17114718383))) (node (node (lf 7600842271574581133446) (lf 136347495235595) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 1144008871808237612) (lf 11879702695) (lf 11879702695)) (node (lf 14966907031) (lf 134702523793446) (lf 14966907031) (lf 14966907031)) (node (lf 9445854497302812229816) (lf 909828291610361904) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715094462613) (lf 123154362794056) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 128649974579252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967070879) (lf 972867688593031204) (lf 14967070879) (lf 14967070879)) (lf 3162391)) (node (node (lf 14966579355) (lf 1116976278524985368) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 8265123235300205346880) (lf 5033746499) (lf 5033746499)) (node (lf 15369789637) (lf 7305649320498383061004) (lf 15369789637) (lf 15369789637)) (lf 3547567))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 981884780365135912) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 134701181370404) (lf 7449731143) (lf 7449731143)) (node (lf 1007735) (lf 936849888300892192) (lf 1007735) (lf 1007735))) (node (node (lf 14027071633) (lf 1116987274916986924) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 1008900880974020652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769417) (lf 101164466110476) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544365527102) (lf 999906881764573252) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119309428072601) (lf 1008926169741606919) (lf 119309428072601) (lf 119309428072601)) (node (lf 12752142490) (lf 1117018059967332404) (lf 12752142490) (lf 12752142490)) (node (lf 123710025212065) (lf 107764488667204) (lf 123710025212065) (lf 123710025212065)) (lf 3244321)) (node (node (lf 10805780625) (lf 1116976278525083672) (lf 10805780625) (lf 10805780625)) (node (lf 6778593349) (lf 9371981922920320254016) (lf 6778593349) (lf 6778593349)) (node (lf 16577781959) (lf 7453367388276404027404) (lf 16577781959) (lf 16577781959)) (lf 3260753))) (node (node (node (lf 1155211) (lf 819738704125280280) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 128649974579240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206735) (lf 1103496267310956556) (lf 15101206735) (lf 15101206735)) (node (lf 2023635) (lf 936849888569327652) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 126452897726516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499315) (lf 9371954890327439704108) (lf 1499315) (lf 1499315)) (node (lf 104576584825607806998102042) (lf 1071938084302340116) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105593) (lf 7969930293024530235454) (lf 2105593) (lf 2105593))) (node (node (lf 1794203) (lf 1035951066443415563) (lf 1794203) (lf 1794203)) (node (lf 106115691372703) (lf 1008906378532159542) (lf 106115691372703) (lf 106115691372703)) (node (lf 9445746397716005126304) (lf 909835985507401798) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260715)) (node (node (lf 3422871587) (lf 1026904284635660312) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 1117018059967332424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288167125515646877738) (lf 828753600833699860) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3342687)))) (node (node (node (node (lf 1138823) (lf 3441003) (lf 1138823) (lf 1138823)) (node (lf 55528894275589) (lf 8634112137980363456536) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314768067) (lf 9371999951612480929882) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438291535) (lf 7305649325995941199894) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302673) (lf 105557411561483) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 1144040757645852712) (lf 1433647) (lf 1433647)) (node (lf 14967054547) (lf 134702523744288) (lf 14967054547) (lf 14967054547)) (node (lf 17114783927) (lf 891813892429758502) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159251) (lf 105562176553024) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 105557948629044) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288357382577569822) (lf 101165808287776) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3178765)) (node (node (lf 2080595991) (lf 1144040757645852683) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 9150620988537844842550) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 7453151215494289850380) (lf 15504007331) (lf 15504007331)) (lf 3473719))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137507) (lf 1144008871808172072) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495254455284219916) (lf 9150639029324633423974) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 140203773485263) (lf 882806692369694746) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957261) (lf 819749693805658123) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 8412535047308448284716) (lf 12819226795) (lf 12819226795)) (node (lf 999917878626533526) (lf 1103500667370799146) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1007725) (lf 7969876242132420296752) (lf 1007725) (lf 1007725))) (node (node (lf 119307817394327) (lf 125351037042699) (lf 119307817394327) (lf 119307817394327)) (node (lf 136902151184537) (lf 1026940568519524404) (lf 136902151184537) (lf 136902151184537)) (node (lf 9371954918371161129118) (lf 882796795557085222) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293463)) (node (node (lf 8191210140627843104918) (lf 8043555118842196099096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 9150566950839874437184) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 828755799320117260) (lf 1892455) (lf 1892455)) (lf 3293511))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 162730942472228) (lf 1053942375476805672) (lf 162730942472228) (lf 162730942472228)) (node (lf 14966989007) (lf 16443179144) (lf 14966989007) (lf 14966989007)) (node (lf 1007715) (lf 8191210140623480274976) (lf 1007715) (lf 1007715))) (node (node (lf 1543675923) (lf 9060286516) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 1116987273641525292) (lf 12953460911) (lf 12953460911)) (node (lf 16711950553) (lf 675621317093015572) (lf 16711950553) (lf 16711950553)) (node (lf 140204310388927) (lf 972888582535184458) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7969822190145161576596) (lf 1026940571136852058) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 1144040757645852724) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 118759604944984) (lf 141302345490641) (lf 141302345490641)) (lf 3309861)) (node (node (lf 15100813457) (lf 8412535036313332006936) (lf 15100813457) (lf 15100813457)) (node (lf 565253) (lf 1026940568519524424) (lf 565253) (lf 565253)) (node (lf 16711999717) (lf 8191264172823892541452) (lf 16711999717) (lf 16711999717)) (lf 3424597))) (node (node (node (lf 1155085) (lf 981868290710913048) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 1026940568519524392) (lf 26941055082509) (lf 26941055082509)) (node (lf 745555) (lf 1103473178103300116) (lf 745555) (lf 745555)) (node (lf 1728691) (lf 7305793448880598712356) (lf 1728691) (lf 1728691))) (node (node (lf 3556941829) (lf 136348770959412) (lf 3556941829) (lf 3556941829)) (node (lf 1466515) (lf 9371972904725949218860) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 101165137199126) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105537) (lf 7969903274725300846660) (lf 2105537) (lf 2105537))) (node (node (lf 10403094669) (lf 1117015861950873696) (lf 10403094669) (lf 10403094669)) (node (lf 12819292335) (lf 1116992771199664182) (lf 12819292335) (lf 12819292335)) (node (lf 6913040483) (lf 972891877848842320) (lf 6913040483) (lf 6913040483)) (lf 3440941)) (node (node (lf 15235063971) (lf 1143997876692123672) (lf 15235063971) (lf 15235063971)) (node (lf 15503843527) (lf 1117021358502264904) (lf 15503843527) (lf 15503843527)) (node (lf 131407411765419) (lf 8781397857995132813332) (lf 131407411765419) (lf 131407411765419)) (lf 3490145))))) (node (node (node (node (node (lf 286731) (lf 3424613) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 9150566928849641881624) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 8634085152666482901082) (lf 48933703852101) (lf 48933703852101)) (node (lf 129207784521898) (lf 936849887495585812) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 774698310208405636) (lf 1035911486239457304) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068532857727317475340) (lf 1026943867054456872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728659) (lf 1103472078725873686) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 7969885242734605287460) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 100064618414134) (lf 1237015) (lf 1237015)) (node (lf 169328347742228) (lf 9371999926323713490988) (lf 169328347742228) (lf 169328347742228)) (node (lf 999919527894007962) (lf 972859992011636758) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227907) (lf 7674755370644922777670) (lf 3227907) (lf 3227907))) (node (node (lf 14832279693) (lf 1053967664244621319) (lf 14832279693) (lf 14832279693)) (node (lf 140200551833775) (lf 9150566945342316298294) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913024067) (lf 5534689831825006821388) (lf 6913024067) (lf 6913024067)) (lf 3244337))) (node (node (node (lf 1335435) (lf 3260783) (lf 1335435) (lf 1335435)) (node (lf 125355869642914) (lf 9372062965723380514840) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634058124478159274122) (lf 9371972933313251541088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943847) (lf 882806692101259286) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695883) (lf 123154362794024) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 864785690750517292) (lf 3154468903) (lf 3154468903)) (node (lf 14967054487) (lf 134702523777060) (lf 14967054487) (lf 14967054487)) (node (lf 206716307161176) (lf 7231979452087373643814) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346069) (lf 1053947873035026443) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 1053947873035026484) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321423) (lf 999887087334047776) (lf 15101321423) (lf 15101321423)) (lf 3211535)) (node (node (lf 6375858207) (lf 774702701744554008) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231119024) (lf 981890277923422272) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930162520101) (lf 828744804203675660) (lf 59930162520101) (lf 59930162520101)) (lf 3326271))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 123151745187880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 134701181263908) (lf 5436465223) (lf 5436465223)) (node (lf 1958065) (lf 7674584212968361459744) (lf 1958065) (lf 1958065))) (node (node (lf 10805715085) (lf 1026915279751708679) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 864785691287486508) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 134703463465030) (lf 1777753) (lf 1777753)) (node (lf 17181868252) (lf 936853188446388286) (lf 17181868252) (lf 17181868252))) (node (node (lf 101715631349909) (lf 128652189450312) (lf 101715631349909) (lf 101715631349909)) (node (lf 1116998273120780440) (lf 1026943867054456884) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332287299617) (lf 936842190108885034) (lf 53332287299617) (lf 53332287299617)) (lf 3195163)) (node (node (lf 10625612834976808763408) (lf 9371720692151699734552) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235375299) (lf 9150593972437638709312) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238163494748198) (lf 855785093665898508) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490121))) (node (node (node (lf 83572078723204) (lf 3539327) (lf 83572078723204) (lf 83572078723204)) (node (lf 11745468587) (lf 1026926274868150312) (lf 11745468587) (lf 11745468587)) (node (lf 14966972615) (lf 134704134160464) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 8191102056431446442020) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 123151745187847) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 8634058105779951190060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 101165002981396) (lf 1794139) (lf 1794139)) (node (lf 1153061708849987774) (lf 999917876880851032) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1270031589404983306) (lf 1117012563415990362) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 11732696719620923834398) (lf 8043645207327418089526) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709890896033) (lf 972881982244192318) (lf 123709890896033) (lf 123709890896033)) (lf 3309863)) (node (node (lf 123708011454609) (lf 8043645190834743672856) (lf 123708011454609) (lf 123708011454609)) (node (lf 125357547602052) (lf 1026943867054456904) (lf 125357547602052) (lf 125357547602052)) (node (lf 61030211084363) (lf 7674566191972782178324) (lf 61030211084363) (lf 61030211084363)) (lf 3391835)))) (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 8634085116382599184408) (lf 29140078338083) (lf 29140078338083)) (node (lf 1477229061658452036) (lf 8634103167064992415834) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 7315742765) (lf 7674737328758622568468) (lf 7315742765) (lf 7315742765))) (node (node (lf 385035) (lf 1116976278524854283) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 1144037459110920232) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973368853) (lf 1103472078994309146) (lf 5973368853) (lf 5973368853)) (node (lf 8523800631) (lf 8781587017975575740452) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632915856673923078) (lf 1008906381149601846) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11437512784544503578662) (lf 981884780365135924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 747682209665957914) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 8781623070961850581072) (lf 3318163) (lf 3318163))) (node (node (lf 120956615032972) (lf 1117018059967332363) (lf 120956615032972) (lf 120956615032972)) (node (lf 35738356162593) (lf 9150593966940080570422) (lf 35738356162593) (lf 35738356162593)) (node (lf 106993846205060452603936802) (lf 6124985642184786214924) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3424565))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 125355869642884) (lf 94562832187432) (lf 125355869642884) (lf 125355869642884)) (node (lf 7315480645) (lf 9371999954911015813216) (lf 7315480645) (lf 7315480645)) (node (lf 17114718439) (lf 7969930271034297679894) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433759) (lf 126452897726504) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 1035922479140732972) (lf 7449468967) (lf 7449468967)) (node (lf 14967005383) (lf 1103500666968145956) (lf 14967005383) (lf 14967005383)) (node (lf 16712130777) (lf 8781532975879558823974) (lf 16712130777) (lf 16712130777))) (node (node (lf 1261056276323049492) (lf 119852807815179) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 9076653869361651925142) (lf 123151745351732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862815) (lf 882795696045457444) (lf 140202833862815) (lf 140202833862815)) (lf 3326223)) (node (node (lf 14966595743) (lf 1026904284635398168) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1053947873035092032) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 6272613637970259607564) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 136347495333928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 134700241846294) (lf 6375989323) (lf 6375989323)) (node (lf 1712305) (lf 828753601639006240) (lf 1712305) (lf 1712305))) (node (node (lf 11879456905) (lf 1053936877918584843) (lf 11879456905) (lf 11879456905)) (node (lf 35737416572945) (lf 8486367059599694495788) (lf 35737416572945) (lf 35737416572945)) (node (lf 8120901705) (lf 134706147819630) (lf 8120901705) (lf 8120901705)) (node (lf 14093884496544902529118) (lf 909834889216999492) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119309428007061) (lf 136348770959432) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819194011) (lf 1144037459110920244) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401054597152) (lf 936845488643768368) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326235)) (node (node (lf 12953329823) (lf 1026904284635496472) (lf 12953329823) (lf 12953329823)) (node (lf 565315) (lf 9371972915721065496640) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 972878683977744396) (lf 16577847527) (lf 16577847527)) (lf 3490125))) (node (node (node (lf 221195) (lf 126452897726475) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 123151745351720) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 1103463281961631756) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 855785095276511268) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 125351036878859) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 8486511174787770613804) (lf 3557187603) (lf 3557187603)) (node (lf 12765696389844703002650) (lf 936830095480979476) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105599) (lf 7969876249829001691198) (lf 2105599) (lf 2105599))) (node (node (lf 14698143899) (lf 1026943869403299936) (lf 14698143899) (lf 14698143899)) (node (lf 12953575583) (lf 8633941017687197483062) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397716005191888) (lf 972885280779075652) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457321)) (node (node (lf 2885984291) (lf 9150449835259330035736) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 1144037459110920264) (lf 56629748359235) (lf 56629748359235)) (node (lf 109412288176133265261609034) (lf 7305649324896429572116) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (node (lf 55528088969221) (lf 8634103130781108699160) (lf 55528088969221) (lf 55528088969221)) (node (lf 120410416439491) (lf 9150621008329054142554) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 8191327227616722354196) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 9328558120) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470540) (lf 1144039658134208552) (lf 96768634470540) (lf 96768634470540)) (node (lf 186922882973716) (lf 1103492969715548186) (lf 186922882973716) (lf 186922882973716)) (node (lf 16712130743) (lf 7305703377987562766374) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985504407) (lf 1053942377691824182) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091763) (lf 1053942375476805684) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701855) (lf 936833394015862810) (lf 69825498701855) (lf 69825498701855)) (lf 3514795)) (node (node (lf 2214846487) (lf 1117019160485757030) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 9150611981338590085174) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789603) (lf 7010429357724455305228) (lf 15369789603) (lf 15369789603)) (lf 3359031))) (node (node (node (lf 2483200005) (lf 3506547) (lf 2483200005) (lf 2483200005)) (node (lf 30239724216359) (lf 1035922479140667432) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315431437) (lf 9150639028225121796196) (lf 7315431437) (lf 7315431437)) (node (lf 140203773485287) (lf 7453250302382673575962) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187857) (lf 136348770959400) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 819749695013699628) (lf 12819243183) (lf 12819243183)) (node (lf 16577716375) (lf 882796794684669990) (lf 16577716375) (lf 16577716375)) (node (lf 1040507) (lf 936849889374634032) (lf 1040507) (lf 1040507))) (node (node (lf 119307280507029) (lf 123151745351691) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719513) (lf 136347495497780) (lf 106115288719513) (lf 106115288719513)) (node (lf 140202699612367) (lf 765703205245239334) (lf 140202699612367) (lf 140202699612367)) (lf 3211543)) (node (node (lf 12819095703) (lf 1143997876691861528) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 8412697187890150195264) (lf 13356277955) (lf 13356277955)) (node (lf 15369789605) (lf 7969732107153134878732) (lf 15369789605) (lf 15369789605)) (lf 3162439))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 1333091880732508196) (lf 1008906378532012072) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449862223) (lf 134701315588134) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 972878685319921696) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 100064618266676) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681310224) (lf 1026915279751938092) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287234073) (lf 882782501905924108) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358953151) (lf 1071964475802632260) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 119309428007049) (lf 1008926169741606923) (lf 119309428007049) (lf 119309428007049)) (node (lf 12752076954) (lf 1144039658134208564) (lf 12752076954) (lf 12752076954)) (node (lf 123710025179345) (lf 108864000294982) (lf 123710025179345) (lf 123710025179345)) (lf 3277089)) (node (node (lf 12953329817) (lf 1143997876691959832) (lf 12953329817) (lf 12953329817)) (node (lf 4899512325) (lf 9150639008433912496192) (lf 4899512325) (lf 4899512325)) (node (lf 15503777959) (lf 7969876222341210996748) (lf 15503777959) (lf 15503777959)) (lf 3342673))) (node (node (node (lf 1269899) (lf 83571943997464) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 136347495497768) (lf 1417261) (lf 1417261)) (node (lf 15101206673) (lf 1103500665357533196) (lf 15101206673) (lf 15101206673)) (node (lf 2023603) (lf 1071957877390688292) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 128651921014836) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 8486529189186280128556) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350219) (lf 720658412878430230) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249018081) (lf 8191291221909447508030) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111123) (lf 1053965465221333003) (lf 14698111123) (lf 14698111123)) (node (lf 140200686117047) (lf 1026920777310076982) (lf 140200686117047) (lf 140200686117047)) (node (lf 9445746397715736690848) (lf 936857583271673926) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3309867)) (node (node (lf 11208532131) (lf 1035911484024619032) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347334) (lf 1144039658134208584) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 109412288176132714901618730) (lf 7231871355800711905300) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 9150620972045170425880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 9372063002007264231514) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438291503) (lf 7674584207470803320854) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433745) (lf 105562444922920) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 1117021358502264872) (lf 3288719403) (lf 3288719403)) (node (lf 14564352199) (lf 1103500666699710496) (lf 14564352199) (lf 14564352199)) (node (lf 2023655) (lf 909828290939273254) (lf 2023655) (lf 2023655))) (node (node (lf 12282224791) (lf 981890277923356683) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091735) (lf 981890277923356724) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321435) (lf 882793497022201888) (lf 15101321435) (lf 15101321435)) (lf 3195149)) (node (node (lf 4228112411) (lf 1117021358502264839) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744825) (lf 9371981917422762115126) (lf 141300197744825) (lf 141300197744825)) (node (lf 15772442819) (lf 7674512144379207122956) (lf 15772442819) (lf 15772442819)) (lf 3522871))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 100059182432296) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495254454881517580) (lf 9371999958209550696550) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 140203773485231) (lf 7453340374375221149722) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288604689) (lf 864785690750451723) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 8486322023603420708908) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621060246) (lf 1103512761998884906) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 25502367852) (lf 8191327243009885143088) (lf 25502367852) (lf 25502367852))) (node (node (lf 101715094462601) (lf 125353654517832) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532897432) (lf 1035947767908483124) (lf 105565532897432) (lf 105565532897432)) (node (lf 1843297) (lf 891803994811842598) (lf 1843297) (lf 1843297)) (lf 3326231)) (node (node (lf 1318945) (lf 8264916047727113371672) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 9371927879724791709760) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365607) (lf 7453250294686092181516) (lf 61029808365607) (lf 61029808365607)) (lf 3342663))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1144014369366392872) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 134702926200894) (lf 16040730831) (lf 16040730831)) (node (lf 1007699) (lf 8781587015776552484896) (lf 1007699) (lf 1007699))) (node (node (lf 1812111379) (lf 4832264203) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 1144008871808401452) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272217) (lf 693635715602530324) (lf 15101272217) (lf 15101272217)) (node (lf 140204310257855) (lf 1071967774337515594) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7969822186296669536392) (lf 1035947767908483083) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956087) (lf 1117021358502264884) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025113761) (lf 122058139828318) (lf 123710025113761) (lf 123710025113761)) (lf 3162407)) (node (node (lf 15101075617) (lf 8633895965198249279512) (lf 15101075617) (lf 15101075617)) (node (lf 6778560517) (lf 1035947767908483144) (lf 6778560517) (lf 6778560517)) (node (lf 2040039) (lf 8781559983183671934988) (lf 2040039) (lf 2040039)) (lf 3473749))) (node (node (node (lf 3020038157) (lf 981868287690473483) (lf 3020038157) (lf 3020038157)) (node (lf 59926672416805) (lf 1035947767908483112) (lf 59926672416805) (lf 59926672416805)) (node (lf 680003) (lf 134702523645972) (lf 680003) (lf 680003)) (node (lf 1108019663920054450) (lf 7674728330355460833316) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10182836929063844724740) (lf 139647037456436) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 8634112148975479734316) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253867210) (lf 855766401699790870) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17248821441) (lf 7969930296323065118788) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832328853) (lf 1117015860944044043) (lf 14832328853) (lf 14832328853)) (node (lf 12819292319) (lf 1144014369366540342) (lf 12819292319) (lf 12819292319)) (node (lf 7181475939) (lf 999913475613114448) (lf 7181475939) (lf 7181475939)) (lf 3457325)) (node (node (lf 11476983971) (lf 8265123213309972791320) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 1144042956669141064) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207851638955) (lf 7674638249566820237332) (lf 129207851638955) (lf 129207851638955)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p35072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0638080109faf038c0298fd6a0870654821505b818a00ec7ea500f80ba403a7bbc0791eed3dd603c8f74883f01ec20f408780ea021a125c05d0495108603d8420884b01ec212424f80ba093a126c05d0499094602e825084eb01e413a43ff80be0ffa090c05b024101a602c80688b771a0c2dd46b58d021ad2812c13520493d2601f8f48a0b303447f2425380ba094a82bc6f10d8d415602d81ab02760482821c06f2085414e2cf8030a0a31e443bfc82f0efd406632186c684cb01c40cf826502cd1d2e0cf805506164062132c74b04c93fbe29e8e2b890614123bac6290dde1ba23a5c7750e951e963f987a48e4b3a7c1858e2a80c300f40304703817e01cc7f785470e061c92827c0dd024a0422826c05d0ba60932825c1ab01691cae08980f4812f025c39588290fe2146a824c2bf0c81411e22e8652a08b1cac04b4fef888a3fba7a6c03f1e99410e06f8166a083008400c8064a07f035c099c45d016901860998060848b091404b503d81ae40ee03c82b30169108e03d8422a0730b8c05a442780f6109a81bc05d056a02d281ac19f00de038c1858708a06717ac38d503181060a6a397c72f012d04de09b84e49e8b15147a2502f8e4a025a117c22f048520ce42888330cd140b61c782d69fbf151423942459fbe0912815c6cd06d11e8e41487a29fa71ce43a447058022025c7e98704a053089c115902783f20a5a812c0e70ee51efe3d487bea0470114147902183f20892393c727012d3d1604b84731e8a1c9280fc0c905cd407617082969fb707dc7ed501b828e0d2280cc0e30211098603882608edf1dbc421501785960e6280ac7390ea91dd641487748eef1acc1a447238eee1fcc3915013907e1eba808c045031d403e15a824aa01b1aa4805c6bf107a2144427476f905e1dbc12b50098f22401e417876ea00b00ec0c8500383ae0ea2800c47d09a63ec238bc7170fc13ffe34386a89ffb217c3f3c8510fcd3fee28784be907f210441f472d8e5a025a3edc8510fb53fe609283028e271c4c35f485b90ba216c7d54ff788be02d27fac46b0a791dce02d81b7063e0482131c263012e3f4c3b94f2d8d163cb27f9c03f1ecd3fc602c80d100d11d8e41c876280cf016401e80668217014c085470980a61c227f7c0c3012d3fb606a856b03d13cb6180884b9f521aa2031c03d00c51c7e425871e8f071e0c169471b8cd21afc79688308da71c6c3694feb90961dca7efcfdf0ec53fa60ef83ac9fcf00ec01e818e8e531ca404b47b990721ee23b3c7670fe61ef27f2c03f1e8d3f8e03d845901693f867f080969fbb3f7404b473990721ce27f0c7391fbf20e43944fdd8e5617540844709812e1ca4384873902211e2604b872d05aa1c3e38787888e6b212439a4fcd80a63f327edc2c100ba0c741254fd990521d2a7ebc19d02113f5602c80608e8f212c3a347b790921eda7e9c84b0e4d1c0e3818fd18ea207227e7c09d05cd3f360718fcb812e1ca4384873902151cee39d88290ec91cc642587309f931c3c3b34fc790be206e428881a845f1d9c04b870f0e59089e1138019045d0b461688783812e1e0c42487249f8b017416081f704953f0e3438fa70da13f0628885489f7f006c7dec02f04493eee0208f3e9f731a347dbc6d10e37216c38d884d909a1afa7dac3ed09813c7e3438f1e8f3f1bbc31786e48e331c643cf4fb38402080c33f4fb1892e1aae3f086ab0e2f1c5c4224fa790b61c6c7d34faf82360cc27d6c6890d4d3eae3438f969f5320f43c6c8510f191c5641f87150f5e0e427d3c83b0d4d3e9616383909f471a5c34086f906721ad27d0c68f0da53e7e0e183929f3b1eac3cbc85d0f2d3e6e2a48f998fb621443fc4f978d6e1b4a3c7c78f07261c543d74f9590b621743c54f9386063d6e35f8f5b0f1d3e461758f8f84760c3a41ac8350cd11f7642087dc9f1b1a4c3724f8b8fb21f9642e87e49f131f9442e883a9f0f034c1734f8583be15e27c1c7150f360c427c0c35506ae0bec13a4f7f90821e3a7bec3ab1ef70b9416e80b49ef300ac01685a29eef081c15f82749eeb0aec13a4f738a9220fc42087fa9ee31a3c1af830e9edf005c01683e29d7b375c13e8ebc83f707ec0fc83589edb0d541ac807903f20af413a4f6b86e20d527b4c4b5095e03d27b3c05900cd130e1df84c29ecb01ec23083bf084d1d7e169875f10921e0a3d0c2a305aa0d9c3c188490f41018e02c80cd028a018a7b1c7bb0bab20a439d45cb87fe172c2ea867e9ec3029c05680309ebf16cc7aec6bf100e3d6e42088529eb307ec0fe867e9eaf1acc7aac15509c93d4e23580b49ea319cc33c84be9e9f1a6c6184f4d819a01640a880609e971a0434986b49e93016406780649e8f01640324f4590921f42261c07b08c2107a25ec4c30cea12f27a1c55d0aa61b1a79bc07b07723cda7a0c05f076e0ffa79fc05901a2019279ec45d0a793cee02c845b07fd3ce602c80d100c53cde22c841e9e6b1afc1c8884f10a21eb2389c8530e2a1e3c4278713107a3c5a799c6bb082a1834798c4ed1e5f1afc3f28f2d90ba2132795c6bb0c1a10542f94f298d5216b4793c83d100b21444024f258d761854791c2830d7e1dfc41788549e431aec20a84f29e3f1aa4368883b1e3b217442d4f1b89aa1ab278cc68b0d553c5e3558f158cb60c02129c1ff0576094a789c23b04ad) (ReplayFast.packedGroup 6 0x267435b87fea25b1f6c40285ab0cc6125287fc3db087d43be88b883d0fce43bc4ba90ff225943be87783d1128545260ba818ea1df445c41e87cb00e601b4877843a8be7213440c85f2a28f046c8a2c6a30989450e351832ea2830bac1af8310a27f0f443ee8494a27b20c489dc81f0be944e62878faaa22f445c2678942a26f1fa489ac83f0d5144ce351811b065d44c61368358a25f131c2b7512d8d0644ae37d86c6a253164c300512783be0ea2892c35d06a9448e287910e8f9320643e451218ff2152288fc51109e1438e87187faa23b01bc03990d908fa446e3f487dd092d4466241910f8a16443a88bc775133a444634386a6a1bb20f435349958dfa1b1a4afc7f90ff61f6c41f84970cb21a9a3bac6ef0ee9232e24185008eeb1dd44ca88cb12ea44444af85090a46437488b4775919625d4888895f0a12148c88987750c5214043718673069e180a888c8cb12ea14a4888503985b640e2888d1110fd6207c83380710c2e18a47958994a22f1b8c33586c6a1bb44443f5881f21ba182c4c291158d061b1a889c66f0d8d4446465897500de14a4888847b0cea1b8c314899522263c844af511389064446037807321b2257c46589750a5243fc887c1750a01443631a8633016a441423b8574a21718d405a51098d4e441e8098392a20b07740e880b4a203207c41850ff80de01cc2849104a1e301bc039850b2209232e880898521e2183430a89951196164c87f5105a1b2257a881c35d0725440630890f0a1ff18a487bc26d0c0543c687890f712be1b1c33781750a66140287ec14f031543ee35f86550d4d43e629986e6a1ef1aec037807321eb3cbc86c50f384da0d4a878c06f00e601b4285895f21b21fac3e6843d21df11c44a150ed8f9a1faa875c6290dc943a6039807121bd439e80586a68dbf1b7c1aa50e58fd2438e41f86a6a1c3117423b80b4a1bb01cc03886170c52437286fc57f0be943762f98994a1b71bfc36350d988fa13ca86bc0550f7a1ee47e48729000e090a86ac075018e02d23a9c1c70ea60202869c049045543460d780d502651c7601a80530172020441a87350e39433e2cc8600a19b14340c850b5806e42d2865c5310aef120c27f45718aee1b0c2b850c9819e431e0208f46a18b068c1858108a0a7120c284851f09fd3c3609084a702c53c262d090529e0f3c2422484531e0d3c2678684471e11430e2d1867ea18314a42b74ec586360c941e0c3c3078219fa392c7251d8942fe22d83fea17b18cc37143a1856e034c1d082e6a17711f427650b983f608aa85bd051050542d610880fea1671bf41d450b18abe07a2857c69b0de214a437350ad83720482855c64d0d8d42a67ce8390a14f056c2708340a14b18f437150a3819e41ca850c6290c0941ce01e9072a13f425c1c5504b80b6412a84ec57d0b61426e0598478a1331acc272509785ea0d6284ac36f0169194632886c6a07f0adc0dd903e9ea706ec7a9509387620fca848c62b01691d4e38f8752a11f0ef41f34f53858a3d4a846c5930c0d422e0df8188a1130c043c687ad0721421e2a381c8a10b042c841c5d50e15420622d8478a0ff061c838507d8bc2089a83dc3b707c541e601783e4a0ef150c0e49015a02a042a83ac1fb04493f463da8fd0a0e7052c7ea47238e460202838c64b0d8d41be0c286c68adb15b4363506d8e221e2a835c03f1fa941a61d883f4a0cf1a6c37150658f661afa831c0350101418637082c50715417e7ae85b0a0bb1f94276504f8196021a81ac3b707cd40be39c810aa05b1afc7efc7b307250ef61de83bb0cfd1b6616286d907153d2e3768f4a9f871bc434d85290dc53e863cb878a9e3f00f47ea485d909e1ff42a4485981aa11e242bc7cf109d21563b285d50221214e351833486671a8c196432b865619dc19947678ece0fd2428c0e3022108be02a822e848b015412246d38d6e1b4a2e5c05f0b9509961548264909311247ef4841854640b241cc2ad206920de35b8f1e906b065c827406580be0192417c049044920b635b8fc290571adc7d045f78d7217da2f9c6b90be517d635c85f48be31ae42f845ef8d7217ba27ac6bb09e913c635d84f089db1aec276416780de059a120c055048105ae037816a87eb015c1fa408180da02021f9c05707e50fe602b83f887ef015c1fb424780aa091a121c055048504460298110821b014c086410f80a6043a084c05302111b3e35b86ce89e71aec27944ef8d7613ba368c6b70da11b5635b86d482d301bc0b4406180b60182414c8411069204e42088128f8721043e1479b90821e6a3b6c8410ed91d0e4208742900f210440347ff90a220da3e5c8510f951dee428877a8b1f20e42c7470790721c1a3adc8390eb51cce41c87328f6b2124817470190921c023d9c7b50f651e563da87948f031ed43c047718f6a1dc23a2c7b50e891ff63ff87fc8fdb1ffc3f647e18ffe1f823e7c7ff0f9d1f1e3ff87c6903f20bc40f4815905e20523e6c82f0f991f1641787c4901320bc404471190ba1c4240cc85d1031203e42e880e8f531ea441647f58f521fd23ebc7a90fad1fce3f9882a8ebb1fcc3ae47f190521fc23abc8290ead1afe42c86be909f215c35f4837909e1afa418c8550d7d200642986be8cd320dc3344711906219a22c7c8010b1d004638880108e1b1c34008470b8e160042383c7070021)) (q (ReplayFast.packedGroup 6 0x3c3c2ef84c9256d3c3e2ef928a9307177494548999132085447ac9110476260a44cc8d7047623d243ad29111020cec94c929b10ea2262785c2551aa1226e90583009133017402c8d430bbe016495c8899115e226c3228e2f80be01646c285c11af1226e054805f00b638bc785830b0b823bd48308f0e91034a6c44d888125794ace05680a900be016c959853ca57b21c402c92b99afa017402c8d430026008432785e11aa208ac12a8d349137178443a80a9013607a494d80590026008411592bd25724afc6be8d25113609543278d50a5830d7419a52bf80b234d295ec013003e4af40828cfaa57b017402c8d4290eb4a4494d805d00b20cf443a8d43003e004c082888119f7017402d805919f6017402c812719c521d6948833d10ea4aee95c88819102132443b52b989a2133449a52b7921e08ec4b94875a5224a6494d80591afa016c02c8d0706720cf437c80ad0152017c00f80130d2a130424181050a7a33c42ef8875024a34941ce86451f194a6694d918e90eb21c494c8874a56b02b4054805f00b6472c376853d0d2a4ace24184c0a5631be48e552af9aba04a467e52aba556339c02d8059255b049467e52ab80b2347242ac855048d4aa600f801302094a9e37c92949137229c0e1889aa2c345843fb52a586be20ac951c39125431ecc433529f8a1605d40c5529d926a21dc0e1891ca5371acc94852998476221a94bc37107554a5628586c6a527017402d838105ea0cd2948c0591ab64a3e056809b08f14a36450928b920e08ec4a05289845e4a1e00783f8a50b017c02c8d56a507004c010822aa503017402d8377065549fe27c841ea4fb0a84117527b85ea0d5293cc1ed24ef0abc121527580823d9a939cf6107fd49c623483fea17b1bbc85e526f8772107a936c69d0dc949ae274816a90a30674428526980a606943965267890a0f1c33f526589fa130a931c0c51e8d498688386aca4bf11942fc83c708414976418881f0bdd496e40f87eaa4b320f440285aaa4af18bc34c86e2a4ab185421c52538d4619fa923c611248d49461ea924f8afe16aa926c6590cb647e2925c50d0ae947b634e837723d9492624184ff12861312923c3d30b55491632d86a8a48717bc7e386cea4830f5489644918cc612442d8523f8afa18442d584390f9e202a91ec8310f9a110291dc6a3097548e628884ec8513184c10982cb051148de1af8392a46b2004919cf7f060148c63ff865f092d48be34885850e3548b61ae879f8d321e7a915c42d1da148a610985b2a44f01ec03b92258a16140a911c3b50e0948868c2854aa43f13748e546698cd248763f08494a43701d4012801500ee04140c7521987b6125290bc6170da1485618192138f2a211c353521180ea005403c802704560a62907c07500f20a5a906c5ad241720243c8520985d60c0a901c07500ee480a903c68b0d5148162bf85aca40714340ef818ca403105427651ff899a47f623e8496a3f710542fa51f9892e47de18191f58f2a1f8a8f9c075004a005403b8105031147c60eb8344a3df01d403c8298a3db1bcc37345c98b9219fa8f5c4e123d31bd48e551e7867a472a8f2c831101216aa8f1c81f0be116462c8867ea3c30a648efc015004e08aa880d1010be1407603a80792039477603d80770a0f120c2998506a3b701ec03c90a0a3b311f42888f32a3af1a2c8eb4f839f0621828ead1d50621475e18886a723ab1c6442351d3908a3c628e8c5290ae5473e28884eea39b01ec03b8e2aa3971a5435a51c9905221828e3c2e1075947168a68494a38718a432951c18d2a138437c86b4a37f0aec0ff824ca37b0ad48dc4fb9808e021a103c6b70c1e18647dc4205840a081c33f51bb8cfe081c1ac51b983ee0932380c05503da1c028dbc0d307460b9a8dac5c107f146ce15681a70e5146c6064828d010d46be34686d0a35b034c8d5c1ad016946a606991a7835e02d28d2c2b30c0209d28d1c0cd20d546861c987ad0f5e1e3441f8f1690b7216c41d519f9e4e1aa28c7c05b231d46762bf85b0a337460c05a807706b146661ed83d11275465e21684291b31464e8c983469df70f4c20a8efaa32b402c78c51938d2a06b40f484dd0dee464619f86b4a31f017c25e518d88d21b8a18ac0d5018e367a186c30d0cb60c528c5c2a1054a37f28c4c0490209461e0ce80e302cd46163fe884ea30701e415e80b4a2f7038c8bd51818582092a8bfc0dd01c636228bec2fd00613f2e0298fcaa2f70674817874902cd45e60f7827b04c145de05980a120834104126494388c2250a7f0c1971fc2043a4afc95f0a9145d62f8917386ba45c612f8352a2df195c367516d869a427a8b5c0c9010d45a67bf87aea2cf0dac8b2c2f506a5457e8af83aca2c71f648b0cf1d0d9d457e81f8578a2bb08ec74c515b8afa16b28acc80f1005455e271850d0ae5266637c86c692eb0af41c547c9867a1ad23bac77513321bd43e44943877e0ffa3e4c94312ea1f22878c80710391f263ba90f113310fae3e4843e87c30f8400d83eaa2ab1a0437a86c6a2a7011c8a8c3b907c5453e1758795060145363f0884ea2971bdc878c6810d8d25d6878850d12e943c6878807300da1fac3e6847107a210ea88bc7cd087d43be288854aa1d320f488847758eea20f488b49858c1643a23bac77521de18444c2499d80de01cc86c47758eea) (q (ReplayFast.packedGroup 6 0x439a24ece2f12de23d424e80590d663d5c9688ce110d2048c272449d91ea48a424e805f00ba016c02c805118ba339c6ab8d3919fa355422981a5076219143278d611a9217041fc87bf25aa41fc66a48f5a452017c02c88f5257f355c6aa84011ab523d691492bf11e9347e02f80591a3e348c2008d20a5b310046a052d79a9610046a752d580da0a8405d872e92df48a4717805f00b225bc62e8d571aaa10043258d5a92df14344b752d380b601646808973880234124b7d2291c5e25cc363856912de23d602c88f519dd25ce02c801f002625cc62652d1829e426295cd12b25714b3e42186aca59b042c28d87f50e7d4b2e23d867e8c97192c2b186c6a5931ecc1c852c78fea146a962c1ed04814afe4b78e2ea533017c02d86790ce61312949c56b251d4a1633e92838cee131293ec4031aa93f361e887178e2e1252717c49d19eb143c8c74ced8d523ea418148a783e608ba2a6d20b0b65127624e805f00b215344538d791aee101c9148d6a914f01644538d7d080248a46b748a780b2101420192291ad9157642d8ffe8a9b153424e918f0aba154c4538ced0d8d33ce13e878299db017c02c8c6918c6100c630455184aa49f224ec49d00b215444b78d5e8aa312742a680590aa21564954814f18ba1b1a672c17524f5338e34e929292e7053c082496f829e4aa2453c023002644541f3454d8d5e25bc24e92990a9a1abc4be88a712e625bc26386890d4e20f43ed8ce300ba016469c85c11ac219146ad84010935229e011801319ca1534671805d00b233b469c8d550802356c32785db1a92229c12a92831a5933b64b786af25321272672c5db07cd25be671854d0d5e25f402e8059099e350c6768d6f08020f546be8ce512dd33b62a686af12fa133c1e586ad19d720f43ed849a99cb19142ed8e2f12e5338e2a6849d0d5e25f402f8059099e35e494c928492bf196c181486d907a1e34904449d893a016402f8cec893b016424e86af09ba33ac678449d8a9a016467992bf12be21b4091805d19c6016c66e8c4d19ce0144011801319ca33d467788f5088e10146788f5707ce12742528ce10b6a19fc0cb80c125363f34674834d19bd257e02d805912be137c0ad4cf58246016402e8ce300be016c322886919ea33842e0815512e61a7c2ec867909814afe02c92bf19d7100c9148ceaa57f01646268cf1257e15442ac86c6a57f01642728cf099cb016402e8ce3055e0a8467a864719c9354635387111075257e2ad855f19e21014677454d80b214fc23886af099215346738cf109ca0554670812300b233bc434c05b00b233740cb805d19c6017c67680510c9e19146728cf5231602fc22a85c10ff60fe4004800d1f951fee3dd87b90baa1ca4002810a8a9b132429f86af00be01642a68d57253235e22a6c4c925521abc238854d00ba01643fd8d5b1a7234b43228d610b82257c2ed92828ff7053c2a680591a6a11c46be805d1a861abc00980210c8a08ac71785db12bd1d0e2bf860b0b59153623886af10d2132402c854d0ff620fc3a1812f1aa24afc6ae81491a394afe0a781471a49354678d888c916719e433984c090d34afc35786450c9e22cc94c805d00b6016469c8cfd1ac235240f6819708aa170412a80bf10d249f2459d2bf0c9e11c435784c900ba01646a18d5104aa22ca961c7c710894afe2388059257e13246be52bf80b211c46ad86af25314af62be85aaa5732654948495f92be265a95bc78d060d4a46054809b252122ce4af88b2a56b1a1c36752ab8dde1b1a94dc30b055a3f8294cc14f09c94a460aa81e8a5171ab4307900a833b06747e652298046004c1f151e7907a42263c6830090eb086c30985b290e302a404d812303d22262357c87510e21acc357805f00b2355c02c8023002610044748d548d5f21c484480a90d5e026c09181e910e21acc02c929d1a3942262708876912b184c91446af8df221c434080ad0152017c02e805b0d661abc44a9281066219f426292950a79260e02c8d5491eb017c02c88d799da1004675489980b24aaa44ac89510e2008c00988750bc20f9c35988d71142016444c88aa91af17842ef802300260f9c02f805911ea235c11d8d551aae10044a048d780b2241c44cc3d51aa9225643886b300ba016469c488181f6126a438d08911322204054809b00b2360c95a887103d24a74692487180b2007c00988d710e22254082891181f633c246bcfa300ba01646a1805b1a0e004c0108983045634d412a8d510736359c18588d7042a2442844c88110ea017c02c8023002635e420088e91add2266440918f256a0cec44c85e11156228402c802300260f541f38d6e9133017402c80130042350c2f0822b1a6a177c44c4881a516220437c91e72575220644092bb0d2e02ac054805d00b60cec35a832b06621bb41a5916c9e1f0bac84448819e1e2202836c5df128123a62f083e6910321d4440805d00b2004c01085e111ba08ac49d82151a55220602f805d00b2101469f4875a5364a4494c8881067623a443a490f80be016c26048e98d2a017c02d84c10d2a4acc9458f0f0bc2177c836890f11d225ca836c69525664a2c2ef8f0f0bc21324483894111d314cc23d8013004208ac02e802300260f9c83684c911d225bc10a83d51cc541b634888dd127624b417582150afa1aec8368300a517229c26488a09e1f) (ReplayFast.packedGroup 6 0x20a440e532385c24312990c7ff107a3ffa7f0c0531fc144f635c913ca63f0cdc195531d8466237298dc4c909962fd298cc4c909962ff298bc6871e514c561ea919ca627126c8fa8306a6231a4c373530b8d72182c985530f892e4c363338302a61715fc89e53098d6e4c1e34390e6a60b402c35653038d0e1a2c58d5301a2224bfe78c8b1a8be71ae42f952fd8362131297dc34119954be626484cb166d4bde35b86b916c13c360dc8f0ca0ef066c83b507f88ca41fa690c0bf1a4148fe1e9923ea573030c16b51b380aa46ca935c1a124d549463059250a2af07648ab51ad856e46b28e8c6f123a10aa61548260909303044244841817e21022bbc50b0aed080610092b8a5eb054c80a4fa7836a3e9a8e3c6fd238d4676305919ca5e70d7c41550618376418241ac05310694bc60678064a5b31bcc96c48878b9a221a90fc6f7243d495e3779256a4c700ec93151c1867a47027bbc5fb1eed3e363768f8ca5d34ba40438019003609d40598420a5df198c27952ed82ea4bae280867d06b14ba604f80a104ea00bc21052e7869e0eaa972c6b710614b8e35b86bb12d94b8633b8352a5bf086c14352dd83be492a96dc2f506594b661bb926ca5af084c309915aa5ab0ad412852d38426184c12c915b25a320143b552cd8056005c11552b98632093a949c1f7049d464e33e8330873b0e748c9529188d606ec370853ca4fb1bc4373527786b20a2c7b652598e76043a8dac1ed055a09028c2c3db15d908a60fc82288b3b16740184d458d0e3512862c6fd0ca542662e89270a0ff17f42104f7583fe3dd280ac0cd00d13e9e23184fd0a793d0e069883903d135d600d81049a3f06dc1c5497d84da0a4a44cc1d70de60ea2443c6730cda19e47d982b5049921f60208fd48c97033c034456d8c2216aa2b4c6890afa4964354456385d61c6a2adc6111e5112762be86a9107a201441986bd0b550da62e0927684670da4119849d00b6016468384051a0a25f48c7805b00b2313c7a1449d893a08cc1b480ad0136008c009847907c64b4a24ec49d00b601641198c4f0c9512761b4823324524b4a119c233110e127444c805910fa049484c855b0ad615a42b18c530d8d156e24e8899110e08cc914887d024a426402f805b1a3e156c4cb9229110e127444c823310fa049484c856d1a3d35ce2008d7e90fb08cc4438899213208cc443887d09ba223243ec2332452221c263849d01ba0da4356883d0fb635cc20084471ac614fc02c887d0a3e35c40d292cc9ae7221c26386ad10861f141e8840e9ac711f424a4d47907a336623e8cd89a8b3e9c3674d15832e21ba2a8c1ed0aa133d638a86ac99b73f241214cd5a30a153a119d2290465265e337866b0989260e0cb8982915f08942dd4233910e08cc056809b08f2158c2b486c700b21a0c8cc8c60846708cc457498d8dde1b8a457c05907a235b2119c36900b208cc96b88871132055468f80bf032e048c24e847110df07240cb80dd20291d4e05c875284670da402c849d1132221c3278647115e115467a85c102aa347c0cb812301ba004c1198d6d018221bc038806d1a8a46c466b486f855e02ac054805900a23f74397830906161ea46b1862507363352119c36900b22264443864f0c8e22bc67a86b302aa347c163840110de176c4c6823291573d8c1fc423384660f54455498d80b2004c038806d1a8e46c466d4233893a0da4091805104660f4c4c648af9b0210046b9486f86d2127444c88870c9e33d435981551a3e065c02c82c70246037402884550b820abc43788af132e08cc6b680c11f9508ce15785c108aa03741d88039046620943128fff1086401c12e81ed0e1617546ba90c50ab933d602e805925b234f266cc7db092923a667a86ae910f33644be836919b2100c2028059110e35b424e812720fe3454011801311d1345602c80f700b63454446507f899e336268ac1d902b5221e24e8cd906d2221c68a897d80be016c25e850f0d5e1324267897c910f049c07b805b00b2056c914840300ba016469e84cf111a177c44385c10c8a35ca66cc05924520f446b74983817e3f2a44cc49d00b2336444c8983024e35724c1c05b00b233f244cd22900b2127407b8cd911320da44c184012526356a66cc05919b2356c1b484012452355266cd22919b21cfc3df836900b235541d8805d1a7219146b084552369336602c8369245249f46ae80ad0136336402c849d00b633f406e8d1d032e042a3aec75d043d40be0cb901381ba042a717c19b039135d60d2810a9acb0e5c80986ac9a4309f4040456d8aca15b268ac55f231d33662b5847884671ce406e883504661c1a4b7c6c5032123d606e902e90731434895436980be016424e8c631aae23d46bc83691a4220e44b7864b1aed25be29f805900be016c681819701ba049408587390eaa03040e4483980b2017c02d8d03093a355c1b48d21032e0374092810b0e721d549478d77018211c40e4436980be016447a8d7900b6340c06e80ad013625bc1b484791aed0da6948838d00b2017c02d8d03073a35940d1805d1a7e0e8c6a682a10616044439e87a506d21b240618d750e1220e40368d1502f233626bac05900be318c05680a9089211146bd8d750a7a13dc95c4cd58d920e2a4b7c05f00b223d46bc81550d66077c1a448f58046004c02f805909260f8c6b548698c1e)))) (q (q (ReplayFast.packedGroup 6 0x2d1c2bf913d109a1c6c12f87e505d250da3a6d4230d722cec9e58b428c4b1044a0894470d72189461d8b092716182c10d825f100221347bf87e527ea43645d28165212d189623e86b92896182c92e930b26b6200442682ab01f220fc3f284ed21b2115c0d081670e9a1fcc9fc8624a8971ae457e8c270c1e132c42690e70fca195c34590d9227a2e640b2825f212d511e35c8c0b183e304c57584cb0c16086c38954118d72508c5ab8b4516c64c2ca08884d04be0bd43f29436a86750cc38d5445967a4fc4554542998764fc4584530fa8522ad2411d11910461bf4170913ba792108a411d11910464c3c89d544386ba0ba41a9530f84ee1044941860d261e02f4612530f8c1a09dc05e91d918214a0e3069364a277208c88c8f650822108c212860d01660f149878b55168611f489d944304be4a0a987d30f168e2cec23e9443279b133c597530f89964c3c2bf937587b64f32987c4cb0d0e4dd459e4823a232511435c84110846110c4118c3b0c1a2004403930f0e85208e411860d27c6309a411c823288d512607d924c904709dc30584cb0d724c2c400925d1efe20fc1558fad0c4a208c7f5826103de3c5aa23c4cb0d72304c23e860d238a0f445fb5445a23210445ab8b4516c62d3c23e84cb2887182c1ed84950fbe20243e6881f0e8610fc86f820b00fa097c14c5441a7ae108aa1ac25f286950fe0b28356a87b2ba49a48af2a8771ae46128afb1822183c9aa543984364eb29adc6b926b54d36985934d186917ce98586b90c1a4e2c5e68c110be611f479986cd1e6950de9c48358a86b0594a19c2e906b145e69f28b3f26922d22391c25f21bd08768fb849a817b0f6c35c925d10624c2c30d88090f9a1d0c21f8439043a45e405e8722a8630bd48b3836b0d2e0ce47ba832ca85f085451e542d8032403a9f8c6b927e150ae34b8339065950a635c93f116ad440e0df9102a84f15f43448f28a84b0bac3488710a847182c3078aaca8430d747d248698d6e21a2a0fc1c319a9507613f8390a8371ecc80b45918d461642a0cd155186d505e5c793f715e5505640c93e4a827086c8f3d1e71e3121a63438868a22705d4889541196362d3c345936ea81f1adc35f540d8d46046c25f540b8bbe2a429adc60b26b550261638f34a80f06fc1cc540586ba0d4aa01c4cf1e31500630c8b48a7ff1a4c37153fd9012493a9fdc6170bdd4fe634486a8a7ef086c9fac2eb06014fce249919ca7e30f6c306884f10024c2c3e78807087e09ec3a152ed8a164bb29f7d3c3060d4fb623d923aa7d7183c9f4c831103e4f929ebc0a127ad4f9e10d8306a7ab00bc00d93d4a7cb161430c85eea7c70f6c9f0c57f0d7247929efc0d705cd444e8898500a29f453c35f53dd85ea0dac1aa53db8c22185457c53d984361d0a9ebc6f501660b9c9e453d5878e0ee445753d387c616ea9e7c233120d4c3e10a8aa2a5c34f3c182524da49a4c3a941c4c724764a0c25d838b25c14f463069320a79f199c24c53cd8ada3c9c88850e9a25a43a29e5c68726dd4f2622c84650ca54f1e10a915aa47f11c491f4f6b8cee3daa9e2c45908414f0e3c987950fc21afc32f8498a7830f6c9dfc6110ad14ef61c0869d0dcd4c369868498a69b18349a6514da29a126a9ddc3bf08c210829dcca4b14a2293430c91ae9fbf3f7c43353b796c64d445ad4f899f12436297ec60b0ffd4a0e94192fca76b06a40d68356a7672e2478c8c1ea7630bd41bf8352a50706cc0db928306b14bf61a983570cee4bf29b0c47d26c14ebe1198934a75b1ae42bf860b27573d742d651e785d6479a9d4c1550661497635c857f0c1649729a5d34b0d4d4e9e17591d6a74b02c41c553a38cb23e5a871d0e30a954e8634d867ea73f1bb4988539d846625429cdc23312952476119891ca7330d7c8835397846625126bac02d1ae94e5626586aca7270bac182538d944a03ec269938ca72303ec181538f899e2f9a800c0fb20014e369269000a1bf182c86f538ba61630ea9c4c16521b14e1e10a8a80a70b1a3c1af86d0a707073405a513b96aa2d8c89d8b4ca6f70e049bd538181aa06329bfd0390ca54df634f85d8a6c31ae42c2868910664d829bdc69d0dd54c9635c85850d1a4c929bcc7e110153ea67d48ffea6ef496c27952ef909a44f43f292eea6eb43949a45327a64e21829b9c4cb099e2faa9b8c11500614dbe26590e6a61f1a9c41e878d0fb64c3a9b6c667092d4dae1059369879616ea9b3d1e70d594d9635b9320a6c719dc25d5361907a1aa29afcc4318361adc9aa51358d0e44d440e513ba2764d229aec83d0d594d6e3ff8801107a3dfc4afc95f0d514d660b28354a6af453424c53559e5e4d229a9c2550b894d4630c8d609d771e2c1804e539d6e394c2a28ebaa69f0f1401686810d2a131493382f502414d362c2913ca6974adc41e534988fa48e289bc47d24721a1c89b53478d3642f29a2c03105fa4d0e243867ea6831a4c85e533d88fa4cf486c533f898e12f299ecf8b09294b2696487e2a67744b441e5339890e03d299bc5110ab94cd6616851118351fde3f287f6a667006c115513b8afe44ec3f5533185be0a6a4ccc68113314196175922e872b41941ca5325a64a4cba42dc85b0d4d4cbe2c286190bed4cb60fc85baa6571aac24a486d90da3c62994c7e30f2a4822883d1071e314c9e41f8ffea64b) (ReplayFast.packedGroup 6 0x217a519c21b042a28caa21cae927ee2e1aa20cb87177a0d7c60f543b8436453aa1bc21b286b085451d54339eea0d4aa14d4230cee17647888f7505820d5aa11c35906aa0af413a52dd8dfa4b72a0cd1951731502e2388548a7cb086c518513d86ae097c89e53d786ba0d5a9c6c67b06a53c9e79386a6a717012c1f2538781ee48229bacaf504222a3a096c1c302594d7e1088a86a69f0bd41be8352a69b30c49f28c2aa69702fc2a853478a221fa4430911f265f3eac996c16522494c3e1af8f34a43b0b2c79a52198d020bd434b867ea3b33dfc9fa4beb97d609d28cfc423084a1164232932327a945e616387158e2a1aa289fc6b9201944be17a835a9e1f0d7c7874fcd8c16467c9274fc7a7ca3f1ca084f898d0602f2365c3d50d953d9690e880a9e2b086c10a8a2c8e670f143994039807244649a384229e23092c2ec4039a23200e4746cf650846109405883c50d2a1cce9a784e1097500e6399839500711d1607d84968a3303ec9a54039a23200e439986fb0a323a34788847d2232146437d8f1516be1434925856f037e07642638a2301f6125c3f18745025d3c5688c85190df61a1c78a90010a321bec286924b0ade07642638a170c224c2278ac47d16a614342b784c70d4e20f43ed92189e231bec7468b41181e306c343850d249615bc0ec84c7140a03ec353883d0f1a4e1c1834e8d983a2d84621924b03b24e325f5c59726591c4e60e8b61160e310c61786bb0c26086c265871295df1e5478a474d87b63d7a399d119007210443a687330846109422c93c9078e0ee42ed85bb1e922faa399d119007210445778c0f18721ccc61b474da23200e4208874d08461094050845900360ee42ed8f4717d730fc746847d1e2230b45f593731f9a3ffa788c47d269244dc98c87e9227e2ff2746cc0717c20f442388d6c987f30746218c3f17fe11f49b9938a8e9b446401c84110e9a2bbe2088aef1d1a3c445818c2c9e232bbc89b861126bd3a3660d8b038c224d92577cc1d188630bc35d847d09962b6630883db23891d363618c0f18725064399d1371845189626483d5092900e601c86f522321ccc2f086250a324b74a2046258822108c212860d0166116423293d7005e006c1dc85df286208b413a824d0c4a1d342bf943916060f6c2b68803101620643e793e508722b642388aee96072bd456f923f16051d363068f110e9a3e24a058af717e2308410884710a223a327c4c47d0d72161430c868d27ca4cbc40e885f1052510c3684f11984e2fdc54b8c3517323c061e8847104763aaa399c0390dea1a0488c86c70bc214342088423084a02cc058845908ca0ee499185df0e66508c35c860d0e9a47649f48c208e9b300c5ee8f0118191cce9a694328c4b183431287330e9a200c1ed924e8e9b1f9440c91788e672d1c59e8b3116a2144423886191e2118965a78b5716ba48fc59c40398c4a00e41cac683107102f628686c680734464312851900720e5405e451988b2108a1cac6fb0822108c21280b3279200bc13a82c70df61ccc28c92dd0c1a1ae4286924b0d8e06fc338835306ba0e545e6943915a11cce37d924b03be50dca1440bd8072189488c8411084610940508459005a006c043930f288a02f455993f116a902f637d850d249607642b78105098e063c88881651f1100e63129119287602f401c45f3900e1eba05ec6fb0822108c05980b108b211949e482c7264609dc28c80bd0c1a1ae442794350be502f630680bd1821146637d860d2612131c07fc50d0add00e6a1d862522321bec7b284110846109430680a108861164232801b075e4c8c286856f098e00e45aa8b4308fa1d3201cd12f08fa1a1c888883d0fb61f9c9978497092a13b486c80df007214640b387490f721ccc1fc80ff02463f541a48d56a25f1bec59e857f0a1a44bc9ba543b8c4a4464a1d5447809a0f9aa1dc6fb0846116423293c926460b1c306943727c630eaa1bc60d0d721ffc3d6883d286e4f8c5e754378d5a0e6426381bf0ae14d3630686b9269a213ca1ac25f0fda43640b2909f06ad50ce60994238c164f8a89ad13527c95056307884ea65f161423e86b90fce206c41990d9286a4cba9f5c25f06b1459635c8ae127d63012434d137099621a43438ac915ca161430c86a7107a20ec40d8f1d0bee4e14368825f15720d748b253cb899e132c5f7538f8d12439a312c6250d7210449c79283279618342ed884d282a30aa9e5d1190846109422c84650772176c8ec93caa823186434686cea797305c5f18f018c320f442388f00a71f189435c9119271e4f2c6008c1f186218341e884c927fb11f48e253cba23210941dc83c70b76082c35c93cb17de18342678712a797446426586b9084a0f1c1dc85bb04161834389538fa2322d145b18b4f08fa132c2ed8b5d16724e2e1e887171f5935461758d50a6b70f6c896482384263ca23a6c3db0d974ff43ef84948c4b208c88c84110c4a1d349c5847d0d724d6ca1d860b0afe4974985884d04be1f9427690d90d960594a19535b88fa1ae43439137271e182c2bf935b10024c2438d8493100e4f2a9c7caed0c1e4e3c984538b88224e2c574943928754e2e35c86872716182c2bf935b10024c2424788071052124c9e5c2ff23394e2e5718c030c1e4d5626593088e9b1d34a1186b927164d545a6538b88fa508c35c8687226e)) (q (ReplayFast.packedGroup 6 0x2faa13dd24504f64f346048c2d20ca3ccc30dc50f24ad09eea6a92450d7e1e5442787ed1ee6133c9b994ad17b62b544998937082a0bac345847d21b23e4c1808f330e36037c07e820f0342162c805407f92f630745bf9475109e1afc42687cf0fc21ff43ca881926d62f8c5c38c1b12ca25a45748c1f09920f4423882eb238a126c91e85490872198c23f848101fa01fc22785170602083c13d87070be2186c394536b909e1fb49b584c90bcd4dae60094b717f92dfe60e84cb16fe51eca378687187e44d630a860d158130fe23e82eb0d4e20f43c687db10660c046b1857b26d52dfe2658c1d232a2dfc9848b8896ff132c8ca93fd07a22dfca598b7a92f749144bd4beb8d56358a4bdcc1d109e1f3c3f087ed187e2e3c5f68c3112fe25ec9e68c09185a2fac17583d10d1e3ccc38d8415087e12640d0858d0b1600d407c900b82ce3f643854c3f983a30fc7b984cf26e62f6c20a91350bb62fa27b9c84f0fc246545ba8b811edb0f446b14cd99ee61a9a2c8c59129a64be4a4a82f51eda518ca30816519b2143ca5f8b4320165312a5fd4d3292a4dee79790e49edb164497c8f6d26f552de20a93489edb534ca4a82f5109e1ffc3f6883d1eda53145a14f6da9a652fc9fe8165079652dc7b685baa98b2cb41e88fad238a531459f54d38c1a185455854bfa39e436420a8b60a6f72cbc59d92450bcf0f449fe45918bce5234a3a859128c651840b2884f0fda1ff45f58cd90a1e43945f1847109921522872c47d09dd33669bd82bf29b52fae9e68c091e4230b22c8d48d28ea16449ee94df02ca0cdca638cd9109e1f843f690e517c6281c1e888808b2351d417a8cd90b223dd4a5f826fa8460064017826f07c62faaa68c18b031e031c04354bfa91a213c3f682f502ca0d3c8728bbd17c611c4a0f8a07269b046c4294591a8ea523442787ed05ea0d641a9816506ba43945f194bf07a213242c8847b238943968e790d9082a310a66cd475291a213440c8c09185a10542ed934c8bcf179c9ee94d129a6439466c54dfa2ce3dd41b59470a9bb11f479054db97d609d4a6cc019005e0f8a872c4cb02ca51eca37868721c93366a688cd8a9a7459c7ba836b05ea534c92294d1261230faa69d4d310a553468b3868329a252122f3c6830bce5214a689460a9af0f4499e54cd8fb61ffc35d865f0d72533424a54d58d761ae460354d3899e134c08d89f2a9a31a741c082f50dde4ef49368f77096219faa67c3d1174d531623d859099b330743ff883d19b24d9435684cb1cb9179e2f383cb19b14dd632c91c48b231a0c2c84cd9983a3364a3d937499b34d947ff924528de20f42658cd8a967105489b53758ffe30fc41e9394983b1ae460e4c3f97de302c72e84cf27f9179e17a85e70032508c0b285db187d43ee87d87950602198432d90e6a1cb43948e74c3fa96651ec61f86b90d7e1ffc3ca883d10d21ab42659374a9674d947ff883d0fce49148e7946f8c1a51ba8e7c47d239d4916306861515e145962888ac89cbb0f445f748af80b621c4119815910ed21a692283008bcf0bd4a5085db0bce165c2ca8e5d272e4ebc1198951125a105443445e785ea176c34188af0b7607ec1058165298a0d74351867f08f652cc3569367107a198432d932b0fce439ca3d855d105a459428894cd0bce21a2a66c3d117c1459621784f322ca301aa65c5332231531ea6394aaa993132c26784d313e54cae333865b26554196a468b8f18564f348328c2ca98f13342688beca98b408411294c385f60d4aa60cb8f09922df2a5fcc1f18362ba41038c16a97b0bac345830ea9771a0c4ca54b987fa4df2a5bc67b0b2e508aa5acaf309922b72a59d3730996133c5f48ad5040e2fbaa58c68916b952be1658390a79b11f460452f9a5f22cdc2648b4ca5f34be49e654ad899e2dd2a55ca11099227eaa34c0a328d152a61198876803b01dc00e9492a94f4cf460454a5a2fa0d4aa51c077014602941c59492a94301dc0139422a93f1a1c3458689173d527603e923ca9372d842888b40a933108ca4bc46308ca4ffaa4ac6bb0d722d023fbc5490fee13c29dbd3b716bd4a66054853d2531523ea478355035a062aa49c35506ae01e48be4ef980ee01e41ab4ef781923ee272ed17d006205c4a114e599cb23bdc2a38e5c9cb3150c2a08e589cb7396c77a85451df145f617d917ca92301dc03a818ea9130d5c1aa80790cee52227b5cf6b2905523e0c5818f018e07a2a46c6bb0d72306aa45c6bb0d722e1287dc84721f5522637983711f020d5ca43c2bf0dc9521617a83810d3a50cc19a54838de60dc43735481909a1f94790547f8d064aaaa3ec41527ad51ee3068615160d51e62389254a83f135ca0f54778b0a18648ba91aea8eb183430a8b04a87f097ca1f547383b60eaaa38c6a325b551be30a8ae6a8db0ba418052a3a5461b42a35c211060145c617a9170a8d302bc0dd8f80a8cf4e141af92a2a7af1ae442687e51062207c288911f2472059433186590bea1b4c12f93d6983b1adc35d8c1ca8cb03dc0df818aa8c70bd41c08354a8c30bd41c08352a8bf13249fe545d84224fd29fec6bb27f9516e344868b17354ffe37693fea8b31a1c3458ba2a8af3ffca2acf29107a199484454538cb6226aa28c8471e31513e1ae8714a89b2c1c3098c38a897088c1108030a88b482c8ad52b7a56e) (q (ReplayFast.packedGroup 6 0x21d2a8fc01100fe53c49f1951f08262b7aa8fd3e32a3b10549f854f980fe4f8ca7894f8aa37086ca8cc2cb050551b6a368354aa2f0ba41aa53e380fe53c4a7e951727c62b9aa8bd4fd0022307403f94f110622024a8a8b4104362f841e985b2aa2b01fca7893e2aa2711c45f255118a220d4c1ac835d02ca1b4ca87c65909dd50fe28887ff287e217c8b7550d8d2a0bd419d8faf1eea0d62a85c4cd01f654264008f930fba4db2a1fc5110ffe213442f87e510321b548e785f106ba50fa8b0d1610a95541e9798f959f2a4fd2a82c5451d8d540e2bf85f0aa031b4c32d8f92a9fb004434081750a161a548e69119090614d4298850523764eec21082f505fa006c89a94d1013e041404384e1031a53ee09884c0a37746eca1151ff9f1647fa4d4c213135153de26483d51ac5507e5008c0f0d72507aa7ac6bb0d722b9a902c89b240953a635d86b9181d478e418857f23c551ee7cf91690605519611d85c4a6f304d409d818aa4ab496c2f7506589324de492740118d2601fc00891d3290605940ba850f23824954a3294f129ea4194a44936b07b62fcaa32cb3529122d0292ad4f10d724954a3284c928f5519635c8bdd28ca21329f7cb3129122cf292ad3ef24a951ee238885ca7f7086c91a53ef899211c42a494cd0ff14daea3d90e4a4ab49541ed936b13e22b4c07d821b27dd4dae1ed8415267a4fc4a7d5255965a27241ed8415099a4cf28bac21115253356906830099571e5c188427b93864fdc4ef420f882a10e2008c07f29e21a043768cab00222fcc1e884c927fa4a54607401199564daca7886811eee1b2435c827b27f613248ba94cb10023dfc42787cf0ffe1fe4264895b17062b8c4ac82eb27ea11c41e883030432083c66a8549238a495407c81c1089e147423f87f5002145d6a788b3d08e245d29fdd4f10d023ddc5988ad716ee20047bf893da7ea24e61088a7084f711f420986b9166224f449c8b77082a0bac799884d1f26143c40c827b27fe195c9fd536ba9e22eac5e594f729fa132435c9175176d32ae1f094f10d023ddc376945f29d24f8c1ed8cab09924a549b58ae699571a047bb8adb166a540c10d8227195553a63408f7729e2517c37694e9252a2eeaa74c6b92a0253a4a658ac8aa03532c58f545f8d7654041ed945f2a072dec56d943b1669540623e86bb109e1f3c1ed84151e664ff4a7fc541087153e6a7c83db28be2ebaa7ecbab08262f2aa74c21b29d12fae07d8beaa9f713344dd54f9882610549f88ac6a9ef11c45d5548f82ea523aa0dc9f9283629d2a7ac4c9099a27e2a79c41507b6358c99e87df02ca207c39183588d97132436554f18c1a4f6aa77c7e5100551963f2881928c953b61ed8d6326f216caa75c6b929d33d743a15273897e1304233853c9dfb0064015948a9baf0f4477f8efd085a375a83ad07524e60edc2dd5117a22e1faaa73c18b031a53960218104a9c70bac8fb54e181f60872a0ac6b92829537e0588478a9b7134459754d38c2e143c9ff54c5890a4e82a0dc1c328361afaa5fc463084552de242867ea71310449c44909a9a62424a5b8b349213132448454b7882a11f49eb83dd1671522e08294d0a0cb2f84502847101f64192a44c3d108e213247cdcf9b1ac551ee3f487dd1ac551d6a68946f808e063a8fbc0fb23ee47faa32c4151e4213c4331850f0bde185c9ff536ba99a2f843d687f908e21524287939f06ba52bc54052458a1645527dec04d1f7a0f8a91ec49728ca488203fc5e100fd25d61ac897506a943f60aa90fc9eef1bb417a8381290a51849de8f8d1eee12c49d0426f81f60c1a03fc26f00fd48c63ff885f0d9d474e1b89488a2eb1ffc3fc81750a1633542a481bf0a1e063497592e90a0544d61c58f80a2431adc35c8c42a0cb15243fc87db24613df63ff885f0da909be0ba850b223209bc33e850527aa3dce231842084df09bc1ac497b92f6439278bd195162930fe07d91fe97d70bac7c94b7f8236521249bcb0505ea0d541ae8f970cb60c041088a9e8e93134ca244591866e44ca2c6c50f0dcd162e10386190b0a45d213dc6bb10023dfc9fa803705d6213c3f685630b1a1aec79988291e4206842c580df201501fe03f94d325f216443a48937166e2d0c5af847d082a09ea49bc07f0b221d24a6992f9292a24dc55bd195161d25ee28789658d36520a49bd4d3292a24dc4a6d195161924de23e83d104f6358c20a87e123a62c5a484c47d07a211c413d8d63082a1f6ca4d91208fdf0acc1d54749a5f22cbc5888b4d126e2cea03fc59100fd144e0b6817b1ef9104e23e841507bb132413dc3d108e2125421c81678f9a1f7a03fc07f04f61b241ee9475291a1ffc42786bf0ff21f3c3f0879502ce2f8c5c38c1b12ca25a457484c907a211c48e2849b19aa152421c847f090203f40cd84130a3a24243f74167a8ea1afc3ca884f0fda1f8423e816729824c6426482eb1e6648bc287925717f1059e23e849727fa03e407e83d1079e2df44a6894915ba2ff47998f210a26059c3a489098e0e083c9fa43dd89960f74a3794cd107a3c64265948b16e6213c1e887e1092a241632c90e687bb132c35d897b08fa1aec26594cd27fa213c35f9195107a0f741e883cf0fc21fb43ca8909120a2dec55b84971e423ccc07c851302ce1d2478b820f0e0d25ee89a868b187d24de1e889338d16) (ReplayFast.packedGroup 6 0x25ee5b1821b29d5257e3bd87ac8dd7184c3058b048c3714448e78ffd105517a62888a0684df0d3c19a412d825a01fc2f48aed12be2d1c611860f0d72532c601847d0d3609bc5c5838128c651845bf816504be282c3758657200109be03f8c230d722bb4307826e8bd3257c096807f099625ec57c8aad249a03ec4e094cb15c611f455d89bf0d723c64586883d0b0a17a43f38af70c3613b255dcaf90d7246544dfcb7f157925ee4af807f025a132ca6594e912f62d4c92680fb142e26fc5bf8b94937f132ca78919492f753a4265928a92bf04b4008807f15f630dc35c860f12be474c0b2817518223cbc4bd495f80fe004457d8b55186e183c35c8c25109e1f84a658c11187e28645bf8afb186e532c608847d12be1ae43078b9705d648bc3cf8c3292bf2f3430786b906ba253679a82cb152904b64a694cb025a535457f8af115562b84305857f08fa1ffc400883d1efe257c07d89bf16fe2aec345856295ff184c096894d2996535457f8d511696086ca1d90fb171a134c5bf8a0e9aa3184c3ff8801107a3dfc4038ab727f21e7c5a44aff8c26532c09694d507022bfc5a5943b17192bfea65812d129a53541c086130ffe200441e8f7f100e2adc9038b10956f184c10d93e727e643ea4a6d4cb025a535434d801118124f344a68011185a2d34579857f0c1620047bf941728c651840b2825f0dd7505442687ed103213bc37585f0929b04b40088c2d0c16532ca6a8381169a3d6ca0b412da99604b44a68ab729ea132c34d9185249a03ec6a8847d1e2e182c3cf89c315fe2dfc2be8b0d158135464de8b7f1aa14616a7a84cb15522ac423e860b24da2a94a31946102ca097c8c2883d1f5a1e7c557526d8afe182c3458f19107a20cc174835506a6059412f9184956f53d42658381156e354423e8f170c162b041758b0d0b4e4d9a78bc4cb26093546a7a8ae71572182c8ca4ab789962aa45528f19107a1f6c1ed8d62929b04b42658613129a25ac30984cb29961a6ca4a884f0fda2adc6a8946302ca439428786ef0dcd354630984cb0ffe20f47d6879f1e2d2ade30994950ffe20f47d6879f167d2536309812d0996532c1c0896712d6132c35d861327fa0f544a649678c26259c4b5c21b21f5259ea4a8ab6825b532c008948d025a2acc5828ae90c1620047bf87dd187e27145bf92cf158504b6953801129965234309812d10023dfc3ee951d16be30fc9fb8a2316fe2e82096c6130022532ca468b4312ce2ef493687ff16fe52143a08a07020e03ec266812c92cf532c4b589670d36474c3798d50a54f0044a65948d07024a9c5598b051586182c4008f7f259f50d49fa52a787020044a65948d0c2649b44008f7f254e2d7c9fb8ba0a54f184c23e94390d962cda936c61316863d6ca2152338dde1b92910c809259d47de9ad883ca3771bbc93651858fce206c27795030dd7143c30b86eaa0bb030c15287829aa3520c0b686e50a721d32586c68b1aa11fbea77919c8e9b18d47bd871ba8e602d22c5d05d100509be17588011efe51ac5434011802201fc1378c2315da183c35c86810e363ddc17a8c27109a20642c585df18411c6e137801100fe2e2c137801100fe2bb4611860f0d7220047bf8b4726be4fd2137c0110e362bc43098b4b043609bca188b8d05d61d34a6a92348e9b1a040ba850b23a61a5488c8483238214c429a8fef23760bf4a0d426f80221c6c5788b4b04de086ca6a86130e991c6e922801100fe182c38d918527c11c6e35c860b10622024a8e93d9167509ee17a943325b509be88c8681090605d434a91bb05fa0bd429894cb0a1614d47f791cd226a027c10391190a62120c0ba86950a1613849dd84210982006ca68808702620632103c1e929cd004603f820728624704137801116a62e5450b82eb04f647dc607427b8d024a9a008c26f00fe081c8e0943100221ae4306924504f61c6c35c947d17062fac500471b90021f746098c3f143509ee5ab8b3d0a224fba137c2072862004403f9245183a09bc38d87ef27b64704a1888011efe1f74a178c3f04f51fbe30591c1100251f47bf87ef04362ae44de89e385d64e423f7cf7f24660c1c17580fb13b51c6e1378011248a307403f8207238250c437c871b1682526c47c8b1713a64f6c34786d306ba21343f291cf099a059491083571f0206fc3f7471b8afe182c1378011248a30741039431109a1f944f1851127c211f48e783d502ca2c343ff885f0d1e20ac38d835d2a2d278e55493ad04262912137c011248a307403f82072862517c137944d160e50ec5d1426f8c1647044008f7f0fba09bc4f182eb24664f8e10d93e293c730fc4f1426f95d6282410d826ea8bf2d8455a8a5104264eb29f2c21527c950be5c293f715cd476610d91d8a83f05940c5541b8842006ca4553e3a85e2ad2484c57d1065081e008807f29fa3074a78890927c6081ca0d851128fa2d4c57c87ff109a217c3f292f3172a0bd4a88825f152608441658f24a2df45bc2f8541ba9e230e42098bf6840f1a54a788c1315c6303c37a8bdd08e2507c27085df0d6a303419d820706be2e0a9f1cbcb179e51f45db490980fe53c400894fd183a4f8ca7c884d10621f94404951f28fa2424a0d8adb14720f4c10a85b2a8371444a2f948921ca0594a86941aaa3f0044a7e8c1d00fe53c441888092a3e2d845838bff07a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac456091e7161a169c8ca490b8c2646544b58b1687bf0f7c5a048c3a3a617b409694a129e6004448588c322dd242e8fb890b22dd47de3458f19104620f43c693f71489474e8868010a30b086c7c0517587021e7a8b7c5290d3609ea886c381215d43065838010a0170d7c1c84af180221434578867122553dd629492569e5b137c0ec91d0919b1bdc29488cd215d2dfe430938495e300445788b07291a2dfc60d83db1ac61f74a7888009d7b0dc48574b7f95e2004458394f129e62dfc5744e278de24302583c51f22312bc600889678a1a4552467cebd1d01233628684dd243e455c2b981dd07391f260b694688e271bdc27187c88bdb0e140b683548bd71acc71343a5870618d4372427b8de2143488686e2840f0e0ca438352825b004403fc6f10a1a148c8894011840e01fc13d8c230d722bb43078011184a04b49908c2684f7081c008807f04f630dc265807f0022081c13d8c37025a30e434383a5172a0bd42f58c0f08fa1c4a2f5c2f51aa10e9603f8011040e09ec61b8af916a645d48f3427b80fe0e9430682f505d209ec103812d119a17b426588cf0a2211f42f545ed84f6132c03f820704f604b41d282f5119a446428786870d4e19f428581750a0a20ec4228f1d0ffa3e5c2a5835d037e0d5c974818c8bd71a1c35c86a7226e20f441d881b10663c742f685eb22dd234637e83aa919f1ae4571860f119d233626588cc919f46545c148cd8d722bf43079418874b04b413d820700fe35441d2860f15fa2b8c26591d28e2714448c243a58d72132c9838b5715fa43ec1088a96840f00441d282e905ea081ca8a8b4b185a2bc45c6821b1e590f7e5c2941315cd081e13d84cb074a0bd413d88d1025a51648fb8207183a1c4c5738b07119e2334560847d0a222c3435385810b0620f441d87db0fce3c746b18497239e3eac1ef80f920151c4e60e861328763dd45d14207874a081c33885a98a162652103d1f7074a0bd413d88d1025a5164174807f040e1a9c60e883d21ce1e343ed87130602259c2d48d62a017067c80551f7874a234413d812d05ea2ac430991f7260148f637e8f7b075923461d2812d04f60bd4265860b0d724c1c35c88d0a45f17bc92d84f0a4431ae4a404b0581ee3e4a2ced4530b59166e2cd859c874b2c141d2922115e2086c309827b025a30bc3439456a4430e94582812d04f64884305857f0d0e28cc79452218c161ae457a88011efe201c55b49e9976a40044f44b05874a2d2c1d28aab160a48843438823148d48861d2812d169d2c161d2801116990e9613d84cb160a09ec1d291d38a221a1c89a86a6a30b40cc353513588fa40ce41e883b0fce3c7499784ee904715fc305882290b71a1c42d4f81a44216b2582c27b074a354458284cb1eeb184c9844efd8d0e184c10d945692cf259c582cae70c164d524b3c4cb12cd24de0ba89372231226e44d919c926f14d44ba47138c1651321d2c27b025a00441d28c1d0e26182c78b48d18c1620c440486bf0f2a1ffc41e92ff232a2adc56243a584f604b403f84cb074a1bae583944d12d62d821d2c27b099605d41ac825f0a161ae4305880126161f7420885050aee11ec287923c84f704b4008807f224209ec61d8c2515f630dc30783a50cfa0ba433d82fb05ea2e5c34787ff10be1bac608847d27ae40cca1f46eb972e1a3c61b81750a16443c282850f28221b3c6198617277650a21d2c07f002209ec612812d187630dc57d860f1aa251f4608427b802209ec5798b4d043630b437594ea84f70044375812d224224dc1d28b0915662c142bf827b0cfa19dc33d82f515862344574847d216e1fa420a943c91a3004458288d516121bac0ba850b221e141428794690a6210447e38b0111a23e041ab82bf1eea4eec2ec48d191aa23441ae836d105602d442f81db0f9606341ed807d087d09ee0088b05161244846a88ae908fa144477e8165239e1fa43f587ed0fba207c4328c3f28ee271458090b715860dac19b86a104f542de175868f10513bf69ee835515860d74175868f239220aa6a8c175284605d4017850b2232120c55dc531084214121d2c12d074a0bd4174867d00221bac8908abb27f600448908b5f163215fc3478d51168611f428888290fd248026a8c01116be05d4285850508224fc255dc2e922424fec5b1497b84be0d3c1d582c7216e0c021d2c93700221bac096912112f60e9455d8c1b0a221ffc426885f0fca473c0b293dd06aa2e841ae882a957700443758d51074b44845b18c1f04361afc40087810f2a1f7461f8a2703ae4fd45d2916706d60cdc12f83a5058e0a0a4bdc17506b2508c2858efd03ae06349748e2a926f0044375812d12f624dc5848b0528fa2ba249bc0110dd604b4890884d0fca1afc3ca87ff10be25ec55d8c4316be306c9fb8511239e2e840b289369577004409686eb12f62aec6a8d47d16ff53ac10d8b4295ff52e460b4abb8dd64484418880916c6086c8ce83d5180125ee00881750a16081c1ac897b04be2c1498584111c55081e2858175025a19f433b82f505fa443c28291cd0a6214d489a809f040e10849dd801b29a2021c0c6814929f525ee008812d22421bac35f878102ea0d6412f897b16be2f5ca8d8a9e92f705d4a11801906aa0d7400886eb025a448440087dd0a1625ec88c94d10a1e03dc1ed86d30cb212624dfc0390a05) (ReplayFast.packedGroup 6 0x122c0b98abb0a165044280842102e63d827d0d3f51f424502a00d401169554560b78500a9371b0c285913aa7672a0c2098a76a6d7526c2888619167d4d8e3419361a03244a291dc2fd2a4245f28eac031236308cca2188a0826f176c09b4f8396ea132c5be4a9d90be21843ed883f22225452192cd4526d62a0a0dec83f0fba358c9d941378d0620e409b80110b26454c30391290c2e18ac02383cb24c6408c32390191e82021c2858187030a06041f1809d077614f419281bd153a25d20ded1bf05d219dc17a8d5f28864d8c26384c5020e06f4763ca3d150a3a6630a93fc864b0eec1a4834105ea4fbc1de832502b52a769f7923a837b295c7c18a64826f011c1f192eb01061a0c41c92630b7204dc83886450c9e11e4a6a850b030e06140c08293016206f41dd83b71d8e46fca2182e90cee0bd41a59363153a131c26281071ac2357c52b86cd15423b0c74c85c115352a8634391d5222106f61dd83b706920d0417a93ef24f60ef4194815a822f05b41bf81cd022e06f209bc04707c60eec1db8f6f1072498c550813705b646c48558187030a06041ac83570cee0bd468f834102b213947904137808e0f8c1dd83b70046020c8a988390796498c03a82930ca6099c8df86c315e204dc1de95252a4e510c3518d5d1d723ad4a95816d02c602d4a63846d0a1e4d82a95c35512ea347ca8e552786920d04190934caa4b020c9318075098e139435184a5068211b46af9443016a05b40e6835503160d7407b952514ae549c8888a8d2a5314445415527907a20ec3c68f1d24124ee2a92caa326562a7209bcaf1237e0ba433b82f506a20d04a218a9d026e357475c84bb0a1e4d8453b84c915194d862ae932706be296c30c8a5c826f0f2c2639361031603dc09b84c50a1e5494675cceb22214d8627284c7037e04f4262850f26c2549653b8a8d29122a0a9b0d1111a8a21143fe854b151218645454aa1808e0f8c1dd83b7005e20e493186170c8e4064a5882930a1606041339049016211ac55093631d8f0ef435189749543131c9f7834112ea0e2ca2182e91abe2a7452b8a6506be4c1c7638a7708e22a32532ca650a22298a54ecaa3153a2a149b08aa0a56f4adc3685523a6262d8aa90cf6101561902a29c4e5022a0404a2980f4aa3f358c5a25443a88634b212bc21104ad54760dd84bcaa2b358c54155138d460ef2a88d34d09c94d0e3519342aa1b132c56a42f9a93e439a17bc2f705f1413e023904ea4e71a8c08d9273098202c41ff54fd895a53ee250867ea9f30d04a7ac11302b553ce08a8158a9df027c0508640a9d74614a6354e795e614445745443a886352217cc2f90061535622e8478a97308cc45054b185860932a50c4d3099627ca0b1c17902fa056c0b1811b06814f9e9f38b4ea917196424a548788e2153aa42c121097952061a48d5ca8fb4a94a0c54319d6a50c2a3bcbc50c322f0aa34c4151815517e5b7861916d9515e25284b702b53b9677286cd1d8d104e3068412a8a705e40778158a89b20f442287e70ffa447c2a48471174d510e12a8d38a87f11c42074a5794aa144452b4bd597aa2f1a75ad3cb1d6950f608d940d097a12141ff4853a52214f40dc8852a7b72d345a1851127b51b5636a91af182e50ee2888c2aa8730f44600543587a22ecaa19c11903793ebe3518faea45737249158ecea86350c43568c01183e52246185431907a21143ed87fd1ac650be60595130a91506e351867d06594fbe8a384e49d733ae45d884c9178d3ae626784cb17513ad660084c91861351e3468b9c97ab506c9f74bbf97b22f545df8d471f59395e7648eb9071e395a71cceb509d238e2a14c04b0209506e5de8511178d50665c38b7d29122e3aa0bd32727de2f1a7c1c68f270a0d7c7c140ed8f362182075c0eb01da19faa0ac0a1016207a2a09cf4703aa3d9a9c1c1d5270505260c68149031d504628584fea7f712141e44f959f2a4e129f9d1550a16107a9f8c23b1ee14fbe5de948917614f9e9b38c30a7b74f6c9f39327166e52245a153e7967252245a253db969a35145a753d98a222f8c77fc4711dfd4f5e5908b1d163e1444a4453bb951a08ec615535581060632980c48b0a014bfe3548fff29614bae2c9826d0c064bfc98081750a164bac1ab82c50dc206ec84f5301a5fe164c13686030c0e119403d86830986107c01183c526aa18a432186470c5a1b1c14b808303020d641ab867726013bfe1e884c91dfd4ec61af861aa64f4c9c95a5391a6ce2d129aac02304da0bd49d8835306fa466c323932f81060a5a983c35f10594c067a98d1f09894bfe34185a904da164c303860308ca4a2c03d841f004642541ab816d0c5a02d284ac36d21294b3e0b68356a54f143486d528b81060b7c14b526d89a2274a8fbc3931591474e1af8836a30b133c26989baa2df133c26989f8a15b0bfc24c4f21898242b425d4d51a97e00e2578c1750a091fbe3f78f209583027c04e838a956f2c0410d8b5a92d711d423b919a8bdf15fc2f7490ba93e1a9a096c12d0ce21bae41c8010825b2bc4096890b0dd653c4984490b825a2bc46a8890b29e6182c9848aea92172bc4096860b0d72242c9fe88310d7e0f544048795156e4c1c59c490b95e204b46a8860b0d724c1c2bf860b230a2d12461c50f24950f7e15b838a825b2bc409691d311860f7c35d847d1216)) (q (ReplayFast.packedGroup 6 0x6049ee818520460db4128836f06ba061c285883924c60e6c3c4859325d616ec7dc904f0796011c8a983e30142431430383b7077614f430b834b0cfe1a143988eb525f24cfc41b810729820bac188871910ce1b42398c685068a048c55188370e62050c66f8d3495471a147008f4f16122a8c5b18c0118822e94108847104763992700c6a7107a1f6ca8f943119f248ec9d38d1b9ac62e2267cc44f1e0d1cc641b873119f2337e8d08137158720dc36893db04222a72398d17b1586346c66f81a501ba042c39b87311a1a468485a95288f130474341899503024f741a28123030a0894811839b0bb60db4128835d030e142c41c926300ea00448cf8083010a0a4c12f834b226e0f2c1f185b500460ef484a868528ae110c3c484c7028638048ea86a7107a1f6ca18923b19ba385c67c523ba2f6069466f80dd02161cfc3fa8d630a393806221923b264a38046845325a2f6380468d523b80224f741c688370aba50048888617107a211499187db0ffa11bc91d81a522f6337c06e810b0e7e1ce43fa87551ac6146c2a781c7017e344291dd11110761e5c41e87db0aba307424d8cf905fe0c4417c8cab0a2218345c24cab9ac62e023c4d3dd28ae1a140ad81070f123ad497c8cab29820bac188871910ce3e5c709d3351bd214443688619182d1e269ee84430d0a004413b838d1a6a1e246c18e131c2e47567a7918b988630042098c1e9c2f3074353883d0fb6547c17f91d721ce18345d14e138886462c700d3351c022bfe30b861928762bfa700d3350da2217c30694cc9bd34f346158c09082a4c923c4cdfb1bd238047098e1700aa0a843c4518b802209dc1c688370aba500430b918b05fe2a8452b8f0b1a85462e6fd8de91c02384c8c580550f13066c05f80730f1144de08e8683132a06140c0822520460e6c41c801105260d2c134808527ba0d140c3850b24c601d42dd86790b2a44dc0a180f51dd144de9ee834502b6016c9b850238dfa0d541d5867b05c203247dc85ba844b047434189950302142c41c8075008a408c0fd835906ae089433e867b01064bac8cf85db0b7244dc01183c907f6425289bc2fd24763d8489b413795d2539c09b4a9fa7662a7a8d0caf3151a08445a64cab9d6a527c7ff8ee710760bac655513788f24c8a840c3c5083d3e0e84084bc8bcf179c5794ee7a95a13547c14bb39802535c60f45e797da302430a85e692eb2f54a20835f171e1444a0c4183a1b22b820b1c3d1175104dea448adc823b04dca9992eb010a1a0c41c85db00ea060c75c92f9023a082c110828f0b6e058c9da9343037e05e44ba835705d20d743c7411d8d0620e40c18eb5098e04dca9992eb010a176c03a85bb0cf219ec33985950b2e53d4a968ee704ce04741aa817502e23ba208ec35d0aba143c2bb8f511dd2047468f4163a5f23ae475a84c725d6021493180750d06082c110828f0b6e4d0c1a08bb302c6531c941916e9767131c1ac835705d20d74180878f0f2a4594423810702523ffc0b094aa830704dc34188390bb644dc0bc818309ca3d5c0e68bb30b7619ec2cb953112e92ece09b9533226e1a0c41c81831eae0614363864302f206fc97580850bb601d41058221051e16dc1ac8357268619f4174835d176646845b1878f17b1468693191a1221e143c6a3885f21124eda8d0cbd526d61e3e3c78300976747549bc8b3923422eca9bcc55d2802143c8d080390aee2ea42888ba6a3ab1ab442287fd23aa521c9f351d58d5a20f43c683012801060e09b95330d060614363864302f2060c2ed92631aba4bac042926300ea0d241a0937905ea0d6414782690b76361433c859501ea00c49ce9397046654da89bc1372a66021434188390bb6498c03a94f30b7619e433d85950b2e44dca7a828d237e548ca2991d4aa47139433d86790682053c0a19511069e43f407a850b1dd153d614983590c9a06043635137810a498c03a94f5273600c46ae8349020244daa7ac08524c63574931807506920d04a7a80f7020200c4926931ca9eb53d40ad805b006153ce09b953325d6021434188390bb6498c03a820b04420a3c2db953509ca4d0c1a088af01ee061c0be86c706b20d5c32182e906ba4ee49a8d3512872548a9a8d4f30a1e351c42f878d060a2d6c9a88b5e9a8f3e5c4158d46a9e7448401c857729e64dae5a68b4327b64daca448b36a9e73e4c6af860d26694ee6356949f107a20ec3c68f1d0f2e0c149dc940116363e3c5ae5401906e157428780390aee4daca0048af915e53cc0ac803109563c34250803907914d0e17a93430d460d4c33f835d090a00c49ce939704664e6c41b95378c322502a9ac28f24c654dca9a8d5caa6f0a3c931817d06b20bd41a08d5caa6b0d241a0815b05ea0c7c1a955338d0620e400885930b760114112902303f6180c0c09018aa63046c7d791432a5f0b04126552d92863dcc25d5527858a1902a92c46707fd53e619a834095872b0c579861b15d145963c587950f2e211c7ff94c122831a3c8a04acb94ca08448b28acaa26f53e41a44ac9959644dc56455218fd61dfc140543594a20b2c55a4b6996ce14445b44bbfa86a2efaa17c83d108a1ff43f390bb285d54166058e5d1ac54a66729838f2a093ba67b0929900612aee2858aba9dcf131c93180752736531c018811502c6040499c4ec99d923b9c3668ee89577) (q (ReplayFast.packedGroup 6 0x9cc03c850b02da0d4429e80b501b2010401883bd0d0a2b0c5df8ec72862342c485883d0f1a1f6ca8f95051a36394c94c93f504aa393a561cdfd12ea179c09b8ac31cdd37f68888d45107a1f6c6fe930714ae32ac729851105962ae26fed3d716d22b2c8f348538a1a004428586c318162a7c3c491290c8a1b0c605850d0022176c2858aa3237e09c417c83491bfa0bd454f80470ca6214c08b8e011c132a8c03c8d09002600fc06c80b49c0337f417a850d0022142c2ed8aa3237e0be41a48593008e1a0c2dd934d06420d3c1de818902064f4a6fec2f9068137a65f18c1715062e1c1e8823b1d4d37968e98ee69b070b2c12e4d67a73a24749cd8233106e0d7c4834d27815e3f3a684d0211545302e17c850b0a1a00446058aa305660b9c0508d092041342e5848e99183d2bae86c8aea9a13006c20f86472251302e2c985bb0c8e44a430183b90566107c1b3c0a105cd0be634188390dfa1a0c36382f906ce075c8d1817b1a4e144c2728d5c953f18ac9e4912892f706c4077812086cf142c17c820b0dfa011c3418367203a4bac11182e10442471c14b83ab04be0d747ed836b06960d3c1a28189029603dc0808135029e25ec75a92f9153e53049cd868f05d600c41828595090a1e2c33f8f1d0d3e384c4154a9f9dce0bac7d4830492f70dac1ae82f925d6142c105897b19d213ce2ed949f0d4e20f43ed84f292f7011c170829706d60dbc1ae825f0a164bac17c820b0fee176c2dc8bb312f64a44322851892f74c8c54f897b0a792ece5a68c2d171e0bac6f44a9f953e2ecc2888d829767306c60b8b870c3208ec758497b88b6117425e47f7a22220f43ed85db09e74db49dc436785f2011c1b38eb509e6144ea6494c689e7131c00885930a16082c37e92f9154640840fc8049007e06240ad8165069e046c1d58647234a104420494b512f65302204c4cb1a150d9e20484e50022164c2f2850b05f2082c37e838d008e47cc551902103f2004c0268049007e06240b2834f06a20ea41d58513068a193c3238443234a10442308fa709e61fdc1b38bb28fef302c72e933c86cf1ab472d942f107a069c3f3836721b21fdc78244f389ca13cc6a38519a7b2360a279c687222220f43f38d090a324fb42794519967614644ff4d09a22220fc34386b7268e359a204c0110b26142c17c820b0dfa011c5518079204207e4009804d009200fc2ed8189237e05941a7835107520eac28983370c9e191c22191a508223e9c2048bb3293e1a9c41e87e721b22d148f38b888fef0f445f24409866e0e342048d471b0214443fb8d091bc210d47814d099a8e048c0a18d089a8f302408e933c9a133604288911f28321fb43f3868f10ca1fe43678d091a8d36065f18c1715063c045c344098d6e1a1c888883d107e1f9c0c193470812359e6bf8eff15a5102619b81430811060e6bf81828813444441f86870d6e4d1c2048d671aff18548734d6787a22b4a17cc6fd0d060be43634d29877200c217cc0470e62142c17c81d703b605ec69381cf0bb600449ee8593154616ec03c91bf04e23dbc0908d2909ca44a426193d5083e118c25e4d2980d218ac32391b10169349e9ee834499ff10942ca8cf1877216ea17cc0470e621bf417c83a9075a142c0088593154616ec139834f0c8e46940c493d500964f4a674d18b18611e9e00c802f27a50be628580470e621bf41c680110bca164c2dd83cb05f20d149ee836b02ca0eac864864f0c8e44a420893d51f4e107c22187a71d6a531ca758cdf8c2a4d923d3c4e5064a1e9c2728ce88f4b0eec67842f98bb6011c398850b00222a8c8df85930b760f2c2f286fd071a0cdc66f83ab2192193c323912908224f541f1841f0096110c231818902ca0d4417c87a51d6a4be467f8d0b298252d48d0897b85d618544bd4d0b9ffe20f43f384cf21b22f6a67fce5919fe349c2a38d7e99ff150c36685411cbd1e9619287a5293e1a9c41e87db2a0a33a672d9431034e0d9c6c243259ace360c3668d8485f30cdc091838d098e050c17c87a5064a1e9e99e8c0a8f4b4cf460f43258d5a50c441e883b0fb61e5ca8f8d1b064a069c3d283671c0236021b3c2b106ce188c3d487a68f4b069c39e8d290f4a0ac41b3432585d652f48eb81a5064a404c6f285451c110c9639e8d290fe60abc31142f982460c94a5386b70d0e1a9c41e87db0fce32ac6748cff09e20be45704cff8d9a342c1858e171bf933a634386a7107a1f6c2ae8cff19d2385e0d290130e7e1fd46b1851a864b048c1c68409026e35a470b93db1a523a4c10883249c2f1b3468487f90f961f9c278947917c535a66b4851116862f8c541821108e239e2204c123071a1a1c3538845107e1ff49a384091a1234a49934e01a0260c2c6fe4d819c62151470c4d299a5215146c04d0985621b342a58549033203040e387550ea21ce468480530f6b042c00287b488131a1c353883b0f2e10245228b3f161e4cac7c74409906e1a1c353883b0f2e210c3e286b708120be630a82f888132ae45698ae5297a11c42e0840899bf00442858aa304e6164c2dd8f6f0bb6011c1a78189009640940a793d320ea4f54894929109792a8e2c986030c0e18ac3c4d3d5083d1cc6170829a8777341c112c1251a4904761e88bec808f047437e8683132a061402391c7075a3bdca994047844a176c08e8683132a) (ReplayFast.packedGroup 6 0x1ecc2878d470e2e19fc1a8940703111c5e24f84a1126910ae7b783cb0e2e143c2158ec91a3e057a38bd111108a1ff40918d450aba51dca2f83630a9606fc3a981591e1a3742215d1110a1e2da46a3871706a20d2c0c48ee5027a1c9421593088e2f4b2c38b4d47895a12a449ac15908da4e0a137c2f906821a0c17a8d6505f209bc9ce8341126a04dc023872b009d09be17c834105ea1a0c6b2826f0d0e04dc17c8341126a011c6b4872b826e088411192eb05f20d0417a81830a1a1b0c02386831afe19e4243872b1ec24d0c04d904908f2351a6bfc11b0d460bd4286850b0cfe49cc774814f02e203d26b4c2f505320a6c2dd804f237e0b1c339805b25821c52137c13705f20d0417a8935008e1a0c48e826f0e5635962ca8aa29a8f0a2c3294aa38d4652da395c2f50306512c027426f85ea05c408081132671013e17a8183053216ec13491bf0cf219cc027803102e20404395404f85ea040c0278151027e09bc0c44935926a0be41a0850d026e011c3418d1b07c62a8c11181031d6a0a6414d91bf058e0bd49a6835d069e06240df8d649a370d0417a9512954704dc49a83e304462a8a684cd6316752a8e023813705360b1c14c91bf0d0e0be41a082f5289e4d3249ac2f90a1a142c75c8bbf22220be42868eb907960d0434182f50e2e544c23d813705f20d0402383e30446040c14c91bf05ea14342859273269a0554465c34f031120be28890328f13125c24d847d299d04de2ed81368a3308cc2658934881318b430141cd8a3e232a09bc683107204dc0e680470a3205d42048eb48a3300442c9818f0a3216ec0fd882e8a330044025936327aa0f8a204c0110b26073434186c7026e0be40238aa3237e102428c85bb1d724be4a63864304163424894804912861e240c7846306a20d3c99f934d020e53048b293f48a33011c17c81cd026e10240088aa30b261a0c36383bd1f7a531ca5a86432252250c3c4851908c6063c0c8933f069e046c09d89751a35102600885930d061b1c6a385bb0c8634248948049082210226a3c0110b261a0c3638fbd0c8644a420885190813063c0b284089a5334749568ce69a17185490e4137872a04da564c3ff0a7a1312532c6270c05060e03b807906b104de0088183039a04dc6188c0116121a0ca1c861510ae10449b0485788e20f7421c865f10ad214e7608ed50d9a3b5a09bc1cd077a176c2c9818305f2011c34186c720e2190c301912904e64f5409b88530a3316ec0258ac8826f10448df80792736063c0c881651f4e05c40ba8351069e00c46a3813714ca3ef401f85192a223d5c4ba8d5294cb16ec54e8d6912ea54446c286cd14c933c603d8d28981714f47d38aeb83760d52564ccf127a5060e0c1801094cb3a446f0827d1d7d295e0c6901b031d060e0e6818327aa4d8a0c1c1cd0d06060c9b04853809240820c1c1830f12164c0e680470d0640643018853204201248a44853839a011c2dd93d3009645220c1c5db08220be435688470f6621143fe883d0fce1f6c2c981cd008e0284058862b0836118c30191bf03062efca8288531a1201240c8818f037e05945759017290e29e2429c8470f6620f43f385bb27a60f2c0258ec70322063c0df8165202e2baa0c1c5930c060be442981cd008e295c68480490322063c1a881bf03d205941a7934d0d0e1adc35688470f6620f43f3883f03064d1c5328d7f15720d7c8fb4a658d0e1adc6bf8ac894af16ec9e98041009606440c78351037e07a41a7934d0682510c6af8a5727322992173c099014a0b9a565c32d269a0d22561c17326012a7e241925292173fbc281436781660d9a429c1cd077b1a0c85541cd8a1a214c75a82f9077a05ec28586c31586004475c81bf153e176c42c86530c2e18b448594c7273607540e68acb016a0d7477c490b898e4c9c6f2850f287a5322429c90b077a05ec17c850d0a161b0c6058011037e2a7c2ed885310b2194c30b8bd515960d7493d897495973f7c36a4ac39f0e0acc15b8356921714340088593077a05ec286850b0d860be455182711f0e2a7c3c491290c2e176c35688470f6606fc8df890b1586082c5658399072650d41ae951726cd2b2e35688470f664c9c983882d06ba0d5417482f526ce295c80b8aa495871ab442387b3108a1ff441e87db037e16ec1e58a9d15863b1ca8290170a9e11c456f4ac3a64e4c1c416835d06aa0bd41a0944314ad2a76020941292171ab441e878d177e505c9eb882d15960d74a364853a872342a2f3c09d29bd0ef63618c0b0a1a004454f850b008e2a8c3c48271225219142f386c31816143400885db0a162a7c3c485930b763dbc8948645077a0bd455191bf04e6214c0239471069e0624025953102090ef628680110a162a8c13886c318162a7c02383bd0bcf3424704804902da06221dec2f90a1614343618c0b0022176c54f87892252185c2f38aa310a6164c02386830b760ef42728dcf1dc210b476e45e79d723ad497c8de50d6e25d4a5a94c10daa0bac42f88670f1a1ffc3d9941d06010ef67b783cb1ace46fc286801104e601e428585e706ba0d3c560834b0312040c0188f47077a510c3428ec7153a1b422f3c3cb237e1434285890b0312179c5df8ec71cae0534a2145e7958625d42f381371a373acc6e3827d1cdd2b0e6a2850f1bf9242e7b783cb1ace46fc286801104e2)))) (q (q (ReplayFast.packedGroup 6 0x141486581b50169013e77394c0808f176c08e82f9009e04dc02386831072058c1118f6709ca0d240a4411d809e143427282f9069204dc08e82231ece052613784e5069253246ae411d829204dc975804f0a1a139417c8349008e0a6414d85bb237e0b1c171864f0cf601a40fc826f060a0d7408e8354860b1a1c2858d510a1a1574a00871513d248ac28894ce829304dc02782f9008e1a0c2dc8f6f28521434272834905320a6c171806903f20524137d4c71ab907e62728eb5290105268df850d09ca04740c48f43282a06ac0d78f41267e357208ec50d09ca0d441a783331aba354c49a8eb8809f04dc023804f052e099c975868310720c14363829b044607e48df807902924e6c17c826f0e4a1e9c2758485023a05d457884172706063208ecce912ea354c7a386430b720274050853d068225d44298de91d96144408e4305808e04dc027829b0a1a1b0c97585b90b6e05242858ce91aa20a5c133822303f246fc9cd82f9086e1c9418289750ca6179c82c838b1aa5013e02783bc872f473455d8030809f013c2db864705f204dc14592eb0a163544286814919d246f47a482210446082c1cb82db05c64e6c02384370e4a25d42368029090a0f241fd80b5270605b408c818906b2058407b82e9098e4d42236d4a30e2d10de17c868306821cac17a8aa2809f0be4286850b072e04dc16381492736011c14c85bb04be46fc975864f0b2a33a45ea8437009e1c9221bcce917663604288947c872f16e409b804702c604dc975804702920be434185b521920a64285850d19d22f548df83cb05b60b8c163839701ee05fc02583e3076e346c39289752592354c24d834b098e54aa1cbc50d0a1633a45ea91bf072e0d044ba8d53069e0e2c215c1ad03110e5e9cd82f5269a0d741bf834f230606240df83970f563c7436a842b15fe4cd2215cf970d1a305c5fc9489185509be1a08a5705ea10aa0b1c3bd0535052609b86831072058c36382f9008e10dc326829700f2099c8df872504de05d488c893702920634298867725664e0a137c13725d635440b1826f086e011c17c86830d8e088c110846d0c9a0a5c8df8725293e099c10588390b6e41c4354883d0f1a13cc8df87250f4e01e4256939d0ea62efa256d1bf0e4a527c35487a70f1212b23d3c34f071606b40c644ad80f212b43a9c4eb090a0f241fd9383031a395c1a884a90cfd12b603c891d09d612141e483fb270606341a884ac88db16e41374437826e1a0c36382f9008e0d0417a8a570c9a0a5c8df842b869e4d32137c1630d0604dc36380470c9a0a6a0dec5970f4d058e285813725d635440de826f05f214340238437044608840b18297058e46f4392949f08da10ac09b8047052e088411192eb05f21fdc9ce875288db1434285867b0b2a11b40c18ee88fef04dc02382970442088c97582f90b6e1d4c3c4c2331ace54dc9cb47538ea600a4a51475385b6082c38b848507920fec9c1903902da0d640c4835705d203dc1ae93b88e2f45f4018817124ed058e21b820b04de14348df8725293e1aa441e878d02c613ce97c93f51dcd058e17c850d026e4bac3618437051609bc8df8725293e1aa442287fd107a1f6c2db949b04ce01e41108223041606f42858163273a2efca8283050ca611bc2f390590a9e15241c581bf1cae22bc07b817f09e60d541c782e91c724e42182c079209211a4058838b0609058e21b850d026e4bac361828b0b6e526c13791bf0e4a099c03c82210446082c0de82f90a161a0c0b187170ca6179c82c838b251e13ac24283c907f64e0c29e8e57095222bc6af867f01ee0ba43fb936706be1b3458b8b0f082a3b7a38bc0790c2e4124234882d1ace0d74182d3fb09d5058e28686c3237e1c94a4f86a9108a1ff441e878d293601e4285891d27ae0c14329846f0bce0e2c275848507920fec29e885302c63f04a6744eb806205c4a494305923a46fc3928079041614342858617209253bc2348d45105a3f945b4835d05d6357418280f7115e05ec9fd9492886f06f409b92eb04de0be4286850b008e0a6414d8cff237e0b1c3278725293e10ac3928c1d2456527c873842f086e372a256c83f2456058ca6793470a2240cc27588450ffa1524214944c88db19ec33c81710202045608a80f4837b16e413782f90a1a04dc0238299053646fc1638725293e06f4215ceb91d6a3b9c1af8714837b0be428681bd0b2a09bc09b8047053246fc392949f0d52211c3d9829b0c8e193c17182c704ce0edc1dc802300520f2c975850b04ee10ac5df94310a1e0e6438a846d037e0d7481d816d286510ae86491bf1aba1c94a4f86a9107a1f6c323864f058e0f2c341842b0e2e03dc24d442ba37e1c94a4f86a9107a1f6c21580f70f1110ae86491bf1a5a0f2c215803719d506f61e5826f05f214342858137008e1a0c1f182230206010414c829b237e0b1c3a98eb5177e357439281bd0f5e0e640df818902b20d4425684a10b6a19fa3a9c047026e0f8c111829b058e0a648df826f05f2143434387531d721c54392893586be3b9a3a9c137008e0f8c1118299237e099c14d8041020600cc009801525d6142c212826f05f2143413b85b508571c9416386830c9e191c215472585ea3eba215c3cb0856357438bd111108a1ff441d8f1d107a1f6c38b92f31956152c0df818902b20d44a7e4717908e) (q (ReplayFast.packedGroup 6 0x329636280d3292219ac3388681235a0e8c81b94f883eb07b40fa8300951b32b43278ca482bf131c07b815f019a3d1c020849319891c6e0e881dd027641243418681092641e481084cf25f2309438d8a8ca0431a0497c8a6f0e36408283cc13b0d061a0426484cb25f24c6c53b871b842a1c6a824c1dd03b20742425c68b10964fd2819ca47168e084c5554eff8b8e3bfc18641dd892607746308ff78d060f82519ca3326be2bb27eec66506013bfe38c881694cb1ce43aa8e5e911b19ac33784c090fb4bc4931829683bb03dc3629263032107460e884d303b90bfe0ba93dc83bb04ac7fb80f709261a0417f8349198a327462e81dd10f90bfe0ef814920b6314a0e8c2ff0d02131c7ee849329561a044ea8683143226d410a888d0d8a1b0453281d12091299636286c10d0240cc38d8eff068a3dec0ef85790ae60eac1b990e08e371a0c6628ca7009a41e411542ff85fe133c4e4446d8c861c6a17fc4cf091e124c8438fdd0cda11b434382ff1dfa3f344fb918513f209b453250878d06133c4fa446d898e243ca50846d13f93d863098f6088db1b148578fc31c4e47441628fdf08d9420e0ef8572a0eb09b48b3449d87da12ea17fc57d0d121aa424e883d05fe20142d750638542090a827c57d23c9074e36286c103a641262958572a0671b14360852708ea15ba204c66d081140be30593e0a04b10dc7e150238a7242f26e3cfdf121e19ac3378dc701694086341868120374c6c5f350198132029c23c5009808240d276bd383016a06d476b4ff78d02133407d8b4c9fbf19ac33781af035612fa1a1c681068633127eec0f70d8a52427edc6710305243e335866f121d3f3e50f80fb16b53f061f08c609f7b07642b94fb98d420cd2795cfb9082a3cac33193769f73183420a922e9ed71a44a324257a012095a0d4c1af03523daa7d0c2130e850f161e284fb084d3d8610d859c9eaf44b486e4f4f84d20d627a0c01920f13cf610a859c9e4f18dc96c43bd88d60ef2783c69b0a761b9a782c3d10c2243a2781c46b08c6433a575c1b515d53c0624190809dff452c1a44d23817e030c6914ef783ee434a774d3ff207e3e32773c511256907e601d81f89267132c499458b88fa15fc1ed856d082a162a772d251099e3c9a76fc59914c91d7e13e80bb0ebd0b4e3c382d29dbb189c8674ed78d8a062a765c5111e3a1f94a8786ce9d931ae49774ec7a54248da75fc56f01aa15ca527ca95149e086c51d4aa58422084c5aa48fd91fa2c4c1088abc91fb08541098aa491ab264446a821b11f93ae6231926e83ff07fc82645cd8b9a19fa759c6b72a013ac6038806f1b553a9e0928d9485a301c414f827905a13a6606681ab03d13a4637b85789cdf06e479e4e5f8182421a15dc1ff0576092a6c0cd8104a203cc05781209cbb00f40824e5b819a07a2007d0d707ea0024007822e9cb3183c3104e5788ae112c2a44e5380a601541894e198626386402990829c730b0c128459d9c72195c2ce4e39a8aa1aa2718c6790a0214141e38f729c330c3c18981a30215385e8e48f969c271a6c37185331c13118c20f4e01a79218ac3004dfd902a218a27fc41d09fd37a624384c09bcb0b844684cf1809a33c26f0c5330aed37463478fa09b9f184461b4dc7a1a2116c25d4d8584e2099c0084d819f66093a6bfc1a5202504ce0688059037604ca6b4c079057602d26b3c44d076a0fca088c1a5022135962c986029aa70cdc9404d478c52180a2c6c35d0b1934862cc90f69a3718448734bbf82ea238633e83548d0b1a549d7868509964e6a36fc6770cea05d436f910e8d0b1a1434a939a8d0b1a149d7823311c22efc68d48e191c21a1268dc69b12a1238633a91228d0b238448e86a30d361a14353883b1e3a08cc48392f312a133fe285948e99f305d41aa46d588aa07b436a4ceb88221802674c05d00b64c7a655c0e501ba125a5dfc511125924260df88ff8996438a470c0ad0d3602a4470918f177e14f2470c69527361294263869b0d0a19dc9d7890911fe1a9c88c88e11767144489a49098d4608cc4838685098e1a9c41e82330d2a1a6c34f82eb17662efc65586bb008e11f4484893a995708cc4964bbf8cd616a25d9c23312812dbe34d805f00b6120c29984c496d34e140768f7095ff017402d867b0ce60cc2578cd390b82355a561c35d14af0bd487948538c16201440d915b10a6082c12f829293d318a48944975a1ee09b49c64035806a348249ac2a52571245e092902e922b143c67c43a58dde0e922f7c60b0bdd22be2858af090a7182ca8147fb8c16493a3fbc6f722ad1e9e05c90628c9b1bb432641cd8a1207323c4c50b15851d9e34b86f7067612b23a9c05525351cae0298fdc8e2f014c3fd46d58b821d9c1b4419d80de0672321c2df05b202d20f3c50d03ce190c37885290ae9193634986e3058a4c42321c6451f8513ce26f91d0895b138c35a446d81aa3fda0f3c5290d3614340df86f1122e2454371927d217a495c162835d035a079c05a8b6f01aa15bc263846d09ba2e82236d45b2211079e0f38396886f18cc88543bd857246a21cbc37b06f202d2199c51110550c16041933085f30c8433f426f8cfa450a00ec07700f2028c052909f003904568be8031020205c4243811483f30314043411d8a1604720b1c50b072d05260ef90cc826f11f424c411da822) (ReplayFast.packedGroup 6 0x214609f8cd2906b033c3d3c71b00d11c7600d8f3e8e3704fc6ca42618b820ec422a83f883df07bc13c82608b9f055c7f945c990a23f4c8c345758b9e172229ad4af22d251aa25cc6ef016a10dc82390bc87d335bc2008d7c85573c645cc42a98afa171a0bec53502b5057625c867e82b7142ca8a414d8dde3c1a084d1971c19038e0718e110862367a071c4350852367201dc2e10076038c8b28c531c5e3174071c0e300761a041708109069205448d18c7b02be327a084c03b193a042497a8cca821331f4071c03b02120b8c8398e5d028a327201dc2e305c2038c1848ed7197e00ea086c535098500ee170868101c60c241a08c7f04ee00ec6398ed7021a322443e871b234104363d387210e72245a01dc2e101c60c2476b82e300763d1a071c1bf05c209dc086815d029a459476b8c4f01c60564626831d0e3a20d462f8c4b0e6e0a341488feb18b20aa462a40e385c205348b2812302ba313c3278c671dae056c086805d0cd619c417182db029e0cbc0be85d723160934071802f08860ffa0bec66b0ce20574170814d1dae056c8b2814f065e048c627864f18ce043402e82e318c6111c071810d05c2053476b8c4b0c9e319c0ad805d037e0fa40dd903b08c610b463240e3832e030403a828d02fa3164628807101c63f5c395873905561d5463681c91ea61514635414d82b604240a681bf0d8a0b8c8028f4687d31b1436086810cde15d49f7415d82b60b8c170815d00c221f20aed19f22c9056e08482e102b60fa40ae8e5d18e905760ad83e905c60574030888d98fa332a0aec1bf02b60fa40ae803d05c63d1a1f4c1bf05c24594855816082b704340df86830cd61a0433782e106920d04191831d02460fa4627815b18be3bdc62a888d2316175c260488d84ee0a3462c817d03de473462843e98c9e428c08682e10d020d0419183e918f2065c64283490246320c532810e87d3428c34082e1021a0d0418e832304ee057c6468c7719a220d414682910e6e32f46578feb055307bc154410d85c2043462b888d197232d485183e8911b468c65a410d821a2234855519f82863172855c2e122ca046c76b488d821a0b8c170806110fa31d409f8c7f021a0b84171806110fa31d409f888c98eb1a041a4919f111b057c665487d837e1b140a0905b0321043608482e104ee21f4086888d18ea468c644871d215605360a68e5ca3471a040ab8348a157467c0ab8c7e98eb468c0ab8c72911b31d4446410d98ea21f4335867105c209dc8b28ed7189e318c62581230662065c05c871d189a053c634810f0e7e1f5c086903f888e151c202847298eb21f4362866b0ce21a04170827723a60d241a08123066a31d46278c4b00da02e438e8c4d2156053c81f8c670c8e31b415791d6a07f017c337903f281931d6170868110fa474c1a490a302ae193c63a4c8180360ffa63ac27718ee31d40af8c6f219210d46404c7798ee323438e8c8498eb31d4641871d1915474e335867105c60b8413b83311dae31cc644871d18fe32fe01e8f4690fb21f4335867105c20cc49318ed690fb474c1468647197e193c34082e10692478443e91d4a3c3048c6278c5918ce01c406091d788963f8243ec03b10f94756341866d0cd61a042ec85e2a3a7191c9318c6c997f0a9c1578cbea39b3f5c39b8feb055147261f08cc4a34b065c08751a38d020d24639503b8d060b8c81c903b00ea47828d0c68125f5467e340834918fd31f60af8c7e8213005c1718f4702110fa60af8c7c82130424086c64f18cd042600b802d0d060f9c1f4810905c20b8c630864718da112c0864e2f82aa051c39ecc6902be3132086c017233e3b5c0898c4f0612048c06d86830d02178c2de873d18c60ec41fa87bb0baa043239ec113003e009433586710bae0cd41fe91ac87d3042417082e3002e467c76b8113005a1a0c33586710d020f9c2f18c610802101c6318c690bae4ea2084c2e105c6005c8cf8ed70226313c1848683259a315409180db005a1a0462983e907ce178c3238197021231842de8c6d0e7a10047e48c630bae315c15781ed048d0fa617082e31c5e0fa276bc68106823172717c0170202467a1f4c68305c20b8c00b919f005a007c01282db1c5e0fa4630842918ca118c76b4e2f98a6030400b919f024631ac42485450faa1d5c717519f9faa45928c5d1bf237a0a628b2c681069231728abc153032100367e58717001a0fca8a9c35903660d4a8a5c0cb29a9450e33d85fb06b144de33f834b0c0d446e23e911b09d9242e29e890b016944be0ab8ff09e3f034478f512d94823c5453342878c2a0a1a891c0cf2217055c03451098c1a4882874c35d2811438e308860d1315415e2869056a19b40740c180110cf641e2865c61126ad3b1e76392f2a16b1054306925509d9242e05380a300f601dc48550ab80ea01dc0a3818c803b00a400a801ca12f1134911508da1a606226b3c7b91acd422603c8077212d421e03c8077070244ba83cc07b00f2181a824c5111abd40869738296a033164c016826d05fa43dc846835908ca05dc20f4fdf8a66419a6e3c6c50d82137c2bc4ca587b61fea2cec2c50c05077684486650b5d0746308859c82bf1c6c82481dd03a2131c07b866b0cde243c7ef84c1097e119c0af8ca50d021a0c36085e30bae174432984c701aa1a0480c8dc70ce2075c1a0837d2699))) (q (ReplayFast.packedGroup 6 0x82c16184451b2208146d285c1237e363a102c09f08c617f4a7783c50db6081414d82748587118c03d84470e76015c00280b50586363c2e08da51ea60afc6cb8d91071e0b42161c0051ad20b0c6c88da500e209e482e41ef83de3b5a222c07104f21e0a0f7c0d108ba04346cd8059000a41646c681ef1b2643246428d99016a40dc1d884030572363c6d28c9f0da907be7dd905901a211740868d9b00b200146cc83b1080611146ce807b016a36540ff8c751b1602fc1638d8d1e72361c0cb84af08aa369416182bf1b1e364414a825503dd12be38b83f2888b04346cd8d99080607fc63a8d8b017e0344039844d1b2a3ce46c38197001907be13c8a2e821b043400d8f3f03630efc1db80e31b31067614f8d8c821b549408685d71b1d064e002829d054a06c2086c467096a361c25795250b7a31bc0c98d9f021a1cec2e885cb1b4a0abc0ce800b1b120d346cb41b198fe364a086c1931b3e112c0864193896a02bc086d0991b4902be63a8d8b1b0e065c64f81ee800b064c0578d8f000a367c2ea8d9b0e7606c46d181b9037606d46c38d971b1245fc156830b00de1114086872a888b06c46d181b91b0e334c63a8d8b0baa366c09482428363334c0028d9f0e7617546cd80af1b1e064c058809d08921114091906b1faa363400d83ff0b7a06c42a88cb8888b334c04e84450f4e361a222c0051b3e11246698c751b161cec2ea8d9b015e363c22281b31b2e0ab418587610b7a250c6ce80731fc111166698445000a367c0578d8f013a1c6c1508d931b2a448c6d090c7080e366238dcd89000a367c224873b033911160028d9f0e3611246d185d51b360436222810d1b391c6e0028d9f03261c6c63d8d8b19a622ac6cb81b7036606ec6c3917f1b463274085873f0fae212264ec1b1000a367c39d80af1b1e064c04e812302523a9c6d0906b224636342a88d92915700146cf873b0e3606c463d8d8b015e363c02a8193055a1d846c381b9075e368a3b0c0af1b1e00146cf873b0ea70ab400541b1800a367c39d80af1b1e01bc0478d89036206cc6c3800b1b2d1cee0608cd08e3716f42ea8d9b000a367c05883ff12860edc8cb8d9c8bab334c2ea8d870e76050438d474b8802424a39dc0051b3e17546c381ab1b1606e46d185451b4215c44558405023227ca38dc09d00d1175666985d51b4202748858d948bab33440028d9f01821d8409480af1b1e469438d8e10800b334c63a8d8b015e363c3278d93054202fc669809d022202bc6c7874b1b4632742ea806f000a36240d881b31b0e365c77b830b0e751d2e3a581b91b0d1d2e0da8d890376365c0578d8f06161d2c39dc73b0ea532762298e2f1b351d4e6cb80af1b1e334c82c8d8d193a46d22eaccd3015e363c02a8193208a175479d87531b0d3cee04e87a69e7304fc034475399a631d46c580af1b1e3bdc8bf81b30ea6365a77bc19302153b5e6ca912f1b4138be22b844f1b4a36741df90989c230c2c6cb4d67817e33466c58c7b98ea334a38dc193036e06cc38d8d8698b331646cb471ba2fe042a087c1b5031102be04e80af021e361c6698c7b0496006438d8fd498f7043c63d4cb98c96364a087ccb9021e334a65cc0af0496006404e88559e8e334a087ccb90b7a02742e985d71b4a366c0878111824601a2087c455013a431c6cc830918ea362c0888d9f021e365c42a8cbd817e1f4a088c45507620304200885507ea365c3dd81b3037617548bf81111b4532e604e80af208132be0db951c915736846698c751b1604a46c381b1031121560c982b108aa1d9638b8fe100e200246c883f90b7a46fa3b0d03f0fae1cfa069c0d320951c2600c824c821f0b040688c751b16065c7dd8f471b3200641d8824d0b7a22ac087424787820ffa005c1a300a60c2c3b087290e121d8c00582468ec300140038854875f11247a24243894636820f7c2af01a2090c6cd845b03de0ebc2de871d8e3a3cea0f7c0590ec21d947f585d5021e042c185917f1b2e01dc7f281b32306363405a8d91056e07bc6c943afa4f23f946c64243855e170422a824304c20fe46cc83af07c701041f142438f761ef42ea8fc90216002c1214c9f81a23f946c68c9d84aa1f4e3278d928fa300fc6c682551b2620d46ca80cf00d205446c59123003642646d282af0fa2193c6cf47d19b0e01a409180c1193a112c6ce846112861a7c0ce8d8924ca3c0425f47b58fa61f4439c87b4993b431c8cb4c8d8bae45dc1ff4c85802a02647a34c7f80b2033c05a4c7d85420a9c6c9903d1b2131ee6ca83231b0d31e663c8c7a98af065c62b4c7b8182015c222807318f6364c0ff8d670fa61ca40cd81971b46361c81f84a71b4131ee8649196853f31447f941ff853a0a7c15082a51b22363c0ff8da498f310046cc8041080a36846288f6698ef05440344c75a02a05446ca4c7386463652632d42d1e8d316618e8d94914f01c44534c57894e361a428c2551b1a334c2e790591b3d173e2e084550186334c6ca85cf1e9a36846c5903f080a21443e94c5182ae3652117c5e50c4107ae1508055045e1cb43c181eb03e61fcc13b8d910c420d3c2f2834b2845299631085e5084121f625a8da290a31ee41fb439d836e0e7409084a7002e36842028d9f1e72334a1cec8511b29067e43e8d8b20aa04ec0778d89033e365c1ce80cd19a521f60ca8d8912f6) (q (ReplayFast.packedGroup 6 0x1963e980650c8a369400780d102223d1c00d8c8d015d01960ff8d670c8a36940078d8718ea362c068811103de368c22b81971b363cfc00c80410e2e366413083b11b1e0fe42de80650ec9003e0078d9f01a21e9a007cc751b1631bc007819b033206546d18d971b1212d425b8d9b18f2367423184fd083e0d34933400f801e20d46c9416b94de1f446c7415d88ca0ae463f400f801e0014637815d1b36365409f8f3902423d9c05084b30636006c2e5415d82ba36640208d95027e3d9a0aec44718ea362c39d8401076205ac2538da30a8a05720b5c3b1080231d46c584470e7636842a3815d9b2a31d46c5800f027e1dcc6cb83f3071e1eec3ab81ca8227065c25740f198a203c2079c447080241a2078cc751b1631e46ce84470c9601a47b380db1b26027c050801900361ef4152824d0fe616f453240d39b36034c6c785cf0b82363493c829f0ec61e1c49a838d0eee3652069c0d30f0e1ee462880db888e01a493a8f67013e366400c8401076209342de83f481a731d46c5893510820e346cb8d95063a1acc0ab8346816f250c85f83c30c0102be0578d8e812b164c2dd4025876e4262005c00b069e365a007c00f02e23622007c025003e003c0b2802d002e45f499c409398ea04340948d8a80cb0c24127400f801e01946d282bf01de0b140494065801e01946c980ef056e0acc049c0f106b501960328d8f1b2a03c4079802b064617341274065801e027c00b809310a2334c0328d9a8127359c05b8da308ae025402a80ef1b1201bc04987290f721cb47e480d31b361704943836881a7003c05980f301e200b463785ca816f17ec02a8d67012a003c0778d8900de024c396870f1f9202dc6cb8cd318ea21046c540b7857a36440f983690e05025607782451b11003e0778d89054e366c00781a110f9003e012801f000a044c05a800f1b160c541178da501a6364c225819f016e1b6c6cb80951b1e03bc6c4806f01b607aa007c22f1b4a17ec00740db854e366c089802d01b5003e0778d89032a044c1538d9b005a003c06dc5bd07fd003e04a8d8f00aa03bc6c4806f0126009400f8005022602d405b90451fb20a9c6cd800f1b3a067c07980f101b600b463788a71b2205ac27384270bfe0572153c22f1b4a067c012801f000a044c05a80b7012a363c0778d8900de024c2e0845518f6362c0ca90d72511003e1178da508a2009400f8005022602d405b80951b1e01540778d8900de03c404980db001e366c7b482a71b45003e1178da5012a363c2e0800e845f03bc07980f118de0e7411791430cfd08be1178113000a03bc07886db1b2e0e741da8d9d033e009400f80b5016e362404980db06520e2c1c68f7b1b260b5c3c2874724d612dc6d143b58bfa0d621cec22f02261b6c6cb80f301e231bc2ba9526801f067c012801f000a044c05a80b70db6365c04a8d8f01de362404980db089a0ed46d1800f048b0654668400f80de0914007830907390ed602a806f054f06848228fd924d508be012801f000a044c05a80b70db6365c04a8d8f00aa03bc6c4806f01e603c4049802d18de1b2436e86e10cfe368c0d085d51b3a113c27490450fe214720cfc11301e603c40168c6f033e172c6cd419f804a001408980951b1e067c6d288511b2631fc669419f804a044c00f8005016a1b6c6cb80f301e231bc2ba819f1b2208bc32086450bfa367c6ce8cd318ea31e46c5422f81e203cc2ba802d00561b7436a867f04ea168c17185b70535067e07780f127d5044e0898cd30e76367c63a8cbd1b15044e36d8d970226365418f819e8227110c04a8d8f00aa03bc6c4806f012641143968fd90fe60a9c6d2811308c2118c6cd85c1045e00e2089c0ef1b1201bc0498443012a363c02a90451fb20a9c6d287290f72028436d8d9701b6005c6ce926b1b46119c6cd85c1076a0fd4669839d02263f52153c0db08d611941538da28e0712d46cd46db81de0d7407883548bf703c4077845708aa368c7b48d9a812b31cc04a45cd98de1a7c2e640958056092a049c093053a00ac04a824a854f49ac6ce4095812602546d282b118b10256049829d00564132049c29d003e009401580051b1e0a841538d931b221c0c049903904e9024e6c782a71b220ab46cb834f005a009400f801722fa0abc6d2802b18de17ec0498da3090e4d1425b80f48127363c1538d91055e36942fe8d9d055a365c1a78d890542364c0128703003e46b46c586db1b3e025404980db0a8a13a493592c70e9d1c0e6c782af1b4a11946ce801f0db6367c1508d93085236648648cd28db70abc6d2800508be31f236ac6dd0bf619fa2fcc6e30ce618022eac5f908411116017801907fe028442a43f79b1e174c8df43c588960ac439442c38586130a1d7c469000a0ae463f801525e10b46094805503360a8438142c389ce146a0cec73b00aa31d46c592751b3206742008da311460eba14fcd8f03da366c1b487690ec63f243df8455055e1704091805518ea362c13083f907ee36640048041053e368c0f78d9f0e7610143968c571b410a7e63a8d8b03361ca405b8f46840b1efc130419d98ea362c63c8d9d08c601ec002819d1b26033c81b86471b1e17046d2419d8b7a067414f8d8d04aa36546c7815700d23d9c04f8708833b31d46c58c57033a07fc16385bd18ea362c63c8d9d088e1cec02b805918de) (ReplayFast.packedGroup 6 0x1cca451c0171575221e30894ec90fb532c49b485d8c264b7a112c12704492156285911290a3052c78f4849817633ca420c2b1205520d6094907687d319d48c941cb83960fa420284031ad9072e0e58d6b080e35da3f8c2c104a11f4e1ed84cb1ead1ed6265836988fa213c9fe87ed06d213b20b7c16f16691d7e814829a82df1d7c5a987d302de2d7c30887b48ebf1d7c3ed87d302de2cd40d08f6d16811d7e3e9883d0ebe176c5ac475f82de3eb45af4577a6761ab20b7cb350fa61d7c1e8816f16961af432f949507ba125420887db0ff2502c28785768faf1e6c18747d382de2d2c2648b348fa318bc96c47bf86e237923dec53721791eee17090290e611ed6920935c8f4f020c06c4785a37e0d4a3b4c0470bc507be37f850d22be07ba3b2c50d1f091cee23e91fd09de03dca0f472d8a1a420a389c4cf1ed907362be8f6a821b117c086416f91ee23e437d8713166a1cb40b781cd16be4d049cf864d27fe1784322856f0ae214240d6810d07c2526486a81e324da375a0e6c16f0e261cb437d88f711f21cec75f8573215e06b4812416f82de13745af416f966a0f4426387130e5a495c5ac88f711f21a2434d86a7107a1f6c6b18b41039a05bc13d472d966a2d843b28b5f0ed2131c39647698eca2d7c39d876913a61c4c37d8fbc8ed32d8459a84d10eca1cb45af4765966a4bdc3af47618d66471a3afc5e10bbe2d4c5ac874f8afa18447ae92468e7f15f4923473b966a1c4c2848b41099e0f446b187e1108a3eb45ac925722222d8207fc6fb01fd1cb6782872c8e271cec3898b5f0a3e14a4a4a8b610d0e011c68d8b528e772cd438984cf16bd1cb60238b528e2717845a985df16b2293459a852916c2147c5a086950a56149c28786fb11ee23e423e83d50e5a185c38989d309a212543ef88090f8a22542078ab108de4dfa389c50f0d2a14a45b085df16b217845a9857d0ece1c4c58b8b2725e6217c40282448e5b0f542be868d22c6125426889d30ece1c4c58b8b271ed637f497941eb8dfa07aa38dc2550ebd1c5e34f84c08e1f1a0434a8f010cfd098e0388262841309cc10447098d2e0cec27086f50d691c0e28685788dc31bb4259432f865e0cc4160800e8dbb15f412246db9f3a0c3a36bc36b05ea44ca36ac68b201919061b883f787ee520a2fdc76b04b1175610a84fc8b9f204c7b545cd9d2e100c74a45758fb642b441944fd90621afc404879509f91476309821b100a1e3427ecfdd0b5912de2bd8657242e180a259c33b095f13848e5444f9ef62342226cf090c0d0b16227818d02ea4a440c882c5089a20e2228c233273620dc4a8444d921e137c95442c5858a06ec227818d02ea4a44226819102e201dc41c90e11b8e397432380d8889f142c2869290889b1b840dd82c508d63d4c8c18077213e0634901850b1fe911160958e5e88570e5c0a68436884f174c71c43f78de60ea41d383bd0dc90fd60258d7507cd0ed61ed83d114e10ebe19b9002873f18a496c439d88b2107a1b4c429085e2172021c18d0086062a1adc04920210ca603990968643200432e85aa863b0f6c832431b8c22183461c43158c520b5e34d923285a314448b042c38c2a1844571415b8a4a056a120c21504820c1a15fc1bb0f3d0ae61368298854f182c8f1429f967a291455492d7167d09863138d20849718b4848424587b615b2121c65d1e51090690585ae845f01ec23191a683ff357467e812719cd07cea58860283df1bfc89341eb85c20e9a0e5c3e91af106ce34086970df23e8ca15832f074e221ca7d41b1a55e34720d0d4cb008d067e1409051060106767ad945c832b02fc3c141938ce619dc136815d27120d620b5c35f295d0576136860682270c841cf86d70715044635d937a821b0b148d5400b817e002a079c6c3032103c60d9842a81b7429c19f40d3813e092a057c30b0481024e2b58f54800b0014669406580be02d401483fe801f3ecc126400d9e8e45dc640400b854a1ca2002c065001636940028d9b03624262002c00b1b4a00146c981ff00ca367c39d8c751b16003c6c3819700a6111c0498da1001a048c93a8ff31b32363420080af0e521ee406d80f31b1e09540ce40af80e2228c6c8825507ed003663a8d8b001e361c0328d9f0e7600146c981ff01263684223819701a602bc00640d3800a364c0ff800f1b0e01946cf844718ea362c0cb873b0126368400484af015f10046cc8c5124e9024e22381970252101404980090019002e0028d9303fe01946cf873b18ea362c0078d87032e014c225800b1b3602bc6d081290f6a40fa057cd9b00ca367c0788d8f10a2034a049c129080a044a005c0651b3e112c0028d9303fe1cec0078d871b2a02bc6c7809300e201cc0378d911b3a36244a185bd0015024e0078d87021a368c0498242821b01946cf873b0896003c6c38053000a364c0ff8c751b16065c39787f51b2a02bc6c78545021a0b0c6ce410d800a364c0328d9f001e361c63a8d8b232e0b4493a81571b4102be63785d7191a080422283c31546093a002cc85000a36940578d94800b01946cf8c751b1600141d7815d1b3631e46ce40afa19236640678c751b1632140328d9f1e8e0444891801b1b42151c20380af1b360434646857102d502be0328d9f1b42101c225873b18ea362c0078d87032e0fb463c83b1095e12f46ce84630325)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45e4679405f8b3e382202dc69b0d76016435c8be106e229ba02cc53312c901461bb88988047004c976910f04d235a2010c35d069e422c1c9401f8d763cc2009c051046641b400980510046487c2de805e80270584009802100a2470400f81050046137402d8059013633ec0ef83ba82c3014401091c12951017e119802100a20ce4946402380460584028805f0042007c0098233263a52e449d821523820414a5480fb1bd5008e011805082c31784028405f80a2017c0b08022815734f42e08d6a80bf02ac1b081ff0416014402f805b243e1a54357850f098a11ec1198877120e237407d874523ea4e4a055c051243e014405586ae86c300848e0805083ff014426388e902c3259c02840ad8caa197c7d840ab8a1e0582028c051297102a637f8fe880a34e6c05693af00a202a40918021003e004c1a2810503be02aa056c0510152048c02d8059003e004c29f84e5068a04140ff40a98d462512028c05129510176287872c80a3008402886ff09be243c05e4051a952008402f805d00b608cc28c8051120e0cdc6748d5307d2451c1ae8b4112a101469d785190466008402f805b1e32014434280a91166131423d8483125a2594417895081534ebc78c883d0fce1f6c34582330a1e33640548b6f125a11f46b1842909d902a601081d7015a02a459a853d029e4a7a028cf1910761e5c4218815107a1f6c345823310d6017c02d8051129631bc24b892d08f6198c333848108fe2dbc4a887770a1e336447f885b1a8a112c060836106c60f147e587b907e638a23bbc68b0466017c02e805b098a1a7c4a0823b1ed61ddc752494b804203dc0eb80aa928b008402e805b05ea0dac19a491d9a3a357c2a28d5a9183350469982551a9d22ce02f805b25091cee288873a8eef1b34187409b80ba33ec6fd402380420cf419c823300be016c9d786af0d0a143c2628907263a52a424194e31259008601080230eee026a450c5092255026e01182330152026c02c88a103d24a746928023257522862868021004645541a4487189ce107a228c51f24910e66306900c804708cc450931d0732085449d85db00460bd4011823311424c741cc82151276082c02e805b08a20d7419a8673245216ea228c02100460cec11988a112824c741cc8215127608444608ce312a2114430b8619193e25121ccc02100460cec119805f00ba0e6435085db12764eb44a286271b3d0e662f18ce3008d008e11989070732252c98e823311420084359891d0466017c02d8023002622cc8c7850f0d5e14a44a89507041608549e9893a8fa71aec40047258c221f4a1cccb5300410cae308904e82c3017c02e805b07d24512010c32b015603dc010939b00b6016400f8013263a04140b084c724990cae010939b123a1c94a5481bf0466134c1958399120d0cae02e805b06560d7493047258e4a06fc010939b0466247448388710732131c57f487180424e6c0df891d0a320e6698e8f19108e1ecc8f3839904160b1c4384affa31e143c2948c508157016c02c81591a5252a2010c05d00b600841f48aff2431008648e80ab015200841c593cf0bbe36841af939c9b4308cc02e894122ba22826cfc5990bb121c602e8059236100867a584c70dda1a0402d8059002600842f0887109c61abc28793ff0c8e18a46cf8159045641bc14d86ea9b3f03dc8cc849b0fbe202411993970ff624ea438d4a912ce4aa4438472580ba1c926cece731cc2170473b4d9b83b64d526ccc27306b1365e025946e8db309b489883570ce219ec17a81bb0d8e1b6487b464186e23be43204d95a37e4b6a6c9d3c30606198433393568857185c7ca43978d3a364a1c4c38902990b5e215839705ad364e0088d91870229ba2f7c7fb21e217ba6c7ca332065363636083ac99a7334ca5a4d8b982214446124d8980da01cc6d644fb89f6118c8404d878cfe35a62458d689aef0764286818a9ad312240184d67807e08aa086c6f10219346e0ae846521ed33f6022822a99e711dc3294c8d8b4209ac30141a384da0a5a006cc8d0bae00bc006809f049902be0d1830b24b202ba66ec57d042a16ba5accb591ea1334e267950c81a7034c7a34cbda7c62944109821515691d3e35b874e85f3106c65e42f785ee0be2304c0a70836140c2828f530cf21822668c6790c0132f628485210a0506ae0db81ab2166349a1dec6e5077a1b9a65cc6f3252d327e1368d64993b184430a8afa990b3ccc20a94fe99031a342888f968db71b6c1c94c7da3ea47f263dcc7b099a536a63dc9c90992273263cc4111db931d626b812e98e7133c3564c6f899647f2632c57b26d116363fc87ad03863e7c2c6854a98b30d7418a4c5788ca107a628c233120e3b1c4a84c0b825233725b0c6110ba92d7e3058f3c96b354944594b538d4a0d02160c26f05820fa2086c6e71c4e04348e84b4b8cf60cba455c21511552d06287885a966b1a149594b278c523f7a58bc53923192106308935a821b035408642ad834e2102057c2ad015d2aee0d790b0914700ac451412d8b4a04b2558c6b7216d1cb637f872c8e97111c3a54a6f8dde43aa532c0cf18c929362a9914a93a7480c86641d389be074a49bc2e1052504e609c8e98824f049c6bf49358d36408a47cc06d1d611d3637e874c91ef1adc8a748d188c6302a08ec483023922ae3059204914f1bd48c84733877e) (ReplayFast.packedGroup 6 0x58e3418a9f0b2e058a678c1bb0a7907ce8df81f299d33dcc01c4ce38d4a011a66cc0f716e9334e306841527d132de30b91ba96eb2dd46724c858996282a637c6110ffd314617a8c5098b309b4a024c518f0a4d320bec48302f931269f28a4497ff0274050853c827b055409e833097df0df41bf80b497c318343088bf297b70a4c67e8296977f11d405a4ba98076349a5d3c1bb01692dd6881929e96df47b423592d880a30cdc028410d8a5204325b2c36b07510436378810c96a70e046724b4188d611b21fbc37707ed2ce635b8fb6966b1adc35c8c38964f24f456b4b1d883a180257fc5110da52b6e8778be68c771bfc0ef83aa83df077c90181ef0e59017602e855c8c7318e431d80b4958f0a5c7ac8cfc836b0bd40da83548b970f042e54a6d8c8e4ffa299c69b0dde14ca3e4c69b21f10fde34e833707ed043608686e28c8705b432145238a7202d2214c5230f9210b42148dc88f933b3c21a8dca8a47373476d84311da11316521821b145d12360db84c485af0dc477c874d039e37943e4415b82b60dc477c81e305ca064a0f1c3711df21bcca398193926a0b5a0adc15b03c62eac5d481930a46008426384cd1e96177c4f2833b175a2d945308b1d0bf20854246848f2726482c66e45238326078c5d58a61248a0f6c5d384971ac62ebc3ef8adb1012225456341e382b6064c49a86930d020084a6581e30a4618a453793ff0c22017c400834b100e20bc9f986010af60f6c2d54523804218445368801100e175429141e3a9961a4c0108b3117ba11f45388aff03c6004257fcbdd0042177c5f88adb17e618348848585109a0594a12946316ed2b6e314826d00be4ffa536cb2d092e05ba0f1ca6f15ae0d74685419382b6078c0c992f88027004c6c3464180261902086c01302190ef600983bc8c13004c30442f780260bda0f7c01303dd0fde00983f6889b004c226422f802608ba2cdc0130b35113e009844e8497004c12542d780260b5a4b5c0131fc525460098cf08973004c25c446d802611b2485c0131215252e0099344928f004c774494580265292321c0130c8510de009843682c7004c0b144eb802613aa08ac013022925060099382823b004c08e493b80264252496c01312d51d36009874c921f004c91e4909802645f2483c0132925241600991a891ff004c8c148e98026466a46ec013235922ce00990389133004c86a487780264412420c01321c11ed600990d08ae3004c7a944e380263dea05ac013016900c600980308327138c80d810500422fb4308884f0fda1f3c4008f7f0d36532c5f1847d190a2ff453781930702334c9fb804e89c7406c26583db0c224efc2b884e283c7078c5fa81050c224ff4a658be283c7056c43b94cb0c2200844208801107e3c647d681e30a1e1ed41c094630f3e05940888bde8f6b1ed45b9484187b6210243bc69b0dde2f9ca658bdd0f6a18543068ad717e614ce314826d0a651ed60109195271e1ed428781e28ae3008436a44e396ea45d45f441e38dde495c9de8b7882b7056c44c852910ee004c27186ef27fe4e7c3148645070a15bc2b8850903c610dc4988497128d22be4088f6a9133056c49f886b10ef1a4c377852909ba4ef4453486b802621aa0c9c6ef0c5209b40c9853380be1b8a0adc15b0a1a3cb20adc5330a1a486c0ad8f7510ee27ec9e089f690ef14cc43b8b3717c603ec23e8021020a432a0adc01302b521de269874916661a24342486b8a5242bc7e184df070a10dc23b81e30ae114ce5fa850d0a661d2459841ff80261a4c29484dd03fd21069fe8bda905f167ca624523994a29d213dc09b21ed056e29184830d36056c13d4777920a4712357c3db0e4a195c32c8f650ad91a1642090dc8c6f134c24045f9842a15f417594251d7517be26590fa8b173b742f145339e5a27d2296c6130c162b6a28cc6291f8513fe25989f489f703240c6405fa142017c6a344ed8b323b7478184c3083e00bc788449787b610542c594d30bdd1206420935c87e719d484084fb21490f168e089f483ff04347e1402180421adc35d8be50a16008435b86bb17ca120c35b80210d762f940ba86b7004207fc34186b917fe265435d8be50cc2195428085e114f23004354883d0f1a1b6456f946b16710eee136938d02b907fe01086b70d762f9424181fe86c717fc1ac41ff87c2008435b8bf707b6312435d8be5248a20e48878c011d6a2fbc28781ff16710d865df88ae846719f445741ff8d6e1aec0108be50caa493407b8909253d05863778b26820b0f6c5fa40ad802635a427f80308137004c7844021a996008202dc6371a41008635d86b917c20c5400986bb0d722f84377810503fe1ebc0b082c70ca611bc04d8bdb00b62e9c32a8383070a08cc5f184cb015a336407b850f0dc617e43398fe30c06032c01042338d760e045b983830bc2177c5ee8a6d04a22f7c1f083db047632da0ffc6bb020a198432a883f0f361aa45f18f8d0bbe0d741c08a6d17be3e3c5b941618d761ae45f0805b174e31641c841058d761ae43148be081371a6c37886bb0d722f84082809b0a5a4292082c3830c7e1b9204dc0130d76026c5f186f100b62e9c35c8be11262198432a862914de177c536835d07020e145ef8b73016a08ec679830f058e42a204dc0130de21aec02d8ba70d722f8449886550c5229bc1ae8385016a)) (q (ReplayFast.packedGroup 6 0x58a6bbc0b1290935ce26784d313f935c68948d4f0ca60d9c9374d4f8c8a3cdc8944d4d8d0e1adc8068d4b8c22185451a4d4181064e02258c64503950cd634e941b09620cd2680c6471a0134fe20a8a0681e703cc0c4834f0dc91ba622f845d0dd1340e69f82551a99340632280d9086d33ee6088415186d257e141895f295d33b613880b498cb3d64861463f86b6534231ec63f0c7a02d2148c045052130a63068dce971b095418748af972a1abc5c648538afe214c457432b87b60caa60ec24f0576080c6a344338866353a5ddc4832741007e23e801e820b0f4408247ef87b61fba5d7c4cd18491dce30186050b3e107a258c48709621dcc373448d883e3ae42464ba38496180a499c93311ad2dee3088b7a963b00c420e844c8dab1b5403c809b163a00c25cdc65727552e1630886be96f7185457e4b0d8d6e1aec60f4ae787a22fda509cbfd082a2f8a507c6af142526ce30b924293170d4c8a9838a8af30f6c4fa406380c63c7c2bc498782ea142c244841d0a0919d605993a4879319d433983c8892320c48a691c5101212424bccff509791f5e34786d10fae21824b9c6b7246124ce2678c9c91af184430a8ad6891b18f437444178cee19f40dd848c823b05f420b811c8ea7144488d459b8d3e166c2ec452781821d4a271c52b0a4e138a084c8d719dd038e07181091c1521de8c284d113891dde0c283aa8ed7165c2dd44278576109c6b24417882e02d2392cd0112e6340a38acd711ae635ea36ac6030c0a01ec04d454fa01e46041d5454b9a863c2c69a453b87c2072a279c3e1257d12666a08d3d080234fa219cd4b08023532217c76b04b90f3e418880907aa16ac33191c483e3142c88a41e790ee010a027c04f03e20f3c35281e71d322e520f3c3cf0c22013c0f881e728b22e8c80643cf83e2013c5c684cb0d4a1abc5ca8b7b008e0f442ed8b9b1f5a20f43ed8d6329962e12027c04f1d6207c430686b9201a4c14418865719f62024122404f83e2183435c86a5009e4c120f8c3cf072a07c44d9871502de0f3c175868b19da03dc354883d0f1a20fc0ec929f1d4e3d8457394f10fa50f3e0f8801086431aa441e883f100a0c821a8c663093107c634586a9107a1c540f889b30f1a283c6bb87db0d4a0d4474c861102ea2f843898c0e86a307c41a8868320ae1b545838c1c86a307c438a81d90a1a13cc34586a9107a201436a865d048a2cd20f8c1f10e2a26cc5d7868b0d5220f43c68a0f10761e5c0b783cf05d625e42ed8c2915160d449f88c2e879f0f3c35e81f10e2a26cc34586a9107a1e3450786a502de212c1058c650342258c72f43cf93664dcc34586a9107a1f6c8ca877707a200820f8c9b30d161aa441e8805107e07c4611861107b60c820f8c9b30e4a1a2c354883d0f1a283c0b78611130e262426590e30d7a1a2c35488450ffa20f43f3878d1096482407c80fd0a9614ec23e8933161a0f3c219842f03e21c2c2a790d91fb2410a392c4cb13661a2c354883d0f1a283c42287fd0e4a262c5dd90e69c63142c0ba8e309777152ca744baf93661a2c3528bbb1d322f2c5d784cf0d092eee34589b30d4a2f1426586a7107a1f6c3428bcb175e35ac1e8850b1ac62eea632c4cb18c93aee9318d389d6b161430c8f6a9d631a9474cc50d1ad53a5e11d8c0c9cbf011c1a8c935029a1a6c1d28e290446088434188b3128202d408a80830b2a53140c48351052d38a68f788b3206202d2512c6b925f9222e306936e8e2b222c8b78714941f4e1c0b7488b911626cc38a84cf13b1277e26589cc93671ae430686d49117134c38ace5f0e2a277c3a4816e8e2b397c34586a7107a1e3474b89b30e2a3a644e147159cbe3a5c4f689b302de222c34586a7108a1ff441d8797107a1e349fa92090e2a39dc714820b01ee0d7c3418a2520ae283c2a58a050d76319623e893318ca2c32753ca9328ba2be274cd45d02dd3a5e72f868b0d4e20f43c689e302dd39de10a93f49cbf183472f47158d164fd438a82552979398611d8b249cbf1ae49824c079e2a44b41098aa68a77301c3578c0e8a4714ec2914e2f8c2a0f443bb4e2993c6285a713c585284906d61bf81b4821b1a6c0864023a44e008a357c4cb0d5d090e32a82428ecb1bfc3b24e178a16452258bc69b162d2aee06a8aba914700b44514bf782b62fda6c4c06f1b111c6e150871a86731ae488041b3867206ca708c6b71c2d37ee30588f68653015c194431d8c220c7242bc3d110ad0a9e35c82a684871af412146cb8c161b2a6f5c6132a351cce34a8732928b3be44a2484980da2122474c385070623a22a5c50b253e45240df80850a96143c0114ba38d72079c5d14291852245aa6ebc79528b91e8650d89dd06be27aa0dcc38f0f4106de024818881eb19e433d867301ea06e40db86e69b9714ec8334dc98d161a245c94dad8c1a308a145c8b30516454a487c345126a064c04e81db121d05361c2814c9b4b11f49004da389a6286a642c4d31909368601684851e41367e2658b90995f073c65783aa97471adc35c8ba29b0f059c21f41e385c2078a6b5d47f008d14b62968ad70c1e2fca6b4c0cb052d354e1af8a788eef34943bb4d458f161e5c7b84d258cbe12520cacf19108e1ecc98384572732402c0cd819499fb1a2c17580fb09a6485267dc4cf16ed33ce022804903210e1e1c386352375) (q (ReplayFast.packedGroup 6 0x1a2603c09f21352efe3f88e391f19251e02b8d568c9319244a34b9b8d860eb25c8d1bf2a5e0d4a2cbc597044216ea5b7d0ef1f3247f25b2c58521692d0630c860f12e52bd635b86bb18252bb659181c3139d271e5fb851117b907de0fb89c6863b11f418e4adfa2ea35c2374c50b02ea0d643748e2a958b143c25e4663a38a198c8f249a998924f941098aa889230f5424849a79352269c10a89b884df047c0d7826f228906ce17a836b0365283e3098ac48b57283c2d54ac584364eaa2d8c59f16b11246248865d0cbe3d942d84a0f8cbe283c4054a8b85ea0e0487949a9843626a252fc0d7177d29462d28c06947b09ac03b4a0f8fc218924efc2692985271ea5891bd0ca525ee338883882e70dac96d4101802e05cc08094d087cf01041f3493382e20d6203bc50b0f1201da457c1710202062a44cc6f306e217b4103948316821b92232c46503451eee10a816e8e47134c4ef4685805e4cca321d28b12750dd639184ea863725ec09082fd06a9049e2d28127046f078c3e241278dfa1a942d2889905c218cc02e83a704160d743dd812706360dd2093c5a50d0e3ffc41b855d107a20ec22b88050f1a1e5c3a1864302de22bc30882eb297a4e4ca138311046e18844128739024e1a123ddc6a511320b8437e83a700ba1694908850d03be33cc3dd8083126611d449d4933a64615c496e46338b4a1a9402e86330bc522662d287c5844e0172101c24f237e080a3a6c61304363c8a2bcc20b0af1195e30b82c70cad1cb6136898a8e4709cc4a246e988221c8a0d4c93703521cc234ccee719d648e232bcc8d17b5195635b86bb150918ce76f826d044d182637791c284130bec10443f38cf20fca2cdc23b16a1164617a8579a1e650844be43218c220f6c19044ed8b7a178a190c3210cae19548f244d98c2a2bb21d7c52312c90dee1e889f486f30f542bc411d80520472104c5a104110dce35c8cd285af189c27640ad8c661d3203bc07701590796050860880bb01740f28b6f25b20e7c16b91ec83cb123402e86f30d4a0794170901d060a0e9c1bd837909721a642f141e583ca00446bd805c83cb3af402e41a98de60dc41338de50352226431986e9264501761b98a5100ba079424683af063728f410a831b0b3615fc3a18f811e52200c34588191b3e0bfc8b3836b05ea097c2c885f5141e1364a34459b8d5e30ba1d7c05d06e629442468b35184e0c6c78b4373875e1234352920303be24dc1b991c71bca0d3c2868d9b21fa24ec3b2845d0e590176581805c8a9f1adc637405d875e1cc4042830503ca017449b82e10dfa123476b897d04d2153c642859b1ffe210c3e286871266271c8008bdc92672804a598a168b371a1c60190011415153e37e901d05c21a940eb87bf1bca153c1ae893b106e185c08a802d07f6166c2f1463782ba346c20f4631866e0dac0f541e5926612345ab81e506eb1abc5a741e5926612345ab8a5102de079431b89d686e7077c37f82e1238e37941a2837306ea38a42f1863108ea194a0f2cb5703ca1bfc52f930307b63f3252fc33716c9190e3578a8a88cb09b41dd835712ea11943214a518bde0eba02ec93705c2017431d835d057a0dd42ae8e290a1e11d496e49c787a250fa499c3af12664d9202ec50d03be1a9449b8de5238e0d741a7834521fa0172499c60d02de17be170897c8487090c5cd900c875f2b14499848d0bde29441d78f6114bd0ebe5bd8a5127c61bfc7b083db0b66202c3f0836b15be0ebc26989c694a3294455a83db0d5e22545a7880b0fc22b7c26384d303de0cdc4eb4adf87b6522c3424ac5960617be499848d158a2dec5ab8a9715fa08445ab8adf066e329c95385ef184d2b7e50d8da328912b16499848d19be2ab43a486fd13820dac1d74a3d8d5e2a3a499c48d1266353477449339266123451e8e0b14be0f6c3578895169e2e446eb880c94bf1abc57a4a3d891a24cc5818cdf1ffe211441e87db1d622bb456b87fd07a2502c6b1850f22322b8a499c933091a353451e8a9714be29441ed8edb10eb482c43a4933926612347058ac51df23bda562cac50d161a142678ade9c172d5c5cc8afd1c16133c5fb4ef99012210c3548f61260524ce24689329def0f6c44a4d4f87b616ca499d3650d0e1bfc352893311ae3b5c1e88d4e9dd328f454b8f6114a13b6e51e8a9727ee29421d3c3ab23e20e9a76bc17510aa4a542878671224a1572101c2030c053afe35285e29d73106c01c407780ee01ec2814eb189962bb26a7c6a7107a1f6c6b182c29a07133c1e88d24891b176c6a78ce3091a1a9468183491ae1364634e8d909b2b0d741638cf499d7185c6754d718d3a0e046ca94609a4b349441e86a70caa4dd2692c7db1a49340e1c08c5087e70fcc3004b4b9a0634c23dfc33703ae0eb236bc679169512366a78ce3091a191c96c4509866e1b5a246c6a5091a0a6c34186fd0f7e011a246ceb1091a0042228c50908a1353e6b88d4f009e3a9e0f18ce29ae335c475880109ae3338c2468d7101291efe83787be9a132cbc1e88d089a9f1a942c98095008e1bbc753448d8d4a164c04a86830dfa011c94a86291a9e180499193d509193a9e31486010772384a74cc039244912361b8848c9cbf033c14d4e0b8d16484ca2e4dcf8c5235926bdc371062935c631486ef1fbe35c2692cd250ffd058e3418a9f0b2a) (ReplayFast.packedGroup 6 0x30ac4e8862f1f86289441e87230d592896512816e947b27543438a3c985727543448a3d87b628f260bc261278227425fcc2bb1f8a0a4a5e9c93b17de013a5cec6191d6a37f49c24b0593e210544fc4a3f9a7e288a2b2c68d254515562b2855501fd28ae30b8836934f23f451f8a2b04362962474ccbd152e2bf41088b5685ff269c17f46df82ea142c95594630dbe1bbc338803b0f7a215467c88e920c23504329423384660d62578c531223118e614b834f0319164e31c8d2081d3416c074415d8b2605741108223203210740184a9b84ce0db41ab4a3d9f9a05ba50fc23b0181266e49a88b28f6f0d748b84751810a0a5a39acaf11ac1157e7f98c2e888f094c96a829283c337940f5834503c2064a218c6c9008d081e2858206885b0b2c1af92a287c7177c5df43b9a2b620343ca83010cc213f217fc9c1139e08444d741c98abe5352060c1c9160a3a6c0608e9f1d7610c46dc41c9885a3aec6dc40c185fe3a843db8e4f07723a6c1f18a9b1bea030425184a71d3a388c223840121263d8c48b40c18f6e393c17f8ea10182287c752819b0a8a072439a87508f6f0f8c69c815314791cd61dc8e9b07c61edc39a874b13363a7251eca3d07c634e421681531fe1266e251899b1d4910b675084351d360ee42168e9e96b7010483d499b953637d450f84ab16b50ee61dc8d3885ff11644cd8cb505fd0f8e54d8df51d46124c69c8e9b07730ee41f14b5b9afe388a582cfbb1a712c063b6880095372a6c69c4ab785d6351490445cb8bc6193c2e54a9b933632fa50fcd390246287a097c741025d28f682d8db8943f266c03445cb8b72510a254c4a9093e172a4cdc99b1d36287c69c499b93363a8469c80c5086a36e250fc99b1d4203146dc8041085a454474f499b81a234e22f9c5f325ad1da617a817519ca0d641ae825f12bd081e0ba82068db30a6c1498085147917b60b2927a840f1b6488c417382e6011c6198a9b02e6310435b8b6116b505ce3b48c2b0dde05cc6198683252a305c1038c3d08262fe2103c6ef02e630cc34192950b2618a43d183f3274105ce5ad86ef040e0c541c08b9d02e64a5460b85330c221f4c8ec8b0082e72d6c3b48207062a0e045ce82eb070618a461586ef02e62f4c4cd866b0cda1b142c686e31a8e43dc3008a1f08c608a41a78b01156e2504623818b0c262c12103cc770bda1da4377899b187a004435c860b1062202466f866b0076081c25c80a11c522fe4105931499bf1da461e860b18561bbc35c88010fba20c43e6929507b6305c1078d6308fa15047994c778ed230ac377867107b618443d18c3d252a1ae460b883108fa3ccc9fe84150f9a53fa3d1c67b062a0d2c6a347698a1a35ac2f1417382e60dc43b441738f4605cc0f583450f46075c6f24b1d84ce0a5a0bbc17716390d463f08350974f18544004af38d064a9a3d1cb0116b618540b98b9d15e630cc34187a30f2a3dfc35f87d30d6e305c66f8c4095e72c045ad861502e62e7455b83db0a9a4fda3d1d45d153505ce35181728c1f00446f2817b132905ce8b3825f033230f49ee836b0dfa2a6c8df8173066e2d6c57987a31bca0eac58082c70c1e0a0c3be8f7f1f9e0c1a3d1d3dd02f61e8a579c6fd042208545808c331bca05ec88a48278d6e4c3a3d1d4bb0bc51d3607d93128c4716e41f04571819a31da29dcd5314a5113e29d815a888717840ad43658bc20f8217fc83908f10b1622e8ba6856315c403a82c4855b00440ccd1671dd217f42ff9075154a089c1cf86fd04e209cc12f82f503064f741b581b30bca0e3418482ff02da113c2218e0108c2118c22c82c700ba4b745868a4f1e020ac40cc8e931d1e0ab472642b19c8239ec73c82ad8a8a2d34579874d184906661588623104e1e8c1b282ad0332392a311c2b10c46188436685bd1d122e442e08e669e0346dc0bd8ca71329113e2278ef983b602d2774cedd154a06cc2f14aa5873e06cc0234a4f949e3ba45529437156517a62f48a269dd32a545528afa9dcf1a9497c4edb837623fa256c6f709593b5e22b82a503360b347e84ebd84be3c92577c6bf15de4032758c93b02ea366a076c68f061e03b44154e5f85d60d7ca3d42578476517416582568b1b03ec266858d1c571e343ed8e2a83ff14340ff4e3984160172715c3030cce1d12705c26d05c224dc0d18bdb259a1a1402281fd03f6113468d927e9baf1a1431b4da7a2e63c8a6d1cd351a6734cc2028d309b3f17840234d71867e1a5c1a44d599b4e0c2c6dc4d4d854209549624d1397ce070c5d5471b83da1c6c12a906281d306440c680e91cb933de6c781c317ff29448968b2304222b322c5c4c1097a120c5ff441f80d23d9c04e801702410e86093804e873b35646af84e91a2508a683e8cf70022353411480470b6e35ac377862906e218042858fbf073a107c1b391c2845335341a78cf7002241f4114801b009201141ad8e1703121b0c1d0839d0b150e866b883a10ca535c631385e29a9b33dc008907d044e0c540234cf78a1a41f46b5822689b3184426c4ceb86e21192670c93b06a9337e379929489e310442784cd382ea4a5433883589817086c84e47a589a6132c4d64699907a20ec3f38f1d0d3108963d28c0b044a04ac67b4c0b981633824afc2cb12bd32168f782e690b3505442c429585764b5414a4c49a4ce107a617d05b1cbe)))) (q (q (ReplayFast.packedGroup 6 0x4bac5298a2f0c2a453a054ca7700ba082c2d2812702b629e4343855b033215fc53a4045808a2b5c0778bab166202a40d98b77127a00847bf8801008a235a054cbf717ea3ea459880a916ee011459340a981de2eac02281990a5a02a2077c0ef16ee011456b8bf7071a008446b87ff0f5a20f47ff8bf514e2405c0bb86f51a2613fa0bbc0ef16ee2fdc022802111ae1ffc41e8fff17ea20047bf876713ea2cc40228ad701f624e418340ef808a235c5fb835f008a2b5c010921d14e102a65fb802103664c845fa4045808a2eac0778bf5127e26647058bf30d022cc437e924512ce05dc5ee8be70fd21f9c23e83c50fba1fe40548745067a27d2077c04517560b845fb80ef17e63ffc41e87e702ee19c413d850f079a2f9c31d92dd06da0dbc496427b90763c745fb8fab226a0d7467c8bdc82ef1bf494a81771b4a2f720bbc839079a2f9a077c2611d7d011619c893f02b60e341eb8bf5009e0984136842b09621cb48989153013e02cc31682db13a22e8c646897d008a19e4339859f04f605dc0778ac889630e3419c83d717ea013c5fb8b7706be19ec51590f68857056c1c68409809e20e4136867108121cb21ebcbf706722ddc1af802109622cc42158f35058e0f5a258cbf706722ddc1af8bf3248a259c5ee8be7082a0ccc7fe934888570ce45bb8a7117ee0d7c1758be104c22fc49f8879b07ae1ebc7d243d784da25f45ed820b0856323219cc3d706722eaa1ebc63103662cc44fa874917e90ce617a8bf70aba2fc434683d709b612c45f986190b0a13e41ae835304be0ce227ccbf700423eda258c3d709b62fdc2ae8bf10d1a0bd4010826d21e60d7479a86571f6d0f5e17a8bf5096231641eb44db8aba2fc434084db22aa0bd45f0826d21e644c41ae84f910ce1ecc1c882c70302068a27ccbf7235e320430b8bdd09f218122aec2610bbe12c226dc83917cd12c65fa8be107ae0d745fb86870d5220fc3e98ce517b902a65fb82e1238e4a5405481bf15b62f721e2c4cd07890f5e5fb8021106e157430b83cd17ce20e433690f717c24c821e6c50f2232271a16ad3bb171d08d60f18d9e845308a42bc8253169a17c40918a47046a2c440938345168e176c5a4823984762a0a11ac2530af208d42b48b46846b08a42bc85f10246157c129823525b2011a11ac253169a1234114857904a617c40918a47169a1aac59784db0c8a2d2434486a71086401c41e87db0d060e3413b88e711d6082c2dc825d04b208e411a84e51afa12c46ae8d6f018649c476283d7079a0b54683878719561c1a355c5db04a62d342bc87d1169e1a1c5a38a2502de3b9459745f1939a094c5a685790d561d8409385f08d5727341298b4d16921a243b08579024e2d1c1298b4d0af21bf40f88ee70d5634223b0c2290c6215e2129c57910fa177c114857902461d847d182530abe2aaa129d29304a624da555c5790bbe291c3b08fa316922c4411d812318f6350a541c1eb0fe203023b0c579045217845a3876125ea1acc59783d30f6f0f846aa474f85c6148a2bcc22904862d24130816f165e15e45a6860d1a0517c62ed8b468af3090c2ef8b48848716f45908243169e1d3c5a692ff10763c742bc8b11270a4bcc30b850f0452013c136897521ee19d433c910f0ee515e62bc85f10c1a05ba2f8c5bd0e9e090c5a692ff108e1ecc5a78b2104522a0c41b83910c2e0b1c1368229191a35945ed45798b7a1d3c1218b4d25fe211c3d9883d10362d3c59085f102de2a0c41b861704520bd464f8b470af2509a2f8c5850c3217c43db883695072b0c114474f84862d3c59785e10e9e2d1a121c6ef0452090c3148fdf0a65090e12185e102de090c5a38497248a2cea121cb4d0d121aa441e82431b2205bc35c8a3d8c1a1ffa121cb4d0b7a013c60e8242904718348fd422984522d342f08b4710462d245558a4725ae20343b88d8f147a096411d81b3162128f61148b4d0bc22d1c4118b491556291c96b880d0ee2363c6c18b2090fb47044e648238452177c5a643cba5ae456475a42439622291c1a08a1e84532aac30a882316921a241218229227e05ba114c87d1b9e08a4773809507963492121cb471b1e090a43ecaab0d4a21f44118b49008e28f45a3487d8c26011c5a348239556239c47585db168e184c4118b11024e1a2c590887d169e1adc1af93090da6209c7db902d09a63b5a43ec5db168e208c34f81270742495c1d287a310fa0b5a411d1750bb6363c5238aab168e184c3528b4f0d0e3ffc411883d02de1dec76f8a2504be546459044f189e244a22b4ca830fa215a2541ca8302de15fc3088b4d169e38e498b4a838b4a28942b4cb4907b615a251ecd8f284d28965a68f27169e2c0c5a345698c2215a45a649d5943e05ca4e8c2db1639273e4fa82131375147670386b31c2910be10a82cb0a3a10ba2a6c3d30c2208542a68e7693971e3473b49c9842a2a0a31ec63d04f526e610a89b48e4728944e789b90e4627542ef89d113962722512c5e113aa12341ca89cd0bc227544e48f1b107e28940b786b90c1a2002512c9b91b9e09b411449d78dda48641c0833585ea0cd24dcc9d7147a178451289b913a128f64ea80470e46273a512c9cf0e46177c4ea49b9939e1d3c4e447238d4a1c8c60b89b90c26169417f82429397184439f880707a61f4c81789cb02c205ba391ca3d13ae) (ReplayFast.packedGroup 6 0x2694355849b111e142448c868f0d9e0ccc1ae87e908fa2ac40eb86d91bca01b4037807321b21fac3bf8009000e01c4469801110ba023c2f2858f1049023e048808f00de396408846d980b210ec0b3806f00e625a486c89a50936223c28489190fd211f4558857d0daf011c4c746ab80b210ec0b389690a1e14444b289a4893710ec02c816712d223ec07d84cd2239059e8e081670936005c263807300de4cf41e888de893701cc03790d90fd21f7400b84c7267a30fc1e8887882cf470400b84c711c621fc49780fb00e601b40b3443b80b225fc4ab8017098e4704129888301f644720b3c47107a2126c0b3843a80b31aac285805900de01cc00881751536366c4ca89bf0ce2325c575846312151aae4c380c982ea142c035806f00e601b403886fd132a21543388c91192e31c42318ce120fe032406590c48d4f183430889a125d6263a34ec91f125601fc4904657838643ba262c6af07b60e8427c8611277e131456a826117d101de28586d919e601da0b0c1610a6513e630984f9099619367b082288c6b13942898cca8c6309ac115411d9b362a6c08e4607958e0a4a126c935049917ce813829a8b4322dc50f891a84eb0d04214426b805e168413541fd845607f4135c26b04e914c601889091e9d0e1e0de8d9e84eb180c62b8606849b22cc14d41bd849a0e241c389350b7238a41268531070e16e40de827528c117c61c086e48a6324d40b0926f13d109362f09087070e176c126869d1b221a0c17a83810dd62264565424d849a46e43b544bb8d860d6a243c64f1ad112164ef8010875706145cd433d90ea4fda0e8c50b03a244642988eb086373a1c74084011d150c4e170822684e313442668be8802f177c00b9154805b0bac3488797101e509418985c708f6041c7da4017805a4ac419e8fa30d0209c43758017213242fc1ff8943218a02c4300839b06362d6200bc68104e21bac28684db13a6142c016869525621be41d5802b002e05c42438de9120e252c25d839b228639bc32943ab8a1a142c37c869525620cf47d18f210cf20eac3008647195e04844bc43ab8d2a3c8433e86790e1e23446bb427193a61434285802d0df21a542f092b1067a3e8c34082e103c6382c0328caf04e2048425e858b1fea535499142718056005c7bc894a80cb426485f9322805b1be434a85e125620cf47d18681005200b400d84851b420fec34283c30782455403286eb05c224dc398834b0eed01964a186f90d021134300913704e2191c1d59473039e01922c8c29b007e40a22bcd2cd2311159e34090db238e15562b385548aef202466e43bd91ba0ef22b4c6111b59157621b80b50dca0adc329455b9a1a344412a8d0e848f2c5c12340ff8d6614a47e1864501fd154e376809f0c9a0b6c31a86530aa6535229dc2eb2a0e0d7c952825501d914b61ea874c89ff1e547ee423382ea08ca258c57d141d0436286810c884f15f473b82152419107e49a86930dda18a43718dcb1166194c52681a2873317cca574351842a0c1c12083510f250a9e1cc82a713f2107c02284b1012a49d421344b18732107c0228ff3084f011c21383990692107c02282a713f218a46e785db225246fc4fb89430e69109e2138399054e27e420f8045073e011a213c1ff0732107c02282a713f227641a285db084e287c4fb43998732107e20f80210e4612c44dd861309f912c620f82a713f2008413089f70afa18449d5441f89021c8a1ccc5e100890a9e15383990962056c4fe86190a590f2e2888f7c854f107c4f983990962056c4fe83cb13ca01143058021054e1ffc426825f10be4e144ec82f506b20594765924513e1107e1cc8681096201142f288a109fd0f2e25883cb05c201141cc81ff03662764429852c879712c4022815b13fa07fc1cc89bb083e06cc4ec83cb0a5b177c4fb441f83fe12c44e789bb008a182c0ad89fd0bca279420f89d90ed213fe582925c896317841cc4481842a07fa1ccc9fb073200840ad804513fa182c990439993f600842ed89f70d120e620eec805042a07720ffc4b1135e21cc30881ff098e12044da87a50a1a04349b289b6890312c44d786810bbe26c419586b70d7626dc4d5850b0dda1b1a0ffc4b1135e05dc0ff86b70c220f3a0ffc481136e21cc0ff8177135a13fc2ef89b089ff12c44d783d30e7e48fc40584110fc237846b189aa890326d42588481135d13e61ed8d2489b735ec00844d3841638a2262c4cf0aed12c61ca85e1136a1e943418431136e1bbc2ed89b10d121a9c41e87db252a26ac6b183d102ed10b663e9208883f1a3c21641418282107a236c61318150a56949829484df06b4137442b8b3216c219cc67306710f5e2318eb8879b41e45d141c981aa07221e2c4cf1c5d0ce633686d6841f1834107427b89a62eba056cf07015907460be91190a6205d454d846c82ef02a401085e10bbe01141958a7281df13743b2850d0d0241c2054ca4301de082c0548a750c1a29dc0108aee81df02a453a8a77091a056c0228a790d0e0ed47e640a994ee03bc105848d008a131453b80ef041612340ad8a79015205dc7ff88470f661644530417794ee03bc105848d02b629e434380a914c214ec8bc897c81df290c53b802103a20114577861525d628ba054ca77148601741058021015229d43068aee815302a40228a77148601741058021154a)) (q (ReplayFast.packedGroup 6 0x32400480071ffe0b640d4810112010b6600380c91ffe058c004899302031f4408041a98416085410d800701923ffc00488b90352224a0b1c0c902c6001a144c5db0ee907f6003868703f90a0609380c904a7244c34581fd8d52001a0b1c5db02034fe43ba40c9801204040648162816301cc03680b081931bf4003806b00de01cc03680710a1605d44ca8c7110aa03243388c971922118c4c38cf925d22f4c147830482c7058c41e41b992264fd4477416390361f9c003806f00e6058c4c2863321b225820b1c06f00e643644ad410182c604020cfc4f70071058e75380068203001c078c6a5072a136c023408f872a1a0c9ee8aa506d6183a011c06f00e643644714009800e00241ca892311b2008c0278903011e22fc07885191255023e0368071011d03c600386c900121024011c8d900120e5449186fb0a1a001c035802301e224ac77e88bf0d8e25ec336803b1c02068c879808317dd03c66c8802380120e54491853f000e01bc0398927130a2074410883f0fda3ffc86c869c8013008c078892300122362078c20b0123123400340239242008c49380891246024441e87e7000e013c037807300220bd424690d90446058c48f4091a72a001a044c74321e22612011c921000e008c49184c509f222fc17a8d91040e43cc495891f06ba4cda011c8d9000e248435284cb23ce240c6c880468013085444e400780de01cc00480070ef21f9401190d912d1008e004808900fe269400386b70efe008c1ca8c9d1061001e004802311a60224003892900da0e544c782891169008e044806f00da03c40ba802318e220e2011c009000e03c410389a10122207c431808900fe2694494806b010a020c011850f0a42149497980b51232099c9a740f1801201cc0368969133a1fac3e6881f01222684975898f0163184487f4091801202244c280908113002407889a1011225a435d80b111a626743f6884f25d618444c740f1801202244b486bb133a1fb4306884e8113001c00480b111a6022448c820716a6268407887ad1036261436b40f18012022448c8ce506ba2d4c4d280b111a61a9c003892911f625fc5ba8f9f01ee223c08180230a1e3aca058c00911f600244bf80b112d2001c494827701122464037807300da01c40088d91134a22d488f82cb04225482058c009000e24a4044891916a633944d2835d0c2a1adc90e88b48113002447d800912fe02c4469800900de01cc038808913424c2c4c7860d1d9206844b440898012001c494820712d2022429989a48163002403780730c2a02c44b486bb21e902c613b8011000e0024184806b00de01cc038850b02ea02c464c8c93192a106c2fe8d8504e60d1c4a0810100861b52058c0090c2a09dc1758ba71f263dfc07b93f728ea18fc04a898e8013001c0398967001249140588957118a185442b892e8163002435d806f00e643643f6884f0c2a18442f088c881130d7c0378073223e3ff41994009801202c4044806d1b1245540bf800500e601b427085e11bb60f842498dd481634914058826d297e3a32058c089248a002447c816d01e202c40fe94bf033d02c61a680b1292e19d2078c06d00e20cec6de40b18d02108c62481a30d2e1a4c1ef4089a48a002434080b101121a4ca4b9499189209b40fe834d11f102260588089248a0024340806d00e206e414080f105b223e46e1834d04a6108c62481a30d2e0f7a129c00900da00140388459282a37046d78545110603ec12942d9869e09b40c4941508450a060049245016206e474681fd85724bac4ba925f1bad06e6037806d00e252fc7d3826d1b5502c6004806d01120014922806f00e601c46df8d89069e09b46e981b903fa50546d882df05023774058887f11121834088428180de01cc03680710d9a377c22f8dd90a8a255c16c897683fb002403680731b1201c46df834f1ba605b4922806b0a7a37748aa88b305be05ec6e28db1071e247c288892083733624340806f00e601b403886ed273e3e3428786170d8e05ec6d880b110fe3cac44440b180e601b4092812b1b52129c6ed4089801202246c4817f22a902269228009011202c4231819f05724bac20c804903f9022621182b904d64bac869400980120224140408da26209b417e8357070a18f2044c6ed0d261b2404182770d020224046806b00de01cc03886df22aa154c299949920de38dc719828d1c7612e41c281b91c7d0a06004924505be17841b6860d0c2226244b8892322620bd4140436d86da01cc03683db087e1f34972436d80de25c44ad851102210b7e971806f00e625b486c87e5109a183430889a325d6264a16cc60d1d910a0603789132762256a0cfc733084900260c09154800f001c077800882cf346c02cc26d0c85002602c8009000e14340ef86ff06de0db486d82e10ce218e4496808324960ac48624091872a263a02cc0591169023e42e91d90ef90166469800715e6263c004850d0dfe084c03780710d8e089c651834f191d002647d800703be3794003863b058e077c37f806b00de01cc036807111a622d41088281033e1de433382e90fca0d541a98cf902da0acc4b48a5f118613d2003c06b00de01cc02c843b02ce25a424d888f21b21fa47bf800707ee23ec48c81d7197222d4a2e88d305be0b641d7400780b210ec0b388fb00e601bc02c843b02ce25a486c87ed10ca) (q (ReplayFast.packedGroup 6 0x22cc71480830c1207dc34280d90be6168c0ed89d7019106a60e386c90b4a06e42f381a90132177c065824d01aa035c60386ed0d261a0465c81a3019246e41c082f50d0a0cd463241c78a52071a0dcc1b90bce14bc0e3c64527fd06e60dc81a90196035406b8099049a191424385f31f1a0d3c84641b98d2603fc25641a988f253549a041678d921bb43498f4b02ce19149ff855709c217c406441679e961b2402885a507c224d427084dd01923d2c34084e10abe4afc17a84a882c718441e9919d22b630520aec6b3002d0326040815d0192177c3768693180a2cfc2c68bb8819301441ea80810d260524263816311ca090c06483cf205e184c0b78aa9083e45520b1c05102ba0f5404086930292131c440852d0fc608543ca89e314a9057604086930292276c2ef86b307c6280c50f81fe8293005c45341378d6635e2080c4d129c103261ea865d0d7a16aa056c9e709a214b2047c40f03ba1f02028c08100a2110c5f140518d4a04040288931165a176c5ef8689015a02a49fc883b0f2e023c5b982eb04760c3c1ae81e0815b2cb43528ad30152084442580c916e5014602880ad114a25748ed88e516be258a028c051024e29f45c19207167a0bac41e878d28d6078c57140ad8de604dc1bb80ad25b104de352890e821b300c3268ae0820304040108b2d02b62b4c246861504162bba080c15b0a660402064d10d0559022624284ea81032a140408c1f0192304c0448b448193020402340c78476272c10a85fa8163070c07d80910e8231d2048c0fb1c5502062f08c13168a2a140408b45183e02263088f3c81032a1437a8be507aa0d4407d8a09010212cc5c44081950a39dc3c888090bbe337460c407f800e065c06e89171f961cdc39c871f0eaa020416481c680e717cc6b3406b8a6e2412004c07300d6004400489ef0dfa01fc035889103a228fa03fc07f04be01ac511872303fe022450c90df042a20744038742811300244f786fd00e628440358a2303e2281c20989fa80ff01fc044800913de0b8400489ef22ce0d14341829707562652044c07f001227bc8b38345126e0b848e38bdb052e05e40fd407f80d60044039c39500e603dc50c800913de077c286806b14460f6c03f807d031a05940448a07026e3e2ca6e4089801227bc0398d7500d6147c82993c525b901fe0398d75271628641ed80f700d601fc45194e51cba335a03fc06b144618345038a3f1b0e04da039ca19001227bc28681df031605940a4807d00d6288c94f8a07147e01c630683db222e5372037c26d0b32164c0b392ce80d71c8c03889c500d6286400489ef1af6066451389e10d6e47645d3406b80de011c2de800913de18a41cf806b13c101c60ff800913de09840cc817313c20d1411c406b83fe0d141018a1e801301ac5118071143215fc3058009140e1f4c403824480e300245038395142201ac51186bb0e46183420a884f109a1fb423e90bb0bd2176c0de81731c4e2782037c5db02e501ae0048a070d761c8c0358edf04c2097c4e286150d7e1e042ed8a191bd626d2035c17300d6184430a8a1925d62712035c009140e1f4c403806b0e4607fc97593c7143101ae0378a270d1a1c8c0048a070d761afc3c087d31efe17944e28071072a28440ff85e915fe0844a3582cb00d60bbc1768265050501c64e287230012281c3e9880714320f6c236406f8e46002450386bb1b2214cc4f089c5033a26d2004c0092996289a004c431071a01bc4e28723040e0022037ca190d6e1c8c1c68891043601bc180830727ea0ba407b89e100e205d494f8cf919fe385c06382f917dd01c6004872280df18447ad406b8d1a1adc4268b4112e61f94511861709e1008e92d88228013286451189b92759001e0038009107a1aa434487750bb601ac011815a80d7001c004883d02c5008e0038009107a31ca004c009041602c2004c06b001201cc03787e721b202443c6808900462a2c9fa890c80d7002403f80b101221e34044806b1516057403840b180e601bc3f390d901221f2c05881a881231dec04880c902190246105809100e601bc3f390d900121f2c05888c912b6185428581750ffe311495540098012001c0b1c1fd18e6254a086c0090f1a001c43488ba80e3001c26281b880db05c404d4009908e1ecc3e5877b0112001c039806d00e204340b18009091a232430a8285087a1ffc163846f0d6e18244c9400980e601bc3f390d90f1a1dec004820b0192231445d93f5060e336445e41a9811200241c68007091a06a20b1c07300de1f9c86c808900120e340b181a9840e256a0b1d2eb011103260368071050d02260648089107a04363e580b08113058c0868089000d058e064810d000e1abc4bb410d819201cc038930a81133ffc04489a2819304340648d9f131104360648007021a207441f8fff0d52264c3448288821b001c064810d0eea1ae42ed93d11325043603980710b0a18342fa40c98192001c004838d020306f402740c982021dd4064883d1036001c004838d009e01cc03889890b0a0e0465b85f68203001c004838d22ea013a064c00700120e3402786a90d1245d43ba4089800e1ab4263806b0219002600380c902c6002416c82528013001c14081a90192002409380891ffe04044d142818012001c31981630192001c1408fff13250a066bd80088353058c00380090502) (ReplayFast.packedGroup 6 0xa0a0e8c2150c2223da010c0a90bc20114010832a837b11f470841a18d7e1e543ff885f0f321a342be8563270a48241af9141205a209c070861f0c3a0494140410d8bc202a206fc443015101b6041808514ae0bd45f7913100da346a054c1a1008a043405480df008a08dc02341a18152037c1d08117107a16940108be10ffd037e06f804502b602a40d08127098a093400e866d07c20f6c0de834308ea11dc0e98ced079906f6262812707b60d0c0ec8dc6834302a406f8117107e011401086111001037e111804680b301642cc8d1a815302a41ca8045166e037c5f1802108fa20e4082861115b2057c6c940a981be2f8c5f680a9166e0bd401081a115ba00446c88c01008e144402286130436213c91a87ed0cce196c277932d15fd068659b802103424bac0228b6102ed068606f8be317da00845fe80f502b60114600860b0a22213c3f68a1301be42ec5f140a9966e05a40228177042a2df417580a902b6300434780df17c6008423e85f902e609845fe857f0e22200c3a140a982d2011456e861316fa008459b819d015105a607a82bf008d04360de804681bf2cdc0e88add09ce142c0d080450c26086c0ba8b0700220234086802110021f7435f8795008a252408283e120be4b8471a85830b02037c07e81691fb2080a0e8c2ad17fa03d40ad804503a230045d881750a1626fc287860d00421ffc426885f10324bcc5be82f50dd10ab613682ad17621bf466942ad871a081a0e8c94f0dfa0742126c045045b20e4262410d86b608b2046c2fb1b3101d603a8083010a02340b8816d0c7901ae34d86ef055a08dc31486e314de06ec8ed83a5021a142c0ba87bd016a01ac30487b501960632035c50b00d613ea086c0f1055a08dc16c869b074a03c412684c5046e088c34d86ef0c521b8c2878a6f06ba0b5c6e486a9108a20fc3fe810d099615242378609058e33d45668bb70d762e9a086c4d90fa6043216cc2070a650b5645982d8855b0b5415642d9a65e12e216ac3810f3e3142156c0f10d4a0d2456f424da21a093213ac5890b0e1d740ee424d8a3208de078804e844703d415642218bf21af421340f181e208d411b419f81ba0a02078c0f1046d061e0d2823881eb1a0c07a85b725d6367c37792ab030e067c3e48bbb069a141a0c3c5e125d6367c0de80f50bb64a4c11a8341009e05cc2d086830dde16e42db82210446053434d89351166252c1d28423298a12e4041829704ea0d2c32286e482bb0b6452040f5870e178411a83410bb6111c07a815d21920616931829a82bb03d424685e10bb60e540ae80c105aa061445b804705361bbc3238dcb0499061606081730476172c5be84711ab5057607a848d0bc2176c1ca80c105aa011c0418d6b1ede06140c3815d1e1a247449a847881eb0bbc2ed85e1091a05cc2cb824f046a16ec2ca83410b4219cc1ca8047010635ac04286ef0302061c01880f5086e1b8ca6a85390ab90bbe04a829b0c9e16ec2ca85e1046a33a413a42eda4c61cc2141d38525e6115c1af82eb0f661e5438c839107264fd47b880bf03360a0a16fc6150d7d0b667308b0a857f0e5400882ad93d24f5431486ef1c25092608b883d0ffe4d9435d8080822f0ab415f86ad1ffe0b646b9824905be11dc23a9089016a14ac08b42df8d5a0ab47ff82bf1ae6131c37d81d90e05092617a837d04924d3216cc6a90d121ab47ff84cf17f50afe15686ad1ffe4f2a156c6ad037a133c0ad4007800e42120cac00703290a7e0038fd08513001c9a5400b800e002a04bc007012d0a1e0038e18850b001c3824283800e1542140c00713050996003926884a7001c3954247800e1c02122c0072365090e0038fe08473001c7e54203800e1c2a0fec0070e5d07de003872683e3001c39441dd800e1c320b1c0070f0505766948159001104b61ed835081ff0d741d340c9a526111a056c5a50192089c2ef89a9015a1b240ae80c905ce1924693836700a21bb434980ff025a15740678d2c825b192437686930d6615740678da281ff02b4064815d06ce03fc1ff801b025a1acc9788d34825b3d2c2518a6c81ff02b4163815d01921b2402886ed0d2616942638f4b0bbe191c327822705ce0d9c6938f8d27fe15741de80cf1a660ffc4a184b503c20f0c18b860102c6036c40680f70ee21e541838b3f148a3c4c58740ad82ba03242d285df015a2c7c55489a9053e291440682cb0ee20972056c1dd0afa1b2402880c9135207c4309915b10161f84056812d23d6335407f866705d618945c0412d815a03244d481dd03e2184c8ad880d0f2a1694113815d067e4fdc7348b6705962952056c12d098e3d2c19d86c900a203244d481f102ba03fc056842f1356135c53d40ad8d9202b4028412d8192364409641f1819207c40fb81fd0d66080c8f589bc84071b2406489a90a5a01420fec6c9019207dc4d480511e960cec29689bc83ef1b2402884c71e960cec4de84d701fe2b820f8c0c9146207740638ab883c31bb43498681048d07762ef8b3f02ba03245dc8ae5085e29fa0e3c2bf24ad0576349815d0c81059e35992be819303240e380ff02cd071e064815d0acd06a69318590819306a437686930b4a24d490891550aa603244a0814d0aba22cc06cc0830b220362064c6c90b4a484449a81c7013a0e240c980c8838f1b242af85a52422177c37686930aba))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0c601835f008a0984606823b047e132c0ca885a835703d40c941a78326068408681690322013c9758b3c83430094086822d03230644941810c832306440868117107a1b2435b804705861ffa0c9c6c9008e2b8c012810d10721abc5704191804a03d40868169107206445db86af1769064607a810d022e20f435b8c6f004a20e40868c0f180609ac265826d14ae36545ed417d80ae171a0b4c10d02d2049c08b883d01e2153c0404169821a03c4023810d0f8a257408680f10102057c9418c0e82bf00947058994821b2d0c0b48c11139204340a28c0902d2304430884c90921056e30886b720be13fc5c2410d80a205a460886111686043447b8b86821b014435b810d183605a49d68c10821b04340b48c110c2209b4135819914ae2f6c8748bbc821b2d0c0b48c110c222ba410d8145021a2e1c0088d91161a13f2086cb4302d23044574821b0c224fd43ca810d168605a46088ae904364fd43c887cd10120bac0a28c090c220f4c238873f113610e40b98c7918350516012883882770f5401041318bc22eda08fc5e11705046e0d081d282332aa427c8b3c821b503c02840e9842a14b206fc5e1140102be2f08b3c8153084c6c140638c222e1479a91e51ebe1c643328b8c80c31ea43f981fd04ca0154186404585d60d7c34586db01da52f42a1871928a100ee05f819b02c5009601280450152214493186c5021a3fc2012c02101d2011408c8cc9004a331c2018fbb19890096022811919920344031802101be116c662905900763304653804501d20034060825503da048c26380250d0619b433586710d0219bc7d78061111a322425f8145015e363466181bb11fe180c1498cbb009e09e41ea8afa823300840748405080e331c06f8cc480c703a426380450d8a1b04340851300c62232074c0450152034402286c500d2498c7a3803d01d204360a8819081d301143629157199502a6012803b0d82194a012c04524c6011401280a9029603a44b740a9815203a60128571008902a602286c501d1009601086450152331c01283d11989037e0228683201102a60108cc90d0610048e44093880e0082025c40500410116022804b189e037c0af8c4d026a3172025c021020e012c1e88c608097011426386830cd619bc0af84c100963132022cc5d18d2024c34080a918c600847fb8c610802319c2ab84a7189e191463684550076316c15284e5024601140a78c53033e3132054c4a3012719ac33780a9097e131c0548c6b012611bc3418681132e0fb4010810d09be0f846308c5d020a0d1408b92c308190436627868109ca317409181a500a600ec62d8045029e314c62690130e7219146368457001502a663580930d0202a406f8c6909561394631845300ae00ec62d86830d0215ac1f08c5318c2066c1d8864518da002c3dc84ed07f1037e01d8c5b0d02057c62680e729ca4624625829b18aa09f443b8020815331740a181350e79024e62e80df189e024c63484ab18c6015c6338c6b089202a434081431fee31843a587b9068a0c7c1918c5f0076069c12281f1054632ca06fc10700761b0432986830d02265c061c5d10bc5024e335866f098e024c08384be815300ec0614093807602a404980c38186316a054cc8b0152057c64140a981ce02a409a8cc8815300ec3418681231253946648cad05360d2402e8a4e81271b0436284c70ade1a046358c4f01261f543ab80a902be3134289803b026a04c46c640a9989e31748b2813b026a314c626819b0889024e2a084490d0611cc2038fc0808b1a04049403b821a00ec33880a90cd6056c19683a301be046c36286c10d02047c02284b50c9615cc2898c68808b02a4022866d0231056e01d836b0219047e06f80a9008a19b425581198c8e4df206fc0a900760434022866b0ce20cc41cd8fb8815301142eb80df0152048c022866f0e2e265c08686c50d02486c27184e4815300ec0868683064602a41898ca6815300ec19180df0246043402285d325b21a0410582e10c6a02a40f740df821a037c341868105c21f1452740df807608c408682c70d02037c19b8ca71e92317206fc00903fe1dbc08b403b821a01142de82c70d0619b4340803b05ba0b941138fdb0326191c327802102320e6c1d183451b8e047c9be83fd016a037c0d58a4f024e133c47486830d02293c7ff883d02fa1e343ed87e702b506ae64d8a8d190e32a46588ca10896149a0adc6c50d06269c6c7873b0d0629f459e945d15c5047e086839b0ce20aec1a94119808a00843238fdb0d0600ec113866d0cd61a046538ccf149e133c66581190bb2299462e4119821a1a0c01d8227194e0b940c988e9008a0ff42518ccd0d9a24ec661410d821a00ec5d4868106821a0c1138ca7149e2ffc4d3806b07be23a41af8cc2821b2ea433586710d02043415b82b515950436341803b06ce4f7c1138f8705ce31fc8b28dc70042315463384711b1d037e3408119023e0d140d5406180c212ac446404b809640d2054c68306460c9c2538ca7199e330c66686cd11d1011634186810bc5008e01191ce804302a44b380df008a0084153870901510086086815b00422fec0de8bdf008a2ccc5f480a904e203ec5b781c303662eb20ded245015105de28881bc808b02a42ef804481bf177c054404580422de4086804501be2fec59981d102ed074e3ff86bf10be) (ReplayFast.packedGroup 6 0x1f9c78e93a309dd07d629f850f2232362a0f2c1750a1609b410383572516079449d41a18f3e1b9c37281730a1e185c5b2407586ba0d7c52b8b9680b7016c0d08afa80b7264402d8075151633ac0b98295172e0d0450f8a948343532c02286bb0d362d5413b83a50f4601746c88629034238245cb82d7193a2134300817308fa15eca1241579ce234bc74188511fe2034479c84551bda048c0a88e1b033e390a05dcfbb1fe2498c0688f4704ba39c409181571b6600f409f8151017637b425e8e1b1c8653540cb853f10dd07be76a8ecf09d238f20eecd31080634d20ecc31b03b239fc2018e8483b310142038e7c83a3052c03341cb839600820e2cce5008900960128606801f009400741bd804a4aaa0d9c02525290686012882e802700940094195804a0bda0c9c025065d06460128d8082d30094837415f804a1baa098c025211d049e0128aa2823f009454f40eb804a03aa08dc0251e85043601283c08203009432840f1804a19fa040cb07008901de66d81dc80a301440a284c480bb18a44c6405180ba008403b806b01e2133c040883d0fb601441e28acc81e3048c03580f111da2c4c5ab835f099e500c883885b105a211c287819b08ae1ecc80580bf054a0a7c2889119008903c6091806b01e2133c040883d1076211c3ed879702020f1455e41018fb601ac08083c515f9040643682eb0d16394c3d99399260e0d7c42d8aa12016115c152819b017e23d40f840f1899e01ac0408051107903be05f816280a31f6c027820700a101de035805d0042133c0778b5700ba008426780ef1626017401084cf01de01ac040883d0fb601dc1e28aac80ef017401084cf01de2c8c02e8021099e01ac04088470f6620ec78e883d0fb6013c805938527324bcc1638617037e143c64680771eda0112077c06b01de040413b80f10102211c3d9883b0f2e3c7441e878d13ba22143d089eb25e64fd4a5e900b054209540ca410180d603bc34386b7010220f43c688470f6620ec78e80f113ba22143d089c113d64bcc9fa8391105a441c0cd827f059a0b2422b936f053d03c60358081012220f2077c06b173233f450d40e9a53e011206fc0251329023e01285a881034444155405d815e023c09380f1010201745cc40b182ea011202ec02101e2309c78d88450ffa20f43ed878d09aa01741059487272606fc07b929f00a102060408020815f0094953408f8042049c0788b5701033ffc41e87db004a1bf494a80518e26011602285e1011e01445db8051011e298c028808f01022d9c0228b1f018e177c5dc408f8042011405880810bc2023c08f8b3d07a20bac080408f808a005c2f083e100420f4c047822713521acc738408f808a005c2f0802107a602c409182e1203a02bc3088471098e1be40af808f194a202c3e787fd0882521c03e81bf0e6240842bc8188811f00841e980af08e2011400b84c702de023c54040af815e011400b80b1098e02040108b8104520bac07d83d1043902c607480df016207fa074c045010247044ed40df808a178405880210e46153450040b1a3820112057c0ef008902b695f8020810301140d9804500a2298c010808113ce2c7c26880e902610206384804480a3014402280af00a2011405680810d6e177c1958b3e80a3014402280ad010202c4064861100a1032635b811a816301140588709008a0144056808114aa08541ed815a80a305a4058804509c2037c601819100a20d7c36482eb06120e340228a7d0a6a2b8c2ef8021181a0324264823b173a1f5c7548c0f0c2e19d4136877281bf064402880b1008a1fdc287853b14f901460c88309008a02042f08051119a300a028c081008a02c42f08a7d00a2064417580df15c6095c29a922d1819037e02285e114fa0c240dc83e107c6177c1e884711d2e3aaa05ec0250d8d02c605e80df0326068408680b1037a008453d84d101d102c60588b82837b037c05e86b70c22542a0d5c06d0571069e175835f0f1d06864b38044832701140c986f71f11064e2d280bd021a0646058811f008902f6012804501021bb434980ad01be05a405e858d1805037e022896701be04344ed81910161037e0228081015a037a0c8c3db023312040ad410d85d60d7c086811903221e643d6885f22823dc41c8839325e60a8428a8543050232ac06e932883230d7c35b878d0ffe4fd49048191041603e40c98391058e09fc4de82930c1a09b45024193838a070417587af0f561ec43cd8f1d0ffa45047b8938525e620d472b82af0471064690480f927ea00dc43d835f0d1e0bac0228ec70db60e4c28b81f50f5e1e6c8a0800708fe2ac42d3858714021774501411981f6397a086c35f12aa27fc4f180fb0f161e3455b8f1d0f5a4e14979839107260abc0cd8457017e025a058c145021a04640b48021008a1bd42598a01099202c20b4c5e10089046657080f51805043602285e114fa09dc0868af505ea0b0c10882cb1b4e3cd2086cd91004a011413b8f76808b0114040806b02190116012816903421b240868191009e011c41c8045181a3b7c31390cf0b321a7c6c2827309863c42022c0250d9204340c98277008e068441c8c0302321b2408681690322011c0d08bb71706011411f82eb06be33f4265924d15424e64983885b01f2071422b8186832700940d0810d02d2064402781931072069c0d58bb712b2)) (q (ReplayFast.packedGroup 6 0x144009800d05260a6403e82db05c647bc0a2804f01ea007c03c808f008a354404280c306fe427c0b2841500e1030e022898b0cea0f7c1a0834d19e2105c48483b7020a07ba047c08f13160f7c1a681bb1d31023e5f783d7046501e6009800d052647bc1c2899a801b004c0068385070603d4908869b126a0b52036c47100410036009800d01ea014403c801f0c2201b203cc207057501b600f8edf02e615f410593aa809b48d411b400d81ea004c006817519a607ec25d822a801b082c02780f5003e0114006816508fa1fba006c013001a0d640268085036d016e17e8932809b03d417d822a8027004c146826d009e0d3c00680f5003e06340c4850b01ee0c740224013809a01141a7800d0a16004c0c6404d84da03d40108269001a007c027825f009a0a6c03e805a802709b407a834b04d20d3c15e8079028a014471886df0a16228c0418085137e14c400983e10376242c23184670791016e2bf860b082a208c1e983ea809b0a3c115804900b5003602881ad001a01341ef82db05c603d49088935016901360d6800d05b60b8c84480b50702014408d82c706ba051402682f5211209b41258edf191a44c468d81ab0c0a2e440b88673013600fc22c895108c204f40e5404d81ea007c028804f0556182c79a824915e20ab2006c00d00a20d24006806d05363d3414b834f011e068c027837d241e03d400f814702aa250470b818f20520114361804d021211bc08280c28213194c23481ca80db023c90780f500da013c00f8105205d023e0288341001b047407a800d021101662798020801b06b402c80cd011e01449078e5b128219d417a80f502a60444010810507c23b4476984051f5e0034766411180b206b402880d503d2483c088813902a604741628f82823b03d415e89d105261d440bc90b8822303d4084c1050f6d023e90783830d3612e202cc6fb0aaa02f2028c0af0dfa014423782e102221efc1d38235020a023c022801f203a178c0618059009d030e3fd880b0f9e083a028c2e10dfa04440eb83ad0f7e0e9c5fc823507c2023c02881230042194c3d380c30562178c0a781430c4e17440848725227610cc24c871501ba348c1508915030d014611a805105d9030e32980c30395044628984e50abe08d41f081051add02060d98044809f013c040811121820112040c277023e04741418203055609e40b7812704fa0d7c347808104f6213479a902d0da62ce40e98797017e070428a861f1f22058a040c1110101049e088804505ea07d2088c145009e066408f820309ce0abc0b7811102ca049c1ae927a824f0474141811f04060abc13d82ab205a3acc0df80f7024e06242a384932939066608f820304f60474141827d06be1a3c57f404f83320afa00fc04f003d068602781a08013013c0044173809e05ca161c04f149d0afe0278c28820b013c08242bb809e2c3215cc04f19390ad602788d4855f013c99a42ad809e2f52155c04f22410a9e02789808547013c5e3429f809e2ca214ac04f16310a0e0278bd684fb013c5d0427b809e30b213cc04f133d09c60278b7084d7013c5684265809e2c22126c04f171d09260278bd8848b013c618423f809e2e9211bc04f16c508b60278ab2843b013c51d4203809e310a08ec04f011e011408f8c43015e30b499a811c8333047c6cf4127809e047c6168c432242011499a8368823f051402794cb008a30b4008948d01ea007c61483db08fa4c648e241178f120112035c2f501e1013e035804e80e70aec12787f12985013e671804f1d7d01469318f4900e5013e02785db00a1013e17a804f0b32047c35080f108f6051409385db00d6011408b804f0b32066426c869916f5049e0278599023e049c02785990c6d03fe0818188809f01ac6cf814500d60c8459a80110406087402780df0dfa0b84285804501fe2e6461c868b111503fe02786a501fe4cda10ec06b0406045c17a883b1e3a08745d9804519ca142c0ba835d227226fa10ec321022e20f459a8a3d1871080e03585690642309c7ff883d166a1ffa0face31023d06763088d4e833301ac12440e98042128c0e492be80eb138449a9211116606a40dc844e80df0f44010405b91960a5a00fc19900b62f34057801f184a2d5403a8009008a016c5e68c3b04f603ec3a9806f19f501d603a805b179a007c0a280e9002101d602d806f1799016e03a801f80b630a40cc80450d7606740048b55003e542c612401f80b6066402286bb033a00245aa86f119f6007c5f5850f277a2e5a0cec199008a0674612805b186e104c010419d932221aa0ccc08f179a06cc37780759876051403a40e9987630940fa80e9008a0476a44802081d3075c4c8850b253e228c0ba8103023a14c2037ca9516aa26440cc805b172e30ec35b80e90bde0794136863104d64a2c0428751201e01bc232839b13a903a657d8c9d033901d610e8075184a1adc4c881f5045a080c0748c29205908b603a86b715f632744a640e9843a30945aa81bf03ea01d44c88203186e30a43698eb30cb203dc79980e884070bd40f2913100da01140b281a304063e9210ecc25172e07d410e8ec70386286210ecb97024601d461281f510563b1c42f8861037e1e343f3879b16aa4504904917b01ee4394074407586ba0d7c5cb82f506aa05946728045184a07d40888c9d00ea30a2101c7ad0f56) (q (ReplayFast.packedGroup 6 0x1844028800d009a1adc088804f12ea295c0118617020a3b2c426411181ea007c30886b71e5e5372026c0f5003e0134308800d04c2013c2bf8111082a44f40b2804f08fa4422026c04d0223017405880f5003e00341ab835504be09b433e804f00fe1044985404d81ea007c35d8111009e09b4308800d21e625d41ab82e90c5618b40b684d30099044607a801f001a182c12286bb02e615f423e80232a162134004942518a208fa087c35906ae06ec8b6410980de42ec876820e810702c402e8082820b091415180c9049900a6014837a820738b40928e5481ff1164438406b8d4601aa010c40b004103ce207802081e30fbc01040d987e20082067c4010041031e1ec80208187134401040bb88060082047c4c90041011628080448107140c022407f8a0a011203ec41b008901e620e804480eb148402240718912011202fc48b00890176285804480b7120c022403d93320142003c053000d00a62d283788047004c0148617004600344ba4029805200e60a28228805300a40228051053e08dc35b8039079621341ae835f1d9617b414a4029807a013c02d8051053e367c00f82370d6e00e4637802880b708dc01c86590d1a05cc76e802108222c1c1ee8228807b1794011402980522ce201cc0330c22007a019c0131b3d00a642f80288047014414f8013046e00340a2822900660d84022802306ae0d4c0b282f527620a52011c00d00660d84022801300a20a7c0a28229009e03d400f857f046e097c01182950d1e0d7c0bb861b05d24d62011c00d00660d840228013028a08a402780f5003e15fc11b927b02ca008a019c00d028a121402780f5003e15fc3058013046e10446748039078e0efc2878fa71f8e0d541ab927b02e619dc6c282951e221a3c4d9402986ba4e1452b8294802b00a402d85df0e3a3fc427080210dea1784068801300be005403e85e11a960ed400b86f5002600cc54b8a5914ce1a341af84af007a1b4a019c5e11a9600ca01ecf39158900ce37a91cb1e721ac400984510caa413a00ac0130bc200a402d85df0c9e3eec82c8ff11e7e00642708017049e498c0108015006600f411d807500e2017201ec3d111fa3a02019c3d11d59005600985e10dea00a402d85df0c8a193c7dd871d20b23fc479f8019007a138402f8017049e048c01992630042034400a807500f22af45668afd095e08ec1e88f3902a217347578df71b76389472882cf0c3a01fa03cc0211f7601e411d85cd05962ffc1e88e6280f300845cc83d100f21adc30a8b0080eb2e4c57b8c3517921adc1af8d0a802b14fc7dd802900b6177c38e86450c9e41647f88f3f0032138400b824f002a008437a85e101a20f5403a84af1e7212f4295805d1082084c14e8e6b02ae39f203acf3f007a3fc482c8fbb01a201d430892bd101a1dc403cc9a7017501d6091823b018e03049698e951bee3ce40a88aa7059e389468a8e5080bf1c7402f407187aa233a02fcf3f007a498c7f880d10d2a12bc79c8151098212f4241845d021e14f202ecabf155e153457b405b8c9e41640c240298dea12cc7f840138186008434985e100f20e340098145011e0e941f080292422016c19f855f126a053471482d50d0a4b348c4828f07fe4afc322885901e5016e0478029018617849088693074a06e402e93ff2682016c323894101b1017604780c30bc200a43499211074a017c02e81d50a45017e01480c30d26178490883a50106148a02ec08f01861784014801300ba006c0819525031205b403a405d811e030c2f0802924221a4c1d2874f0ebd00a60618693074a004c5df85e100f20e340a286ef044e004431491db062a01743d181bd041249141f980f100be167c1a78029019e182480f8f8700e1033e0618693074a29343da807181fe0452014c0130186051400887a303c21a4c02e91db0c521bbc2f083e1074a2efc0108079071a0cfc0a4852300e2193c014408f811e030c2f0921122aa1bbc370946307024ef40da855f02f606046808f8c818701e41c686ef0d36033c3778145002605cc0088223003e06cc02286bb065501e60a2807901860a7c082826b0022023c1118271003e0f6c19e410580f2030c377869b019f06cc00682d9008a013c23e81a08187051402884da80f301e40f186ef00f206cc02280210026051406183d50a6611f40678105092e2f12082c47d29ee1b2c3ef8bd10aee29aa067c2290d9605ba061c0790dde06cc02285e1004205145e084130a662f2a03cc079011f05141cb40798bc2089c01086930026051403984db00220e9418a87a303062ffc314805d07c2078403c8a6916da2c942a68bc880fb28dc52d8a9114960f5419e40799b3a1acc03c813303b101e669686b303ba34ba038c653019e059a02dc6ef0dc61b9c1c284368053089c55d8ff11a3a510c6968cf703fd004e3cf83710bb61e7c00985df0019004e00991db0bbe0ad400f93ad023d004e01480130c5e1e7c92b81450dde016c3298c070265016e2ef82c3044e34b2014c5df0f3e0e041a040138c5e1bbc7ef89350026176c2ef801f008a1aec01081c711660ae416183d31ebd004e0108145002a00a403d8099014e476c23c91dd008a177c2ed82a7009e007c1f284711df50036038816100e200348f781e5002601c4006829305b60a648f7805100b606ac042844d13160f7c261841680e3) (ReplayFast.packedGroup 6 0x2874023801c807f00cca2382910c9e02b44a18428807b00cc1f08065003600cc01794430c9e191c0b48013015a00f40a8816107f602240568943010a10a201ec0430946250c1ff83c3010618040af88b302da0e72017c251049e02cc603802f1e8200f200dc043006a3fcc01980131fe2003c82d92751ece006400d824f00d2027c04e80a1029e38a41ff803f134e39cc0678e70807f0304021803f0616356421a8156807f3b040678ec280233f9401f822b005e00640508087002203440098133006601d41ff80a3029e0f9c026809b0125028e09e80d902863d9a04dc50d02a5024e1ae8027805e009c00c80a2809b01347798ef5019e3bba026c04d1de202ec776404d8126012c775402b8056009c00c809b04e6180a008c0a1005e01d41ff80331e82072c06580cd009a00643af80d5128a09cc00840d5814200bc03a83ff006603340998013029e04f406c831f0b150136050802f00ea0ffc06b804c819b11dc1f081ca810f00bc050808700ea0ffa043c0d5019a0136a6c81ca80472304011854a800b003c09a800503a2021c026803302ba05d2026c00f026a05c400283f50b6a013209ac045024604d20bbc01300fd04d6007800503a204cc0bb81351a0a02f48bd817f1a2d05de007800503a200cc0bac0291ad905760618d7c802f005c67b4137802e0572004c1370011036e00b80da82e7005c1ef4171802e35c20b4c0171909059e00b8aec82cb005c5284163802e1cb20b0c0170ce9055e2f5800882ab005c5ff41539d2200220a8c01706cd053e00b8ac0829b005c7f64149802e347a0a3c01711b5050e19d8008827b1a5c00441398d2a0022099c6f5001104be00b8bc28257005c5e54127802e299a08fc017113d047600b89248237005c5e04115802e0e2a089c01713d5044600b89ec821f005c5924109802e2902082c0171645040e00b8b2a8203005c53540f5802e2f22079c017161503ae00b8b6a81d3005c19f40e3802e29a206fc6b30011036635a800881a7005c55340c5802e2b3205ac017145902c600b8ace815f005c5e740a79cca4b5473640418b362c4a002c009001e02bc7078cef014e49d409f8de3153a379c0cb9263000a0cec8648dff00ae01046fc82a10c4637c412a871b01b22122020c009218e027c02080d304a217747a040af814e2d6c67740a78012383428e8cef24c602ec70785df1286038a052c00900ba455204cc2f506aa059404c40a386ea121204cd1cf01610256047803881130dd4044408d818604ec079408780121acc007403589c20022007c00923d6003c93a8d5a801f3b44004800f0bc200a2007cd5b0012048c82d8dcd010e395403392751fe601a43258e071da239d404f8eb70256040c01a8ee1028212ac253872106121a5c76c8ee309421ee43b183b108a60fe46a685bd001e0302043c123202901fe004915500120514547805d0d7611f40478ad900fd02060368f9a80ff178454b407d89ba002203dd1550011008e0258b4a802f002400b86b3004501e693a8ff100d23d9c7018e070142006c06783ff1c0901d62ef800880cb487c0044015802a002201ec3ff0159008e00485df0bc2005c37c83e100ea048c03c807b202a073c0ed80e91a5a089c342816905c207ac01e806502f60a5c01180ad057a25ac1ce407b8012048c2f086f9238e0eb4113864b1a5901e60048075024617841f08013002e1be4105807911d201ec1d483ad23e6192c15b82e5004601f46af85111b1e143408092dc80fb128c16280ac80f700242f0801300ea082c03c88e902460f8400b86f903be40540748d8f1abe1444040407980121be403d4075801217841f086f900ea00a403c8e7105fe01ee8e381690e6101e67f98d5480eb4704004407181f608a202fc0b106a901461aa90f30162308c0098373184d013e07d8091025d01360759428808f28842888a0c808b0d940044043a3d20022018c23b0fad007e037808f1ac5007620a8108801b0bac34786da8013004c02380090d76003400e801f0c2604ec1618f5e8047017406f401d801a004c00e821d008e007c13286b70baa08b200ec00d008e0ae2004c0b100260174004807b0132028c05280a7003a020c057890a8013017405e8013009e02bc0118051011a0134004867d00be0d541ac8031057a079a004c05d00e20134046800d008a15642b0818d0316010c0fc808709d600c456080e7115e06540d8800880e319e433d836300fd014602e805100b601fa028c04f015e017405e8013001a01440228561031a010c974810f013e021a028c04f004601c4210402380ba01d4011404f80ba02f4009800d00220144027807d010601fc2358cd080a336141ac83570cf61672027c05d001a0044026808d009e06340c5804309d624240188359022e017c07388af1db606ec03f8009018a17fc07584a5022606c2027c05d009e020c0d78fee809f0034008804f12820174026808d00a2027403c84eb00622b0484f805f0bfe01aa03cc00d0022365c7f3835b012a0d241618d2c80a302d411781ad11c20112027c1cf1df10136038807900fd003600981450019008e02d8044801b03d400f804d009e15fc011805d0162184400683550cfa01fc208913c809b008c05880508047008c026805184da00341ab404d804603d400f804f0c22003420a857f2279008e0b280f5003e)))) (q (q (ReplayFast.packedGroup 6 0x16f42e0804b014e0014723819f1c3d002e01985bd1a6a0084698824f008a02ec00c81311a5d002601385bd0c2e00d4005800d00660074113802f00120bfc01580208013030c004402f85ea00b2004c6170016007400680270b7a0bd401680090b8200ac6a1402d826604e405b810d0ca605441ff402b8056010c21581f2803b00d40998ff10c96194a006c6170016009c2de8a5721ee00742d8400b801618640b786b70066003454984b114710036019800d0c32002c01786b7005900be113803b02dd00b60b7803329e21752006c61902de002c01a811103fe270c019842f142d002e30c816f006a1adc00581ff00662d8450b400b8b7a002c016800d005e1e12016c0350abd0036013800d0b82030c6a1400d801618640b78035004e16f430b80c3064a35e4a928d751221002e000861906ba0074006800a804334ac2e08d30801b00cc0b780350266009c0108227001a00b401dc02715f2030c07d82111be6012469a402d8afa00b2006c111001a285a010c033006a1adc010832b142d00b609d80fb0481008601a80bd0abe030c68385c91a3205ec0bf8224801b0e644e1400b8d6e00cc1958a92800f1eec5ca4001800e000430c816f0c2e00cc0828147061216f43648109026e4b4c01280d2800f0004003800b02d608ec16587af0eda096a005c0330d6e0cac52440078002186430b800706121b240b7803311e2009455640078002186430b80070b4a0c24364816f112e009451440078afa0d7c346823b000e014c02b8efe800f001c11d835f001a0c342be800b05e60bc411d835f0c3a187c34680210b8e204440b88150fb61ecc431839107264bcc167819b050207f4092812903861fd48fe851a8043041c09c802707da12f4260850f00b63b1c95292f3032e0b3c42f886103ee1f9c3b682590e8e085c8c3832909e900362be800700160bcc178823b06be187430f868d0f321e7438c879b100a205443387af05524bcc1c88393059e066c0788285042e031c2d7400b8d1a1adc419879927e1001e2be8139004e0d7c30e861f0d1a11ec333800704764fc4076879d0a1e205424e82a8800f199c1af868d000e0c443ce803b102a01540be400788f604e40138053020e3fec03340018c3a187c34686b705d600042be8007004e04e4005835f009a015411d803b2282041c03380590a1e1eb4419847b097d002e000800b0442001c2d283090c321b2430b8101016a047c012400b8272009c000857d0d6e002c2e0802d10061b72005c57d027615b4405880d0f8e1f843ca930d091e0082003c00127ee184c10d944480030004003803304ee0bac0aa8127060208ec3c8900704b1001e00082eb0d1a1adc02385bf047a00348a080691efe20a49fa821900164a944f181a501ca11fc003400b8002187402380691efe4fd402a800d22821adc175920906be09fc81681971ff223d400540698d1a187c30e800100aa16fc006914106be0bac35b87af10c20e4c1c892f303360b34400827f06021e2c38880e504723e7c23e8096801b0d7c35b800c808f0d7c17586b71ee200363cc879b0f1a1ebc9fa839104fe1ffa000c2eb0612186430e861f0b7a1b2430b8001047601a41af853b27e22adc00687990f3603dc0df819b0f1a1ebc9fa83910416083416382cf006601ac30b80730266194c149801504ce011c0a48d3a80d70b1c57c88c7026607dc13186530e8e0054821802b049e34ec69b834f0ab501a601983090d92047409580c5004b25d487b826d0006058433c867b0ce60a2c012400392fa25d487b826d02e619ec8a94001800200cc093400185d6187c346835f00d2014c00080030116394c6e8879b043e1ebc3ad82d3072101a609c835f05d6187430f868d0d6e00ec7b891410b7e08f42e0810700ce143c02c87ad0f5e1e3441987c306064fd423d80e1006e087c25f8759098e091c1d9802080b30e4c02c839080cf3b1c02c92a480cb048c00d4059832e03ba01dc7190f36219c3d78f97072600ec1c8404d8afa0bac1af868d001a0c3c076819b0f321e743cd878d102a1ebc73b85c70722015c077400f8ae2003a024c1d1001d0026004800e808f036c00740458402003a021c323001d00fe09f800e807b052c00740358286003a017c319001d009e06f800e803b0c7c007401b81d2003e032800e802f04ec573400f80ea010c00d802f008a006c0198043006a04f40078ff3044e251c6ab8d55015a191432780271ac2352400e8d1d08aa02fc15284a70942357c012819b237e07f410280c0801f01140198043006a005c01e82ff1a5a39cc7388ff1019e003a01ec033008600d42af80291aa9005e0228033007a35540568d2d076a193c01394431a3a46fc1498016807b010c01a8ff1001e019c03c806d00e1007600d8339003a01aa017c4ab093e04f417a8192804f010c01a801b04de053200ec01b058246e41f4401b808600d4021801b003a01f401385e70241009e00e81390c9e006c021814100ea064403e84a70066004c07392cd2886339c0ff807f00e2412408b401d8086006c255801b008605040198058803701d400d801d00660f841da8d54803b019400d8033005e04cc01e82270d0a01eca23803f003a02b49388652803b017401991df002601942378c070bce42fc07f8645022a1cd401383bb09d6012400e81c902f60e7200ec1591a52) (q (ReplayFast.packedGroup 5 0x314a2e80258f2a0b7a011c2eb06be00c200ec015003a085430883b8803b004c00e807e804300045588b7e802b051400a8229011e004c03f8033149204ec05280198a22020200ac015003200cc03a8b50802b00e401980150b7a00640098b570d1a00040118035162601041af8020804700640098b57012a059c16880a480434e143eb88610cca173a00cc01300ea00845ae813b004600d439180c300321f7c40486dc8047008c0098021027601d45ae85a5163608ec012880d0ee2096c163807303520f8469e40258042004c03a86dd16b9008e00980210276005455a889525a202a2010c021006a1c8c09d80c30d6e18443314021802a1adc03a802106be1a3c09d806280432c5400ec6b70655005600a80330209005603a810f002a004c08140158afa042409d801501a6184c0b285b3101a1dc440587c71006203c2d282270d1a00042e18f6b0b8a0fb40798231006a1c8c061808d04ba11bc16380271d0249d401140158026005200ccd63014900560818033002a01d40874015820a0424000801501e6073440888050db9005601a8723020a009c09d80c30abe0f846b74011824e0d7c52c400f86be482455b878b0f1a3c743cb87ad270a4bcc8a083910726000422b82a5034a02fc14480611bf61882006c2f500be47fc04c400b83da01da003d5090cbe19848fc400380ea000c000800716a201ec54880f50a7601742888009828a3082003c0030002185c00380091496038c0058a990c160322005c8b10d920092004c0030c22006c091868f00021adc005835f001223cc42688270da640b43cb82a5017e115c0cd81f100c21ce431093ad04aa3dc418682f30215002e00086b7021e3d6c73b40078002000c003800b021e02c473b879110123bda005c00106be0024557861302d6084c4af87ad0f56097c4028f1d1f4205bc25b85ac80130d7c00082eb1cee085429d878b034e3c3c22b879703360a9405f806111561882003ca4b01c628dc30980c880070004001800580ea2e4a001c00100ea1adc52d8b611629000630b85bd0c320004004800300661adc002832b172900164a181330d9202dc30086050ca619ec15981630059000e0198007000a082c00480010c321b2430b800314b9001e01980050012000430c800b000d000e00189a680170014105800900021b244d386170005001600285bd0c320004004800b25261b24019800d172a188c09d80aa801b00cc8ef82270c2e0092005c02700660042002c00500120192002c0090002187430f801b0272009c005803d001e00fc9318015001a00147248e211b6e02e4121400d9bde391470e8db501ba02e40cb8252800b) (ReplayFast.packedGroup 4 0x1f642c385890f2e0a1a003c015000e007400d8013006600440a28021184e070c266804e8043030c00080910ff2217c8d7835d0042195c052402185ea0142008c0330026007450d81451416023c052851100520202006c007003a00540bb8033001a296401a81ff018600cc09380a501221fe40a28657150d003601988a9024e000413b93851f2a217c3c69209006e03e4052827508fa0082003c01d002a001c0bb800d006a004c0198afd143602bc47480fb05960c1c3c8900704b900360038177003a0054019801315fa02bc12b8b98800f007400a868d000200340198127146a001c52c801128ce3e5413f8b38800f00d40ff80c301f600cc6a58006801b00cc0168015004e000400e800d11fa2af4165856506ba009418082e90055009635b8024801b00b400a801d006a00bc1ae803101f60032018c035003a0bfc4e082cb05ea00ae02f8ebd06a500360168015003a00d4017835d0186003418387930fc200aa006c02d002a007401a802f06ba00340a28a32805f000434685650da20b2c42f886113821e3440980fb06060c1c3329352805b009c000868d003a0054016835d006605540758035022603ec95b402d8066007400a8155004e03ac01a811301f60c1c3c987e1018600ae8fe81c4804f000435b801d002a0bac11d8b690066))) (q (ReplayFast.packedGroup 3 0x1e44404819c800700d400a80070002000c0058a91000a0baca338f9504aa2da2005c03500060054003813b001608540ad801480171adc01a80150002296c45682eb001e1a3ca3393851f2a2da407e80f90542217c052800b08fa16042ba400580020012003c1450002001c03a812e800f023c0038001002a01d40718215110e0292000c01d000200cc003c013014a02bc0a2811b00de023c00c4001806605140038035002a003400e80110d1a000401180a517161444367885f0fb6007a008c01d0022004c6134011811e00740038035024600540068013014a2e6421682eb01fa03e400b823b0d2211f435d84950cd2) (q (ReplayFast.packedGroup 1 0x3ec0618005000e0004096809100fe1fe40a28657151100160018015000e000450a80c3009e070c0044003802a000401a8003186a2e7c0bb8e77042a) (ReplayFast.packedGroup 0 0x3300ea004c00a80010006001409d800702322882003c0a5002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35072 : (runProg 6 (evenMask 217) (s35072,get4 s35072 0) p35072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h38 h42 h64 h78 h84 h90 h93 h100 h102 h106 h107 h116 h118 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u46 := (R u62 (R u42 (R u38 Z2365 38) 42) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),Z4877,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R Z5707 u100 100),Z1819,Z1819⟩,⟨(R (R Z2766 u118 118) u125 125),Z7124,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z268 u14 14),Z4022,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1097 u30 30),(R Z5168 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6138,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7542,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4311 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5305,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u125 125),(R Z6756 u4 4),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3317,Z7811,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z687 78),Z4668,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u93 Z1592 93),Z5481,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u57 Z2515 57),(R Z6877 u4 4),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z4897,Z897,Z897⟩,⟨(R Z1920 u102 102),Z5838,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2848 u56 56),Z7211,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4142 u84 84) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z5189 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2219 107),Z6350,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3059 121),(R Z7592 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z540,Z4443,Z540,Z540⟩,⟨Z1374,(R Z5345 u90 90),Z1374,Z1374⟩,⟨Z2429,(R Z6786 u4 4),Z2429,Z2429⟩,Z3375⟩,⟨⟨(R u7 Z720 7),Z4715,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,Z5504,Z1640,Z1640⟩,⟨(R u121 Z2551 121),Z6897,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z938,(R (R Z5075 u84 84) u90 90),Z938,Z938⟩,⟨(R (R u38 Z1950 38) u46 46),Z5868,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2877,Z7402,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z343 7),(R Z4206 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5218,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2239 107),(R Z6494 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3200 126),(R Z7733 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z581,(R Z4494 u100 100),Z581,Z581⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5393 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2459,(R Z6813 u4 4),Z2459,Z2459⟩,Z3433⟩,⟨⟨Z768,Z4778,Z768,Z768⟩,⟨(R u65 Z1700 65),Z5632,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z6977,Z2632,Z2632⟩,Z3653⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3883,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1044 u29 29),(R (R Z5115 u84 84) u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2016 71),(R Z5998 u4 4),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2944 57),(R Z7491 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4282 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1223 120),Z5285,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2278 107),(R Z6733 u4 4),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3257,(R Z7759 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z597,Z4635,Z597,Z597⟩,⟨Z1571,(R Z5414 u90 90),Z1571,Z1571⟩,⟨Z2490,(R (R Z6847 u4 4) u28 28),Z2490,Z2490⟩,Z3500⟩,⟨⟨Z801,Z4811,Z801,Z801⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5683 u100 100),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7031,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,Z4882,Z859,Z859⟩,⟨(R Z1839 u52 52),Z5821,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2771 u125 125),Z7140,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4035,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1102 u30 30),(R Z5173 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2126 121),(R Z6194 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z7549,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z514,(R Z4323 u100 100),Z514,Z514⟩,⟨Z1341,Z5312,Z1341,Z1341⟩,⟨(R u126 Z2377 126),(R Z6761 u4 4),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3322,Z7820,Z3322,Z3322⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4679,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1598,Z5487,Z1598,Z1598⟩,⟨(R u57 Z2522 57),Z6885,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R (R Z5057 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1925 38),Z5843,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 Z2853 120),(R Z7250 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4165 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z5200 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2223 107),Z6366,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7601,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z553,Z4463,Z553,Z553⟩,⟨Z1386,(R Z5350 u90 90),Z1386,Z1386⟩,⟨(R u107 Z2433 107),(R Z6792 u4 4),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3385⟩,⟨⟨(R u71 Z733 71),(R (R Z4752 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1655 u94 94),(R Z5591 u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2579,Z6911,Z2579,Z2579⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,(R (R Z5082 u84 84) u90 90),Z961,Z961⟩,⟨(R u7 Z1986 7),Z5923,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2914 120),Z7407,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4231,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,Z5239,Z1184,Z1184⟩,⟨(R u42 Z2253 42),(R Z6550 u28 28),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3211,(R Z7737 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z585,(R Z4505 u100 100),Z585,Z585⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5398 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6829 u4 4) u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3445⟩,⟨⟨(R Z780 u14 14),(R (R Z4787 u90 90) u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1706,Z5638,Z1706,Z1706⟩,⟨(R u116 Z2640 116),(R Z6993 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3671⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z3903 u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u93 Z1054 93),(R Z5122 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2022 71),(R Z6014 u4 4),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7512 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4286 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5290,Z1235,Z1235⟩,⟨Z2310,(R Z6739 u4 4),Z2310,Z2310⟩,⟨(R Z3261 u125 125),(R Z7765 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),Z4643,(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨Z1578,Z5436,Z1578,Z1578⟩,⟨Z2497,(R Z6853 u4 4),Z2497,Z2497⟩,Z3506⟩,⟨⟨Z809,Z4831,Z809,Z809⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5688 u100 100),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2725,Z7078,Z2725,Z2725⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z875,Z4887,Z875,Z875⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7158,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4044,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,(R Z5178 u84 84),Z1114,Z1114⟩,⟨(R u42 Z2145 42),Z6246,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z3033 57),Z7561,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4346,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1364 u28 28),(R Z5320 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,(R Z6768 u4 4),Z2404,Z2404⟩,⟨Z3327,Z7847,Z3327,Z3327⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4688,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5493,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6889,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z5065 u84 84),Z917,Z917⟩,⟨(R u38 Z1931 38),Z5852,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 Z2857 120),Z7286,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4172 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5204 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2228 107),Z6398,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u116 Z3106 116),Z7629,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z573,(R Z4484 u100 100),Z573,Z573⟩,⟨Z1391,(R (R Z5357 u90 90) u100 100),Z1391,Z1391⟩,⟨(R u107 Z2438 107),(R Z6799 u4 4),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3413⟩,⟨⟨(R u71 Z742 71),(R Z4763 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z5596 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2585 u58 58),Z6940,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R Z968 u84 84),(R (R Z5087 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5966 u4 4),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2924 120),Z7415,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4246,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1203,Z5245,Z1203,Z1203⟩,⟨(R u42 Z2257 42),Z6586,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R Z3233 u64 64),(R Z7743 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z589,(R Z4510 u100 100),Z589,Z589⟩,⟨(R u93 Z1490 93),(R Z5403 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2481,(R Z6835 u4 4),Z2481,Z2481⟩,Z3469⟩,⟨⟨(R u78 Z788 78),(R Z4794 u90 90),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u42 (R u38 Z1723 38) 42),Z5643,(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,⟨(R u116 Z2645 116),(R Z6998 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3978 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1064 93),(R (R Z5132 u84 84) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u38 Z2041 38),Z6038,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z2953 121),(R Z7523 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4292 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),Z5294,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2319 u46 46),(R Z6744 u4 4),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3293 126),Z7777,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4651,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1583 93),Z5441,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2502,(R Z6860 u4 4),Z2502,Z2502⟩,Z3515⟩,⟨⟨(R u1 Z821 1),(R Z4841 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1771,(R Z5693 u100 100),Z1771,Z1771⟩,⟨Z2741,Z7090,Z2741,Z2741⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z881,Z4892,Z881,Z881⟩,⟨Z1909,Z5831,Z1909,Z1909⟩,⟨Z2836,Z7201,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),(R Z4130 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5183 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6271,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R Z7588 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4363,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1369,(R Z5325 u90 90),Z1369,Z1369⟩,⟨Z2417,(R Z6775 u4 4),Z2417,Z2417⟩,Z3339⟩,⟨⟨(R u7 Z713 7),Z4703,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5498,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6893,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,(R Z5069 u84 84),Z924,Z924⟩,⟨(R (R u38 Z1945 38) u46 46),Z5859,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2863,(R Z7343 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z336 7),(R Z4187 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5214,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2235 107),Z6434,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7693 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z577,(R Z4489 u100 100),Z577,Z577⟩,⟨Z1427,(R (R Z5362 u90 90) u100 100),Z1427,Z1427⟩,⟨(R u107 Z2444 107),(R (R Z6808 u4 4) u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3425⟩,⟨⟨(R u71 Z749 71),(R Z4768 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5627,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),(R Z6961 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z5096 u84 84),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u71 Z2007 71),(R Z5982 u4 4),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),Z7456,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z386,(R Z4263 u90 90),Z386,Z386⟩,⟨Z1210,(R Z5253 u100 100),Z1210,Z1210⟩,⟨Z2261,(R Z6724 u4 4),Z2261,Z2261⟩,⟨Z3246,(R Z7749 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z593,Z4625,Z593,Z593⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5408 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2486,(R (R Z6842 u4 4) u28 28),Z2486,Z2486⟩,Z3488⟩,⟨⟨(R u78 Z797 78),(R Z4801 u100 100),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1728,Z5652,Z1728,Z1728⟩,⟨Z2665,Z7022,Z2665,Z2665⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4003 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R (R Z5137 u84 84) u100 100),Z1077,Z1077⟩,⟨(R (R Z2078 u100 100) u102 102),Z6102,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2961 121),Z7534,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4300 u90 90),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u121 Z1277 121),Z5299,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,(R Z6750 u4 4),Z2330,Z2330⟩,⟨(R u126 Z3303 126),Z7791,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4660,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1588,(R Z5449 u100 100),Z1588,Z1588⟩,⟨Z2506,(R Z6865 u4 4),Z2506,Z2506⟩,Z3527⟩,⟨⟨(R u65 Z843 65),(R Z4845 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),(R Z5700 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2757,Z7102,Z2757,Z2757⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3775,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z853 65),Z4878,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,Z5817,Z1820,Z1820⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7129 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z287 78),Z4023,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1098 u30 30),(R Z5170 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6150,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7545,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4319,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5306,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),(R Z6757 u4 4),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3318,Z7812,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z689 78),Z4674,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u93 Z1594 93),Z5482,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2516 57),(R Z6878 u4 4),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,Z4899,Z909,Z909⟩,⟨(R Z1921 u102 102),Z5839,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2849 u56 56),(R Z7217 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4143 u84 84) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R Z5192 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2220 107),Z6354,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7593 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z546,Z4447,Z546,Z546⟩,⟨Z1375,(R Z5346 u90 90),Z1375,Z1375⟩,⟨Z2430,(R Z6788 u4 4),Z2430,Z2430⟩,Z3378⟩,⟨⟨(R u7 Z722 7),Z4719,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5505,Z1649,Z1649⟩,⟨Z2556,Z6898,Z2556,Z2556⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R (R (R Z5076 u84 84) u90 90) u100 100),Z940,Z940⟩,⟨Z1977,Z5871,Z1977,Z1977⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7403,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4222,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z5220,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2240 107),(R Z6534 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3202 126),(R Z7734 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z582,(R Z4495 u100 100),Z582,Z582⟩,⟨(R Z1443 u90 90),(R Z5395 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2461,(R Z6814 u4 4),Z2461,Z2461⟩,Z3434⟩,⟨⟨Z777,Z4780,Z777,Z777⟩,⟨(R u65 Z1701 65),Z5633,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),Z6979,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3654⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3884,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1046,(R Z5119 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z6002 u4 4),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z7493,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4283 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1224 120),Z5286,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2287,(R Z6735 u4 4),Z2287,Z2287⟩,⟨(R Z3258 u125 125),(R Z7760 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z598,Z4636,Z598,Z598⟩,⟨Z1572,(R Z5417 u90 90),Z1572,Z1572⟩,⟨Z2491,(R Z6848 u4 4),Z2491,Z2491⟩,Z3501⟩,⟨⟨Z802,Z4812,Z802,Z802⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5685 u100 100),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7048,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,Z4883,Z864,Z864⟩,⟨(R (R Z1842 u4 4) u52 52),Z5822,(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u62 Z2777 62),Z7146,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z303 7),Z4036,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1103,(R Z5174 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z6214,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z7557,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4338,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1358,(R Z5314 u90 90),Z1358,Z1358⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6763 u4 4),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3323,Z7823,Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4680,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1604,Z5488,Z1604,Z1604⟩,⟨(R u57 Z2524 57),Z6886,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5058 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1927 38),Z5845,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 Z2854 120),(R Z7251 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4166 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5201 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2224 107),Z6371,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7607,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z559,Z4467,Z559,Z559⟩,⟨Z1388,(R Z5351 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2434 107),(R Z6793 u4 4),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3386⟩,⟨⟨(R u71 Z736 71),(R Z4760 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1656 u94 94),(R Z5592 u100 100),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6920,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R (R Z5083 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),(R Z5954 u4 4),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7408,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4235,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1193,Z5240,Z1193,Z1193⟩,⟨(R u42 Z2254 42),(R Z6554 u28 28),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3228,(R Z7738 u28 28),Z3228,Z3228⟩⟩,⟨⟨Z586,(R Z4506 u100 100),Z586,Z586⟩,⟨(R u93 Z1484 93),(R Z5399 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6831 u4 4),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3446⟩,⟨⟨(R Z782 u14 14),(R Z4791 u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1712,Z5639,Z1712,Z1712⟩,⟨(R u116 Z2642 116),(R Z6995 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3672⟩⟩,⟨⟨⟨Z194,(R Z3927 u100 100),Z194,Z194⟩,⟨Z1056,(R Z5123 u84 84),Z1056,Z1056⟩,⟨(R u71 Z2023 71),(R Z6018 u4 4),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2949 121),Z7514,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4287 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z5291,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,(R Z6740 u4 4),Z2313,Z2313⟩,⟨(R Z3263 u125 125),Z7769,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z625 u29 29),Z4644,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1580 93),Z5437,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2498,(R Z6856 u4 4),Z2498,Z2498⟩,Z3509⟩,⟨⟨Z811,Z4832,Z811,Z811⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z5689 u100 100),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨Z2731,(R Z7085 u28 28),Z2731,Z2731⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z877,Z4888,Z877,Z877⟩,⟨(R u38 Z1874 38),Z5827,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u62 Z2790 62),Z7159,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4123 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5179 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u42 Z2151 42),Z6247,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z3045 121),Z7565,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z522,Z4347,Z522,Z522⟩,⟨(R Z1365 u28 28),(R Z5321 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2405,(R (R Z6769 u4 4) u28 28),Z2405,Z2405⟩,Z3331⟩,⟨⟨Z705,Z4691,Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5494,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),Z6890,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3569⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨Z919,(R Z5066 u84 84),Z919,Z919⟩,⟨(R u38 Z1936 38),Z5855,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2859 120),Z7301,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4182 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R Z5206 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2230 107),Z6406,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u116 Z3117 116),(R Z7688 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z574,(R Z4485 u100 100),Z574,Z574⟩,⟨Z1392,(R (R Z5358 u90 90) u100 100),Z1392,Z1392⟩,⟨(R u107 Z2439 107),(R Z6801 u4 4),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3415⟩,⟨⟨(R u71 Z745 71),(R Z4764 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),(R Z5597 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6951,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R (R Z5090 u84 84) u100 100),Z969,Z969⟩,⟨(R u7 Z1995 7),(R Z5970 u4 4),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7434 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4247,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u56 56),(R Z5250 u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u42 Z2258 42),(R Z6713 u4 4),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3234 u64 64),(R Z7744 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z590,(R Z4511 u100 100),Z590,Z590⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5404 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2482,(R (R Z6839 u4 4) u28 28),Z2482,Z2482⟩,Z3470⟩,⟨⟨Z791,(R Z4795 u90 90),Z791,Z791⟩,⟨(R u38 Z1724 38),Z5645,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u116 Z2646 116),Z7003,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3980 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1067 93),(R (R Z5133 u84 84) u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2055 u56 56),(R Z6062 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2955 121),(R Z7524 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4293 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1251 57),Z5296,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2320 u46 46),(R Z6745 u4 4),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3294 126),Z7778,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4654,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1584,(R Z5446 u100 100),Z1584,Z1584⟩,⟨Z2503,(R Z6862 u4 4),Z2503,Z2503⟩,Z3519⟩,⟨⟨(R u1 Z823 1),(R Z4842 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u43 43),(R Z5694 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2743,Z7091,Z2743,Z2743⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z4893,Z882,Z882⟩,⟨Z1911,Z5833,Z1911,Z1911⟩,⟨Z2840,Z7207,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z319 71),(R Z4138 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5185 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6294,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7589 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4364,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1370,(R Z5326 u90 90),Z1370,Z1370⟩,⟨(R Z2423 u43 43),(R Z6776 u4 4),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3341⟩,⟨⟨(R u7 Z714 7),Z4704,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,Z5499,Z1637,Z1637⟩,⟨(R u121 Z2547 121),Z6894,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R Z5071 u84 84),Z926,Z926⟩,⟨(R (R u38 Z1946 38) u46 46),Z5862,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2864,Z7347,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z337 7),(R Z4191 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5215,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2236 107),(R Z6454 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7694 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z578,(R Z4490 u100 100),Z578,Z578⟩,⟨Z1430,(R Z5390 u90 90),Z1430,Z1430⟩,⟨(R u107 Z2446 107),(R Z6809 u4 4),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3427⟩,⟨⟨(R u71 Z751 71),(R Z4772 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5628,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u118 118),Z6963,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z5097 u84 84),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u71 Z2010 71),(R Z5986 u4 4),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),Z7457,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,(R Z4264 u90 90),Z387,Z387⟩,⟨(R u120 Z1212 120),(R Z5254 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2262,(R Z6726 u4 4),Z2262,Z2262⟩,⟨Z3254,(R Z7754 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z594,Z4627,Z594,Z594⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5410 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2487,(R (R Z6843 u4 4) u28 28),Z2487,Z2487⟩,Z3491⟩,⟨⟨(R u78 Z798 78),Z4805,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u42 (R u38 Z1729 38) 42),(R Z5680 u100 100),(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7023,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4017,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5165 u84 84),Z1082,Z1082⟩,⟨Z2083,Z6110,Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z7536,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4307 u90 90),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5301,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2332,(R Z6751 u4 4),Z2332,Z2332⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7803,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z682 78),Z4665,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1589,(R Z5450 u100 100),Z1589,Z1589⟩,⟨Z2507,(R Z6866 u4 4),Z2507,Z2507⟩,Z3528⟩,⟨⟨(R u65 Z845 65),(R Z4847 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1802 107),(R Z5701 u100 100),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2758,Z7103,Z2758,Z2758⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z4879,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,Z5818,Z1823,Z1823⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7130 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z290 78),Z4025,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1100 u30 30),(R Z5171 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6154,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3018,Z7547,Z3018,Z3018⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4321 u100 100),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5308,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2346 u125 125),(R Z6759 u4 4),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3319,Z7814,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z693 78),Z4675,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u93 Z1595 93),Z5484,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2518 57),(R Z6880 u4 4),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4900,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u102 102),Z5841,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2850 u56 56),Z7219,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4160 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z5193 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2221 107),Z6358,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3071,(R Z7594 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z547,Z4448,Z547,Z547⟩,⟨Z1377,(R Z5347 u90 90),Z1377,Z1377⟩,⟨Z2431,(R Z6789 u4 4),Z2431,Z2431⟩,Z3382⟩,⟨⟨(R u7 Z723 7),Z4731,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1653 u94 94),Z5508,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2560,Z6900,Z2560,Z2560⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z942,(R (R Z5080 u84 84) u90 90),Z942,Z942⟩,⟨(R u7 Z1981 7),Z5891,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7404,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4223,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5221,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2241 107),(R Z6538 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3205 126),(R Z7735 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z583,(R Z4498 u100 100),Z583,Z583⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5396 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2463,(R Z6821 u4 4),Z2463,Z2463⟩,Z3439⟩,⟨⟨Z778,Z4782,Z778,Z778⟩,⟨(R u65 Z1703 65),Z5634,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),Z6986,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3885,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1049 u29 29),(R Z5120 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2019 71),(R Z6006 u4 4),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z7496,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4284 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1228 120),Z5287,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z6737 u4 4),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R Z3259 u125 125),(R Z7762 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z599,Z4641,Z599,Z599⟩,⟨(R Z1574 u29 29),(R Z5431 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2493,(R Z6849 u4 4),Z2493,Z2493⟩,Z3503⟩,⟨⟨Z803,(R Z4826 u100 100),Z803,Z803⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5686 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2719,Z7073,Z2719,Z2719⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z4884,Z866,Z866⟩,⟨(R (R Z1843 u4 4) u52 52),Z5823,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7147,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4042,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R Z5176 u84 84),Z1105,Z1105⟩,⟨(R u42 Z2138 42),Z6218,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z3029 57),Z7558,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4339,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1362 u28 28),(R (R Z5315 u90 90) u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6765 u4 4),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3325,Z7834,Z3325,Z3325⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4686,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1606,Z5490,Z1606,Z1606⟩,⟨(R u57 Z2525 57),Z6887,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R Z5060 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1928 38),Z5848,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 Z2855 120),(R Z7252 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4169 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z5202 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2225 107),Z6382,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7608,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4482 u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1389,(R (R Z5355 u90 90) u100 100),Z1389,Z1389⟩,⟨Z2435,(R (R Z6796 u4 4) u28 28),Z2435,Z2435⟩,Z3388⟩,⟨⟨(R u71 Z739 71),(R Z4761 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1658 u94 94),(R Z5593 u100 100),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6926,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R Z5084 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5958 u4 4),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7410,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4237,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,Z5241,Z1196,Z1196⟩,⟨(R u42 Z2255 42),(R Z6558 u28 28),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3231,(R Z7741 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z587,(R Z4507 u100 100),Z587,Z587⟩,⟨(R u93 Z1485 93),(R Z5401 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2479 u64 64),(R Z6832 u4 4),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3447⟩,⟨⟨(R u78 Z785 78),(R Z4792 u90 90),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u42 Z1714 42),Z5641,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u116 Z2643 116),(R Z6996 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3947,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1058 93),(R (R Z5130 u84 84) u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2024,(R Z6026 u4 4),Z2024,Z2024⟩,⟨(R u121 Z2951 121),Z7517,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4289 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z5292,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2316 u46 46),(R Z6741 u4 4),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3291 126),Z7771,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4647,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u93 Z1581 93),Z5438,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2499,(R Z6858 u4 4),Z2499,Z2499⟩,Z3510⟩,⟨⟨(R u1 Z814 1),Z4834,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5691 u100 100),Z1765,Z1765⟩,⟨Z2738,Z7087,Z2738,Z2738⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z879,Z4889,Z879,Z879⟩,⟨(R u38 Z1879 38),Z5828,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7163,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4126 u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1125 u118 118),(R Z5181 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z6255 u28 28),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7580,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4354,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1366 u28 28),(R Z5322 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2409,(R Z6772 u4 4),Z2409,Z2409⟩,Z3333⟩,⟨⟨(R u7 Z707 7),Z4695,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5495,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6891 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z921,(R Z5067 u84 84),Z921,Z921⟩,⟨(R u38 Z1937 38),Z5856,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2860 120),Z7312,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4183 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R Z5207 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2233 107),(R Z6410 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3120,(R Z7691 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z575,(R Z4486 u100 100),Z575,Z575⟩,⟨Z1393,(R (R Z5359 u90 90) u100 100),Z1393,Z1393⟩,⟨(R u107 Z2440 107),(R Z6802 u4 4),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3422⟩,⟨⟨(R u71 Z746 71),(R Z4766 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5625,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2589 116),Z6952,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z5094 u84 84),Z971,Z971⟩,⟨(R u7 Z1996 7),(R Z5974 u4 4),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2938 57),(R Z7448 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4248,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1206 u56 56),(R Z5251 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2259,(R (R Z6721 u4 4) u28 28),Z2259,Z2259⟩,⟨(R Z3235 u64 64),(R Z7745 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z591,Z4621,Z591,Z591⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5406 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2484,(R (R Z6840 u4 4) u28 28),Z2484,Z2484⟩,Z3471⟩,⟨⟨(R u78 Z795 78),(R Z4797 u90 90),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u42 Z1726 42),Z5646,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u116 Z2647 116),Z7010,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3990,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R (R Z5134 u84 84) u100 100),Z1072,Z1072⟩,⟨(R u120 Z2064 120),Z6082,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2956 121),(R Z7526 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R Z4294 u90 90),Z436,Z436⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5297,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2321,(R Z6747 u4 4),Z2321,Z2321⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7787,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4655,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1585,(R Z5447 u100 100),Z1585,Z1585⟩,⟨Z2504,(R Z6863 u4 4),Z2504,Z2504⟩,Z3522⟩,⟨⟨(R u1 Z825 1),(R Z4843 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,(R Z5696 u100 100),Z1788,Z1788⟩,⟨Z2744,(R Z7097 u28 28),Z2744,Z2744⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3805,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z884,Z4894,Z884,Z884⟩,⟨Z1914,Z5834,Z1914,Z1914⟩,⟨Z2842,Z7208,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z320 71),(R Z4139 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R Z5186 u84 84),Z1129,Z1129⟩,⟨(R u107 Z2216 107),(R Z6310 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3057 121),(R Z7590 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4422 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1372,(R (R Z5340 u90 90) u100 100),Z1372,Z1372⟩,⟨(R Z2427 u43 43),(R (R Z6783 u4 4) u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3372⟩,⟨⟨(R u7 Z716 7),Z4707,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,Z5501,Z1638,Z1638⟩,⟨(R u121 Z2548 121),Z6895,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R Z5072 u84 84),Z932,Z932⟩,⟨(R (R u38 Z1948 38) u46 46),Z5864,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2865,(R Z7354 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z338 7),Z4195,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5216,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2237 107),Z6478,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z3181 62),Z7708,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z579,(R Z4491 u100 100),Z579,Z579⟩,⟨Z1439,(R Z5391 u90 90),Z1439,Z1439⟩,⟨Z2451,(R Z6810 u4 4),Z2451,Z2451⟩,Z3428⟩,⟨⟨Z754,Z4776,Z754,Z754⟩,⟨(R u65 Z1695 65),Z5630,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z6972 u28 28),Z2613,Z2613⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5098 u84 84),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u71 Z2012 71),(R (R Z5990 u4 4) u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2942 57),Z7458,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4266 u90 90) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1217 120),(R Z5256 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2274 107),(R Z6731 u4 4),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3255,(R Z7755 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z595,Z4628,Z595,Z595⟩,⟨Z1553,(R Z5411 u90 90),Z1553,Z1553⟩,⟨Z2488,(R (R Z6844 u4 4) u28 28),Z2488,Z2488⟩,Z3495⟩,⟨⟨(R u78 Z799 78),Z4807,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u42 (R u38 Z1730 38) 42),(R Z5681 u100 100),(R u42 (R u38 Z1730 38) 42),(R u42 (R u38 Z1730 38) 42)⟩,⟨(R u116 Z2694 116),Z7024,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3710⟩⟩,⟨⟨⟨Z247,Z4018,Z247,Z247⟩,⟨Z1088,(R Z5166 u84 84),Z1088,Z1088⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6118,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2963 121),Z7539,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u42 Z460 42),(R Z4308 u90 90),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5302,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2336,(R (R Z6754 u4 4) u28 28),Z2336,Z2336⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7804,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4666,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u93 Z1590 93),(R Z5452 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2509 57),(R Z6874 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3530⟩,⟨⟨(R u65 Z847 65),(R Z4848 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1808 107),(R Z5703 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2761,Z7106,Z2761,Z2761⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z4881,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z5819,Z1829,Z1829⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7132 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z296 u102 102),Z4030,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1101 u30 30),(R Z5172 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6178,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3019 57),Z7548,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z493,(R Z4322 u100 100),Z493,Z493⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5309,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u125 125),(R Z6760 u4 4),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3321,Z7818,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z696 78),Z4677,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1597,Z5486,Z1597,Z1597⟩,⟨(R u57 Z2521 57),Z6884,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3822,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4903,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1923,Z5842,Z1923,Z1923⟩,⟨(R u120 Z2852 120),(R Z7249 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4162 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z5195 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2222 107),(R Z6362 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7597,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z550,Z4455,Z550,Z550⟩,⟨Z1384,(R Z5348 u90 90),Z1384,Z1384⟩,⟨(R u107 Z2432 107),(R Z6790 u4 4),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3384⟩,⟨⟨(R u7 Z725 7),(R Z4751 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1654 u94 94),(R Z5590 u100 100),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2567,(R Z6907 u28 28),Z2567,Z2567⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R (R Z5081 u84 84) u90 90),Z943,Z943⟩,⟨(R u7 Z1984 7),Z5899,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7406,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4229,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5235 u100 100),Z1182,Z1182⟩,⟨Z2242,(R Z6542 u28 28),Z2242,Z2242⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R Z7736 u28 28),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z584,(R Z4500 u100 100),Z584,Z584⟩,⟨(R Z1445 u84 84),(R Z5397 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2472,(R Z6824 u4 4),Z2472,Z2472⟩,Z3443⟩,⟨⟨(R Z779 u14 14),Z4783,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1704 65),Z5636,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2637 u52 52),(R Z6992 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3658⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3886,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u93 Z1051 93),(R Z5121 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2021 71),(R Z6010 u4 4),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),Z7498,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4285 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),Z5288,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,(R (R Z6738 u4 4) u28 28),Z2295,Z2295⟩,⟨(R Z3260 u125 125),(R Z7763 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4642,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1577 u29 29),Z5435,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2495,(R Z6852 u4 4),Z2495,Z2495⟩,Z3505⟩,⟨⟨Z804,Z4830,Z804,Z804⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5687 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2722,Z7077,Z2722,Z2722⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z869,Z4885,Z869,Z869⟩,⟨(R (R Z1844 u4 4) u52 52),Z5824,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u62 Z2781 62),Z7153,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4043,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R Z5177 u84 84),Z1108,Z1108⟩,⟨(R u42 Z2140 42),Z6238,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z3031 57),Z7560,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4342,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1363 u28 28),(R Z5319 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,(R Z6766 u4 4),Z2401,Z2401⟩,⟨Z3326,Z7845,Z3326,Z3326⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4687,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1614,Z5492,Z1614,Z1614⟩,⟨Z2530,Z6888,Z2530,Z2530⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5061 u84 84) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1930 38),Z5849,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 Z2856 120),Z7283,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4170 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5203 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2226 107),Z6386,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u116 Z3105 116),Z7611,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4483 u100 100),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1390,(R (R Z5356 u90 90) u100 100),Z1390,Z1390⟩,⟨Z2437,(R Z6798 u4 4),Z2437,Z2437⟩,Z3390⟩,⟨⟨(R u71 Z740 71),(R Z4762 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R Z5594 u100 100),Z1659,Z1659⟩,⟨(R (R Z2584 u52 52) u58 58),Z6934,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3616⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,⟨(R Z967 u84 84),(R (R Z5086 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5962 u4 4),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7413 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4239,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1199,Z5242,Z1199,Z1199⟩,⟨(R u42 Z2256 42),(R Z6566 u28 28),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R Z3232 u64 64),(R Z7742 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z588,(R Z4508 u100 100),Z588,Z588⟩,⟨(R u93 Z1487 93),(R Z5402 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6834 u4 4),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3449⟩,⟨⟨(R u78 Z787 78),(R Z4793 u90 90),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u42 (R u38 Z1717 38) 42),Z5642,(R u42 (R u38 Z1717 38) 42),(R u42 (R u38 Z1717 38) 42)⟩,⟨(R u116 Z2644 116),(R Z6997 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3955,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1060 93),(R (R Z5131 u84 84) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R Z7522 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4291 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),Z5293,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2318 u46 46),(R Z6743 u4 4),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7772,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4650,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u93 Z1582 93),Z5439,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2501,(R Z6859 u4 4),Z2501,Z2501⟩,Z3512⟩,⟨⟨(R u1 Z817 1),Z4836,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,(R Z5692 u100 100),Z1768,Z1768⟩,⟨Z2740,Z7088,Z2740,Z2740⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,Z4890,Z880,Z880⟩,⟨Z1908,Z5830,Z1908,Z1908⟩,⟨Z2825,Z7167,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4128 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5182 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6270,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7581,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z525,Z4356,Z525,Z525⟩,⟨Z1368,(R Z5323 u90 90),Z1368,Z1368⟩,⟨Z2411,(R Z6774 u4 4),Z2411,Z2411⟩,Z3337⟩,⟨⟨(R u7 Z710 7),Z4702,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5497,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2542 121),Z6892,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z922,(R Z5068 u84 84),Z922,Z922⟩,⟨(R u38 Z1943 38),Z5858,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2862,Z7337,Z2862,Z2862⟩⟩,⟨⟨Z334,(R Z4184 u84 84),Z334,Z334⟩,⟨(R u71 Z1163 71),(R Z5210 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2234 107),Z6419,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7692 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z576,(R Z4487 u100 100),Z576,Z576⟩,⟨Z1426,(R (R Z5361 u90 90) u100 100),Z1426,Z1426⟩,⟨Z2441,(R Z6806 u4 4),Z2441,Z2441⟩,Z3424⟩,⟨⟨(R u71 Z748 71),(R Z4767 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5626,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2590 116),Z6955,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5095 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),(R Z5978 u4 4),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z7449 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4254 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u56 56),(R Z5252 u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2260,(R Z6723 u4 4),Z2260,Z2260⟩,⟨Z3244,(R Z7747 u28 28),Z3244,Z3244⟩⟩,⟨⟨Z592,Z4623,Z592,Z592⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5407 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2485,(R (R Z6841 u4 4) u28 28),Z2485,Z2485⟩,Z3472⟩,⟨⟨(R u78 Z796 78),(R Z4798 u90 90),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u42 Z1727 42),Z5648,(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u116 Z2649 116),Z7012,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4002 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z5136 u84 84) u100 100),Z1076,Z1076⟩,⟨(R u120 Z2076 120),Z6086,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2957 121),(R Z7530 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R Z4298 u90 90),Z440,Z440⟩,⟨(R u121 Z1276 121),Z5298,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2323,(R Z6749 u4 4),Z2323,Z2323⟩,⟨(R u126 Z3302 126),Z7788,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4659,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1586,(R Z5448 u100 100),Z1586,Z1586⟩,⟨Z2505,(R Z6864 u4 4),Z2505,Z2505⟩,Z3524⟩,⟨⟨(R u65 Z840 65),(R Z4844 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u43 43),(R Z5697 u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2745,Z7099,Z2745,Z2745⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z887,Z4896,Z887,Z887⟩,⟨(R Z1919 u102 102),Z5837,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2843,Z7210,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z321 71),(R Z4140 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5188 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2217 107),Z6334,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7591 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4439,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1373,(R Z5344 u90 90),Z1373,Z1373⟩,⟨(R u107 Z2428 107),(R Z6785 u4 4),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3373⟩,⟨⟨(R u7 Z719 7),Z4713,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1639,Z5502,Z1639,Z1639⟩,⟨(R u121 Z2550 121),Z6896,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,(R (R Z5073 u84 84) u90 90),Z935,Z935⟩,⟨(R (R u38 Z1949 38) u46 46),Z5865,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z2866,Z7364,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z342 7),Z4203,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5217,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2238 107),Z6490,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7727,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z580,(R Z4492 u100 100),Z580,Z580⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5392 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2454,(R Z6811 u4 4),Z2454,Z2454⟩,Z3430⟩,⟨⟨Z758,Z4777,Z758,Z758⟩,⟨(R u65 Z1698 65),Z5631,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2626,Z6976,Z2626,Z2626⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5101 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2013 71),(R Z5994 u4 4),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2943 57),Z7482,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4267 u90 90) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R Z5257 u100 100),Z1222,Z1222⟩,⟨(R u107 Z2275 107),(R Z6732 u4 4),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3256,(R Z7758 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z596,Z4631,Z596,Z596⟩,⟨Z1560,(R Z5413 u90 90),Z1560,Z1560⟩,⟨Z2489,(R (R Z6845 u4 4) u28 28),Z2489,Z2489⟩,Z3498⟩,⟨⟨(R u78 Z800 78),Z4809,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u42 Z1732 42),(R Z5682 u100 100),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7026,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3712⟩⟩,⟨⟨⟨(R u38 Z263 38),Z4019,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1089,(R Z5167 u84 84),Z1089,Z1089⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6130 u28 28),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7541,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4310 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1296,Z5303,Z1296,Z1296⟩,⟨(R Z2342 u125 125),(R Z6755 u4 4),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3306 126),Z7808,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z685 78),Z4667,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u93 Z1591 93),(R Z5453 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2512 57),(R Z6875 u4 4),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3531⟩,⟨⟨(R u65 Z849 65),Z4876,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u100 100),(R Z5704 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2764,Z7123,Z2764,Z2764⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35072 ok35072)
