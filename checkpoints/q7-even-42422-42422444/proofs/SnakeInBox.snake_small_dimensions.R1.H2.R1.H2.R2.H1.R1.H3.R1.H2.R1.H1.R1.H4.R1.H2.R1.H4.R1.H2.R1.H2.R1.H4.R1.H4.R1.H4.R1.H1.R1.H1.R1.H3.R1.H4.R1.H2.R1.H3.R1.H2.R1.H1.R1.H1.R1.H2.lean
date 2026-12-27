import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s22494 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1026915279752036396) (lf 286725) (lf 286725)) (node (lf 1581121) (lf 1026938369496236116) (lf 1581121) (lf 1581121)) (node (lf 195719848296484) (lf 936830091722489876) (lf 195719848296484) (lf 195719848296484)) (lf 3211615)) (node (node (lf 1302673) (lf 9150548929844295155764) (lf 1302673) (lf 1302673)) (node (lf 12175256455500754599946) (lf 9150639029324633423974) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1076488969238724782) (lf 936859778536783904) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 94567060275244)) (node (node (lf 2214846491) (lf 8855473083357955145782) (lf 2214846491) (lf 2214846491)) (node (lf 5704933395) (lf 138002668584992) (lf 5704933395) (lf 5704933395)) (node (lf 2056427) (lf 7969930297422576746566) (lf 2056427) (lf 2056427)) (lf 1053967666190827620)) (node (node (lf 16040452267) (lf 1035933474257272896) (lf 16040452267) (lf 16040452267)) (node (lf 1126021967331868874) (lf 104463939616776) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277083) (lf 119856968712276))) (node (node (node (lf 1597579) (lf 9150593961442522431532) (lf 1597579) (lf 1597579)) (node (lf 13356277955) (lf 1080989262411497556) (lf 13356277955) (lf 13356277955)) (node (lf 16712081639) (lf 8191237155624174780436) (lf 16712081639) (lf 16712081639)) (lf 3539307)) (node (node (lf 5435957261) (lf 8634112153373526245428) (lf 5435957261) (lf 5435957261)) (node (lf 15906463885) (lf 134703730999304) (lf 15906463885) (lf 15906463885)) (node (lf 974931) (lf 13959299110) (lf 974931) (lf 974931)) (lf 1080962874132037643)) (node (node (lf 3422855203) (lf 119852807815226) (lf 3422855203) (lf 3422855203)) (node (lf 1761367) (lf 138003608223782) (lf 1761367) (lf 1761367)) (lf 25636487262) (lf 1026915283241828396)) (node (node (lf 3691421747) (lf 9150566950839874437184) (lf 3691421747) (lf 3691421747)) (node (lf 123710025195727) (lf 15972810760) (lf 123710025195727) (lf 123710025195727)) (lf 3440941) (lf 1053965468308422752))) (node (node (node (lf 13221666949) (lf 1080962874132086836) (lf 13221666949) (lf 13221666949)) (node (lf 15369543813) (lf 8634112172065223917654) (lf 15369543813) (lf 15369543813)) (node (lf 9224444023324234498250) (lf 13288128534) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3424633)) (node (node (lf 46732801122309) (lf 9150449851752004452406) (lf 46732801122309) (lf 46732801122309)) (node (lf 6375989323) (lf 1130514566540247052) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 111063828348996) (lf 2056371) (lf 2056371)) (lf 136348770959418)) (node (node (lf 10847144912192639614982) (lf 1035945568885194810) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1777753) (lf 16846143582) (lf 1777753) (lf 1777753)) (lf 3350935) (lf 963870386016665654)) (node (node (lf 134153036538034) (lf 117653516222536) (lf 134153036538034) (lf 134153036538034)) (node (lf 53332690018337) (lf 76968364261388) (lf 53332690018337) (lf 53332690018337)) (lf 3408193) (lf 819749695013699628))) (node (node (node (lf 1269899) (lf 1026919677798449204) (lf 1269899) (lf 1269899)) (node (lf 1035945575865442438) (lf 9150666044325327929434) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129856929895) (lf 7969885237237047148570) (lf 62129856929895) (lf 62129856929895)) (lf 123154362793995)) (node (node (lf 1269787) (lf 1116992771199762486) (lf 1269787) (lf 1269787)) (node (lf 62127843434569) (lf 138003608223766) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 936856487383924804) (lf 7986798647) (lf 7986798647)) (lf 1008923973335646294)) (node (node (lf 164929764409380) (lf 1080992560946430010) (lf 164929764409380) (lf 164929764409380)) (node (lf 123159866687640) (lf 1130534361642156102) (lf 123159866687640) (lf 123159866687640)) (lf 3211535) (lf 963875883574804544)) (node (node (lf 172627285393434) (lf 1117012562409111624) (lf 172627285393434) (lf 172627285393434)) (node (lf 6913040483) (lf 111060070252556) (lf 6913040483) (lf 6913040483)) (lf 3244363) (lf 8265006130714777223212)))) (node (node (node (node (lf 548883) (lf 1116987273641623596) (lf 548883) (lf 548883)) (node (lf 21475368992) (lf 1026940568519524436) (lf 21475368992) (lf 21475368992)) (node (lf 1892455) (lf 999880487445233684) (lf 1892455) (lf 1892455)) (lf 3375461)) (node (node (lf 1433739) (lf 8634058110177997701172) (lf 1433739) (lf 1433739)) (node (lf 14698537163) (lf 16441851912) (lf 14698537163) (lf 14698537163)) (node (lf 202317723713616) (lf 13288128548) (lf 202317723713616) (lf 202317723713616)) (lf 1116987273641295883)) (node (node (lf 6375596059) (lf 9150666024534118629430) (lf 6375596059) (lf 6375596059)) (node (lf 14698602707) (lf 2056228) (lf 14698602707) (lf 14698602707)) (lf 2056381) (lf 1053968763756265483)) (node (node (lf 16174669997) (lf 8043744292016778559552) (lf 16174669997) (lf 16174669997)) (node (lf 794715) (lf 12750979080) (lf 794715) (lf 794715)) (lf 3244321) (lf 128653061865556))) (node (node (node (lf 7158066364012550996100) (lf 9150638997438796218412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 13624729795) (lf 1117019159478976596) (lf 13624729795) (lf 13624729795)) (node (lf 1974501) (lf 8191264177221939052564) (lf 1974501) (lf 1974501)) (lf 3408241)) (node (node (lf 1187981) (lf 9150666023434607001652) (lf 1187981) (lf 1187981)) (node (lf 15906414733) (lf 138003608223752) (lf 15906414733) (lf 15906414733)) (node (lf 679987) (lf 972885277557686310) (lf 679987) (lf 679987)) (lf 1116992772475125814)) (node (node (lf 124256760709283) (lf 128649974579258) (lf 124256760709283) (lf 124256760709283)) (node (lf 103367511432038939215151174) (lf 1130514568553513002) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248952545) (lf 864790094702706740)) (node (node (lf 3959840787) (lf 8855446067257749012544) (lf 3959840787) (lf 3959840787)) (node (lf 122610245099727) (lf 114361960628232) (lf 122610245099727) (lf 122610245099727)) (lf 3391797) (lf 1080989265095950436))) (node (node (node (lf 319495) (lf 7896071253637961613364) (lf 319495) (lf 319495)) (node (lf 47834058006599) (lf 8486511200076538052698) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444022773874507946) (lf 14898937878) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3187075)) (node (node (lf 10268876933) (lf 1008906378532159542) (lf 10268876933) (lf 10268876933)) (node (lf 7449862223) (lf 137999044263958) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 130855037943876) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 123154362794056)) (node (node (lf 90067113590792198824411146) (lf 1080983764853276730) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332287348809) (lf 138001998397510) (lf 53332287348809) (lf 53332287348809)) (lf 3178761) (lf 1116992773347541046)) (node (node (lf 30239992635415) (lf 131948912214088) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510223393) (lf 693631310576697356) (lf 6510223393) (lf 6510223393)) (lf 3547567) (lf 864785690750566444))) (node (node (node (lf 9887652990688889487364) (lf 1116991671688036404) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 40136939708425) (lf 8634112177562782056544) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210991) (lf 936842186350477344) (lf 7584210991) (lf 7584210991)) (lf 10201653332)) (node (node (lf 14698111123) (lf 9150548930943806783542) (lf 14698111123) (lf 14698111123)) (node (lf 12396716465226540187664) (lf 16845586458) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130743) (lf 999907981678854214) (lf 16712130743) (lf 16712130743)) (lf 1026940571136852058)) (node (node (lf 12684992683) (lf 963875879145504832) (lf 12684992683) (lf 12684992683)) (node (lf 136354476007576) (lf 1130534361910591562) (lf 136354476007576) (lf 136354476007576)) (lf 3326223) (lf 1080969473886650432)) (node (node (lf 12953559213) (lf 1117015860944044104) (lf 12953559213) (lf 12953559213)) (node (lf 15772459235) (lf 909831587729326092) (lf 15772459235) (lf 15772459235)) (lf 3178833) (lf 8855301941074556616748)))) (node (node (node (node (lf 1138821) (lf 8265123224305089069100) (lf 1138821) (lf 1138821)) (node (lf 1597507) (lf 1117012562409111636) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 12751896596) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539301)) (node (node (lf 1695879) (lf 8486511179185817124916) (lf 1695879) (lf 1695879)) (node (lf 15772377291) (lf 16441982984) (lf 15772377291) (lf 15772377291)) (node (lf 16175194321) (lf 114361960628260) (lf 16175194321) (lf 16175194321)) (lf 98960878764043)) (node (node (lf 14966841503) (lf 981890277923356730) (lf 14966841503) (lf 14966841503)) (node (lf 5973385299) (lf 138000118136870) (lf 5973385299) (lf 5973385299)) (lf 2007277) (lf 1117024657037197323)) (node (node (lf 1417361) (lf 8634040102376557953088) (lf 1417361) (lf 1417361)) (node (lf 1826911) (lf 104465013489672) (lf 1826911) (lf 1826911)) (lf 3211559) (lf 1008923974476496982))) (node (node (node (lf 4630585349) (lf 819754093865517108) (lf 4630585349) (lf 4630585349)) (node (lf 15235375299) (lf 8412697199984778100822) (lf 15235375299) (lf 15235375299)) (node (lf 1925227) (lf 104463939616790) (lf 1925227) (lf 1925227)) (lf 3539313)) (node (node (lf 1812111379) (lf 1026920777309962294) (lf 1812111379) (lf 1812111379)) (node (lf 129755929673868) (lf 137998104821772) (lf 129755929673868) (lf 129755929673868)) (node (lf 2007251) (lf 972881984525893674) (lf 2007251) (lf 2007251)) (lf 117653516009483)) (node (node (lf 55528894341157) (lf 119852807913530) (lf 55528894341157) (lf 55528894341157)) (node (lf 122610110881991) (lf 2056382) (lf 122610110881991) (lf 122610110881991)) (lf 3162371) (lf 981883685014552628)) (node (node (lf 12282388643) (lf 8855464081656258527296) (lf 12282388643) (lf 12282388643)) (node (lf 1008928926708973726) (lf 936856480001851400) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3359031) (lf 1117021360649863274))) (node (node (node (lf 9740205138888510980100) (lf 8486367063997741006900) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 98531217821735768226848774) (lf 8486529214475047567450) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906726061) (lf 130854635290646) (lf 15906726061) (lf 15906726061)) (lf 3383707)) (node (node (lf 10256632915856606773254) (lf 1080963973643829302) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16040730831) (lf 2007062) (lf 16040730831) (lf 16040730831)) (node (lf 991351) (lf 122059079008326) (lf 991351) (lf 991351)) (lf 136348502523976)) (node (node (lf 129204361715875) (lf 1080987063388209210) (lf 129204361715875) (lf 129204361715875)) (node (lf 66526963769429) (lf 138004682752110) (lf 66526963769429) (lf 66526963769429)) (lf 3326217) (lf 119856968712250)) (node (node (lf 11437512780695877238806) (lf 1035945568885194824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 141302345490641) (lf 9395503116) (lf 141302345490641) (lf 141302345490641)) (lf 3211591) (lf 1008900880973905964))) (node (node (node (lf 1155205) (lf 1026919677798547508) (lf 1155205) (lf 1155205)) (node (lf 48933703852101) (lf 9150639026026098540640) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192090831) (lf 13556596768) (lf 132507192090831) (lf 132507192090831)) (lf 125354526933003)) (node (node (lf 12684845197) (lf 8855419040162426601526) (lf 12684845197) (lf 12684845197)) (node (lf 16174948559) (lf 16844636192) (lf 16174948559) (lf 16174948559)) (node (lf 2039929) (lf 999913479236993104) (lf 2039929) (lf 2039929)) (lf 1053962168901124186)) (node (node (lf 1433647) (lf 1035933474257174592) (lf 1433647) (lf 1433647)) (node (lf 6107586635) (lf 9395339272) (lf 6107586635) (lf 6107586635)) (lf 3162391) (lf 119856968712264)) (node (node (lf 1548461) (lf 1117018059967332424) (lf 1548461) (lf 1548461)) (node (lf 15504007363) (lf 9932292116) (lf 15504007363) (lf 15504007363)) (lf 3342673) (lf 1008900880974020652)))) (node (node (node (node (lf 1204359) (lf 8412724198492798189612) (lf 1204359) (lf 1204359)) (node (lf 6644342851) (lf 1080987063388209236) (lf 6644342851) (lf 6644342851)) (node (lf 1108016365720846534) (lf 114359142055956) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359083)) (node (node (lf 7600842271574581133446) (lf 8486529193584326639668) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 14027415749) (lf 2056200) (lf 14027415749) (lf 14027415749)) (node (lf 16175177937) (lf 1556518) (lf 16175177937) (lf 16175177937)) (lf 1026919677798285323)) (node (node (lf 1297089473536073744) (lf 1080969471201902650) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 5973385237) (lf 138002265882662) (lf 5973385237) (lf 5973385237)) (lf 7986864223) (lf 94568201125932)) (node (node (lf 1581201) (lf 8412697187890150195264) (lf 1581201) (lf 1581201)) (node (lf 6376087639) (lf 13556596744) (lf 6376087639) (lf 6376087639)) (lf 3260715) (lf 1117010365533585494))) (node (node (node (lf 2483200005) (lf 864790088797077556) (lf 2483200005) (lf 2483200005)) (node (lf 55531042054213) (lf 9150593984532266614870) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545428901930) (lf 311318) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539315)) (node (node (lf 10403094675) (lf 8265006136212335362102) (lf 10403094675) (lf 10403094675)) (node (lf 5436465223) (lf 138001461116940) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 13960200272) (lf 2023635) (lf 2023635)) (lf 128649974464523)) (node (node (lf 30239724199971) (lf 128649974677562) (lf 30239724199971) (lf 30239724199971)) (node (lf 1108007568621101266) (lf 16845979722) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3260675) (lf 1080962876816883764)) (node (node (lf 169328347856932) (lf 9150620994035402981440) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843297) (lf 972891874627551240) (lf 1843297) (lf 1843297)) (lf 3473723) (lf 810742496564248620))) (node (node (node (lf 221195) (lf 98961684234292) (lf 221195) (lf 221195)) (node (lf 127008023109831) (lf 8855473103149164445786) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941733) (lf 10335076378) (lf 1941733) (lf 1941733)) (lf 3506559)) (node (node (lf 1253524) (lf 1008906378532257846) (lf 1253524) (lf 1253524)) (node (lf 14966972615) (lf 134703462531094) (lf 14966972615) (lf 14966972615)) (node (lf 974951) (lf 122059750096976) (lf 974951) (lf 974951)) (lf 131950455947348)) (node (node (lf 1053936882281627786) (lf 1117018059967332410) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709622509721) (lf 1130514570432561222) (lf 123709622509721) (lf 123709622509721)) (lf 3260685) (lf 131951596798010)) (node (node (lf 16510279858) (lf 1008926169741606984) (lf 16510279858) (lf 16510279858)) (node (lf 140752589668568) (lf 1071933684510359564) (lf 140752589668568) (lf 140752589668568)) (lf 3342663) (lf 864785691287486508))) (node (node (node (lf 385035) (lf 1116991671688134708) (lf 385035) (lf 385035)) (node (lf 12101460473106039095364) (lf 9150621013826612281444) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1080995317913796814) (lf 15972810784) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 136349643530360)) (node (node (lf 12617728140) (lf 8855446061760190873654) (lf 12617728140) (lf 12617728140)) (node (lf 1080987069898670224) (lf 16845881376) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 25233924184) (lf 7674737355146901635140) (lf 25233924184) (lf 25233924184)) (lf 1035951066443415563)) (node (node (lf 1433771) (lf 963875879145603136) (lf 1433771) (lf 1433771)) (node (lf 122610245066955) (lf 180232) (lf 122610245066955) (lf 122610245066955)) (lf 3326231) (lf 128653061865544)) (node (node (lf 105565935550622) (lf 1080992560946430024) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876069) (lf 84672327663636) (lf 1876069) (lf 1876069)) (lf 3359063) (lf 1116987273641525292))))) (node (node (node (node (node (lf 548869) (lf 1035922479140995116) (lf 548869) (lf 548869)) (node (lf 2621505) (lf 1035945568885194836) (lf 2621505) (lf 2621505)) (node (lf 15369789637) (lf 999880487445200916) (lf 15369789637) (lf 15369789637)) (lf 3318163)) (node (node (lf 1433745) (lf 8265123228703135580212) (lf 1433745) (lf 1433745)) (node (lf 12175328513094792527882) (lf 9150666050922397696102) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 1071971067906097184) (lf 1974385) (lf 1974385)) (lf 94567328710700)) (node (node (lf 2214846487) (lf 9150620988537844842550) (lf 2214846487) (lf 2214846487)) (node (lf 6107619411) (lf 138003608223776) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 8191291228506517274698) (lf 2056411) (lf 2056411)) (lf 1080989263955099748)) (node (node (lf 16040583343) (lf 1053947873035190336) (lf 16040583343) (lf 16040583343)) (node (lf 1126021967331868826) (lf 262152) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326235) (lf 123155503644756))) (node (node (node (lf 1335443) (lf 8855464070661142249516) (lf 1335443) (lf 1335443)) (node (lf 13624713411) (lf 1117018059967332436) (lf 13624713411) (lf 13624713411)) (node (lf 1974503) (lf 7674737328758622568468) (lf 1974503) (lf 1974503)) (lf 3285391)) (node (node (lf 2214731785) (lf 9150620987438333214772) (lf 2214731785) (lf 2214731785)) (node (lf 15906513093) (lf 138002265882632) (lf 15906513093) (lf 15906513093)) (node (lf 974899) (lf 14496235558) (lf 974899) (lf 974899)) (lf 1116991671687872523)) (node (node (lf 2886000675) (lf 123151745351738) (lf 2886000675) (lf 2886000675)) (node (lf 52232775720983) (lf 16443064362) (lf 52232775720983) (lf 52232775720983)) (lf 17249018097) (lf 1035922482496585772)) (node (node (lf 3959857203) (lf 8412724209487914467392) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195679) (lf 107764890763272) (lf 123710025195679) (lf 123710025195679)) (lf 3457325) (lf 1117015863091724384))) (node (node (node (lf 1105927) (lf 1116991671687921716) (lf 1105927) (lf 1105927)) (node (lf 125357547602052) (lf 8855473100950141190230) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224444023324234498218) (lf 13556596758) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3449251)) (node (node (lf 1243039678052057092) (lf 100061195862070) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 7449731147) (lf 1130517865075179532) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 114362363281476) (lf 1859795) (lf 1859795)) (lf 1026926274868150279)) (node (node (lf 88859811120685952352403462) (lf 1008926169741606970) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53332287348821) (lf 16443621486) (lf 53332287348821) (lf 53332287348821)) (lf 3449251) (lf 1026920780799967286)) (node (node (lf 1098981675319574676) (lf 119852807913544) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332689952801) (lf 104463000059916) (lf 53332689952801) (lf 53332689952801)) (lf 3440961) (lf 819749695819005996))) (node (node (node (lf 1400971) (lf 1035926877187407924) (lf 1400971) (lf 1400971)) (node (lf 8486466157489704943750) (lf 8634103170363527299168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 311328) (lf 7584211051) (lf 7584211051)) (lf 94568200896523)) (node (node (lf 50031738740763) (lf 8265105215404137693238) (lf 50031738740763) (lf 50031738740763)) (node (lf 62128917192777) (lf 138004682096662) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 972885284402954308) (lf 7986667575) (lf 7986667575)) (lf 1026938371845161046)) (node (node (lf 164929764409356) (lf 1117021358502264890) (lf 164929764409356) (lf 164929764409356)) (node (lf 1117015867454570648) (lf 1130517869235929162) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3244303) (lf 1026926278358106176)) (node (node (lf 172627285327898) (lf 1026943867054456904) (lf 172627285327898) (lf 172627285327898)) (node (lf 7181475939) (lf 118756651761676) (lf 7181475939) (lf 7181475939)) (lf 3260747) (lf 8412580083304722071596)))) (node (node (node (node (lf 548899) (lf 8486466138791496826924) (lf 548899) (lf 548899)) (node (lf 12953575613) (lf 1035947767908483156) (lf 12953575613) (lf 12953575613)) (node (lf 61029808136231) (lf 9932423188) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 1695883) (lf 8855419039062914973748) (lf 1695883) (lf 1695883)) (node (lf 15772278987) (lf 134700509380616) (lf 15772278987) (lf 15772278987)) (node (lf 202317723713616) (lf 13959299108) (lf 202317723713616) (lf 202317723713616)) (lf 98959939239947)) (node (node (lf 6375596055) (lf 105557948629050) (lf 6375596055) (lf 6375596055)) (node (lf 14430134467) (lf 134703328296996) (lf 14430134467) (lf 14430134467)) (lf 2105589) (lf 1117019159478976523)) (node (node (lf 1581231) (lf 8265105220901695832128) (lf 1581231) (lf 1581231)) (node (lf 745557) (lf 311304) (lf 745557) (lf 745557)) (lf 3277089) (lf 131951596798036))) (node (node (node (lf 872488965) (lf 9150666019036560490540) (lf 872488965) (lf 872488965)) (node (lf 14161600707) (lf 1080992560946430036) (lf 14161600707) (lf 14161600707)) (node (lf 2040037) (lf 8191291198819703324692) (lf 2040037) (lf 2040037)) (lf 3441009)) (node (node (lf 14026940557) (lf 100060390441014) (lf 14026940557) (lf 14026940557)) (node (lf 129756332376260) (lf 134706147213320) (lf 129756332376260) (lf 129756332376260)) (node (lf 1666396739890462770) (lf 972891874627551270) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9060286522)) (node (node (lf 29140078338083) (lf 131948912115770) (lf 29140078338083) (lf 29140078338083)) (node (lf 103367511405016791359471638) (lf 1130517867088445482) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17248952513) (lf 98966247637044)) (node (node (lf 12282405043) (lf 9150593972437638709312) (lf 12282405043) (lf 12282405043)) (node (lf 122610245099679) (lf 122058542137352) (lf 122610245099679) (lf 122610245099679)) (lf 3424565) (lf 1117018062114979940))) (node (node (node (lf 581639) (lf 8043645206227906461748) (lf 581639) (lf 581639)) (node (lf 56630687899719) (lf 8634085152666482901082) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177963) (lf 108864402407446) (lf 16175177963) (lf 16175177963)) (lf 3219847)) (node (node (lf 12147957909) (lf 1026920777310076982) (lf 12147957909) (lf 12147957909)) (node (lf 14027448523) (lf 16844587030) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 111063962566726) (lf 2040053) (lf 2040053)) (lf 126452897726536)) (node (node (lf 90068884478223274941366282) (lf 1117012562409111610) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526963769431) (lf 138002266832970) (lf 66526963769431) (lf 66526963769431)) (lf 3211529) (lf 10201137210)) (node (node (lf 65424633159703) (lf 136347495596104) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287299617) (lf 7453178237092054122508) (lf 53332287299617) (lf 53332287299617)) (lf 3178821) (lf 94562832302124))) (node (node (node (lf 1206973497100812292) (lf 963869282075836468) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 48933703852103) (lf 8855473106447699329120) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960551) (lf 1556512) (lf 7449960551) (lf 7449960551)) (lf 117657945825366)) (node (node (lf 981871590588432522) (lf 8265123229802647207990) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12396716473473078771728) (lf 1130512368456482842) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577781975) (lf 1071965575716913222) (lf 16577781975) (lf 16577781975)) (lf 1035947770123173978)) (node (node (lf 11611234445) (lf 981890277923422272) (lf 11611234445) (lf 11611234445)) (node (lf 1794139) (lf 1130525566220091472) (lf 1794139) (lf 1794139)) (lf 3195157) (lf 1116998270905679936)) (node (node (lf 1581245) (lf 1035953265466703944) (lf 1581245) (lf 1581245)) (node (lf 15369789635) (lf 1071961174314958860) (lf 15369789635) (lf 15369789635)) (lf 3211601) (lf 9150449846254446313516)))) (node (node (node (node (lf 1204357) (lf 8486484153190006341676) (lf 1204357) (lf 1204357)) (node (lf 4765294659) (lf 1026943867054456916) (lf 4765294659) (lf 4765294659)) (node (lf 16040911075) (lf 107762072190996) (lf 16040911075) (lf 16040911075)) (lf 3359079)) (node (node (lf 1433759) (lf 8634085131775761973300) (lf 1433759) (lf 1433759)) (node (lf 129207314800843) (lf 134701583253512) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974511) (lf 130854635290660) (lf 1974511) (lf 1974511)) (lf 98961684070411)) (node (node (lf 1297071879269629968) (lf 1008911876090232890) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5704933445) (lf 2007078) (lf 5704933445) (lf 5704933445)) (lf 2007229) (lf 819749700382408748)) (node (node (lf 1974445) (lf 8855401031261475225664) (lf 1974445) (lf 1974445)) (node (lf 53332690034775) (lf 1556488) (lf 53332690034775) (lf 53332690034775)) (lf 3227943) (lf 1026938372986011734))) (node (node (node (lf 1409392645) (lf 8264961099116549947444) (lf 1409392645) (lf 1409392645)) (node (lf 8338874188302428700867) (lf 8486484176279750525014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 262166) (lf 61030076604459) (lf 61030076604459)) (lf 3359091)) (node (node (lf 5570207763) (lf 1116992771199549494) (lf 5570207763) (lf 5570207763)) (node (lf 129756332327052) (lf 137998104838156) (lf 129756332327052) (lf 129756332327052)) (node (lf 2007219) (lf 1071961176328224810) (lf 2007219) (lf 2007219)) (lf 119852807700491)) (node (node (lf 55528357404677) (lf 123151745450042) (lf 55528357404677) (lf 55528357404677)) (node (lf 135804653084887) (lf 16443277380) (lf 135804653084887) (lf 135804653084887)) (lf 3187075) (lf 1008905282778824756)) (node (node (lf 12282388627) (lf 9150611986836148224064) (lf 12282388627) (lf 12282388627)) (node (lf 1008928926708908190) (lf 972885277557686280) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359035) (lf 1117024659184746608))) (node (node (node (lf 9740205138888510980100) (lf 8633941016587685855284) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 98531217821735768159698950) (lf 8855464095949909688410) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177957) (lf 999913472794427414) (lf 16175177957) (lf 16175177957)) (lf 3408255)) (node (node (lf 10256777031044682629126) (lf 1116992771199664182) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13893198023) (lf 16443228182) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 130855172161606) (lf 8121147495) (lf 8121147495)) (lf 117656804573268)) (node (node (lf 783720904639398026) (lf 1117015860944044090) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526426865737) (lf 1103496271069052996) (lf 66526426865737) (lf 66526426865737)) (lf 3178765) (lf 125354526933050)) (node (node (lf 12752183474) (lf 1053959967663112264) (lf 12752183474) (lf 12752183474)) (node (lf 141302345441489) (lf 104463000141836) (lf 141302345441489) (lf 141302345441489)) (lf 3227975) (lf 1053936877918699564))) (node (node (node (lf 1417357) (lf 1035926877187506228) (lf 1417357) (lf 1417357)) (node (lf 44535120437257) (lf 9150666047623862812768) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090799) (lf 13959299104) (lf 132507192090799) (lf 132507192090799)) (lf 126454038847590)) (node (node (lf 12684796045) (lf 9150566945342316298294) (lf 12684796045) (lf 12684796045)) (node (lf 16175079633) (lf 138000118136864) (lf 16175079633) (lf 16175079633)) (node (lf 206716307161176) (lf 1071971073275052112) (lf 206716307161176) (lf 206716307161176)) (lf 1117012562409111563)) (node (node (lf 3154468903) (lf 1053947873035092032) (lf 3154468903) (lf 3154468903)) (node (lf 6107586587) (lf 104462999977992) (lf 6107586587) (lf 6107586587)) (lf 3211543) (lf 123155503644744)) (node (node (lf 106115691372719) (lf 1053968763756265544) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 891794094777614356) (lf 15504007331) (lf 15504007331)) (lf 3162451) (lf 1035922479140896812)))) (node (node (node (node (lf 1335431) (lf 8486511174787770613804) (lf 1335431) (lf 1335431)) (node (lf 5033746499) (lf 1117015860944044116) (lf 5033746499) (lf 5033746499)) (node (lf 16175128805) (lf 130851816718356) (lf 16175128805) (lf 16175128805)) (lf 3391851)) (node (node (lf 1187857) (lf 8634103146174271488052) (lf 1187857) (lf 1187857)) (node (lf 15906513099) (lf 16845881352) (lf 15906513099) (lf 15906513099)) (node (lf 17248952529) (lf 13153894438) (lf 17248952529) (lf 17248952529)) (lf 1035926877187244043)) (node (node (lf 1335331) (lf 1116998268757737530) (lf 1335331) (lf 1335331)) (node (lf 48933972254741) (lf 134704133701670) (lf 48933972254741) (lf 48933972254741)) (lf 210014640652382) (lf 94568201224236)) (node (node (lf 1974465) (lf 8486484164185122619456) (lf 1974465) (lf 1974465)) (node (lf 6376054815) (lf 13959299080) (lf 6376054815) (lf 6376054815)) (lf 3309867) (lf 1026940572009267290))) (node (node (node (lf 4630683653) (lf 98960878813236) (lf 4630683653) (lf 4630683653)) (node (lf 55531042021381) (lf 8486529212276024311894) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630361895557480490) (lf 104465013489686) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3252619)) (node (node (lf 14161240211) (lf 8412580088802280210486) (lf 14161240211) (lf 14161240211)) (node (lf 6376005711) (lf 1103489670241091596) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 14497071192) (lf 2023603) (lf 2023603)) (lf 131948912001035)) (node (node (lf 56628540203047) (lf 131948912214074) (lf 56628540203047) (lf 56628540203047)) (node (lf 1108004270019068102) (lf 16443375696) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3293443) (lf 1116991673835913268)) (node (node (lf 169328347856916) (lf 8855491103254022799424) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510338137) (lf 1071975465952673800) (lf 6510338137) (lf 6510338137)) (lf 3522875) (lf 8264952087519248678956))) (node (node (node (lf 352267) (lf 963869282075738164) (lf 352267) (lf 352267)) (node (lf 963883583311200390) (lf 9150621008329054142554) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676909) (lf 108861986488346) (lf 15906676909) (lf 15906676909)) (lf 3539327)) (node (node (lf 14496768148) (lf 1026920777310175286) (lf 14496768148) (lf 14496768148)) (node (lf 16040714439) (lf 138001997414422) (lf 16040714439) (lf 16040714439)) (node (lf 974935) (lf 130855843250256) (lf 974935) (lf 974935)) (lf 136348502523988)) (node (node (lf 1053937981793255562) (lf 1053968763756265530) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 136903762043033) (lf 1103496271203270726) (lf 136903762043033) (lf 136903762043033)) (lf 3293453) (lf 136349643374650)) (node (node (lf 16510337207) (lf 1035947767908483144) (lf 16510337207) (lf 16510337207)) (node (lf 140752589668560) (lf 9395552268) (lf 140752589668560) (lf 140752589668560)) (lf 3457353) (lf 864785692092792876))) (node (node (node (lf 81605370723245044590002182) (lf 8486466143189543338036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12101460469257547055112) (lf 8855491123045232099428) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1080995317913796782) (lf 108864402407456) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 810742494416699403)) (node (node (lf 103364428988556) (lf 9150593966940080570422) (lf 103364428988556) (lf 103364428988556)) (node (lf 1728595) (lf 134703328296992) (lf 1728595) (lf 1728595)) (node (lf 16712130777) (lf 7969885260326791331908) (lf 16712130777) (lf 16712130777)) (lf 1080987064931844192)) (node (node (lf 1564847) (lf 981890277923520576) (lf 1564847) (lf 1564847)) (node (lf 122610245066907) (lf 12750864392) (lf 122610245066907) (lf 122610245066907)) (lf 3162395) (lf 131951596798024)) (node (node (lf 105565935485086) (lf 1117021358502264904) (lf 105565935485086) (lf 105565935485086)) (node (lf 195719848542276) (lf 7674539170375017906196) (lf 195719848542276) (lf 195719848542276)) (lf 3424599) (lf 963864884029325356))))) (node (node (node (node (node (lf 155659) (lf 1053936877918912556) (lf 155659) (lf 155659)) (node (lf 21475368992) (lf 1080981565829988436) (lf 21475368992) (lf 21475368992)) (node (lf 15906676933) (lf 891794094777729044) (lf 15906676933) (lf 15906676933)) (lf 3342687)) (node (node (lf 1695889) (lf 8412697181293080428596) (lf 1695889) (lf 1695889)) (node (lf 12175328519692063694858) (lf 9150666053121420951658) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 202317723713616) (lf 311332) (lf 202317723713616) (lf 202317723713616)) (lf 963864884028997643)) (node (node (lf 6375612447) (lf 8855491097756464660534) (lf 6375612447) (lf 6375612447)) (node (lf 5839151171) (lf 138004682096672) (lf 5839151171) (lf 5839151171)) (lf 2105595) (lf 1117018059967332359)) (node (node (lf 1433773) (lf 1080969471202066496) (lf 1433773) (lf 1433773)) (node (lf 1126021967331803290) (lf 12750946312) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3178785) (lf 125354526933076))) (node (node (node (lf 1597587) (lf 9150611975841031946284) (lf 1597587) (lf 1597587)) (node (lf 14161584323) (lf 1053968763756265556) (lf 14161584323) (lf 14161584323)) (node (lf 2040039) (lf 7969885233938512265236) (lf 2040039) (lf 2040039)) (lf 3309935)) (node (node (lf 5435957257) (lf 8855491096656953032756) (lf 5435957257) (lf 5435957257)) (node (lf 14027366541) (lf 138003205521416) (lf 14027366541) (lf 14027366541)) (node (lf 811091) (lf 14898937894) (lf 811091) (lf 811091)) (lf 100064618414134)) (node (node (lf 12013887651) (lf 125351037042746) (lf 12013887651) (lf 12013887651)) (node (lf 48934106488855) (lf 16845717546) (lf 48934106488855) (lf 48934106488855)) (lf 17249018081) (lf 1080958478770372652)) (node (node (lf 3557187603) (lf 8486511185782886891584) (lf 3557187603) (lf 3557187603)) (node (lf 123710025162959) (lf 108864402407432) (lf 123710025162959) (lf 123710025162959)) (lf 3522861) (lf 1035953268822163556))) (node (node (node (lf 73735) (lf 864790089333997620) (lf 73735) (lf 73735)) (node (lf 1630279) (lf 9150621006130030886998) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 13959299094) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473785)) (node (node (lf 10268876947) (lf 963870381587365942) (lf 10268876947) (lf 10268876947)) (node (lf 6375989319) (lf 1130525561656688652) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 118760409858116) (lf 1859763) (lf 1859763)) (lf 9060384840)) (node (node (lf 1400875) (lf 1026940568519524410) (lf 1400875) (lf 1400875)) (node (lf 48934106603593) (lf 16846274670) (lf 48934106603593) (lf 48934106603593)) (lf 3482023) (lf 1053942378564239414)) (node (node (lf 134153036538004) (lf 123151745450056) (lf 134153036538004) (lf 134153036538004)) (node (lf 6510288977) (lf 891789696731103244) (lf 6510288977) (lf 6510288977)) (lf 3473729) (lf 8264961094718503436332))) (node (node (node (lf 1663115) (lf 1053941275965325364) (lf 1663115) (lf 1663115)) (node (lf 44535120453701) (lf 8855464099248444571744) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584211047) (lf 12750995488) (lf 7584211047) (lf 7584211047)) (lf 10201022475)) (node (node (lf 10404368998033136959498) (lf 8412679167994082541622) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 53331750363153) (lf 137999044362266) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130791) (lf 1071964476205285444) (lf 16712130791) (lf 16712130791)) (lf 1080981567373705302)) (node (node (lf 1351104630041640972) (lf 1117024657037197370) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 136354006220952) (lf 1130522267282505802) (lf 136354006220952) (lf 136354006220952)) (lf 3260687) (lf 1035933477612863552)) (node (node (lf 1414162721943142426) (lf 1053965465221333064) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 122055186694156) (lf 7181492323) (lf 7181492323)) (lf 3293515) (lf 8486367059599694495788)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855401020266358947884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 17248559295) (lf 1053962166686400596) (lf 17248559295) (lf 17248559295)) (node (lf 13208400242012121219142) (lf 999880487445250068) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424613)) (node (node (lf 1302663) (lf 9150566944242804670516) (lf 1302663) (lf 1302663)) (node (lf 14698504387) (lf 137999044263944) (lf 14698504387) (lf 14698504387)) (node (lf 24696987728) (lf 14496235556) (lf 24696987728) (lf 24696987728)) (lf 98960878764039)) (node (node (lf 12819095707) (lf 105558753935418) (lf 12819095707) (lf 12819095707)) (node (lf 14698569923) (lf 134703462531108) (lf 14698569923) (lf 14698569923)) (lf 2105581) (lf 1117019160754192486)) (node (node (lf 16174817455) (lf 8412679173491640680512) (lf 16174817455) (lf 16174817455)) (node (lf 794709) (lf 118753161691144) (lf 794709) (lf 794709)) (lf 3195173) (lf 136349643374676))) (node (node (node (lf 1409359877) (lf 7084369478396991160372) (lf 1409359877) (lf 1409359877)) (node (lf 15235342531) (lf 1117021358502264916) (lf 15235342531) (lf 15235342531)) (node (lf 2040049) (lf 8191327227616722354196) (lf 2040049) (lf 2040049)) (lf 3457393)) (node (node (lf 1712273) (lf 100061195747382) (lf 1712273) (lf 1712273)) (node (lf 114362766885004) (lf 137998104707084) (lf 114362766885004) (lf 114362766885004)) (node (lf 2023669) (lf 118758665027626) (lf 2023669) (lf 2023669)) (lf 4832313355)) (node (node (lf 55528357404707) (lf 136347495497786) (lf 55528357404707) (lf 55528357404707)) (node (lf 122610110882003) (lf 1130525563669954602) (lf 122610110882003) (lf 122610110882003)) (lf 17248821441) (lf 98966247735348)) (node (node (lf 12148170915) (lf 8486529200181396406336) (lf 12148170915) (lf 12148170915)) (node (lf 1008928926708973774) (lf 130854635290632) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3473717) (lf 1117019161626607718))) (node (node (node (lf 1630343) (lf 8265006135112823734324) (lf 1630343) (lf 1630343)) (node (lf 98530627489893313900199942) (lf 8855446081551400173658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726117) (lf 111063425695766) (lf 15906726117) (lf 15906726117)) (lf 3416479)) (node (node (lf 12147925125) (lf 1035927976699035702) (lf 12147925125) (lf 12147925125)) (node (lf 14027448519) (lf 16844636182) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 114362497499206) (lf 2007269) (lf 2007269)) (lf 128651921014856)) (node (node (lf 129204361732267) (lf 1026943867054456890) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526426882121) (lf 138002669486160) (lf 66526426882121) (lf 66526426882121)) (lf 3227913) (lf 10201235514)) (node (node (lf 1396180759362289702) (lf 1008923970718318664) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 123710025179345) (lf 76968364343308) (lf 123710025179345) (lf 123710025179345)) (lf 3195205) (lf 94563637608492))) (node (node (node (lf 1187981) (lf 981883680853753908) (lf 1187981) (lf 1187981)) (node (lf 44535120453641) (lf 9150621011627589025888) (lf 44535120453641) (lf 44535120453641)) (node (lf 110620845065368920025317422) (lf 13153894432) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 119856969080922)) (node (node (lf 10403094669) (lf 8412697182392592056374) (lf 10403094669) (lf 10403094669)) (node (lf 101553901350691461298454544) (lf 1130514567479771162) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781943) (lf 972888582937837642) (lf 16577781943) (lf 16577781943)) (lf 1035947767908483083)) (node (node (lf 12684992653) (lf 1008911876090298432) (lf 12684992653) (lf 12684992653)) (node (lf 6376087627) (lf 1103512764549021776) (lf 6376087627) (lf 6376087627)) (lf 3227925) (lf 10201235528)) (node (node (lf 12685058221) (lf 1053967664244621384) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 7969885229540465754124) (lf 15369789603) (lf 15369789603)) (lf 3244369) (lf 94563637723180)))) (node (node (node (node (lf 1335429) (lf 8855419034664868462636) (lf 1335429) (lf 1335429)) (node (lf 5033730115) (lf 1035951066443415636) (lf 5033730115) (lf 5033730115)) (node (lf 15504007367) (lf 108861583835156) (lf 15504007367) (lf 15504007367)) (lf 3424615)) (node (node (lf 1695903) (lf 8855446060660679245876) (lf 1695903) (lf 1695903)) (node (lf 129207314768067) (lf 138000118136840) (lf 129207314768067) (lf 129207314768067)) (node (lf 141303419363537) (lf 999913472794427428) (lf 141303419363537) (lf 141303419363537)) (lf 981883680853491723)) (node (node (lf 1297089471455674384) (lf 1026926274868150330) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 5704933397) (lf 2056230) (lf 5704933397) (lf 5704933397)) (lf 1941693) (lf 94568201011244)) (node (node (lf 12953428113) (lf 9150548936441364922432) (lf 12953428113) (lf 12953428113)) (node (lf 6510338139) (lf 13153894408) (lf 6510338139) (lf 6510338139)) (lf 3309863) (lf 1053959970750283862))) (node (node (node (lf 2483134469) (lf 8412535051706494795828) (lf 2483134469) (lf 2483134469)) (node (lf 1613893) (lf 9150566962934502342742) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 12750946326) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391859)) (node (node (lf 1812127763) (lf 864791188845625398) (lf 1812127763) (lf 1812127763)) (node (lf 1695823) (lf 1130496974353940492) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 13154893892) (lf 2056439) (lf 2056439)) (lf 125351036928011)) (node (node (lf 55528894275589) (lf 125351037141050) (lf 55528894275589) (lf 55528894275589)) (node (lf 135804250415303) (lf 16443293766) (lf 135804250415303) (lf 135804250415303)) (lf 3195139) (lf 1026919681288339508)) (node (node (lf 819754100241744018) (lf 8634112159970596012096) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1008928926440472734) (lf 936857579513495560) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391803) (lf 7084360466799689891884))) (node (node (node (lf 1188989885118226438) (lf 8855301945472603127860) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 118211393151171) (lf 9150612001129799385178) (lf 118211393151171) (lf 118211393151171)) (node (lf 1974509) (lf 104463939665946) (lf 1974509) (lf 1974509)) (lf 3441023)) (node (node (lf 10256777044239291965446) (lf 963870381587464246) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14966972619) (lf 16845881366) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 118760812511306) (lf 8121147479) (lf 8121147479)) (lf 123154362794068)) (node (node (lf 8633859947400709554314) (lf 1053967664244621370) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526963769417) (lf 1103500669115629636) (lf 66526963769417) (lf 66526963769417)) (lf 3195149) (lf 126454038577210)) (node (node (lf 135252682399922) (lf 1080981565829988424) (lf 135252682399922) (lf 135252682399922)) (node (lf 1153045214564909264) (lf 891789696731185164) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3260743) (lf 1080958476085575724))) (node (node (node (lf 385041) (lf 1053941275965423668) (lf 385041) (lf 385041)) (node (lf 48933166948361) (lf 8634112179761805312100) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411994831) (lf 14496235552) (lf 131407411994831) (lf 131407411994831)) (lf 128653061865483)) (node (node (lf 10335977612) (lf 8412724203990356328502) (lf 10335977612) (lf 10335977612)) (node (lf 15101206673) (lf 2007072) (lf 15101206673) (lf 15101206673)) (node (lf 25233924214) (lf 999917877283504216) (lf 25233924214) (lf 25233924214)) (lf 1026943869403299936)) (node (node (lf 7449468971) (lf 1080969471201968192) (lf 7449468971) (lf 7449468971)) (node (lf 6107521051) (lf 9932275720) (lf 6107521051) (lf 6107521051)) (lf 3227927) (lf 125354526933064)) (node (node (lf 106115691372703) (lf 1080990361923141704) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442819) (lf 936830091722407956) (lf 15772442819) (lf 15772442819)) (lf 3277139) (lf 1053936877918814252)))) (node (node (node (node (lf 1597575) (lf 8634085127377715462188) (lf 1597575) (lf 1597575)) (node (lf 5570617411) (lf 1035953265466703956) (lf 5570617411) (lf 5570617411)) (node (lf 16711999717) (lf 7305793440084505690132) (lf 16711999717) (lf 16711999717)) (lf 3441003)) (node (node (lf 1140957193) (lf 8855464075059188760628) (lf 1140957193) (lf 1140957193)) (node (lf 14027415693) (lf 134703328296968) (lf 14027415693) (lf 14027415693)) (node (lf 1974481) (lf 13288128550) (lf 1974481) (lf 1974481)) (lf 1053941275965161483)) (node (node (lf 2617548835) (lf 5637734458) (lf 2617548835) (lf 2617548835)) (node (lf 5704818709) (lf 138002668584998) (lf 5704818709) (lf 5704818709)) (lf 25636552814) (lf 963864888458526764)) (node (node (lf 16174817425) (lf 8634058116775067467840) (lf 16174817425) (lf 16174817425)) (node (lf 105784551419033653416149022) (lf 14496235528) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375405) (lf 1053962169773539418))) (node (node (node (lf 4630814725) (lf 98961684119604) (lf 4630814725) (lf 4630814725)) (node (lf 11953868501719538221060) (lf 8855464093750886432854) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407411962027) (lf 1556502) (lf 131407411962027) (lf 131407411962027)) (lf 3375481)) (node (node (lf 1220629) (lf 8633941017687197483062) (lf 1220629) (lf 1220629)) (node (lf 7449747535) (lf 1103490769752735756) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 15973466222) (lf 2056419) (lf 2056419)) (lf 131950724382778)) (node (node (lf 10846928735012479320070) (lf 136347495596090) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1108007568621101254) (lf 16846028880) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3318163) (lf 100065759264822)) (node (node (lf 1387137825643986964) (lf 9150639008433912496192) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510338129) (lf 8191020978444014092300) (lf 6510338129) (lf 6510338129)) (lf 3350935) (lf 8855247897879028072492))) (node (node (node (lf 614411) (lf 981883680853655604) (lf 614411) (lf 614411)) (node (lf 1035941177349128326) (lf 8855491117547673960538) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941677) (lf 114359544709146) (lf 1941677) (lf 1941677)) (lf 10201653259)) (node (node (lf 14496768148) (lf 1035927976699134006) (lf 14496768148) (lf 14496768148)) (node (lf 16040845519) (lf 138002265882646) (lf 16040845519) (lf 16040845519)) (node (lf 974903) (lf 122060286967896) (lf 974903) (lf 974903)) (lf 136347495596043)) (node (node (lf 1417261) (lf 1080990361923141690) (lf 1417261) (lf 1417261)) (node (lf 136904298930329) (lf 1130517868967493702) (lf 136904298930329) (lf 136904298930329)) (lf 3326221) (lf 105563317403712)) (node (node (lf 135252682399922) (lf 1053962166686400584) (lf 135252682399922) (lf 135252682399922)) (node (lf 140752589619408) (lf 12751831052) (lf 140752589619408) (lf 140752589619408)) (lf 3162443) (lf 7896071249239915102252))) (node (node (node (lf 1187979) (lf 8634040095779488186420) (lf 1187979) (lf 1187979)) (node (lf 12101460473106039078920) (lf 9150639028225121796196) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1080995317913600174) (lf 130854635290656) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 819749693805658123)) (node (node (lf 12617678988) (lf 8855464076158700388406) (lf 12617678988) (lf 12617678988)) (node (lf 5839167571) (lf 134703462531104) (lf 5839167571) (lf 5839167571)) (node (lf 17249018073) (lf 7969930296323065118788) (lf 17249018073) (lf 17249018073)) (lf 1117015861950873696)) (node (node (lf 1958063) (lf 1008911876090396736) (lf 1958063) (lf 1958063)) (node (lf 122610245001371) (lf 108856348950536) (lf 122610245001371) (lf 122610245001371)) (lf 3195163) (lf 136349643374664)) (node (node (lf 864796144030826654) (lf 1117024657037197384) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848542244) (lf 8191048004439824875540) (lf 195719848542244) (lf 195719848542244)) (lf 3490135) (lf 981879282807242796))))) (node (node (node (node (node (lf 548875) (lf 1080958476085788716) (lf 548875) (lf 548875)) (node (lf 21475368992) (lf 1117010363385823316) (lf 21475368992) (lf 21475368992)) (node (lf 1099008066820260036) (lf 936830091722522644) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3514795)) (node (node (lf 1302667) (lf 8486484157588052852788) (lf 1302667) (lf 1302667)) (node (lf 99740291233317385788735498) (lf 134699569741832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 24696987758) (lf 1556516) (lf 24696987758) (lf 24696987758)) (lf 1035922479140667403)) (node (node (lf 2080595991) (lf 9150639002936354357302) (lf 2080595991) (lf 2080595991)) (node (lf 102157552558725185994768402) (lf 2007076) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2056429) (lf 1117018059967332363)) (node (node (lf 12953444525) (lf 1116998268757901376) (lf 12953444525) (lf 12953444525)) (node (lf 1126020317460381850) (lf 294920) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211553) (lf 126454038577236))) (node (node (node (lf 1597603) (lf 9150620983040286703660) (lf 1597603) (lf 1597603)) (node (lf 15235326147) (lf 1080990361923141716) (lf 15235326147) (lf 15235326147)) (node (lf 16712081637) (lf 8191246162823429537812) (lf 16712081637) (lf 16712081637)) (lf 3375473)) (node (node (lf 5436088337) (lf 9150639001836842729524) (lf 5436088337) (lf 5436088337)) (node (lf 15906513037) (lf 134705073340424) (lf 15906513037) (lf 15906513037)) (node (lf 811059) (lf 15972810790) (lf 811059) (lf 811059)) (lf 1116992771199516683)) (node (node (lf 15235113123) (lf 126450682888250) (lf 15235113123) (lf 15235113123)) (node (lf 52232641372183) (lf 138001461362730) (lf 52232641372183) (lf 52232641372183)) (lf 17249018049) (lf 1116987275789402156)) (node (node (lf 3959873587) (lf 8634085138372831739968) (lf 3959873587) (lf 3959873587)) (node (lf 123710025162911) (lf 111063425695752) (lf 123710025162911) (lf 123710025162911)) (lf 3375413) (lf 1053967667331678308))) (node (node (node (lf 188423) (lf 864790090139303988) (lf 188423) (lf 188423)) (node (lf 47833655337027) (lf 8412724223781565628506) (lf 47833655337027) (lf 47833655337027)) (node (lf 9224435015574619766954) (lf 14496235542) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3539321)) (node (node (lf 12147925139) (lf 981884780365283382) (lf 12147925139) (lf 12147925139)) (node (lf 7449731143) (lf 138001461182484) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 122058944790596) (lf 1728691) (lf 1728691)) (lf 117656804573256)) (node (node (lf 58827831877675) (lf 1035947767908483130) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882133) (lf 138001864179780) (lf 66526426882133) (lf 66526426882133)) (lf 3383707) (lf 1080963976328511542)) (node (node (lf 1499191) (lf 125351037141064) (lf 1499191) (lf 1499191)) (node (lf 6510288929) (lf 1071933684510277644) (lf 6510288929) (lf 6510288929)) (lf 3522881) (lf 9150404810258172526636))) (node (node (node (lf 1155085) (lf 1080962874132201524) (lf 1155085) (lf 1155085)) (node (lf 48933166964805) (lf 9150612004428334268512) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856897071) (lf 114354578309152) (lf 62129856897071) (lf 62129856897071)) (lf 10201653320)) (node (node (lf 14698143899) (lf 8855401025763917086774) (lf 14698143899) (lf 14698143899)) (node (lf 12396644407632502259728) (lf 1130496975293464602) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130775) (lf 936857586895552582) (lf 16712130775) (lf 16712130775)) (lf 1117010364392734806)) (node (node (lf 164929764360204) (lf 105558754000960) (lf 164929764360204) (lf 164929764360204)) (node (lf 1117015867454570648) (lf 1130525565817438282) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3293455) (lf 1053947876122378304)) (node (node (lf 12953559221) (lf 1080987063388209224) (lf 12953559221) (lf 12953559221)) (node (lf 7181459523) (lf 891817189219811340) (lf 7181459523) (lf 7181459523)) (lf 3342667) (lf 8633941012189639344172)))) (node (node (node (node (lf 1106053) (lf 9150548925446248644652) (lf 1106053) (lf 1106053)) (node (lf 140750441922748) (lf 1080983764853276756) (lf 140750441922748) (lf 140750441922748)) (node (lf 13208400242012121219110) (lf 93468420816916) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381)) (node (node (lf 1433735) (lf 8412724202890844700724) (lf 1433735) (lf 1433735)) (node (lf 15772246211) (lf 16441966600) (lf 15772246211) (lf 15772246211)) (node (lf 17248952559) (lf 108864402407460) (lf 17248952559) (lf 17248952559)) (lf 98965106786356)) (node (node (lf 14966579355) (lf 963875879145439290) (lf 14966579355) (lf 14966579355)) (node (lf 14698569875) (lf 134704133701668) (lf 14698569875) (lf 14698569875)) (lf 2105533) (lf 1117021358502264843)) (node (node (lf 1581229) (lf 8486466149786613104704) (lf 1581229) (lf 1581229)) (node (lf 191321466421332) (lf 11408850952) (lf 191321466421332) (lf 191321466421332)) (lf 3162407) (lf 981902376712224854))) (node (node (node (lf 2483101701) (lf 819754093060210740) (lf 2483101701) (lf 2483101701)) (node (lf 14161633475) (lf 1117024657037197396) (lf 14161633475) (lf 14161633475)) (node (lf 136355549855972) (lf 10334978070) (lf 136355549855972) (lf 136355549855972)) (lf 3482023)) (node (node (lf 1543675923) (lf 1008906378532044854) (lf 1543675923) (lf 1543675923)) (node (lf 129756332376204) (lf 137998104789004) (lf 129756332376204) (lf 129756332376204)) (node (lf 2007267) (lf 130853293113386) (lf 2007267) (lf 2007267)) (lf 5637619723)) (node (node (lf 55528894275619) (lf 117653516222522) (lf 55528894275619) (lf 55528894275619)) (node (lf 119311441748167) (lf 2007230) (lf 119311441748167) (lf 119311441748167)) (lf 1157561459784024256) (lf 963869286505037876)) (node (node (lf 12148170899) (lf 8634103152771341254720) (lf 12148170899) (lf 12148170899)) (node (lf 8265145767599913156766) (lf 891820483057057800) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522869) (lf 1080992563630833770))) (node (node (node (lf 1188959098322862084) (lf 8412580087702768582708) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 98531217785703672605851654) (lf 9150593986731289870426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941739) (lf 122058542137366) (lf 1941739) (lf 1941739)) (lf 3359103)) (node (node (lf 810731505810817156) (lf 1053942375476953142) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 14966989007) (lf 138000118136854) (lf 14966989007) (lf 14966989007)) (node (lf 2007221) (lf 118760544075846) (lf 2007221) (lf 2007221)) (lf 131950455947336)) (node (node (lf 129204227498147) (lf 1053965465221333050) (lf 129204227498147) (lf 129204227498147)) (node (lf 53332287332425) (lf 138003609010270) (lf 53332287332425) (lf 53332287332425)) (lf 3260681) (lf 117657945423930)) (node (node (lf 1396180759362289686) (lf 1026938369496236104) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 141302345490649) (lf 765688905285763084) (lf 141302345490649) (lf 141302345490649)) (lf 3162439) (lf 981879282807029804))) (node (node (node (lf 11611021453) (lf 1008905279020630068) (lf 11611021453) (lf 11611021453)) (node (lf 48933166964745) (lf 8855491120846208843872) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090855) (lf 13288128544) (lf 132507192090855) (lf 132507192090855)) (lf 123155503964256)) (node (node (lf 12684845205) (lf 8486484158687564480566) (lf 12684845205) (lf 12684845205)) (node (lf 15101206735) (lf 1130534358689366042) (lf 15101206735) (lf 15101206735)) (node (lf 16577650871) (lf 972891881472720976) (lf 16577650871) (lf 16577650871)) (lf 1035947770391609434)) (node (node (lf 1062952877763674252) (lf 1026926274868215872) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6376087579) (lf 1130534363252768862) (lf 6376087579) (lf 6376087579)) (lf 3277077) (lf 117657945423944)) (node (node (lf 1548469) (lf 1080989262411497544) (lf 1548469) (lf 1548469)) (node (lf 15772475619) (lf 7969903243938975268876) (lf 15772475619) (lf 15772475619)) (lf 3260753) (lf 963864884029227052)))) (node (node (node (node (lf 1597573) (lf 9150566939844758159404) (lf 1597573) (lf 1597573)) (node (lf 5570601027) (lf 1053965465221333076) (lf 5570601027) (lf 5570601027)) (node (lf 16040911047) (lf 111060607123476) (lf 16040911047) (lf 16040911047)) (lf 3457383)) (node (node (lf 1695919) (lf 9150593965840568942644) (lf 1695919) (lf 1695919)) (node (lf 8634058124478159274122) (lf 2007048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194321) (lf 11408850982) (lf 16175194321) (lf 16175194321)) (lf 1008905281637974068)) (node (node (lf 10625756967207516225552) (lf 1053947873035026490) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973385285) (lf 16845881382) (lf 5973385285) (lf 5973385285)) (lf 1153058959936815292) (lf 864785696656195628)) (node (node (lf 16174817453) (lf 8265123235300205346880) (lf 16174817453) (lf 16174817453)) (node (lf 6510338135) (lf 13288128520) (lf 6510338135) (lf 6510338135)) (lf 3195179) (lf 1080981568514555990))) (node (node (node (lf 4630618117) (lf 9150404814656219037748) (lf 4630618117) (lf 4630618117)) (node (lf 55531042021443) (lf 8486511197877514797142) (lf 55531042021443) (lf 55531042021443)) (node (lf 1630363545429098538) (lf 111055640723478) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424627)) (node (node (lf 5570256915) (lf 8043645207327418089526) (lf 5570256915) (lf 5570256915)) (node (lf 5436465227) (lf 16442818572) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 13289111622) (lf 2023651) (lf 2023651)) (lf 126450682773515)) (node (node (lf 10773348927598900822020) (lf 126450682986554) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 999917878962176198) (lf 16845946950) (lf 999917878962176198) (lf 999917878962176198)) (lf 3227907) (lf 1035926880543096884)) (node (node (lf 1482805) (lf 8855473088855513284672) (lf 1482805) (lf 1482805)) (node (lf 1004422578034032798) (lf 972886377069330440) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440955) (lf 810742495758942252))) (node (node (node (lf 106507) (lf 9150449850652492824628) (lf 106507) (lf 106507)) (node (lf 127008023044291) (lf 8634112174264247173210) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177901) (lf 909811792090497050) (lf 16175177901) (lf 16175177901)) (lf 3473791)) (node (node (lf 84023517546408279781031942) (lf 981884780365381686) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040714443) (lf 138001863180310) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 118761215164496) (lf 8121147447) (lf 8121147447)) (lf 126450682986507)) (node (node (lf 1053937981860438154) (lf 1080989262411497530) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 136904298930391) (lf 1130525565414785092) (lf 136904298930391) (lf 136904298930391)) (lf 3244301) (lf 128653061865530)) (node (node (lf 135252682399922) (lf 1117010363385823304) (lf 135252682399922) (lf 135252682399922)) (node (lf 123709958062288) (lf 936825693675978764) (lf 123709958062288) (lf 123709958062288)) (lf 3293511) (lf 1116987273641410604))) (node (node (node (lf 647185) (lf 1080962874132299828) (lf 647185) (lf 647185)) (node (lf 48933703852041) (lf 8855473108646722584676) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411994799) (lf 14898937888) (lf 131407411994799) (lf 131407411994799)) (lf 136349643497592)) (node (node (lf 12617728148) (lf 8486511180285328752694) (lf 12617728148) (lf 12617728148)) (node (lf 16174948497) (lf 2056224) (lf 16174948497) (lf 16174948497)) (node (lf 206716307161176) (lf 1071975471321563224) (lf 206716307161176) (lf 206716307161176)) (lf 1035951068658057312)) (node (node (lf 7449468967) (lf 1116998268757803072) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 891794094777597960) (lf 52232909840411) (lf 52232909840411)) (lf 3277079) (lf 126454038577224)) (node (node (lf 105565935550638) (lf 1117019159478976584) (lf 105565935550638) (lf 105565935550638)) (node (lf 15772442787) (lf 999880487445118996) (lf 15772442787) (lf 15772442787)) (lf 3391829) (lf 1080958476085690412)))) (node (node (node (node (lf 1335435) (lf 8855446056262632734764) (lf 1335435) (lf 1335435)) (node (lf 6644359235) (lf 1053967664244621396) (lf 6644359235) (lf 6644359235)) (node (lf 1892581) (lf 7969876226739257507860) (lf 1892581) (lf 1892581)) (lf 3457387)) (node (node (lf 2214731789) (lf 9150611980239078457396) (lf 2214731789) (lf 2214731789)) (node (lf 13624713357) (lf 134703462531080) (lf 13624713357) (lf 13624713357)) (node (lf 974947) (lf 13556596774) (lf 974947) (lf 974947)) (lf 1080962874132037639)) (node (node (lf 2885984291) (lf 117653516124218) (lf 2885984291) (lf 2885984291)) (node (lf 12544182333624451366932) (lf 138003205521446) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 25636552798) (lf 981879286968041516)) (node (node (lf 1080969475363537040) (lf 8855419045659984740416) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 123710025195735) (lf 14898937864) (lf 123710025195735) (lf 123710025195735)) (lf 3391789) (lf 1117012564556841050))) (node (node (node (lf 13221601413) (lf 1008905279020417076) (lf 13221601413) (lf 13221601413)) (node (lf 15369543875) (lf 9150611998930776129622) (lf 15369543875) (lf 15369543875)) (node (lf 131407411765419) (lf 13153894422) (lf 131407411765419) (lf 131407411765419)) (lf 3408249)) (node (node (lf 46732801122323) (lf 8855301946572114755638) (lf 46732801122323) (lf 46732801122323)) (node (lf 5302214727) (lf 1130512367516958732) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 108864805060676) (lf 2056403) (lf 2056403)) (lf 136347495383051)) (node (node (lf 10847144907794593103878) (lf 1008923970718318650) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1108007568553951430) (lf 16443441240) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326211) (lf 100065759363126)) (node (node (lf 169328347742228) (lf 9150666030031676768320) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338081) (lf 76967961608204) (lf 6510338081) (lf 6510338081)) (lf 3375425) (lf 9150395803058917769260))) (node (node (node (lf 1155211) (lf 1008905279020531764) (lf 1155211) (lf 1155211)) (node (lf 1035945575395639430) (lf 9150639022727563657306) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 999903581216423962) (lf 1957999) (lf 1957999)) (lf 117656804573195)) (node (node (lf 1769625) (lf 1080963973643927606) (lf 1769625) (lf 1769625)) (node (lf 1712209) (lf 138002668584982) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 891820491110137924) (lf 7986798679) (lf 7986798679)) (lf 981902375571374166)) (node (node (lf 24741897609229) (lf 1117019159478976570) (lf 24741897609229) (lf 24741897609229)) (node (lf 136354476007638) (lf 1130525565549002822) (lf 136354476007638) (lf 136354476007638)) (lf 3162383) (lf 105563317502016)) (node (node (lf 172627285393450) (lf 1080983764853276744) (lf 172627285393450) (lf 172627285393450)) (node (lf 1859683) (lf 108861046964236) (lf 1859683) (lf 1859683)) (lf 3195211) (lf 8043645201829859950636))) (node (node (node (lf 1187975) (lf 8855401024664405458996) (lf 1187975) (lf 1187975)) (node (lf 1663051) (lf 9150666049822886068324) (lf 1663051) (lf 1663051)) (node (lf 1080995317645164718) (lf 936857579513495584) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 94561892663307)) (node (node (lf 1302559) (lf 9150611981338590085174) (lf 1302559) (lf 1302559)) (node (lf 6107603027) (lf 138002265882656) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284696) (lf 8781623064364780814404) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 1035953265466703883)) (node (node (lf 12819226795) (lf 1026926274868314176) (lf 12819226795) (lf 12819226795)) (node (lf 120410684874907) (lf 10334978056) (lf 120410684874907) (lf 120410684874907)) (lf 3244315) (lf 117657945423956)) (node (node (lf 105015575691422) (lf 1008923970718318676) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603336999258325028) (lf 891794094777696276) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178845) (lf 1008900880974118956))))))
set_option maxRecDepth 524288 in
private def p22494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5dc08d81c7027a1654301856700f62ba60808b0295b72b6c5804ae3838e07fa56dc0650a06140416580ad15c60a5a561c06500f2140404d809d014a2b6c0ad801b01320b2c6e68ac295c301e4281850106de0dd40328d3305ae0a5c5af821104462d5c1348ae916d605f403282d70a06140414b801d15c211f2574cae905720294280847d0902120c20482e91a4a2d021bac36f06ea2d9a584c2b7008a086c5844b41808a2c26136824e95c301945704ae983062d3a571c01d01312b8617b809895bf018c280818102b6009c28182d7052d2b762048aca958b2b1414e8b6a95b72cb455a8b2b06ee0a74594428588660a1256bc5030a022d82567c04501a50a1e2198286959b15342f64ac98abe01ea563cd3316912ab65a88177162d15f66cc8b6680f33754574807901fe024c04380450a022b245668ae100b22d04563857d159e056c0138ad715c605dc56d8acb013a2ab256dc095011a1024205825d15b52b5e5748087012a1404049857d159e2c240ab4acb9ae604fa2becae91baa2b845638acd168201e4564805901fe025404980450a0205cc2be8ae3090211f4204813f0b2a180c2b3807b014a125c56f457d95d22b340b98dd515c22b1c03c8ac900b203fc0228ad715ba0ddc2198acb014601ec2b0864b0afa177c143800901c92b5e03c8ac900b203fc04a8087008a140c2808d33052e2b6c108822308162b5c134824f0ba618ec2b1807b01462b2a6eacae902222b525a0c093010e140408d812302b62b3a574cae915ed18d6326863509552c260c9847c95d32cc458a8111014601e407f8095011a01145748b4100b202d4584802f023a36842a486490a6215c400680d304220c84193825b166d36860228da080ab011402a4dd386420ee41d64dd1805601a203cc10d00f22c5a6e7c069156536ce2198b2696bb0e4c08a407980f2043456a4aad9b9a2ab2563c5030a020b041628add1a662b6a03cc10d012601146d98af90146013c2a4854b0c92192c2af85710aaa2b1c03c8173164e36dc6e68ab982ba01a455c4ac7821a2be4051810f169e03fc02285030a022d7456380af01a60c9c5a48d3316960174160807a96bb043457c80a3021e2d3c07f804501da2ae402b807b05820aec1628b5d1695166e301859a8bb316f42ec4dcd80be14040b581569b5b05f46d64dcb8ac201ea691c2e71a46157a6d3cda702253726086817b03f5052602d81489b8f02e407e4dc582f2056a6e1c6530b6b19342da45998c46166232cc6070b85190624b847c8c0f190c32045fd8bfa181c32c45f78c9a17da6a5c1a3037516ce1018d4b0b6537066aa81b89b7f130425a8b3115d207646dc4dbd834606e26ddcb4b05862d426dbc0610a0236da6dcc17b021a07fa6dbc15902ae008c0498d649b6b134427a4db3805600b455c80ed158d36c60d381e08c9f19443278d5c9a3f068c0f085b30ca218f427a4a8d9a3e2a326d7c2d10131360605c8d809b5b1204211847c9b4b068c6d24dab95e6040c5674b5d96ba36a6015806a9b4f16242a6c63b0a99035e023807b1b2a035a6d2c1b91a8a07826d1c6510b653686017804e9b3f02540ff4b5d8a0614046998b5c9b37355427a4d579aae13d25accb1908162d626bec64b0aa92d765ae829d157d175e68486088b2f0ff42c7c4ab1afa18222b4c05b0092048c6cd814b0a83164432585968a7b1404231895a8a67176403d85410ad1014e2c785950a6614f42a485d700a5364e2b1807a80a7364c0294d9d8c76174a6cdc123027d36666998b5e9b2f18ec2ba4d958aea18ec2b14d938006093a6c8c6490ae1363e0278d6d80f635b42a44d8d8c4616026c5c6490b1d3626325857c9b0f19242e74d858b0a04526c1c17b03fd35ae26084b503b235aa6c0c10d1ac935fe2b886490a9115ae2c3864b0ad535f632886329af714046b8c0631ae135e602f806101f135de329861b8c9a186a6bac0a7022535ce2ca807b0a7a159a6b8c17f02ad35be091813c9adb19242af4b6196c234cc5b44d6b811a023c0ff4d69810218b604181fe8a8b15143164d6789a2151c28e4d658a0603ae03080ea9a17134468541f985b20f520fbc1f9012607da6b1c09503f535166a285b29a8307ac69e48199a8220626b0cd490a8f151c3274d5f80da0aca6aec4d10a3d17e62fc85b29ab7068c6acc4f71aaf06ec6aac63f0b5319342d445438c82150c2e182028a8f151c31e84f69aa707bc28b4d5189be092c1944d4f89d2132c29384fe9a9b134427b4d4b8a8e16fa6a4c4dd0a3d16c632885b09a8f193c6a2c6510b4d350e0d081ba9a830e3440046378c6e12aa2fcc6510c7916ae32885f8833b190c2d5418d833a063404c4d3f824e06040aa4d3d80da03e269dc4bd095e344a69cc17f02a5172e11e800d0b9619242984d37889e0a441554d358a36121432786510c4d34ce03282d304520a5a698c1e90a2d34be2ea85778c4615da696c04d05a6096a695c2dd013134a616782f89a4f09341738d258b9e348e32485e8867b05f423f4337867a12e419b4d2187a2145a68fcaa306ee2aa268ec2cd07630134110825c875b0ec404a83ac9a370b3412d4d19898e12c40e04d1783e2145a68ac4bf0962344e0f585169a2313d41fe8d0f8c7e182e326860a9a1b131c25c81d89a1713d428e863d1a1319443274d0789ae13da682c1a703bd) (ReplayFast.packedGroup 6 0xe06281838084bb013412e4407899a101a222c5010889112628084488883140422041c3899e070a0e2c4cf0389070626781c089ff132c27f425f809a097a130c04d04c1096e026825a8c6308a469645e980f22aa22f3c0791549177e03c8aa28ba701e454a45cf854e145a2d1c4590a2d16666d3804e8b2b0fd4014459382ca16062d6857d8c5e168a131c04d04c515ee2cc85808aeb16f42f3456f8c9215ea2b3c2d1055d159603c8a9a8ac702bc068456180c2043c143455f80f22a622aac221048514f616c8418827f012409f407b8aca01ea1bac0ad059a0262143c0ad059e0262142c18b01310946311856e80f301e46df42099b0e152203cc07901462bda103c2070b8e1724318848c831317242e3820881c7086c143407980f2130425a859501c504f60b98d6e81c7038c03c85030a0204f45a680ad04a20ad41ba8dbb03122b1a128c13d169a016403c80450a0609445a78af9059e04041ba83b7155a0c8403d85630c762b542ba859284a304f45a680ad01c6016403c80450a061404084825106ea2ab45a2807b0ac2192c2ef8189169201346998b4b0a7a02640bc82848a7b140c28080631b661bc20c4cb45162e140c25e84b50a02091420584190dd61bbc52b89470132118c0bc8a59164e06240a3881286eb14040be864084a304f45a68b1701c6140c25e84b50a020b341688b4908322d142058a5708c6127452c413d84a22c5c09e805900f201142818555076e0dd41908aad0a791556071805905b20b7416a8b49168a2d2c205821b0aaa2c22176c64b0bbd094615a82b9057a0adc1ba8ad68423018c0bc8098827b038c02c80450a06140409e82510abe2d3c58b8b49021201346998b4b06ea2ab403d85610c96177c140821100160bb22afc5030a020aec15b857c85db2b7412e4251827a038c02c80450a0614040458097056a2d3c5a481091a660b6c5a58aad168a01ec2af85610c92192c2a985df0502000c1288285850a2c9a128c5010ace2ae40ab413d81c601640228503097a12d42808245057209b409e8375155a10645a78b17168a0424205807b14ae157c2b184630c9218ec2f485d305da0e5c122824d04a2084410d8ab116b22da209ec26d057209140718059008a140c25e84b50a022d3c58b8109027a2d145568419081601ec52b855f0ac6118c324863b0bd2174c176839704a104f604b82b901c6016428082d71696086c2aa813d161115562e8864b0bbe0a0209ec409092611ea071c079027a038c04d80a3013a029457c8aaf02f6017c58082cf0aa9164e05a8ace81c7038c03c85ce8287026402f80f881c7050c22f80e30a0614045a485931a6636ea0a1c14306ea2d122b8c5710c9236122c9caad0b25173e26084b50b2b05ec0ec81fe8b2704f4281807902860edc1908059008a14f656a80b5020e14ce03d8d9501a5038e0a1813d00b201e40228375168a0b1c29985930a7a174c31d856300f604040718aff15f205ec56d40e382860dd45a282c700b201e42998593008a04f429e85d30c76158c03d80e30202173c324855304fe16546d48af28a7b0b1c122850300f20edc19083b3008a14f4108821b15622d6457082509563140c280829780ca0a5a2c9c17102ea05dc5568b11163a018c05685559ad6026229ec2c70a0601e41db832107660114126825304de102c55f453382860dd45a282c70a0604f403c83b307720164022826d0aaa164c299840b156205d403d810115e114ce0228143027a140c03c83b706420ecc1dc824506ea2d141368593058e12d425e841900b214cc29e4ab1848a140c2808b590816019414b8b11004e371229ec2c70a7a094469282ec8b270b1c691455584da050c1ba8b45058e140c09e807907660ee41db8321008a086c693453381c601ec0bb8b14828704f416c8b37027a0b3c59e813d0a660b540a18b39027a0b7425a82d9097a10645a285010866256c2058b14828704f416e8b450a6605d416a82b5012e016403c804501c601ec2b1863b0ba6164c58a812308162c240a18ae3169514ce09e82dd168a0b5416c82cf056a025c045805900f2011425e84b5083215545598ac51562159c5888177158636ac2994ab1956204045574ac58a0e019c1574ab38a022ca45ac8b4b02ae14f40fd819712b9155609e82b500b2038c56285551562159c5924ab1827a0b745a282b5156a2ac45594ac5827a0b745a282d5056a2ca458c8ab182ee2ac22aac02b043601ac2ab85550c76192c2e985eb1589165612284bd096a14041ba841915fe2c1457884330b292bce5798567155d2ba613982e695c309bc1368b65079a2d8a562c0450a0609b41268dd305cd2afe58f83cd16392ac60318059008a01ec09e80790a0205e42b3815702b6057400d811b15622afc281850505b20edc1d98099066202b41ee4abf8abe19242a980591ba22afa558c059008a01ec2af86490aa62ac40178dcf008a2b12558c55f0c92154c02c8dd115612b0e03c80450a06086c205825316120c8459582cf076d0dd62808dac827b140c2808ae106de0dd46998b5f027a2b0c5748b6f164205d41638059008a048c562c40b15952b0e04e80a5158904f6570836f16de140428183751a662d7c1638b2d158604f45a74ac386de2cb41ba817915851656205895a8acf05e46e6413d80b201e4022850100c605fc590815b03fe)) (q (ReplayFast.packedGroup 6 0x2eee0268bbb08162eda715c5cd047938a626c84651a6934b669680e49c4f1b841c686d29c4b3524711c2031c43171c32d4d1f83e2347a339c6730cce092c3354b6796ce070270fc01d001e10b42158243012201fc17c804d199a2e6c66182691c3b1b141c686c88cdf19bc1c686689c3710ac121413f812201fc6f9405380a604fa2fac11d02ee04fa2f2c2db04b90dee1bd80ea88db0a0c23685f50bc908c611884c89c330a241d44e17965613e270ac1f101f203f405c80ea9c270c24251849f07060e04070827f03c2375c21a4e1181c209fc1c24e0f80da0aba706c5291c170bcc1ee4e098c7e182c1fd4e0789de1322698c52d1a61381625381bc9c0708e4700c3e307f537fe2808b45030611ea6fec29105612d865b081ba96df118c1f18b6f086937ee0328063159537e6306862a9bef0f8c1fe85af8b5e18426fac06500c20e126f9c49105f11266158849905f137c61ab8dba9bdf342428e4de780ca018c559805f004200442278de69bdb111c224844b08fd37ae22f851c9bd318fc2d48d4a9bb311546ec4de784860ac26f2c3fd1bc718142d64de180be018407d4ddf83d635e26eec08b010e01940308dd1076a0e126edc19d1b793766032805f05e60aba6ebc6130b7137561f183fc96b3133c5ac4dd385f20aba6e8c06500c20c241c34dcf83d603e26e6c1eb041d371628a80f89aa7133c6a94dbb89ce13fa6d9c6170ca936b60928127099136ae26c851c9b5333141398cd69b4f0b6c1304a5b94b60e2c514464f8c9e18f26ccc38b13c1365668784f487ff0f8c1ff4d85963210da6b9c4871adf1514322400d8aea00326b5c04d066d35061bb82809a7f05ec0fe4d3988660a0a696cd8d0ab201aa328c03b0ca134ae031817f0131349e22784428c3f013c2a58d7d0c3d14ce02385329a4b0cc4691c2d904c1313e1698c4e9a3f01cc07e433d85ba0cf25a0c28707b92c9e1f083fc95ab17fc304459787c2165a385c35d07b11bfe06581c28df3149c28b46d786120e0a34dc4630a391a1e36b8b410e16132c281869b0d0e1be428b468788ba1a1c37f805700b618842d281628d6f132c2918ad48d37016402d81ef0d361adc0d181e50b7215f45934d1b8896145a62fc2dd08fd1be629286f8989f08a412e4b6f87f6183430e4b6b8a46145a5b4c4a707fd16be2d781b896cf13142034b6585222be25b1c63f1b692d8625383fa968336d431f85b516821ada5afc5290a2d2d660f3851696af180c2ce4b5185220e1a5a7c5b7033a352a5a6c39107052d2e231843880df01bc1574b4987d211025a0c05900b6078a59ec29107012ce60bf81fa966f13342d14b2d8a56145a58ec23507f50fae1f683eb00511be658e86f8965719641024b2780ae016c0f881630d0d1bb60b1857d0b711b5e376838b0dad2c862d281648e13068c0f246ff889e116438486ff163f017402d8b16963b0e3436b4b198c0e187258bc3e308752c4602e82c30bb9050e6a081eb02852c26110825a960b2c240838b04961330c40858c5e960b04246274b0387de1102104c24f041201421d4c3a916030c241c04aff88ba0ac2249c493033d2be6184839f07012ace2268ab295ef01cc07c459587ee1652579c44f159d2bc60bd819e845b08b411584c895d307bc0e04ae383560702570c02b00d52b762278446955f00ac5574adb87c20ffa56bc09d0056013a143c17b02220a1a56ac4550a2d2ae60888ab8959f11fc23e8acb87de111a564c213049911c62388098958f0454562c06b1afa161a561c63704852afe16e864a9573060c6954ab387d2111a2b6c56d0aad00d60af8034955f076c0274aad8346077a554c1b9154b16a4551c5c104052a6e1e581149533034c2bb85388937126c24c8516952b020c04081fa8c9302d43244a8d8a9e29662c581148ca30c6c061464d8bba3612325c18308fd094612885388c930e24072464383d603da31dc18303f518e622785168ab715340274035806a047c0a5859b0ab601a231bc227044a13220edc54b1afa01aa0e9c1d30976076a319c049159518be26b8d1e80a7012c0294625814a2ba2071c05d01c5158e081856286eb01341ba462382062b3a30fc0571ba115a60b985688c3301e4546404f808a013a028c04500a1052e02d814a81cb0164072424f8096093a034c05700d10a0e02e8282849b012c12642538096094a0a0c0490281034e02380d281ab011c06a40d1808e0342140c05d050101ae02b806a8c2f190c31b46158c8618522fdc6430bf51836321860c8b3f19342cf45378c7614da2b6c63b0ad914fe324853e8bbb192456445318c9214c22e4c6490bb9171e2e485c68b7717242dd45af8b9216ba2d2c5c90b49184e317861e8c1f18bc30b45db8c5e176a302c62f0c1d17ce32885f28c07194430c45ff8ca2184a2dec5bd0c0917c62de85f08beb180c31243078c460c1a2c5c6230b1514d632585348b9b192c2e6458d8c961632255c639095517ce31984aa871f17fc1c743078bea0c1a29fc5f3060d003629f800c8a7714ec00645398a72003229bc537001914d629a800c8a6314c40064599814601142cc413d809204f2378c0631a7d1bbe0318d388c83013468d44438a02110a0adc06302b5054e031815282ab018c0aa415780c6055a0acc06302b10e0e2818382888f140422343858a060e121c3c503070d) (q (ReplayFast.packedGroup 6 0x12ec19f469784de099c5ca458d89aa13da249c52d07b10b8603c83911ad601341708b9716f22e7406f8e4085c30e446b5804d0926333c620832305c1124e1c88d6b04de311c19382e181be19aa08ec26d19ad036e13b8ccc80f30b8408e849301b609b41378cd704d209bc34b858d00f2023c03f8cc50546145c24e81f103d6067a319c1230c651bee546804e8def378c2004697826e2d5206dc11d009a333c17080db023a124c2c68079009a09d465f80df0de91636026858d04da09bc66e83d119ad16366678cd104ee0f446664493823a124c2c6464f8c9e36d22c6c04d172e2e741358b9a89270b8408e8b9f009a0f445cb8b79173a037c7208df10cee0d4c334445788ae145a202cd9b1a8504de00e800f099a090a08ec2e1026e04740b4c3cd173d047609b8b9f01b60b8409b858d011e01fc1e7869704ca157c5c58b79152e2e545c184050a2e03bc5bf80b5023a05dc0b98ba1171e2e4c0b4820b092504761328b951c362e2c5c3811d014e2de408182b90a66092c31946f5880a38fa34bc1371735163609b841a8a63193c279441b809a2e5a09bc2e1026e09a41398235009a106c1e68cd08837013466c413780f20b8406d8137009a010c00e800f08360f341e784a1014616341218405099a145c0778661199a311462e8ca100b202d4645802f023a36842a48d910a62091c3114661814601341368c4102062ff4644458d9c5a330a250c04d18e609b4637441b98ee0134668826d0836331c05182a5155e2f9220dc0a318a6040c5fe8c948807330c1e68cc685c3036c09b82090dfa0b8420d834108061bdc26984f30c7e16a42fb84a104d20da41a086d5063e12a40dd80cb0d2d128609b82090dfa100c37b841b0682134c279863d1a120b845c5840b0a35100e20d8341026e082437e804d003a003c250835f048613ac201841908be359a250c2e10942024403f8b9504ca303c5cd44a1803a003c5fd826d012201fc026842305f2336220dc2e1026e082437e809100fe1b541a9858d171a12845d9826504722ee420d86f4894304dc10486fd0daa0d4c11a84f90c7e18f42fb8d09063e128428f441b85f204fc20d8bbb0ded163609b82090dfa1b541a982e104da163400e800f0486024403f842905f21bec65584f90c8a107c2a286f7081612122c6c26904da024403f8cfd1952306c5fa82f885c304dc10486fd01b6024403f804d05c21b541a9858d176e33ec13982391a022ddc37a458d841201341af8b971c5a1632170c137177a082437e804d0daa0d4c667801d001e090c330804d00860d7c5cb8c9d18820c8463780a5020632246d085490852107c6c886fb0dee0354170813a977b00740078243012201fc10f8b7788520be2339c63f0b52350a10fc04d1999036e339804d16ee036c61180a517e604dc5ff810317fa301206dc04d0ce62ddc6138bbd079a309406d8275183a087c33583450cd1087e1cf821e977b04dc33982df012201fc10486fd05f210a421186f50dee2ef41a986d4977b082437e84d309e619142ed827904721b52339cb750ce6316c5de4bf58816108c37b4bbd84da3062339cb7504d209bc136813717ee2ef43398bf51802028c0818c0717fb2a346d04673879a307c06d8673003a003c5fdc41f04852ef66158c211806028c1528aaf17792fde0218bfb185a30ac6068bf718420d6460182991812028c6d0865d15f230a4017811d0a9638d410d8bfd016a14d25fdc321073e391c5fa8c071c6a30045fd80a3016a36846bf86229c8f0f3460f821f854a38d407a421d8dce072e68580d7881605dc6c98d9d04a6002410f821d01ae072c0e48e4589e6390e2f9863c9c830c943354d8f8baa36742bb8d93000a034a09bc3b9012201fc09b86d91b1d38fe00c800f1aa6033a6c7c2e5173533fe1768590983733f409f8cfe981f108c17c446d8056363a09bc2e50122023c03f804d003604dc60c8c1518160be4134848318260a6409f8c1718360afc10d8177081611b4218843302b6303a09bc2e50412024403f813701be19dc1aa86d919ad04de09b820906bd332e026804304d200c464e8c4118de05dc0518103009e15242a58b111afa332c14e806b17bd336666685e984d2330a09bc2e50bd2007400c800f00360c842c6826918b62cec66c8ca1188a31cc6618333065a028c081824307f2100c64581370991316e048807f0db3127417c458d864217a40268ccd188231bc051858d18b602d431185770a9e013c015803117be0a9465f458d81de024403f82f9009a2cd424d42e58bd20824026801d0032003c00d82e50db22cd45cb8c9d1882334413b8e2d199e0d7c121832106660cb463783f90806040c2648c89026f00bc6d0811d0a92152c6c8858d01aa04dc0e381b7036938f6268851a9c770a442204e3986fa0eca719c45d00e60aca36cc2e31c660e3436c4e3384ca09b47198b949c6f086c1404e35811a00640754e33803a003c21482428bd302440468503076617a2717c5a90371387e1f083fa9bd337a427c4e1d826210022b6c06b0ada030a70dc05700ba2dc414f8b988413387c70e804d003a003c1048b971c3638b2104c01d001e09b41328e2e801738b45cb4001801600041044e3185fa3542717ce1b172938b61368273197d101600e800f080a090a09dcda10a9204ec2ee4aa983422aa22d7c5af164d) (ReplayFast.packedGroup 6 0x10625c6cd4b0376068445846d18c3a18347004297800a1b42011c023004a056c04b829695d7024c04a8aea970f05fc08681fa96ff03843844b77804a005c0674b75804603aa5b8c38912f92dae26585250a2d2d5626e851c969302f407080fa82d30f94269816896430b7c1ed4b199a8a2ab2577cdb50bf22ab2576cd4b1aaa36d2575c15b004e0a5a573c6970ca92b961a8835313cd2b7e2328d668ac713442b1861c958f186c557c62909092a3626c84650a3527d6515846514491bfe231846b13e91bee231846b14d51be6231846b144d1bd61a5835513811bc66d48b9c8dd70e2c52346e789962daa372c52907b51b8625685168037006c047815a8dbf132c37c440d8496103206bc46301ad1b5623d89f88da7342400e46c588c6359a339c6731a0d1a7630986570a391a6612084068d2f181c6da4695800a1a3a349c34f06a227c21ffc23907fd1a4658c8b4a8cef0014362466f869e0d441a189d68cdb36c4335cdc30a3919a62328d0a8cc3060423e465f869e0d44434465d89ba3582019c09f0065035626c80d48657135419540e3857e038a1adc10f06b5188e0f786fe8af30164280850300ba2bb46998aeb00b62b9c5728adf15de12f425a85788c3f11345a440bb821e02ea2ecc5251be110f621e86f08003102c00045cf80b2016c38445bd85ba060404c457988161064343456d85b20cc458445638c0e13d22aecb1f02622c84310455b8d22116422786990d3a2c7c30e860d1c061a4a2a3c3910c9d13f634a838b0d2512862468d6f09f1014e26381d880030004029432b868e0bf4195447b88ca118c4f9441b89de07621bdc02b083502ee05d837a87e70fcc01440d789a2035a23cc2210c81115e20b85e48837027430f435b85aa38e2180c44f07ea0a3c220425383e214a422b424988f2025c23d421f89a60f8470484f48397072c36a834b0da5072e1a883470dc105a672184f48277143c07e4139896212b419f40d78a8e146a019c033158d03462a184f880ff0f4c28b40438972131c0ee4005827603445cd807f057200145bc80af017a010c06c8b830cba040c053821f01ae365c2b180d3048e193432e8b79015e2e2c02181390a6e00e45c340d796f2040c2c4811481a304ec5c5807f01a21a5c5ca8b9d0426035c2bc8c5b079a072c5cf40d7827601fc0688697173a00145bc80af017a03645c1810301a60c840b4820906cd0346002813b16f22e2c03f8043054a2dc414c8b99057e086c5c1803300ae02bc08180d7013e155c2a98d970a6e177409c80d082d304ec5bc807f000a02f406c8e410cd62e741938168827704ec051809d00fe09a41248bd1054a31b2124c13b0146128209dc005005a013c12985491b22152c002802d00fe09bc05e804301b21974124813b18ea311c65182990ac6040c0578cd5057e086c1804249800a02f406c865d0a9236442a5807f04da00b40218c73188a32842b18103015e034c123824906030c0429a413b800a02f406c866f0a9e162c1dc83cd06b630cc09d8c4886b7001405e80d90cba15246c8807f015e0d6c63b840382160c9c069435b800a02bc2a48d910a9600b403f80430c46158c0818247064e092429a8ca5060304e42ee42538a92364403f826d04d209bc0028cc5187e02bc129840318da0c9c311425380fe09a41368c5b198501fe0268c6f0836028c002802d009a01fc10f83011881087e1dc825280ff01fc10f430182061bea048c103060101fe026807f0206310203fc09100fe1b6420d8005014600b41ad848b8ab616221adc3b908360b96051811485c3040c08a425387860b9209fc03301af027c03540798066027c2b64005812201e403f86d901ae00140268b97172a09945cd407980f2035c5c14079827e035c00282e100f201342af8a9716ea2e5c5ca826504262e6c0e5825316e203cc10e42538aba027c01b806a839701345cb8b79064e0b14048808f0bb2094c204840b03962e8210ec3d30b9d072e248847e827f2e2c06bc1cb0062035c03c813f07720874082830181461bea10ec04d18dd04fe10e81cb01ae013409f8ccb19a508760e5827301ae087a0e5c0d7000a013465f40d784da09a403c800505c2024403f804d187e336436c8c9b064e042c162834100860bcc0e58c6d06b20d7405186e50cbe1b9c06b84f91ade122a0e5c66b02160d041dc83570cee19a427c863f0bee0c7c18082ff01a60e742de85788277041408a4137828e341206ac465081900762328daa800b013400282a5003a2f7c0268b97013a2aba00ec0d5000a0074007829904860a8c2af813705c201e41c881cb07a604ec28b824b064e03bc6218c2f070a0ddc20f86ea8397024403f8b7682770a64151813707a6145c37a80ef06b20e14369838b0dbd0356002829900f2024403f8bf1182e0c9c24e82f901b219ac57c8e350cda0ddc5fc400580f2010c33082c503962e6c6228ca102160c9c6458c73005e028c02785491b0e364406a8623000a002409d8252839701e433082c5001e0b841c8804d003209b45ba8b8b16f2386c08583271706029c1e181cb07b6143c27e821d019e0d9454681c0843b0d0402183590439072e2af8b79064e042c70d8b8b058a0d0402186e116aa1bd41ad81ca96ab2de45c58341008613f40e5c1cb0df9198603c804d199a31bc1e1804d172e19846374a8d898e)))) (q (q (ReplayFast.packedGroup 6 0x72e3648e270412072c1cb85310db53b0e6d885b50b820812760c1a303c13afe0708db09d7b16d40ef46db871a1b6a6b7cd6f09e91bf626284b703b10d0e0d185f283970c840e586db06861bf257fc07315fd332e0f78cca9d7714b41ed4eb988ba1a626fec44f1bf91c2e292870a9d6f13a4758c5251d612ff60518bfc9b1f011c6c74eb582063a2a759c273006201420cac195030e02620f6c1ed03813ac61ae84fe9a2f117468b4b2b965613d2757c03f008203d2756c093012a11f2755c05f00ca0ac2668c06100ca0e1a4ecccd113b10fb61f681b10251075e26284b703ad395e1f681289957134472b4c2583d603f21d4c381070e0ea40878098947328e46554b399672043407c4a4f8082033a51acc25146a293a185c30b0465023603080eb011a00a274fc1ef01fa03e40638e9e9d53051c0f14e619cc20d1c1a989689d4f0e7c36b4ea58722147a751c3591d430e7c1ec4e9f80c200a274ec38d10412dd65ba81529d1b01947464e078a0639a47034e9b8fb60e343f04e99859e0ed271ec0e91c793a5e0bc81569c0f0c247034e9582f205f42214e9382f2054a748c14703bd3a3e08680ea9b0303e407e8d8116613a3611180289d033a04491835312653a061a88e809d1702bc0694e7f9cfe1efa51cca3906aa3a1a503c081140d395e26d8e568903060c2404c0d851a0aaa17fc2ff181a2842744c0e707053a1e46188c906a2234a742c1471cd52fce5f989869d0702bc081853298db088473c479198da1e42740c355123939fe4218147114d39f606380289cf71fc41a887ec9cf306b40d780289cd306c473c408f811e39a21a7c7f910420d3c4044e79836600a23b9c76d06a21dca51ac3971469354628f8dc303c50c0e18183991aa139de1c88ae69ceb01cc1574be3973a0dec5f14ccb81960712335c66b03c532ae66588e0935732ac4bb8987069e26aa655ccab06a60d444b64e7386a6247a738c73107321cba737c0e7070d39b60ef8dc30a4139162688e449cd72c646de4e69811a07ec0e94e3d861e0e0a44bc879071a225a6a3c3911a8d2b9e5738e3c9a6311442808d308f331e643c64d959b2a194a733c4d1062e2dc2732c71b06a61c62731c78906a61de23bfc3530efd1fee3fd8353068e1fba3fdc7fb069a1fb2730c967069a25e272fc29b0a2d397617d86349cb70d1439747998efa0d143cc46f78dee06e272cc1451ca9395e26c8a449cab09fc21d4e53904e04c44514e518442097a727c3e3086939361c588149c970e2c445488987162222206c46108193926415813111512abe3058aae9c8f0e2c3ef4e4589b613744744a07810a0eda17fc2ff0606281a721c2f505de02621f9c3f107e5316e5738c5a8a6313442984a0b871a282a720c3970c9d164e0d085929c7f096420c4e3988aa0aca71ac46b1451388e533838d1445154e2e485528da31b446f24c0789ae301a6f7cdef0c4d38862318bf6949b29341c58a18902320441c587fe9c3701c407e4e0988c61a726f8c38d143d178629b82c30bc20a023fec389071a1ff26a3cd491a8e08c22c9c1310b251a7634e8de587c610da2d2c07101f105960988e1d02ca16943084cd1871a3342504c38d1411283e1c68a0e9ba706846e0c1311bed36a62468d7f9afe080a6cdc38d10e936563058e0094130e245044d8585aa0eba50bc085076928365068a169aff15142e24d7784fe08d41554d6b88c62d526b0c4d913a117fe2ff86269aab11942434d3588c6137428d4d33828a10da688c0e101ed343e1a883530ee5305e6c284f48b27164c0dc48eb87160e344754c05980a305a66cc3e508d610da668c3891385332e47d834f11a533162318d0a839b068426b81cc995732ac4be465f8cbe21a444b834f10f1197e662865f06aa2162662c85f06a621ba655c35512cd28e646c83531191286e1c6838b132d27363d1877d069e1e32436c05f00ca01f40458dd28deb32ac441838910d919be00286668693273433786f50691283e1c48a0e93ff27343378c6d0f1927364ff89cd147127fe4ff8a1b069a27124e6c34706a627324ecc9c507162762661c38b0e5932ae441886e947327a41a28a388693281c1a489ca99531e7c1c5878c992b0fb42034c898d920e3433b4c7787ca118421b4c6d86960d543b747918ee60d343c84c5d856202ac17c40c3818615ac08a4c5b88c638f2629ce230a3931266b98db485b70b6c12d4c4388c610d424f851c9883117c2434c33986628361c68389141930ce5258a16985b38746fc848c9857092c06a4c2985c6136423283971a69309e0988bf989a22fe46da48138262204a612c399072a28e2611cd0f09e530861028e211a91307e2358bd11aee36aa46bc8d70712236260ec54309e9306e0988aa896e33654700497b96e225ea60bca110712286a607ca090712284a606c2fd1469292e1c5838d14951b9617986e4981311ac26c851a980f06847224c05871a0e2c527488387160e344414c0382620f846f28230980304c41f084d31a212ffe1f2846b08192fe631f85a90372129c6884bf79c462d525fac4ed03b12fce1c689aa97e30e345384b8f82622e3c6834be586a6341a5efc131046306840dc422f845e08c25e8c3e508d610d2352c0050d492ef607086d6977711ac6d54b9f8312196a364c0050d912e3e0d08dc085970b2c17c44e589ca) (q (ReplayFast.packedGroup 6 0x112c21f43a986120ea20d9c1b303b1229e2848d808f33143c750476f8ede1e62452c63108f20aba450c37d1b09226e04f81149127041c76d47738416083428b427184e21dcc137826b04ce2ec2138c893113609d41388bb4913733e413b8bae91272edc67d400b80163332444c5271e6921f616f848c90eb03c415748659b8e3a3a429c8531b36224a429c889114e1494429839110ea2294432887d06ae10941ee88a105be38a2432c889114e10944328889114e214c1c88875114a22841258ec90856226a5a0c52d16823c626b9cd7309e93cee16e847c9a2302f468848898a8e214e4448525114e14b44298f398a8636d2590c5c70405222659083d9111221d445283410942229a444c3d906ae21f479c8875114a136c3138d091112147279cc875114a2c84242888988ca2222680c46509b237ba444c425114121d6372842d114e340443a834710fa0e7c4444d01885a229c6a6863f0c1610a4211889b10ca22841f083fb047221d25dbcbb71a013cde121803f055d2a0e79b8a8308d62a1279bc46308ca2a02236c057008a02742364df385a237ca207c3e508d6103a799c3a9052602641d5c3ab1d113b261f08a8d1d920352557c463155e38026fcc4470882060423f4b598a5a2d626f7cdef09091dfe2328df88edf1dbc1a6877e8edf1db41a3876e8f83010412146d39e661f0479b80bd084a1fcc21687f70f6e06840dd86d30b4d06f60d181bc9e671c6475b8f330fe13cde66587189e6b079c0e084bb09fd3cce1c687ec9b1f11346c74f31834e18d21ddc64f07760efc70b4e058262381277ec1310c1616a477e83fc9bd70f7c24f8deb0885395659684c316a106266a685310c8e0efc0c44ddb9bb6187255fc4a71ca908261048f3103322afa54ac93d071a254a240ca2f071a29ca104cabf0412117c54a420983d6132c104842509012afe0c1811103f52a56685829689030b7455f8a9509013cc60888183157201846e781fa8def068c37b4f2f8a4e079c1074c6d809a31b269cc2c31a713cb60f78b6a96ef01045bb8242818f033406383f29e5701045614f29807e2b0a793cd951a6915ae2318de485a70b4c2b586509a830b046a04c77828e31da6ebc1f303a510de21b8dd703bd2a562948d1a867313ac0ec81d3098e0ce419d8a9505b204440bd80989e4b0e8c7444e3b889e38ea791c02702a605640c083009a5b00dc04f8d2c9c0b182c2d48e0507f92d7e22a8b5e9a37140468d447188e611c2790c0bd1a3d3c7e0a281de9e3b07c407b4d7f9afe121a6c2c10f1b093c6e08780ea9e3314b46e64bb78ee609cc5db4f1787de0fa42174df987c237e2319c1730c65307e070838704fe307a2c0c58103713c560e783231a9115ee6828db1029615ec0724e75846a09fc57f4b4d9b6203845a685309b1b113c27584b916a22cf40738ee507692cb61488adc8577117473a40a183d62cb2001c2bb01420ddc07285831b1a15d42ac8281000601aa24bc17d092e067a69cc2151a713c4e124847f05ae111a788c28b1a1d3c360818f0c9e1f0d2c1a889789b5f105c6d34d8f87d2101a22bc22108ad33f60568cfc875f0b3c1e683ae86f30edc1bc837d16a1343e2278b02858f0b1c205824e99fb05f46d74bb981460142126cd8f04992b261328ac8976736b40ad4b4f87de349a4e6c2290c8118ce02d86328f072d3c76047738ee62ecc1368cfc8ee709941348bb8866b27343b98d0f06aa1e0a197c335065e1322786c0a302253c2e1848b3c96bb13bc19c40d3820e15dc6c6858b01a62d740724ef1807e3bc2299c5331b1e0026004824c9e1320cc3e2813111e913961f784e49bdb0ecc6ee80989ac3136c6b045f99a0e17e46824acf959e1112436c45910d9308e045808900ca018c6f6421185da0a0200dc16f003608425b7cc231c010e8615982af046a09fc5b7419585120e841c0418788ba061c0ca8e4305120aba783c06300ca2aca782c3a107b53c0e26684af095a132c20c842e9e0309fc7274eff815e042c0694e2f8c162da47174efd894e06e22c7c58f07f53bee09885ae9df335f409f4eb3814a3aca766c3e11d993bde28583a707b12cae26b8b2a94cf288c3498a6694270d4c5094ef593c61a4c4e34ef38b6a36c2509c35514253bc626685549ddf1cec09887aa9ddb068c0a381e49dd71144774c3ef0885305e1f28461182d3b9e198863095c707bc5714ee585ba0b545814b7d808a011c0258b7c9dc7140c28b40c3815e040c0614ee19c060d4c611446f85e60aaa21fc46f1605055621f815480030b1c0004edf813a014276ec2cd04c116ce2d98d049adf35bc2464edb816a034a245cdad02a5046624581189db300ac04846ef9b5a1bba76bc21b057e093a76ac27f070118de3de8d4b0fa906d60138025036a18da6adc1f108a22daa54dc52507b90b4e0538a9a84c70b4c114826283a311346ad4049808e01240e84ed3856e0ba2712c3911c4936ce6d9851e8dcf140c3734601898e12ec19c439d873a03946c486009da3140422786de9bf312146fc83fa9d9f05145564ecd87f63b2e36986089d93183c32b4ac783ce2b8a14ac2950701175e00e85d7164d10d656384349d8f268c1c6897e9d8b0afc10d824c9c4f02c408080e4824f055c0a9812708810b961e0810505c9198621f86609ab70fa422146db89aa356a1cbc0e11d81) (ReplayFast.packedGroup 6 0x73c38088ab034e1344337838b0632355c42e48ab839e1c04468882f118e22ac18c8aec91571b1456f8d6708be3a02321c1cf0e02232c4308aed0c5e39a405e80e10c851c060e78925115620ec26e81a1184e355c79087ca839f276c0e789f113fa234c49689cb09ba1a5e38085bb0d2d1c0632d851d003a1a6c22f89f71b3627ea34bc4dd1b6234140708145071a27a47538e5513ae27ec17e869b07c63cc4329439d86323042164c5431a0d073e3808b410e0227744ed836b09a21a5c4618967034e2cac6858db50c9e0f1c08282c90c7e18f42da8d090b6236c478a839d039d1a5e4ed8701068e25d41a889dd12e21a5c6d880e113da39e46da49ed83de27b406580f68d2f1a5c2db49ed8ede2d947338e6292eb0d040f78a390e7a3d0c4624971868207bc4e38693068e193c3ba89cf07220f5c0658f4715f11c064ee89db12e225d44f688d109a2353431f85310b6a0e446d88d0501c20514380838293db353431f863d0b6a34244f688c31b62352407083910706131c311876c93db353431e8d090c7e16d40f784cf071a27b46d88d051a921b14070814507221b5c1c184c70c460d943558e5513c927b628188c90a5a331431c88ce92eb27bc56f86c51ace27ac4f6845f1b3525c64ed897101a225d24b8cd4d0d8a359c56f864708be171c10189709d03233c6cd88cc93bb07bc4ed891d12563a044ee46cb88c61b2a7a4c6530d353d1e14e80fc92e325c46cd89729d030d041a38e810e96247c7a1c0cb073e2be407e8b4f853a0f5a4eec6c51ace2b7c494845f1b36249a4edc5331e862d04337c8c70cde135c279863f0b6a36c44ed89c306de19724edc1a709ae13cc31f85b503be051431e8d091a16117c1c589df0cd21a6c4ed8b4f13b919be337891c96830d042498f450669124e6ef8b4109253d1606580dc8d571aac327439d816a0e727a1cf4503ee14cc6da8f470c8e032c2e38c1106323d0a7a3cdb50c8e171c7a1838b0ee13d1629984f90c8e231c2e38f43071619dc4b54f438406259a463c8c30716231a23bc47508ee02627a0c1f70ede0d9465d4b03805e0242490c92116053cfe6d681589e7b051c6f24f378c12180c6f24f33830a064404c4edb8346370274fc0eb1b9d3a3643e8e329cfb04c437b4e798c8e171c101896c9c87390c434468183e21a02734c9f112de19dc4654e4382621fe2703c10d07b60a9c6e24e05821a03da2decb7701f90a160cc8284800b00142de4c4b800a312a61dc005187537b60028f32968300145a043f3800a0fca063c005018d0ce6002833888e300142384cfd800a33f20c3c005030d0fae00283ea9b3300146f64285800a0a121d4c0050751356e0028e8c9a8b00147034d2b800a3a7a644c0051cf131060028e4296b300147344ab9800a34aa0a1c0050285279e0028ab8850f00141434561800a15820c6c005031902660028098805300140144777884a1dda4f1c28f0f81248e6a28bde924318c420c4703871a279a380ce5505f627e41f18f308dc70e3449146db83d61ada367c5ad0c0a2c9a364c35d15351a4e34989e28d2b07ac768468f83462dc418e8d568d031174039816e8cef135c60e466f87162482333ce950152067a2cacf371a6d10363148486852b001461d829500510a5e00285948397114428b400f800a033473e4005800a322400786950ccd01361f2840c801f003c337401982ee3b6a007c00f0d92072a007c019052e1b2406f83411a9a036405e8677001e07ac0cd852d0abe18fc322860b0bee1514340831f094a0bf41fd86e3009a168a340c6450a8a18fc007818f0d9e08e43478e050d011b3e00781eb033614b42af804d0a2e1164381844f198a1c02026c04d099a3c0c62087028d9332241ac80de8d8f113c5ac46ab8722124a352c1470da11a561ae80de89cb118424344d389a611846b940cf8c7e16a4047cf211a85003e007866f0033032c272400f89ca02f40478297000a006400786950cee033c06f8341071a1b241ac86c70db61aaa272c0d90cdd023e047842d0d4a001436784e516aa1b3632b86cb8a8a121a272c04d08be119423186cb09ca1b3269cc3e104960fec56a80d49a070b7c6b74c559c76130c59e448b8882111c0c0848a94e7298c0a3894c949329cc5728a18857b0af416482c31a052856524838b142931464ef838b139114ce6cc89ca849b39844ca8345130d001e299800704992f2e02b805d179531361768d389897140c2648c3b861e0c3401440e398a2312c61d80e3189930d66ad8df8982f134c60b417389a635ca0a5c9fd10ce2bbc4954123824605cc0a54c319862041c0818c54986330c40808c349e6b0aa407e4ef78df629ba6b8cd7103a93b7e1a3878a8b7b018c2de4edb813a0002764c081012a0be2750c35306a21fc271bc0ad05f12e7e5cf801c9563043c16a8d65004a2ac26f9c14f07ee04a26e3c14f0251366e1488d0e9b0b117c71d4b5d89ae069c6ab4659874e2d720fcc50f059a07e2102c2050cb236d26c0c83d06a620ea6adc477160507ee04481fa905b20e46d8882c99f716d40f24cf9834637da666ca6d181229c203cc0af00f12ede25d84b30982131c5d9489b8202226a207c4d9081d2ed615f8e36976302b46f94ac985722b2224bc0ad092d11be22a846e975f14046ad466186b23bda225c02b1dbd0b5e16b8660887f))) (q (ReplayFast.packedGroup 6 0x524683863f0b6a25c44018137126d0cae2da8a6a8293023c007875f12e22872047c32b011e1e1426b84f30c7a16c431f861b0b6a16a430583211c0237540a487b9026e20f20a4cbdf02910c1e4bf87db17be211a047c4d709e618fc2d4875f011d052601e8b1f07c6135c0d08d43025e301c0248217016614ec29c859b060e0dc41b98e4f162e36c40ba8148811f023c438475f89ae1d7a3d0c3951c061d0a3cac83111b6309c3e1416985fa135c0b4441189e210ba195c4f106ca276a0e4c3e30bf22dba0b4c3e502d2092c20881c9065501364c08985009a259a3afc75f09e51e4628186388d8f140436346ef85e638e21aac0591795034e05a80d28233028c08c4109861237b2001c109000505de6bd86ee800305dc000434f86aa0d3a026c4df00991e2627c875f8c7e186c305874187c61c7670085f9846a17e21cac4f1072917e63408e5915fd0d5673d8ea106aa1ffa252c75f06a61d720f6c9a7071a260a007c00f03da06b4234415b82b605ba234c68102b706140ad400f883e108c0074351899e3cac0e1400f9996003a0d5c4f11191003e063800f09e213440d5835109e618fc2da85f9094a0e342348365092517e6268835109e618fc32385c70b6a129441185f9040622fa2fcc5f9059226ea2fcc4f30c8e171c31e8317034e080c48c431787c62dc418985f28357003c26884f50c7e16d427884a507160c5c41181ab061207347708905169a258218bc3170f5e2dc43d444a59022237a234c81f14de23e409b8950835729744788949138e2052007c00f018f06ac5fa400f9996003c06384f1039a11a4268871d09e6191c2e386c5141a1c7436284d109e6191c2e3863f0bee16d430585f9126608e41c583fb11da129418f80bd03de070c2638b4d15511c761a6874f0e821c743c98795034e051c23183e3086d031e00787910d8a1e241c687a0801f332c00784f1039a031c2348d4d0c8e171c7048cc5141938266a686470b8e18fc2da86c512660e2c4768ea701c236c4554c203122d23b6164899c8bf3353431e8d0909a20b2427b40c786a639944768e630e7e1d340a384d71c11003e66581ef09e20da419a84eb039a35e42fc8309018e06b45548257001e386c64440c78a0607bc6bc84cf0992031c0e14e0b808207122fcc93111ae1ff426b84f30c7e182c2da85f91866380c525c1370e9917e62fc8a4a9ad7095c5544a4b929a0e244a24a0d840622f2499c2c9130524c63fe89311496051c3714931941a051c475c931071224ca46bc8eb11ad356623184869a2713445b84c21984a02e46e749c5938a227247ac8f5071a236a608cd6b0f4d2ef647c838d11bd20464088a2a971f29ec4b88a7696570e7c5954b8d8222360a46cc0e91d4d2046403813712750d4676f879686970d2c40888d886970d441a588d491cb20cc1a8883091c7236c1a388e488fb0b4423e4811868e238a229c81111b5028622984cd01412d060988e6a96570c2419f4aa9898e0cea066c1ef15d207140668c8894d71f6c4868137130523f646e838d11ed208e53d88fd1046271c4ab43b5821e0ed2524c7e3135e04dc48a4a219d7a194a50bc0bd1719282e268851c94030e4416f83d693db03840338dce93d30a94453897493bb0d341a98a0093b707dc65d49c7828e17e24e2c1a109ae3c846ac49c394420e3453248ed86a61e12408c38b11d91ff63fe8810938308cc5ac4439828e3bb4708843892eb14b4689497188d6359a4b5c93b071625224a1c3911da9234e10783d9050e0f72464c3551491231e0fa81d2918b3c3c4c5834712f90bde086863a85e30bdc178809891870e24505489191220e3443948b5934a0e344c043ab86120eaa455c12708890ece0408085076521f60408a1685b7088416d485d85563ca415747f1939e0d1c4e346e387160e344a146d782220262355c38d10ed1a5e535838d144d1a4e43b838d112919be4c2838d135119765528dbc89ef1a6c4d7446989a2124c1a084f30a6219141c8854510fa3aea1b7c859071621720e6c39506de073c23481cc839f0e540e7836f93d20e344e541cf872a0dbc434897703ee234c4f881cd039e27842818b2f04a6390c554436f899e07341ca81ef039e0dbc4f044699e32360c08886e48783230c1c688c8873b0d043554395872a066c0e6439588d2135c0fb81cd0d2e19bc349839d135625b432e84f71c820e441ca863f12d225ac2da8ebf0dad0e761ce89c51c8203444e083c1078e30821e0c39107820e547618bbd13850e760688351066a0e7442f8b630b522f7c0c987f0873b0344065839c8d27271c4b7869301a119be0e684690a5219bc37147018b522f7a371c57b0cb91a5e0e6891d0dc6163e294858f0cdf0d04705464381c218be0f88af688d3073445a84690e7a14a446188c70c5e3a8c462462f868e163e298857b87221b92234ce87031223221b7c50316bd0c460a3856a839b07344fe892d11a613744f889cb039e1a5c4f041cf8716272a0e6c701039e07344e388c3139221646da862f17f2309c5768d0b0c9e18fc084836f025e02c423484630b6a15ea0e6c701039e190c455866f034e07341a384d106320c5c188858f07c6355c32f885b0ad32d9442941cd89a23534298863f0c7a0e442da85b11b623414070814507060bec79883e107c625c45c78569039925c672a88528cdf) (q (ReplayFast.packedGroup 6 0x31c0cd8493001e08fc43680cc801f3d1424989ff0336003a138c8f307162382007c4931e8a09c4227800f0b3509c62f38d53041a32ea063c0c708b2079c5b340c7833610bc378850d018e18b4155863104e20732316c42f018e14b41a4862d19751ee647087af871a23ea3cacec9004a0a3414e80eb01f11bc62498ccb0ede179c6a9819b085e031c6ef81cd019a1bc421783f103ce34643ca411d974a09945d440db81b604723d1c6311b4e187a3a2c74517151e5671b829b059a08ca135cedd04d51b5637f86d48ebf14ac68d411d999e04745ce4745993a09b465044439e26110a375c18102a519466428bdb02be325a316c3971d9218b417c45e988b208fc5b3400f89e2003c21745b1859a38da2cdc78d071a1e8a29dcbd704da2f521e0c4631bdd09ae14d82328017002c1e085e91735036e06d8b9b04d62e5a06dc26f01b513ce262823288a7051c40443c19c5a09945ca4397812e367a1a5ca6f071a28aa128cd25046506ae57281ab139108c63e7838b0f990726305861b1c0235dc727404997a2250c604401b8092006c2688c1d1179006e00d841f00920724685846308d624020e4c429003501361ac8f44803722fc00d8049009a20d40e48db50c7e16d42298ea7072e22c20e4c04d009222ec47180d0809b01240268795072a08e4689404d89a21f1200dc04909e228e4024804d0035023e0d18e90809b10a45de84f90c8e171c25083c105c6080c45c401b811e332c024801b009a23d447287950fd22fe2026c01b0092204200dc049009a0d2c0f8801a809b13e431f861b0c161d0447a40498cee0124026841f085226d433489ba829320741c68804809b19dc02489af0292012404784d7009a260c06581ef122e03f407b80e1071626743af8991068e13cc779863e829301240f6404d809201343f38c2710a5013602484d7011e332c3288d1e809319dc0478ccb04620724026808f00920d6426b84f50dd6135c27a863f0b6a166a024c1c90462052402484d709ea18fc30d8251071a1f844d48913083e31dc4d2425189ae13d431f861b083e14ea024c4d7009213d431e83171d8d08c603981f101f2038407e80bd09ae13d431f85b50292355c4164049908e068426b84f50c7a16c4024863f0b52211c4bf897d1aae08c41288744839310a40e4432b943625ea0e4c1c9009a135c047876709ea052431f863d1d8e0c5c19541c98852013404784d70ece13d431f8ec70c3613c44d581c88ecf0d64706475f86b22be41cf8b4e8dd718f468486450a8a118c69a8a01090919ce05382e68c1f303c50486ea89ef13dc1a9834d10d513de42d834710b1101648e834d125d0dc63dc838d0f750c1e4ee87f0809b135c60e804c82d320f41c6883e809b023c6658307009a135c73084f30c7e16d40b484291a3e1d7a0b4c4d709e618f42d586450c1e18fc2d480bd1a8621244228169083e2142026c97909ae10a473084f30c8a183c20f804c860f19cc26b830706e23984279863f0c7a182c68487af08090dc618384d71cc213cc31f863d0c1634241b88405872a380c27b89b086e3023c18383711cc2347c411842309ae13cc31e85ab0c8a183c1ca8ee102d226b21b8c0bd0196135c27a863f0b520dc46a18823109e0bf41f181490c690dc626b85a90c36350c4278849068e0722183c08f09ae101418381ef01ee038468f8e6109e624341b8863f034e33ea183c08f1cc2135c2028d1f09e618fc2d48306880b135c05e80cb080a211a339c8c50ece19cc4be898b09ae13cc4b6863d0b5619143078169083e2692339c08f071a231426b84f30c7e19cc2da88c91996211a464cd1f06e22ab448648bf9996023a3b3c76709ae2314279863f12fa262c4d182fd07c63cc44894767918a023c6658ec70e8b135c279863f0c3616a40e4838d060d19ce05e80cb0ce61cf61c68846811f023c3a2808f09ae30743b3465190a602f4202408f811e194439f83530e79194632884d7011e13d431f85b5117e0d4c73281370e9522fe525871a904721243ee8dd31319194626b808f09ea18f46848823085219441a9869b0ef5208e26b84f50c7a34240478193072a0d4c328c69b0f15094601c84f50c7e186c1f18b1f16e204bc31a80b3042e094432847c589ea18fc30d85f987c617e45b84149834205223d0c2570f130da419d47479c66356c15d4743846a02f45b0408f811e1d140478747001e1d0c6a6863d1a121b145dd89008e871d1c3d78747001e023c3a184f90c8a151439f838d11f2139447b401b91ae01cc22e8e1903220eac00d47438852023c0c98747001e13e431f87430c361cfc1c687c511ee22bc0a3846b1bc91d1e047878909f219142a28d590e8d1e26214808f0f1213e431f860b0f421e52408c4f90c7e182c47a87951baa1fa61c68f088f13023c27c863f0c36064c3c4841f0d8a240434083e508d634ca3c4c08f0f121d0a3e1c939071a253a3d7c1ef099e1da65af82c983ee2cc2047c4d7011e13cc32385c704061d9a047c2c9011d1d7e362859b8fd204dc48c453b8fb626144c08c771219023e04786c50ed114e620f8980811f10a40474371921a051c3ed4149834e20e2047c14909ae023c279863f0b6a0b24524408f811e135c279863f0c16380c1ca41498ebe052400781930d8a2e3a0a4c75f1a0e18f4684819318222712047c08f001e) (ReplayFast.packedGroup 6 0xb2e27084e314890af61218eaa855b3104157428d8f8237f200fc01f14f9009614b802480072b8c001426b85ba37e2130c2df1a6d072616f81c884a336c40fc8d0484670e344a6422f92a20e3449d422d92260e34486422991862852113ca0f149908961488e0f021107e60a280e11ca9073e0418811115507161c8845f18a9070e3a881af87161d3208ec81f071a201a071cf2501310376227808100da34f4157829116e9032e1f78dc6800707bc001404d9d2a067a01ac1f904c100961b18028803f25640a38824802f0b2c1584003801e089426787690006033400f82268007013411284cf035e17642928003061a3b8c01a801703860a3479a82ac802f005c0138469004900d61148d2307010096007804d002e06bc11284cf0a4a000c771830d06d6009c0fb8159051a06541c380ed0bb209841dc8ae90492131401286d3006a3244647826d171100d624a80cb17222e9c5c28ba916e605d421980a70069032e06580a3013a2f4a065c02f009e15242a585c91afa038c0358b030a75000e0d782250006032c1ae80dc8007000c0e24025854609aa001c00f03ee08940d785d90a4a01340018565099e0094691822d1dba13ec1ea4025899e08940d78003001e07dc292804d002e15945b58025023a13fc25c84b704660a8c54d411d885615945b583b909f60d440e782a70239073e12482510f750096117829b09f62a6a001c225035e17640128027009a005c124800f03ee13045b584691e46024c0758d3d033e025c0b88261076e2c140e7822305520a8c36984950fe20fc415e8003071611b43c78be7064e2f0a0e7c4c5098e09ac156825105421b4a001cba716f62e045d48b73016a000a0d7c04d002e0924007801b03ee1a9200bc01715d106b61768586802f01342628c23019a005c11281ad175e17920d6c04d098a308c06685e9009a10ba08ecb9318d630f476c8bdc809b332c212804d001e3d02026cae9044a01340d681af001e08942ec841f039e131c0fb84eb04ae12ec180801b067e0e441e687490f621ecc3d5811d1e4d06be20f84eb044a105c0d68b2b002e00842ec81af0982131c275833b067e0f3c1d38d5301d6371415482a10f4106b60d680cd044f004402f8d2a844b0ed41858227001e07dc267842d084610a40e78301003613cc11a8223044208947118b31093612542f384491c3e18246848c05071a0e041c88ccc89e70c2c22a80270326003c113830102b2006c214842d039e108c0fb84cf1c4613cc2f38239168e126c6068c048bcf38d451644f399ca32cc11c8452892b33ac679826d17590c2e11383010616003c0fb8cbd091f0fc41c68ef70df6179a229ca2d08a624f21f8c6f913e90c2e20f800f044e0c0400d81f7084a073c18582290442095c57f834906be3c8c71186f119c608e4516430b801e089c180801b084a107c0e7852f03ee133c18582231662354c68b82a31e4612041f8834906be1bc467782e314e10fc600b80250042166a185c42507e2005c0108027091e0c2c1198c3b0fc1123e3ca8250855b131c2794227801e07dc1138229166235e406682210c460ab422a8d53092a0aaa156c00f003608ac0fb824904ae109415643b59af20332156c3b50fc108a603282290199089e00781f71662089c22a848f1aa5089e40e82ad044e109412442278856188c7058243004e009411387cf17621d1a311c44f1d562bfc066856b87ea0d8e791856a855b003c0fb881d1662133c29786391aa60924756836305520ab406580fc855b20746bc80cd01f2009411280eb055a0ed21b1c3630c46032c26384c51bc208cc06643639af203341f8830b06c61f1240ec81d085a0194066800f051e006c1468c04903b0194066828f051a00941248ead103a109400781f70a5e15946a9481d81d60a846e243b587020e1c16e83b49023020c042847e900b3bd45098a668fe32eac674826d19e11fa62318a2e8fc30d7c1a483ad146a33d2369c2490daa1b4c6498cb302be2faa3e7c44f15ba1bac22047c593fe32ea3ddc6d519791e8611983f3085d1e2629284fe8de333b4658843319ed18e628086388d4b2a0c65e462d9a4a0f6a25dc4bb1ad517966448f230c59097612e85e5189e025c4554093812602040cf462d898a15ac64445e788ca29a2221c60d094e0ff20a9c1530885079e1d681e68ad70a3c56e4449871a29b212aca550716288a0f3ca3519b907067268806801f2b1c0f3800f09820702007c2551e3214b42678975018e095478c817b001e377c20ac19901320e946208eba84ab063c6ef8255019a079c2f442ad89d61e8212ac19b15d2079c0078ddf1996033431681ad1d261314212818b0332179c2d8841504aa08a423f83a90892276415680670ad6283c171848d0c52167c49881630ff915ae2b586f10d4915ae3c4860f12621ff4619816316ae15aa3c4ca65047228622f3cae90976003c6ef8ccb019a18b426385e68de3183c4988c3308c61b42352ca651dee254440f86a514dd179e797833f0222179a316c4bb098e1e2412b842e8bcf360c797459b89d60fcc20c44159c1631b2197c415065d0946128811d823a09a41398ce684a333845d1826d19bd031e0888e06801f003c0638ccb06c23c646ef8527158e033457484c7098213147968db91b9e0a9c15482a1084a09441ed40c7801e332c1b2400f9112))))) (q (q (q (ReplayFast.packedGroup 6 0x151e1f48e3a89ef0a4c4554241847e09045ac44df97e228b221acaaf1cea10d2112c44f0449126e2d685a70afa368c0b389ed1d81014e24d805286c30d846a744d79956147a252c1b11be511a623b8e3e80a714b427484cb08820a1423482ef00e23aec16a82d90abe25d402982a90dfa27040ec449b8a5a11040c58c410a5a3c14142430b82620c2a220c1eb03ea083a20dc3e11c52250c21a405389d2014a202c4df1c062b545ff43d788c6365428e428f851e2bfa146c1eb05190f0631888a505610e8e11182b280332e145e98c6518f6006463e434f967a38ec5968b5110fa043c002413d976a33fc09e4339889e2cf4148826a860f0a2c45542bd8362106a0e5c501039507ee1ac81d31a1a19640fd83388023004401082bc84bb06c40ec401384ba064c009425d804a006c009825d1b6a18fc3058307052214042488e3b09860f7c2578387093603c458e8dfc860f000c009825d05e60f0212ec3f9004a006c009856b0846113c12e839503ee32e465b826d17250ace12187c11c35032e2d485b50de1004e009802507f2032c1ca84a506a619dc39f4231800638cc067c07303e2347c1da80f88197033c012801b1bce08c403981f10006004c1a083f9051a347c07c80bd018a0e541a9834d05662d9470a810f0c020cdc2aa8aff051e313c0658028856713dc46a8b5d080908c60678013068208c4287854707b108c606780250006004c1fc82b300360d04278842f1e2e134418384f516ca151c31f834f0b6a343c693829d028a03e407081e30462309c6c0434f882e0cda159c0cf00260d042a383d6809b053c34040138026033c1dc8c75191a2e745818c468027004c067802500360fe403981f102ba113c280804d0bce01fa0e0c4771e21004e012801313b5013622782af0566278c07e4013804a000c278801b03820e8c1f78013004a13c400d80cf07460fbc227804c8027009400d856b019e13c41b28b65089e0fe422082b3069e2ddc121850f01ea004c78d83da8883009400d844f0ccd0e8e1fc842e869f16f415941c1819e009400d83f903820a446f3856b074e0bbc17a834f07de343c07483a308ed0e9e148844f0b29070600181c1074e0b7c25043a789ae000c1fc80250036033c1a781c109a20fbc22783dd07ae143c772828d08820e9c2f283011a4e090c6af8ab91975179622f8d728883110406744d7804a006c067834f07de113c26b804d85ea013226bc0cf06b21106012801b069e0fbc22784410a1e0f6c503804c8883009400d83ef08820a3401283f9003615ac1214441804a006c227866705650d3e1fc84108383070461383b684d709ac22040cf800617941a781f1004a13c400d84d7019e14bc31144d789e2135a067c4f511ae033c37a434f869e179226bc4d714711796012801b0a0213c429785e50bd305740398d170bcf2adc1bd8a968bcb0f0401281c500350f063fe8c270de900960018024852b38f414a41c988c61a6c1e081c90ca516660f580fd1b9e031474744b78756386414244499b06083a1fbc2a313d10ed605c8a4e804b063c0124183802a056a0bbc4550a5634ea012c0250306066c2f28cc502ee1a4a1cbc4b50dc10d6e0178598851b032470d417f80da0a346124177984e0472012cddf0306066c2278025072e35a40bf84c3095e12dc1f781770c96111414885e682ff05fc1cb85e901d3113c1488e3b0e9211dc6fc40259b9a142c6ef819b089e14040c181eb0da61bec26184b707ee0fbc07483b5067a11141ad80f70b4a031401240e98306066c1f785e709860a445a88e6f01d2112403882968df71b4c6e6850b0336060c1fc85e9089e14041488e3b165a1f3c16e833d024a363471b885c8da737340c1819b0df6377c0c183f90bd2142c2278501052238ec59e87490972131c67e885c8bd31b4c0b485e911ad1d2614880e707091bee26183ef167a179e2f386d3984e1ff22f3c8830bcd112609d8dcf0172293c6fe80ea873b1f441c687cc8307063c0c1418780e6373c0878ddf030d060e1ce819b03d6060c22484f90c7e16a42da8efd0de21b4c3e9444983060fe40cd84d110a6112477083948df3151c75d4183830613e431f8efd0b6a16a4296844f1a761be40bf8f188df314b42278d1503d62cf43788230830713442a386f882ff04440ff817f0306349a37cc52d089e34540cd8ebb167a0b7c6b783b68de3352c6888ec087fb37ac1fe45e590a6309c0a444718a5a234a0e2cd67038a14c2178c2511c7616ec22f85e482db2d540e28d4880df37641798529089e0a44037816d055d01be22e82910f2212c42578381070e38ec087847308e20bc4037431783460c5a369ccc50fa91a9642f823910dd188e3c884b1095e38ec59e845f1ced17a66da863f0b6a342c682845f028a349a2f3c8770cd221ca2f2c65b16a9159622f8eea8a83211c61387da8a77051457744f387c230aa245c5010915031e28680c6852b37d414a44eb820234b2071cddf032a038a267c45f1a1512ee6f18e1c869f13c432f8c27069d0c1e18387fb184e13da24ac1eb1dc5101620283471ce511b604b8d6288931124429446998423a7a224ccc510ed0ede7258876876b36b47494363944e281412589c886a314b4771433f87d6312a091c13d0a82048a186c3ef12410c2e79b8dd4801b086c0068bb485970b2c47484df1205) (q (ReplayFast.packedGroup 6 0x15408380770002066c0c581990032050c78180550016036c2af820d02a607ac31c8773055203e42cc80610176038c1d4835f084a123a02acb9300aa0b640cd818b000200643118cb880ab066c0c58199000200640a981eb041e14340c78f191b32043c2d280df0a4e0d7c196833301ee031404380550a16044c0a1833d1d5a104c245414399b62e841368cd28227117c2cd842f0c3e123a00cc2cf00323c6471b40018332062c0cd800100323c6469440198222050c1434001803200045c14019800200645cb80779bbe015200cc0190002062c0cd80770226049e5d0840b1715044e00c800104023b5c2ea858b173635d40818b7880ef0cf42048ed70ba20bb403b410793ce017c1044077857e086c79d8431050501560a981eb05b20a14088820f01be14342b682aa803300040a98b98800306c40a9818f000201dc051809d014a32045eb805f050a0b6416e8c7f1906086c00c85d105da0a0c21884331d2e31a200cc2c718cd000606c81b1033201542a58d7d0032044c083806101da0a144f381e705b22b845ea80011799041e089801900aa152c6be854902a6063c0c581571b8a08246388127020e0af2093cae11791041e0f38045020e2c440ba812715c22f3a0abc113003201542a885f10a9215bc0d881530332017c14289e7056a0b640ab8c8118ae30dc17381070c91055e0c780550aa217c42a485c91b0e062c6378c7904363b5c141843108c210cc174815718d1044e02a854f0b1608040898f0d020230bc02a854f0b16080478680190a9635f406c81b103320184076828513ce0b645708bc7178a00045e0401980aa153c2c5854b1afa03640d881990316080478c8d9905b20b740d68c3101da00647868ae117850af65708bbe83cf2b845ec41ad840206b20d8c20101fe04440d6c1ad0146029463941ad80aa153c2c5811318d5054e100806505aa0a1407f811102a6321c1ad8c6a82a7080403282d5050a03fc088810f1e32373c14e8ba916f22e040a98d751709054e2c38d890b12365c05a889301ca0c840a8c36b0759050e030808b0285045e0c7842b1e0e07d410082bd0852107c0a988c7050a11340d88e5702a20fa43d18117035a117c1a4835f1a16079a0d6c44d060d045e0a884f706d6054416b847f0bce09ac15a834906be333c66b8c7519aa337405383c30436041414081ad022d054e214841f089a0fa474a8152857b11341f484291bae0af420f815283eb140478c81f506e6377c29e85d9033606641428379085e082e78c8501041618ca1bcc4ef07de11a21b9cf1903e6063c1b9806503360de422788aa86f3022c032806315e50dce78c81f5050a0de40c781f30a5a113c1b988aa86f33c640fa852d03e631041ee83db06b20b541bc437399fa0b741ed42f1853a18620a5c37305e227f4685845f07aa27e40e8800302950f5620f86fe86e70bc44fe800306e50e3e0a38b191a950bc64e48703085627bc495838f11a213740d383d5042e1dec38589c907220bf41c58db313be0f7c1f182f113f10f56265852506ae31441d9c50315f20e7c3cc8e5f07a90e3e75b877a86e727bc4338c270fee13c4340814b828a052a10bc21707650c362668418842f0dcc10b89cf085627544eb830d0cd227421b9c2170852273a10bc30d13a2358448f8529016619644ea40b383460f8400e8b9f1a02194c1e4860b0b5216d431a83fb1a963b040598313042e0dcc29f838e8cb30c346b08529183a10b44eb452992d2247c0d1830d13a216bc098818f0fdd146e09886cf1b7910e677e840c861b109418643b38006216a186c30d08be342c4eb430d884a275c001885b061a1fbc20f8c27139d0c361d98451083e10944eb83b3072a13b418643b3884a275c4e98db50c8a108c36589d4867720cc1c688308597012c02e82bf1b2509c619d833706120eca038c2af055601c4121418d8d522384138890908aa14ac68a838b071a23cc47d81951e4a0632138c2cb00de09c2165c51b0f8d01be47087af052210e4484843f1206113c2808b650a5201bc23788e90596354c3e38235106e238445982fd085223fc32c83e106861822312c4a71e3e37aa21cc8b3000620dc312839108721ee2312c625000620dc0d18e6d0a42051432985b51d82038472a851b0c5e1f1a28dc9070f722384231815d071623cc00188370a3610e232cc13115b5146e3e3851b0ca622cc2da808e8c6714b459b451b87220e7c722851a887322cc31284390ca618cc28e890716ca391221cc1a30b6a186c76081df01c2051472a890708721a043e34633916614742908e450722384a312c45f08c611944838d9b1205188e1368cb6858b0adc31240099b22361c19382c50012100a0b7c14d02dd180638b8729184e1d8a2fec4e90f11179e168847e8a7b014c26681eb0b4608340e9441983d6168a1baceef0e4d0d9e1ba841886c30b7429e405380a60d841b389ff03a607d40cd842f081213b412e8c750bce328c5ce80a3031e3a4c1428cad056a18ca2f3c103188d179660c8c1304ca30521b0c05306c1135e1c884d682b7116c6c7815a85ff116c64a426385f60ce417f425f869a2b7a115cd2304c6097c11583808b7b17f4546459584c63b7472882aa882b062c20a40538926014c1b2457d9442147206bcd4d0c7e186c2da80d68aab117c2a3848e81af035c23183910871) (ReplayFast.packedGroup 6 0x2860ad8503011e02840c0848103ce137c0a4811700dd079e00b818d828e068c0bb418182b6140c26681eb02ff149c2d1408f811e388c08e81a302b6005c08e86950212051c28186db138605de23181df086e16ec24f865b0d3504266f88a62811f07ac0ad8503011e1b7c00b8a9502123b6c26f410982ee056c00b815d011e15ac0bf815b03d6140c36f818102123c5c71d41819e2e2cb2084c45f02b607ac28186df0522005c0ae8a950346018c0c0843d0dd6042409281e71cde1d2425c811103ba06c40c641e7802e04c405d815704c613642cb417783d6056c281808f0dbe005c54a852b02ee34546688edb09be38ec1a78473092208920deca69071a2892047c0170262023c2278a9519f2137a047c69508aa023c00b81311dfa06f42d686051baa10040f384251449079e1c6823913c906f66de81b9045e128c7a487c2811f005c0988455011e175c1a5408f802e04c459386091b4606f4047822e837b005c0988b270c1606ae31484e4832322b41c688ae82b7000c37a801702b630140c88229083e309c307419180061bd40ad8c05002e300430784290cd2089a0adc0030dea005c0ae8695084a30cc498842d0856123c185860e829b0a4422e8e3b088a130c0a6815b16a104761198934802f005c0c7811c8293151c22f81b0823b04740018370823b005c08e81bd1b6a18fc2da85a9073a07ac378411d802e07ac26586950a4e06443fe814903e60e74281811d0b4620641f1842503ce11840018371034613647a4860b0c6a0fec17d831308361ffc17187ec8323063c00b40fb81f605145bf4017802e06ac0c88003050e2fca0d5c21f002e06440018193052e0e3414781ab0cde26ac27c84a10c7e0b7c3058e33057608d41488e01130506ae1c6828b040e21dc0d582ad045d0a3e195828f044d087e00b8191043e254c5f981f10286081210fc01703220a5c0398f3906560ad42688db50c7e186c2fc89a7052237f421f8235043e269215ac32b0a0619bc2978cc51892345c4d3845f095e38ea159c00302d10a5e0148ec7052e25340a98003111d0ab67908de8852f00a4763838d126a000c0a988708527000c438428f840e0a2e1e483c51c2d081e25083c7040d0a1e0f8889702862a52104cd4b0b4e368c0f2c1a303e21a040a281e501c22bda102c003112d064600b81bd1d3608240c882048413005c32781bd9d3a20220c8c1bd00060dc40c8811d041205241ce8519077e1ffc41084290d1e20620dec7fd073a000c1b88191023a08240a48283037a079a141c1a309b211ac1f28dab0ca616d431a8ec105f6307a104c4550ffa0e742148291103210fc0f384d907c2082422f8e3b18aa11142618391028a2d440708d50841313641ce81a31b56194c2d486351a16352c18a880883231ff41ce800306e2068c0c881e70506052414883ef1a1e2cb422f81451a160824736428380060dc40c881e708c606f60de8a0b0a4208261df8820837b000c1b887fd073a194c32a85b50c363b0455680e1028a06f418482090393136c268880e837b06f40e44209873a000c1b881a305f6185c1f181c9883e20620c8c7fd073a068c26c801d0ca616d47608aad01c2051472a814907ca397460f41838196194a00bc0170412109421681e7023a000c1b8839d09b2007432985b501963b04556851501c205142158e55103207240a44017841210b4039845d0506132c143828b1d923a640c18191002d060e039845d005207c42818299070212e4263818315850a2e01481f11c660e8c15d42879bba0eac70c8f32850710ac21282831bba064414384c30522315407482d105750a1e1c08e8905263cca141c45103e201cc1488dfd04d60fd415942098ffa0cac1068153041109461f1869d094610da106c6e311d5082600186f483e71ff422a8ee283cf206c1c68802837b1ff472a83871e0205220d8c4dd0a3a194c2da825083331ff4307832b0dea306c46b40eb868a38c2006c04b00ba0032026c28b0ace187a014c4cd00e600a44538d1680531a042148d1f03e22bdc05c8029009a05e40f88af700c2347c05c80eb0a0a00a4039845b02ba13340738bb306120dfc156842b06be0d245f140eb83e22bdc03084b90d0205e407580e702b60a24799415b857615841c040eb88521a040f88af71a3e02e4014804d81d6020404a8aeb00060aec0cc815b07a6037a014c1b107d23ae4783804d005106c611f828e835b2bac6b2415b83e201cc06782ff02b5066617c82ba82cf0a5c19c4157820e257a0a9cd1f017a2a946a5410782a6041c4dc82030b8216d45568ec101c205143408827028e2a0472a8a5a828701cc10185c10b5216d46a58b491d81044e366869a820f063c0a9815703d6209c0db81430b4e368c0b3811301ee03840834167904e2a04047895e8287050c53c816717be240a0b3c1670a5a055a0b3c16702af055c53641678f5a37340f984410e1a31040008eba82af0e3451441538006228a0a1c1eb099a11641a88a5a8227063c36388a303d614b42808b3714f2394c05e895f037a16b43028a2913ee08e42004107914614b40f580fd1a3e019c41381070a022cdc53c8e5302ce16840ce8dbd12bd041e4138a8112be051c3768eec81c7133420385070991036e31c8852817737ec23b40778006214a02ac2cf0dad006639e884c8003066c0c581990032))) (q (ReplayFast.packedGroup 6 0xa74041c13f17b500fe04182211ca2096c16c803f078214341ed403f844200fc5fd4083993600ac605831d0772020c61c40859d662b3416240839942318c053802b1816326c01d80c280d730e40578c6302060b4a01bc031177100ae01b8c9b00d632840158bdb18c603b462c8101002e0ee405381150b1215347598b8a80d700dc64d802b17b6318c0768c59020203cc00b83b916262c545c58031014604542c4854d00a209d410e8ca2806f00ac5ed82a5006e2e2a030c29f010a0b9a01bc02b17b6318c0768c590202005c1dc8ca1014e04542c581088057005c033803719362e2c631810b18b2018405c802b1942020c04f874504ee14341108ca3019a293c1ac88a48057042c62c80ef18c62e2c01b8c9b002e2c4c58a802b19460a8c03f402b805602745898b15054601ac6908559194a162c172410b98c62e2c015809d002e0ee4562889a813f0f741ed856d0e8900de01b809f18c500de00b8c39006e0ee46318ac505c1020e05380828213153c0518da11909041e190832304b60b6465240a99c56152a04dc2150479021615b8c9e80db02a45ed8b8b00da026c041c44b0056076a040c327187101f60238c3880db01b4650807d194609dc5c5407d820e01b4650809b010a2c4c58a811d194a042464d83b104422c2419783211872042c63183c30102302c020807d193102062b88eb480fb0204041807d16b207fa084c06d0212328208ec06d1942041c2b68c9b021309cc5c5410780da1d12074cdcb0157040c61c406d81562f6c0368b8a811f09d41378c9b08ae3272036cad70a9635f45c580ab17b600ac04d806a80330f8c03983a105be10d200bc01700e2006421680030d25006600c81c7011e01b400d8204802f01c400c81c7011e01b400d8017023a0d2a00bc10701d201c400b806d0032071c047801b026e16dc0ce8bdf0212270a08ec42d09bd04262168e22820f10a40388019038e023c036801b08561202074c07100da00640e3808f003608bc54a80e9084e0472074c019002e01b41068071045e11540e3808f00362a5437381ef02d206846e087c280e301c4159808f00da01c400c81c700362a5421580190342005c03680710f86370408e4071802e0574036801900e216cc084893080e300640d3801700da045c0ad406d803203a403880e900da023c08e8429083e05da074c06d041a183c00c84dd011e0cac074814503a2117c62940e98032023c2d9832a80db023c00c81c7002e05741fc806d00060662036c01900da01c6148844f0362117c62a8445072205146a48dc31a0901b600c801702da000c329870102d1006600c8149003201b45de88d7011e03a43dc801b00260a4447a861f083e117c0b9807081d303a4212807081d3006400b819103463bec21588f480e3006447e406d803210a447a8013085a1ee200cc08f002e0574083800302520064117869300da1a5c141834b089e0a44038406d80061a4c00b822f00da0d2c7428131083e270a036c0030d26005c11783ef083e2cb44e18145168100660948ddd002e057400c856b052206241f7841f165a1f3c00a812501d201b41218dfc81d3366c23a83ef09da113c05d80e9022207720c4c12900320a4400b815d089e023c038c177039e0a4400b815d0ad6113c0388d2905f20b4462a41818522113c71d833904d637e4258838505a221d431c41778522113c26683e9085609ac6fc852f070a013407886388033005c0948003011e05dc116815b003206040c4842517e626ac06b4189811e22d20c0c08f002e05740948177045a000c00c81a302b6118c0a38503081213641f28c77182e09240c4861d099613a430b8caf05f63cfa0bbc1290213005c00182030b8217142df861b0a8a342400e81810212214c0a3869b094605da0c0c7c308c6310c34d84890a4209fc26d8391077a2c0449f4109840617042da80170cba2ab409881470212107c0de4129844e04a4602808f002e000c37a832b0856183c098865d041904a600b80030dea312461384650251056e04781ec820f056c047842d0852000c2118181020e3b1c711880501a1041e00b81ab152a041c28d88968357005c61388530cbe07120c0c0170862062426881810356309c3528b708357005c08e8a7315de223a0c0c08f03020eec7634189952a041c14188968303005c613865f031200620adc42d002e301400186f5184e056a0bfc41f02ad056e214860e8253183c20f82288033023c00c40a189c21194629408f83ce05fc04784ed02b6377400b815d0142014c14688c703660fcc1428085051207041b081288143056c6ee84b6811f05fc20f815b02fe06046cd845f011e00940504181811e00940c081e70143028447a4181811e0604295802502fe107c0d541e7883e05fa0d5c9c308c604220c0c08f004a05fc0ad801709e2140c0f58b37023a23d4050845f1b36042409b8da30c7a20146a6417f833605fa094c3810986140c1c08b010972131c29e8d71051a04a461d417f82fe1044047417f811e056c2aa8d0a8293000c19d4117828e05da050c15b002e04740478a0b0362194c08485b5026d023e04782050006056c0f585030dbe116436d86950142023c00b88530d26051c2318117071a21c46f284250c3606ac4484117828e223c43786d10472217a050c2b3011f056c28181eb011e1334050817f1529) (q (ReplayFast.packedGroup 6 0x149420e873700f21cbc02287390e6239c42de830280f31cac3978045045601e41f4818080f31cdc12580450e7211941248cd280eb149400b406f8066132c396801707160d5c29283b30e6100ce019873a808b00cc216873a806700cc3998cc3008a1cc2036c02500d707d400b4069998a214a030c00f10a5017e0018868808b342c327839108be3154372885308c6011200cc46308ba006202ac4630225014603788f280970a9c07c404790ee392c022c877008a0d4c0a54045808a116428184cd10ee0e3444a897501a22152022c8770d3e1a8444e804710fe0d1c17e84d50b1a18fc31e860b0c360edc1b5804b10a601141f18dd50bf208ec11b85f30f7a048442081471e7a06a42f0843a80970edc023887f10ee0d1c0e24047913a1aac44a814b10ee0d4c27c863f0c16380c2b483b6808b2dc4429403f8172023201dc14704a100de212873680670ee400b402d96ca005a015c1f100e603ec340400987ca11ac004402188c6136c6294009828e069c21b400798c601f4004802119420f0c0538007193e0b04082805d0c9a30e4010800919420f0c0538105005a120c01d8ca70ae200ac60580af0066326c01b8008807705c4010810b17b600cc64d806d16262c540ba8c99192e05ac1548773033d00b6010800919420f0c0538007193e0b04082802d05d500de75a840306420b6c64e40338042002465083c3000e327c0428b8a805b29642f74021801204140158c0b005a00845ed813f0066155c1c98d9701d900860108009020a001c64f802b181600dc64e803b0596365c0614037807e00dc0108007193e0024160810500ba01b45898b15009603bc61c8577008e00ec03d402d807e00dc0038c9f005a326c10a802b18160024160805117b6015464e8211008901560038c9f058201b45898b15009603bc108857280a3085409f85530501012e16682a701e201fc28b82f90a460d7a022c021000e327c00482c1020a0174025803b1b9500fe0038c9f005a326c10a80090056302c62c83771c4e160c2ba8d408077028c5c540378042001c64f802d19360024160810500ba328c01b8b8a804300ec0368321007e32743208171059a008404c804518b2043464c4045801230e403a8007193e00b464d821501a6178c6a0403f8102002201dcc390056302c75a8b8b0aee0422016cc39001200b40668050805b0c841938479193900260038c9f0056302c0048ca300760afc1618c9d194e00fc5c5802d177215246c880451936088461c81071d6901160048007193e00ec1618ca7007e328c0158c0b171600b45dc854b0b9a0c6c04d403f9946023c5c5403b8076326201bc04504ea028c6b68036807700246518007193e00ac605803f193600ec18d8215171609d40548036807f00fc5c54051854a2f6a01fcca5022201b401f82cf1572325c0048ca3000e327c02e802b1816028c028826f011e3274653847902ea0c847418c3880a3028c0158c0b005a3294088806d007e0b3c55c8bb90a9635f41528bdb0ca201a201fc0091946001c64f802b1816328408580a707962f6c5c5802d010a09dc5dc8c9b0aa217c40304009994a002401f8745194a01b416783cd0db100fe652802b181600fc5c5802d014601442a58d7d00aa0a9404140558056302c6528b8b005a028c02885510be215240048c9d1942042c5ed8c390206052402f8007193e0afc10d8d87049e012c02e806d0bba05c404c82dd194e119c174403f800e327c0048c9d04360afc03c824f013e03a401f80a31762049a01fc0e9000e327c0048c9d057e086c01f809f00d6012c02e806d0156372c0b8810100be015464c410180da03a41678007013e1262074c007193e002464e82bf043600fc04f806b0bd601e4127804b00ba32840538ed301d2120c204817108ce317c653409f800e327c0048c9d057e0ee41e68ca1014e0b9c2f7858b05c230e203cc03f000e327c0048c9d04360afc2e88d9d0bda01ac1dc83cd0ce63282035c2ed000e327c0a88280807f002464e8007193e00ac60583211d8a047461c400980da0024198803f1a4a1094198835e80130b641e682f908463492003c00717b6318c085809f00d5001e6318007194a041414e8ca10012001e0038c9d1dce01aa004cc63014e32940048114800f318c0038c59020201640928129053a3284032806d00f205c404c81498222326203cc2b90096029c1e4864c800f0494094829d194201e464d82650572318c05382a100d601940368b13162a043c04c817101e2145c1e788a1064230e40818006824b0a746508c63014e0492094c29d1942318c05382d5024b32940048105022b0f0c08a411d9a5e3ad2004c585023a04942c2811d025232940048c38825301e464d8265024b18c464e411d864201e464d806b1b0e36445648c9d066203bc6524079853e04745ed406b824a3284651807917b60a7c64d802b00d6302a092c079053a2f6a03ccca30056302c631810b0532326c18d80791871047614c810b994200ac6058c631872040c1e4803281df00ac60583211dfe30e2066c02b18163ad477c8572813f00ac6058299053a027c64d8bdb0aae15646cb858b0216316406680ef1399042e0158c0b0162226c1c484ea819b00ac60580cd021e0df41d780ef864203b675a8c38819b32740158c0b194a030e08280811d1630e204fc02b1816) (ReplayFast.packedGroup 6 0x15e022876b03d6113c02b86790f1a005c1c5852d0f3e345469d8291167a06547928b2d186a061c054809880af01140cd876a808b32a402280030066015c393805b0f6610a41ba8da51cd63a1407081451caa1ec202dc0030066080c32e85bf06ea342402cc01d02fd015e0018153006500d628a82a91b8a0ed407e402380462d8c02c8109006a017402b829100e62f8202cc5b50006041c02b859f024900d601a802300b2016c0114035804600d402dcdb501e218fa01ac0230ac6030c011805b1b6a18fc2da803480b7008c085849f094e13d431f85b50852016c0ef86b48217017402d843a8213000c2da84fd0216173c084410b8b6a1abc2e784fc82130e2c35940f1800616d407841078cf6173c33f40f190a6173c35c40c38046017402d86911b6901662b18b1e806b016402d81e30d75008e01a859d1b46008c02c805b03c61afa01ac023006a049c34440358046030c02e80570d7e041c2dc8613006a1bcc03980290e0e2c7c3878291029a2fa417b8354806b0424011c0170996149401a8baf1a2e017402b805b0a0615e40398ab500462b0201ac52500ba015c02d80350af236dc55a8b29053a2ac41ed4035800604542ec811d006a2dac0898eb70d921c2c1c880f102160482093c057024b016c0b1412180ba015c35786ad0d620d1414d82a717dd00d602b805b02263adc38583910bb203c408586af0d5a1ac41a28035083a1ad411c81648217015c02d810a81e3016402d86850cfe19f42718d50806b1ab4358805900ae1a1c01a824b17da03c4630411d86ba044c08ac67b0d16016402b805b02c616746d181e28227015c02d86630cca042e37685ce8187005c296810b01da0d74089866300ba016c5d781150a0615e42e985df0047008c06141158996345a089c15d001e132c089855b022a25d2089c0ed06ba057429681eb022a2dac2278b370cea044c338411580b615e46db85d28217042c00b81150e1e34c425886dd07161bcc0c38b3c822b000c35181150e0e2c7c31085bb0b9e1afa08ac02902171a24085870f00ae016c00186a3022a16740b1411582261c1c214871100ba016c3018b4a8227015c02d855c82171a2400b805700b6082c383800303ea1a8c2c986a682130e2c36e41078b9e000c35140978006211a044c097060d01961b48335167d018e03180650112022c5674105811a21a2081c6f700fd040625d8bde81f7000c43d40ef847234e2076c493002d03a60018046819f000c057409b800621ca013c0270602056203fc01700fe10ac022407f800600cc067875703861d3403880450ea603a403f83570e9e1014212875480ff011429284cb0766026c3a78759080a01fa04dc09b0c1618a46ac40cf819e1d4c21480450a4a070c1f4841d0301033e001803301d201c406782390e9903a6022842d006e1d62067c3f9000600cc0ae8e1d0ad6182c314874d07161d441d382df05e612343ac40b383e2072a04dcdd5000604c4019407f88421d52022c09b0c7a342402287590eb6134403f869b0ead01fe038875b00fe1d3c1a681af038a1d42022c4290ea61d6c02281930e2901166138044813736d43ad407f80fe1d5c04d87530eb610a43ac874d00e20d4c362407f802e1d345b2807e8137000c3ad8033184e1c546da86450a8a064c3ac80cf1d1901fe1c58750806f10b404d818f0bb2117403884250b2a00dc3aa81530ec900de26c80370e9e02cc3b0403780fe2a34232824b1a7200dc1cc8cd3046a08e416f82491a6e1e02066c07f0039026e038842d0e4a10943918ecb0e3608e470f84250e4501c6038814b01360334076871901d21d740078033184e1df2076c0e90eba01c40cb814a81d33ce4066877c80e30114066877d00e2020c6da863f0b6a309c38c874b00f72bb4015c0bd005501c603d8779089a1334066877d0a021db4038838b0ee22d944ba876f01a21d72066c42b09960334293807b0ef201bc38c874b001e00cc0d180831df61dda069c42b01050336066800300661d2c38c875d0cba04c404640cd83e201ec3bc84510a022dac00b407b819a10ac03d818f019a034c26c877681a71d74069814b08c6314a06ec42d029501ee38c80030066020c069814b00f61d2a069c42d019b0114066814b08521df40418c2703261c62066ccc50ef90136226804c8187140c0d640b988a205ba057c047115102ae23a8f1081530bd406e40a7899a0cfa051c531028e3aa41c88e9101c22afc1c2409f86ba124a04dc42901050236041842b002e023420f84290296026c685845f0daa14ec0e8409b8cd2107c493408d8852272c0a5892d0346133422c80290ff20e2c4f0850312ea25dc08b820313f617041f48b2d0b6a3c7a042c1eb0dbd020e041896f010a3ce44f840838336020a042c42d01070234465808313e2021400b408389a213d431f808312de003c4308925011f07ac065408d802e02341c881c7072a27c43858774811b020c4b781eb001e21846a4865301962492042ceb70ee9020e0a582031afe170c232860713d636d421289f0810307d40e6407f87c2119432986550cae182c30a85451c3e0354132848480fb0c44429407b862204c46ed40799d1a1d0c68f406f83d2072a022c003006500de23284f30bfe1212019c033008a1ce4037872f0e5601e439a872d047234e401b407980de1cb400b872b1cb6)))) (q (q (ReplayFast.packedGroup 6 0x17c28883c11de218c457f801100be144431883c11de20aac033802280232cd402a826d16760154134801106f62ccc1528ab68023057402f801500c20044320863108f23b742048023151e2a745508daf15222aac01385f5152631342c8402380be004423c8023093a16c41dc8af5015a0464048820115e22b4a011c031005e2c2a008c01100aa017c26685130a16132c24e8f0302fa33f424b8bb1041e0ee4469847d022204341b280d90ad61f040118abd150e09a455d4023899a15ac3e08b7d01fe0154257829d0f9e046c0118a9f161a2bf45818ad8804701c45478a9d154e2a245458213007a02d4011407184d22c2c5fe8afa80c32cec02a84cd0996028c0384015810a057400a806700be14441e08b34802b05e40338055099a14441228a97013a09a4136808716a62c3c1578da1044615241218d8b002a0554030408782f2004402f84cd0a26142c2658511015a12740cf8f0317620b5c46982b1010e0d92011c3270045021e06c8f230f810216583815f1645004626685110021018658d80610bea2db2032c96508c6258a02fc0930316023402a80650116025412c80b700bd019604980651bbe0a12032c08d00aa034c049808700ca021476480a31675034e0cd8093811a108c04940a388122a5c0038b07014a09b46d08b350a92105c6c585f51685024e06980a3165e024c69f40d3965e023405180d302220374032c4cb00ca2b445838a9715ea0ee458140dd80aa13343308ec901b204e459d8257152e09cc3e08b3281a706140fe40b7895e12b467e8366814702342598bf4811b132c266807180e210ba042c51306b211c203ac46b00e9020e53a846314ed01d62328a7a80e3144454b849d16760154139826d16662cd46278ef1055d018658d8b6d08162d6a02fca97167609b459a40558006048402a8071002e3ac402f405580c201d400b805f09d22334038870b1a8e017c00b852500c201541cb81f10fe604c4069407580c20484431406180ea018402f80030f6e10b40a5818f00fa211203ac0a300c201d43e5807d0fb2015402f80850a1204a203ac4650906102402a805f099601d40f880b30a2e09245a2407580ea017a03ec4651afd018603081130296020404640618006044c0a5846500fa1364417883b18a6007442286530c3631dc035806080fb01f4082808307c2000c26c805f0226052c2328c030d1a211441d80a91b56175c0d38057042e194c099812d0c6a02dc17e83050c16042c70f407d80be028406e406180c225ca02ac45d020a020c02a81250006211441d87b7027e052c10185c1089e186c03e4125824e049209fc5150a0e1adc02f412788ba015409387d9089e25cc6e081a31215049e283805f0a2a049c35b814a824f1174093805f084a1fcc093845d0a2a1f2c094c1830039049e21c81310cba118c22789288103119421c405588ba015402f800f0a2a0204768885281031454040805f084a015422c80831da2233c3fa8c0313e5049622c80828243109402f405580aa028a089c42d00bd0416215805e80ab0204082805f084a233426e8054820b136402a408188ba017c274850701520204341853d1d62005a040c05f084a02a46b0842b01060204051847b001e04142eb813110a620ec7a4861b1e79041602f842b01061094007808113e6249c76d8862815302a407640a381ba017a040c05f0a2a3b4202fc05f0242000c04080831b6a18fc2da861b020a214c268885906de399c2fc87b70146044a082c05f0242005c040808309a2309c6da863d020a1fd43f68317022504160418db50c8a151431f85a90c16041403c814a8243005c02f8081072a07d402f800302423ce4422412180be02040418125184e0484041814b1b6a18fc32285450b52182c03c412580be041400b412180be3ce43ec410580e236d431e8d090ece1b9410b839109aa147a040c3f9011a10a40a5800300be36d431e8d09003a107c431405f80be24b40db808112ee054c3fc865d02620412040c0170242082c0404121801e21a4496812113f604940c787f8824b068c08b814a824314cc02f81930ff210a40418131125a3a147358da503f227ea08ece47012d0146028890681f707ac4328dce80df01bc08e8a3a80df01bc0c98a43000621ec07d81571b6a19142a2863f0b52182c03c806e81f7280c037838d146e0e2c51981f10a0611745b5406f81f6047451d880b026201bc4c7865d12810476215811c80df0484037842b147501be001887b00de202c090869514823b6c4a0406f8242149c265812500de2902092c121085a290c21580191475048607d8157023a28ec6da863f1dfa063c405411d82ae280c10b835308b2280c2668017071628cc281897501a2263a04bc003108e025c08a89871b6a18fc2da8681028a24343218708822b04542128980812f04544c08425023a25fc3ed8987184e025a08ec539022b04544c284651a16261c08e842b12fd04764b38115019a261208ac193085204542168986822b000c2a0897e82271f2c001892d0106309c41d402380462a62085c0230b9504260118534820f008c29b40f19dd2055a061c813110d02a61ab8016813310ac3cd405d884a221a02dc58102c1015e26e866c808b005c022876b00ae1ec40018033031e1c9c02e805b0f550176022876b03d614b426684591dc632a202dcedb00fd) (q (ReplayFast.packedGroup 6 0xe441b682fb04fe02ce1c0802e8133026402e8cc50fa502c6003812315590266036802680d7009c0128003198a01ac429405d804e00946da863f002e3bf402e8099000607d404940999b6a18fc77e80e880bb36d431f8efd09e2312406740279e72000c02e8027005e02646da863f0c3600d402388390cd20c444288853013f133c6cd4099984e017679c811d1e72000c3da87c91b6a18fc2d48d4b0c7a025c02e8319038901763e487b50fce025c2688316806b163c00b400b81da01542838ddf013e00d478c80c7001605ec620404b868a015201cc52d089200b678c8111021a01740258eba803f0954001889f003e26cc4ac8153104a000c44f81a3005a29f408b828314fe108c0ab402d805a28fc4ac84db0006227c0d180390a3e194c2da80b303c100e6001889f0346136c1b5870507220e6c04c85a90b6a06ec0dc81df03c202c401c811f01c203941c183850afe0bec083863507ce0a4453e4099803e2a8c4d9401f9c46063c41281eb0402140c00f852d11fe000c44f81a1011a026453f8a7d022e256200fc9b3031e26cc29681eb016a02741cb8501003e13042808d71164902d628389b303d602d40468a7e816b000c412852d03d6227c0518a7d031a2562059c9590b52352c05e80e11e3a03d403388250b3e058c0a28e55003d002e29283db0016109469240378e4200dc39240a98166264c21680a8816702a402a80ad131a1094066806e815b10ac054c055000621244ca80a9131a10a401489930fba025c126838b005e243c06b81c5132102a64ca80ad0c7e16d42d480031092309c05487dc815b01544ca824d1a9902a6015890e8023004405940a3802218e204ec01112e902660088790812b0044129409180221dca046c01116bd021e00881b480f700446a2407180e2003c00b8011003611644ba84bf096a12f426080e307ee3aec5c68b3080e301ec017800f00e20e2c6da86450a8a021c46f8d55083e2372043c00f00f600bc1c58db50c7a342431f85b50b52000c00b8d8f16aa352422f839103a2187c0a28299053e0f6c682813b017a350c41e407b801e0fa42678e3a80e310a4007405d802214b44ba8f19092a03ec5c68db9005e0bc41ed400f8026003c02a80030036017404b83530a62359c1c8845f07163154017405d80ba20d4438854317c90176068834106a6005c46d89351546032c2878e2507b1003e007818f00ba004401281eb0e42005c29686390f4e02343a94035802200d44ba405d80ba353431f85a9001e00946ef81eb002e14b478c800102f60f6c6208a171c0901761a080ec80a70e2c017400f802e0044007819b004a227429681eb198a036a017c02f0856021c02e807100220154043805d133200bc08a823900f6014c45b84dd05c6265c292891107ae267428080b3089e1f7c6a9803d109501ee043805d00f601c6038899e80f7021c02e8999005e01ec212899a80f700bc043805d00f5021e00b802f00a600440f585271e321124063855f12e90216005805480a700bc04281eb00061094215805314a2221c4a381a3010e030c6fb8ed114ad021e0c7808480a700bc042842d0856000c0298a53111625240c7851b1029014e042802f015200bc215805500a60334518405380aa30a4066802f010a10ac3748a471d6e014a042c02f00aa0174043899b085a267c0428989022a10ac077899880f701ec08a408580aa0174017842d133e17644cb82e3010e266c08a807b0856266203dc05504721dfa02ec003010a017403d888480bb000c042802f00ba0214017842d0122222a049c46310a502160178093010a005c712870a812700bc04280931d6e005a049c085002e00bc364870b085a109416f839111e238a44774091819a0152043c425005d0216042871f00fe021c04c802e810b07c40a1807e80f710ac0174071885a00be0388db5005e18f468480170af63572015c02b1a9500be01780710122024c61380850fbe36d431f85b500f62442049c02f000602144254091812200bc0428998812300bc042899f005e01c420f899b00aa025c1a98ade81170d4c06840859e7201c2017c02f010a2514001888500e207ac0658b62810b01c40128ddf002e14b4220828505de1be2017c085011601c40c783f9000607ac214888b102a2974017808d9b6a18fc2da8aed1a223bb2045c071011633143ce408b80e2134400b852d0002340c1ed40858416005a038c08514c201c42148a5480e3252c03880111296022c479808514c207ac3af8a5f032e205c09b85b70c1a0154007888d02620ffc508408b810a2984045808d032e205a046c0110116021453081eb0ebe297c4a58edb158e2232045c94b00e32684038881700062234043c1310cb901c64a5815300e102160428a55010e00a422c8a5f08c6205c241894b0116107c6ff8b3081170044231801712ea268408b84a318a5021e0088501010a295422c801712ea26846bf846502fd02164a580850b6a021c40b80031dfa2232043c1e500e1021631480871d1a252c3148817000622340d1808b1b82297c22780848117223440b81451682252a043c94b046a021c40b8e7d00e1021e4a5800300be2232042c061090d01c6001888c80c3117c23280f080bf3c84104403d847239f2018c23900a900be4a284291291009e1c5809680471fa4516401584d20152008ca970022) (ReplayFast.packedGroup 6 0x39ac2d685a7028a02b43028d0907f9033604a838b005100b6214802c817703046fc409d80060062008c4d9004500161f480e10182022456e861f028a117c00280bb0cd600446554091811602bc048809f0716032c6bf4091805600ec22780cd013a005a016c031000d004e0168090801f003c009813101a100b60f5852d088200b2048cf191bbe10546c1855f0a790056664801519a5002e0018f190abe002c04840bd817a07ac07b80d301c236fa069c0bd184a14b406983db054e0272069c0bd03d603dc070810f01ae034c78c40d78002377c14283a51b7e14f2069c0bd03d636e407b40d1803e003c0098e8500c9033601585010077003c01d40cb815e117c0078465016e03260608d0e805f0304017405584e60152063c26700a903161258054805f0e1401740c3870e00ba060c291005d0226073802e80ef0e7c01740298a0600ba013c44f0111006600c80af004e140c03b401980ee006404c84510182117c014800700e60a446fe82bb046a0b7c24286290c4e182c2da8d090c4a0fea060c0c10033007c0148019000d03060a6807780ee00ba05ac14515b900ee04c801f016a02bc01d80b719b2136430d8f48817f008c003403b883e00ec003405b826210e422f8ee9028a058402d84430b41023630b86550d35020e491813680f3068c0d0804880ef0e2c0454063884602da02cc0a10047107c05b401f80ee018c00f802f002e0164281802300f210a4046800703de214c0988dbd1b4a169c07086e51a123a9c21184d68047008c04182030b7e342400e80b70006214c32e813100f7107c003407780ee008c041815300b1007e1c5807a800f001c00f4061800e0182032c00700c901460038050808b001c02240b9800e1c9a05bc00702ad02d60038e7e8163001c72440ad800e114a054c0071505029e0038880814b001c48d40a3800e26fa04fc00710ad026600388428127001c41b408b800e21e2041c007137901ee0038a2c80f3001c5424075800e2302038c00711c101b6003880880d7001c4154069800e1faa031c00710510166003896280a7001c3eb404f800e2592024c0071165011e003893c8083001c360403f800e1f1a01ec007121100d6003880e8057001c3df4025800e28ba011c18f000e000c42988290046007c0988963093636f2011c00708522a140f589630006214c065865300b1006e00380030336003c0c780130036007c0118055007a019200dc0070336107c5414013800e20ac2318828801f024c057400d80ea020a003c0070052003c003818f0c5e37240e94007802e0034029801b0722004c00384290055006e003801307d236145734013801a001c00980350035004e0068007006a00340038429071600bc0098db50c7a342431f861b004a1af44b08459083e25740248cd90972130c263830f028a1a641f680a6804b36d432285451aaa331420f895a802700341c5802f1b6a18fc32385c70c7a16a42688007085200946a58203062a0c6420f834300aa11641ef8699080e08fc00980ad008200fc3f384d30fc901064db83e5137500fe06b825f136900d6296838b005e140c186400d800e3ce404b820b000e107c003842907e2342a003c035000e36d4006854312fd00d600680071002009449a81a3002e003c6da81f50c7e287c2da8e90800f003c00b8025001a36d431f800703d607d40cd80cb12aa33144ab4007804a005c01a80c1017e36d431f85a9001a13c401f805500821f8c48a8dbd0256001c054876703f610ba003c4d1001a1b0c1a98db50c8a176c31e81c705fa0d0c0238007028216446c581090a920864123827b04f2029402740479b6a18f42d5800d04be03ac2bd89b08083022c02a403f9b6a191c2e380030406180201acdb50c7e17dc01f838b005e140c01285a9037612a418f82351a9619142a28017001a00d44ab8cc512aa0984246403585e602343778e0d0dca11bc02a80f31dce1792012c003006a011c01280410cd2107c04d404180a6005c0128003006a011c020839118b6214c1f48d85004a005c01a8e770083000c023802b10a61b1401fc35300a900ae71e8df5089a0fa41058699052a325420f80710482059c2a38749097218ec0ee4025801a0a4c0018035008e009433488990716027c0174025800601a402340139ba223641f5807a80233c2c017400d801a36d431f861b07c60094305871c801b00fc6da863f0c16003432285450b6a16a4012802b00810036035803f1b6a18fc2da85a9004a004401586811a3e053c00980c5019224ec3a382df00aa00fc6da86450bb618fc2d4802502ba0d4c11c838b1c5e09e413e802f026a04bc1bd829100c600340d280bf0375018e66082a517c10046012845d00d6018c036803f1b6a18fc2da85a909e207c4039802b002202e42978013046231041e8874912d501ae0c980248083064c03c8960807f000c6da863f0c1600fc30d88530e82009201fc0250a0213c400980cf004f025400b4013804a004c2528db50c8a1514012807303e23a34243845f029a0c0407e80f9008200fa012c0250336009a02ec1eb0145009602e8db50c7e16a4305800300d600947008637063a201a012c05d004e01ac2788003015e00946da863f0b6a1f540e380b080d702640358027004a36d431f805d0b6a071c05884d11b6a18fc30d863d07c6118c62d83431c9e))) (q (ReplayFast.packedGroup 6 0x6004803d0001000e01380170082001c009801f0022000c014806f00560e2c0108c5310a6117c00d4029800611940168c53005100b670f860b0819009e00b80230022002401e80030066002401e8001001200f43d480258262040a00ec01f0716006e0118027000e006c262801c8047005c01d855f0bd1007e00b8011000e0104001801f10e221dc04d886b08ca0f8406280d50c2a18ac243401f803e005c01d8007008a09241f88b450bd1007e00b8011000e002401e87870f161e14040871a8017002c325401d801e00d40ec400f802e00ec00380090092003c00885e9000600f40028039046a00cc000807f010e090c75780e11d8216dc2dd860d0cb638743d4801d0f49003e00380410012003c01d8edd0c59003e024803b0bd2002401e8011000a021416f800f0f5236a4016400f801200f40018033000e00440028085079a0b7c00f800f0e261cfc0188c2c803f002401e878b0062007a007c009007a001c04282df001e36a4012400f8012001c0088005010a0f3416f8009007a000c019801f1806003a00fc041001200f461f8cbf198e0c9c03787930efe1e5a004c047003e010c00c8007000a0024020802f1a3a008a017c009007e14340028043003201040038037059a313c62e4023805e09c469483368013037c0118cbb008600640038edd196e0024008804b064a30f2025c06f0efe1e4a011c017000a001c011804100de289c025801f1975008e01d8023096a010c00c800700823b7400880050006013402780c506c628f443f8031020217a4406404f8082010c00c80071dba007c65b404d91ce237c062804b199d010e16f8043002d011e0238016806f002465a4001806e0002005c00b08d9012600582c8808f17f40004045975e0002021ca9b000101062ec8000807f36ec000403d86ba000201dc525000100e627d8000806b13a4000402f89ce0002016c00b0ec500ae00588508053002c427402580161d92011c4ff0001007e00581f68037113c05d4019802e0ee46398c4519162c0c5cd401389b2136c037401188560002007c0310e35002e00b800b0001002665b80c71975001e2128000800b10b4000c001000600242418091013a0006002818f000a07ac0048483000e005c296820b002600041ed818b003611f45a28b36800f003c00b8007000a07ac05e81bf007216b40fa86051baa007a007c007000a07ac0db8009090604c402980170072023c0fa8629001e121a004c0050336005c0018005015e14b405e818f00ba01ac027838f003d0016014800300320244012802307d200a42278011000a002401580970716107c060802f04d62acc5c38043016500ae1018d7f0b8201842da8ece80470064003802b026201b4014801103460094002838b004602dc0178ecd01c20c743c14023803201b41c58017004a004401181c9008900ae0038011034600946de85af0b4e16a405b8da30b820fbc015838b01823b3c56e402b8406025a00cc00300320042012c0030022009400cc05f0031009600f8003002200a4012803b0056004476d807a8057068c00f8147016e02a41f28436804b007c0018011000a01b401581a3004a02dc1f284d9003a194c2d48635062a352a012c005002201b4001802b034600940118016804b107c01a800705fa136c1f1808c804700240fd80b88023000c0238029000a002404c801100a6008c0328025083e10e40034025803e071c05b83e51aaa18a4315838b0c36185466c8bd101aa04f4207402380a602640118067004a02dc2328439000e0fa46aa86290716167c06080b502c500962278053004a0262011c0530132008c2278025883e016c0034023889e02dc2328439000e0fa40268df907160302008c0a5000a004403e80b680230024023807303e201043408b39030a1a043178011176e02ac1c580891e65004627681d4800b00a40678029014600940278023003e068c227800503be07840a280e107160304565802e800b013c0a98023003e068c0db85b7033a36f41c580b1000a00440034023834606dc0a9806b1d0a3a440a380b10b72001c3098cd900450026016802900920024012809700e200f471085b301422fdc00f81450aca02da01ec05900d900260148049005a01e403b803f007a01ac26e838b000a007c0048083017d00160db8045089e03040e7802f01c200146d280b1000d00be060844f005e030c261826a807f00a40168079009201dc02b803f022e0e2c028405780f2018c051807500d2137408b801f089e0e2c02280c1016e11946018057000e03841f4826b005d01de024805f005901260148047009e02940248063871638840508bf7003e02dc22f80c880b3306c02c8006805b000c0164045889e03041f78d0f088e117c0a2857c805b00a404f808b01260e2c0658bf68053005c05680030052022c016806d02a6011a016c0290006022c2148007005a04c437b80468053000c014838b0dca0e4403b80a705fa136c025851f0caa17ec19480c500c500a60568aa5015a033421480070346352c6de8131008a2c841c58029012a196c068849f1d4a1b92068c3150ece072425540cd815a10a4003802d019a014c0988b21037218445b440ad8006027c0528097005a005c2148007071600a404a8e7d00d100b6056802d012d02b6001802d008e022c0a9806d0852001c09884551b7a) (q (ReplayFast.packedGroup 2 0xc00e800f000e002c0e94003846a005c0088007008209240068ba100aa005476e80188003003c011801f0012005c01e803504ba0044013800300020e2c012801308ca008400d8159195e01fc0a387a68043008c007803504ba001c124800b0182075c3e74013802e002401e80070022008c00080250f49) (ReplayFast.packedGroup 0 0x1400f80010062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22494 : (runProg 6 (evenMask 217) (s22494,get4 s22494 0) p22494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h63 h64 h75 h78 h80 h84 h88 h93 h100 h102 h106 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s22494 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5271 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1606,(R Z5755 u106 106),Z1606,Z1606⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7077 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3752⟩,⟨⟨(R u71 Z320 71),Z5388,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1893 u38 38),Z5864,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2877 u127 127),(R Z7474 u80 80),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4206 u100 100)⟩,⟨⟨(R u7 Z707 7),Z5500,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u57 Z2093 57),(R Z6332 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7823,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4678⟩,⟨⟨(R u71 Z1171 71),(R Z5612 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2342 u110 110),(R (R Z6770 u31 31) u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3446,(R (R Z4860 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5296,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z1689 65),(R Z5776 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2697 116),Z7149,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3809⟩,⟨⟨(R u7 Z338 7),Z5408,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u102 Z1960 102),(R Z6006 u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z2940 57),(R (R (R Z7592 u28 28) u83 83) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4303⟩,⟨⟨(R u1 Z819 1),(R (R Z5524 u93 93) u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2189,(R Z6440 u83 83),Z2189,Z2189⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z4778 u12 12)⟩,⟨⟨(R u57 Z1239 57),Z5630,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2429,(R (R (R Z6847 u28 28) u68 68) u92 92),Z2429,Z2429⟩,Z3530,(R Z4885 u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5337 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u102 Z1757 102),Z5807,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2766,(R (R (R Z7250 u28 28) u75 75) u92 92),Z2766,Z2766⟩,Z3860⟩,⟨⟨Z460,Z5441,Z460,Z460⟩,⟨(R u7 Z1992 7),Z6080,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R (R Z7742 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4416 u93 93)⟩,⟨⟨(R Z941 u20 20),(R Z5554 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2242,(R (R Z6560 u28 28) u92 92),Z2242,Z2242⟩,Z3328,(R Z4804 u12 12)⟩,⟨⟨(R (R Z1336 u82 82) u92 92),(R (R Z5663 u100 100) u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2461,(R (R Z6904 u75 75) u83 83),Z2461,Z2461⟩,Z3615,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5357 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1816 u100 100),Z5835,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2826,Z7379,Z2826,Z2826⟩,Z3947⟩,⟨⟨Z599,(R Z5471 u106 106),Z599,Z599⟩,⟨Z2036,(R Z6224 u75 75),Z2036,Z2036⟩,⟨(R u57 Z3033 57),(R Z7771 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4594⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5581 u93 93),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R (R Z2290 u100 100) u106 106),Z6652,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,Z3384,(R Z4829 u12 12)⟩,⟨⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5685 u100 100),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2509 57),(R (R Z6995 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5275 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5762 u106 106),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7092 u82 82),Z2613,Z2613⟩,Z3775⟩,⟨⟨(R u71 Z325 71),Z5393,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u102 Z1899 102),(R (R Z5962 u68 68) u75 75),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z7524 u28 28) u82 82) u92 92),(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,Z4247⟩,⟨⟨(R u7 Z720 7),Z5506,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 Z2121 121),(R (R (R Z6364 u28 28) u82 82) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3199 126),Z4695⟩,⟨⟨(R u88 Z1212 88),Z5617,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R (R Z6797 u31 31) u68 68) u82 82),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3471,(R (R Z4864 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5308,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z1698 65),(R Z5781 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7160,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3827⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z5415,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u102 Z1969 102),(R Z6020 u68 68),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2947 57),(R Z7608 u83 83),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4364⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R (R Z5528 u93 93) u100 100),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨Z2210,Z6472,Z2210,Z2210⟩,(R u126 Z3304 126),(R Z4786 u12 12)⟩,⟨⟨(R u57 Z1254 57),Z5635,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2438,(R (R Z6851 u31 31) u68 68),Z2438,Z2438⟩,Z3564,(R Z4891 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5343,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1770,Z5818,Z1770,Z1770⟩,⟨Z2771,(R (R (R Z7254 u28 28) u75 75) u92 92),Z2771,Z2771⟩,Z3866⟩,⟨⟨(R u78 Z477 78),(R Z5447 u100 100),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u7 Z1997 7),(R Z6172 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),(R (R Z7747 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4486 u100 100)⟩,⟨⟨Z1044,(R Z5563 u93 93),Z1044,Z1044⟩,⟨Z2247,(R Z6576 u31 31),Z2247,Z2247⟩,Z3351,(R Z4811 u12 12)⟩,⟨⟨Z1355,(R (R Z5669 u100 100) u106 106),Z1355,Z1355⟩,⟨(R u46 Z2469 46),(R Z6917 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3620,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5361 u100 100),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1822,Z5843,Z1822,Z1822⟩,⟨(R u63 Z2834 63),(R Z7429 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R (R Z4010 u12 12) u106 106)⟩,⟨⟨(R u78 Z632 78),Z5479,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z2053 u38 38),(R (R Z6256 u28 28) u92 92),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3048 121),(R Z7779 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4628⟩,⟨⟨(R u88 Z1104 88),(R Z5589 u100 100),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6672,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3390,(R Z4835 u12 12)⟩,⟨⟨(R u126 Z1541 126),(R Z5691 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2538 121),(R Z7003 u31 31),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3689,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5285,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1659,(R Z5766 u106 106),Z1659,Z1659⟩,⟨(R Z2637 u52 52),(R (R (R Z7128 u28 28) u31 31) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3783⟩,⟨⟨(R u71 Z329 71),Z5398,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u102 Z1905 102),(R (R Z5978 u68 68) u83 83),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 Z2910 116),(R (R Z7534 u31 31) u82 82),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4267 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z5513 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u46 Z2137 46),(R Z6404 u83 83),(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u126 Z3204 126),Z4723⟩,⟨⟨(R u88 (R u84 Z1220 84) 88),Z5621,(R u88 (R u84 Z1220 84) 88),(R u88 (R u84 Z1220 84) 88)⟩,⟨Z2401,(R (R Z6820 u31 31) u68 68),Z2401,Z2401⟩,Z3500,(R Z4869 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5317 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z1704 65),Z5790,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2719,(R (R Z7179 u31 31) u75 75),Z2719,Z2719⟩,Z3832⟩,⟨⟨(R u1 Z392 1),(R Z5425 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6048 u82 82),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2952 121),(R Z7656 u31 31),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4387 u93 93)⟩,⟨⟨Z882,(R (R Z5543 u93 93) u106 106),Z882,Z882⟩,⟨Z2220,(R (R (R Z6536 u28 28) u31 31) u92 92),Z2220,Z2220⟩,Z3317,(R Z4791 u12 12)⟩,⟨⟨(R u121 Z1276 121),Z5640,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2450 u127 127),(R Z6858 u68 68),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3572,(R Z4899 u12 12)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5347,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1790,Z5823,Z1790,Z1790⟩,⟨(R u126 Z2807 126),(R (R Z7264 u31 31) u75 75),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3881⟩,⟨⟨(R Z514 u12 12),(R Z5451 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u71 Z2013 71),(R (R (R Z6194 u28 28) u75 75) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7751 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4506 u100 100)⟩,⟨⟨Z1062,(R Z5569 u93 93),Z1062,Z1062⟩,⟨Z2254,(R Z6600 u31 31),Z2254,Z2254⟩,Z3359,(R (R Z4818 u12 12) u93 93)⟩,⟨⟨(R Z1365 u28 28),(R Z5675 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2488,(R (R (R Z6936 u28 28) u80 80) u92 92),Z2488,Z2488⟩,Z3644,(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),(R Z5376 u106 106),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1829,Z5848,Z1829,Z1829⟩,⟨Z2854,(R (R (R Z7447 u28 28) u80 80) u92 92),Z2854,Z2854⟩,(R Z4027 u12 12)⟩,⟨⟨(R u78 Z686 78),Z5485,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u102 Z2059 102),(R (R Z6300 u80 80) u83 83),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3071,(R Z7788 u31 31),Z3071,Z3071⟩,Z4636⟩,⟨⟨Z1129,(R Z5593 u100 100),Z1129,Z1129⟩,⟨(R u46 Z2300 46),(R (R (R Z6721 u28 28) u68 68) u92 92),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3422,(R (R Z4841 u12 12) u100 100)⟩,⟨⟨(R u126 (R u78 Z1546 78) 126),(R Z5696 u100 100),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2547 121),(R (R (R Z7043 u28 28) u75 75) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696,(R Z5251 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z1669 1),(R Z5771 u106 106),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2665 u83 83),(R (R Z7132 u28 28) u92 92),(R Z2665 u83 83),(R Z2665 u83 83)⟩,Z3801⟩,⟨⟨(R u71 Z333 71),Z5403,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u102 Z1951 102),(R (R (R Z5992 u28 28) u68 68) u92 92),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u116 Z2916 116),(R (R (R (R Z7588 u28 28) u31 31) u83 83) u92 92),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4291⟩,⟨⟨(R (R Z784 u12 12) u14 14),(R Z5518 u93 93),(R (R Z784 u12 12) u14 14),(R (R Z784 u12 12) u14 14)⟩,⟨(R u46 Z2149 46),(R Z6428 u83 83),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u63 Z3228 63),(R (R Z4772 u12 12) u100 100)⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),Z5626,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u63 Z2413 63),(R (R (R Z6842 u28 28) u68 68) u92 92),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3522,(R Z4874 u12 12)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5327 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1726,Z5800,Z1726,Z1726⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R (R Z7217 u28 28) u75 75) u83 83) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3841⟩,⟨⟨(R u65 Z418 65),Z5436,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1984 7),(R Z6068 u31 31),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R (R (R Z7736 u28 28) u31 31) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4407 u93 93)⟩,⟨⟨Z928,(R (R Z5547 u93 93) u106 106),Z928,Z928⟩,⟨(R Z2238 u75 75),(R (R Z6548 u28 28) u92 92),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3323,(R Z4796 u12 12)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5645,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2454,(R Z6874 u68 68),Z2454,Z2454⟩,Z3594,(R Z5198 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5353 u100 100) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1808,Z5829,Z1808,Z1808⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R (R Z7322 u28 28) u83 83) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3885⟩,⟨⟨(R (R (R (R Z593 u68 68) u75 75) u80 80) u92 92),(R Z5466 u106 106),(R (R (R (R Z593 u68 68) u75 75) u80 80) u92 92),(R (R (R (R Z593 u68 68) u75 75) u80 80) u92 92)⟩,⟨(R u71 Z2021 71),(R Z6206 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7760 u28 28) u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4578 u106 106)⟩,⟨⟨(R Z1074 u93 93),(R Z5575 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2275,Z6632,Z2275,Z2275⟩,Z3376,(R (R Z4823 u12 12) u93 93)⟩,⟨⟨(R (R (R Z1391 u75 75) u83 83) u92 92),(R Z5680 u100 100),(R (R (R Z1391 u75 75) u83 83) u92 92),(R (R (R Z1391 u75 75) u83 83) u92 92)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6945 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3651,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5380 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1839 u52 52),Z5855,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2872 u127 127),(R (R (R Z7452 u28 28) u80 80) u92 92),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4044 u12 12)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z5491,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R Z2081 u100 100),(R (R Z6316 u31 31) u80 80),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7798,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4655⟩,⟨⟨(R u88 (R u71 Z1158 71) 88),(R Z5608 u106 106),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2332,(R (R (R (R Z6754 u28 28) u68 68) u75 75) u92 92),Z2332,Z2332⟩,Z3430,(R (R Z4845 u12 12) u100 100)⟩,⟨⟨(R (R Z1602 u93 93) u127 127),(R Z5702 u100 100),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2560,(R (R Z7058 u28 28) u92 92),Z2560,Z2560⟩,Z3716,(R Z5256 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5272 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) u64 64),(R Z5756 u106 106),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) u64 64),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u116 Z2589 116),(R Z7079 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3756⟩,⟨⟨(R u71 Z321 71),Z5390,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1894 u38 38),Z5866,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2878,(R Z7482 u80 80),Z2878,Z2878⟩,(R Z4208 u100 100)⟩,⟨⟨(R u7 Z710 7),Z5501,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u57 Z2095 57),(R Z6340 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7834,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4682⟩,⟨⟨(R u71 Z1175 71),(R Z5613 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2344 u110 110),(R (R (R (R Z6783 u28 28) u68 68) u80 80) u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3449,(R (R Z4861 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5300,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z1692 65),(R Z5777 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7153,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3823⟩,⟨⟨(R u7 Z339 7),Z5410,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u102 Z1962 102),(R Z6008 u68 68),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z2941 57),(R (R (R Z7593 u28 28) u83 83) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4307⟩,⟨⟨(R u1 Z823 1),(R (R Z5525 u93 93) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2196,(R (R Z6454 u28 28) u92 92),Z2196,Z2196⟩,(R u126 Z3301 126),(R Z4779 u12 12)⟩,⟨⟨(R u57 Z1242 57),Z5632,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2431,(R (R Z6848 u31 31) u68 68),Z2431,Z2431⟩,Z3531,(R Z4887 u12 12)⟩⟩,⟨⟨⟨Z88,(R Z5338 u93 93),Z88,Z88⟩,⟨(R (R Z1762 u100 100) u106 106),Z5808,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2767,(R (R (R Z7251 u28 28) u75 75) u92 92),Z2767,Z2767⟩,Z3861⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z5444 u100 100) u106 106),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u7 Z1993 7),Z6084,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R (R Z7743 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4445⟩,⟨⟨Z943,(R Z5559 u93 93),Z943,Z943⟩,⟨Z2243,(R (R Z6566 u28 28) u92 92),Z2243,Z2243⟩,Z3333,(R Z4807 u12 12)⟩,⟨⟨(R Z1337 u92 92),(R (R Z5664 u100 100) u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2463,(R (R Z6908 u31 31) u75 75),Z2463,Z2463⟩,Z3616,(R Z5212 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5358 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1817,Z5839,Z1817,Z1817⟩,⟨(R u63 Z2827 63),(R (R (R (R Z7413 u28 28) u80 80) u83 83) u92 92),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z3983 u12 12)⟩,⟨⟨Z615,Z5474,Z615,Z615⟩,⟨Z2047,(R Z6232 u75 75),Z2047,Z2047⟩,⟨(R u57 Z3034 57),(R Z7772 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4598⟩,⟨⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5582 u93 93),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R Z2291 u106 106),Z6656,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3385,(R Z4832 u12 12)⟩,⟨⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5687 u100 100),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2512 57),(R (R Z6997 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3666,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5280,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 Z1634 88),(R Z5763 u106 106),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2632,(R (R (R Z7097 u28 28) u83 83) u92 92),Z2632,Z2632⟩,Z3776⟩,⟨⟨(R u71 Z326 71),Z5394,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u102 Z1900 102),(R Z5966 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z7526 u28 28) u82 82) u92 92),(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩,(R Z4259 u93 93)⟩,⟨⟨(R u7 Z723 7),(R (R Z5509 u93 93) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u121 Z2123 121),(R Z6370 u82 82),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3200 126),Z4703⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),Z5618,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R (R (R Z6808 u28 28) u68 68) u83 83) u92 92),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3472,(R (R Z4865 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5310,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z1700 65),(R Z5783 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7164,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3828⟩,⟨⟨(R u71 Z364 71),(R (R Z5419 u93 93) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6026 u68 68),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7623 u83 83),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z869,(R (R Z5529 u93 93) u100 100),Z869,Z869⟩,⟨Z2213,Z6476,Z2213,Z2213⟩,(R u126 Z3305 126),(R (R Z4787 u12 12) u100 100)⟩,⟨⟨(R u121 Z1265 121),Z5636,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2440,(R (R Z6853 u31 31) u68 68),Z2440,Z2440⟩,Z3566,(R Z4892 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5344,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1773,Z5819,Z1773,Z1773⟩,⟨(R u126 Z2800 126),(R (R Z7258 u31 31) u75 75),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3868⟩,⟨⟨(R u78 Z478 78),(R Z5448 u100 100),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u71 Z2007 71),(R (R Z6176 u75 75) u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7748 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4494 u100 100)⟩,⟨⟨Z1046,(R Z5564 u93 93),Z1046,Z1046⟩,⟨Z2248,(R Z6580 u31 31),Z2248,Z2248⟩,Z3352,(R (R (R Z4814 u12 12) u93 93) u100 100)⟩,⟨⟨Z1361,(R (R Z5670 u100 100) u106 106),Z1361,Z1361⟩,⟨Z2472,Z6926,Z2472,Z2472⟩,Z3632,(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z5373 u106 106),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1823,Z5844,Z1823,Z1823⟩,⟨(R u63 Z2836 63),(R (R (R (R Z7444 u28 28) u31 31) u80 80) u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4014 u12 12)⟩,⟨⟨(R Z651 u93 93),Z5481,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z2054 u38 38),Z6268,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z3058 121),(R Z7781 u31 31),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4630⟩,⟨⟨(R u88 Z1105 88),(R Z5590 u100 100),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2295,Z6680,Z2295,Z2295⟩,Z3413,(R Z4836 u12 12)⟩,⟨⟨(R u126 (R u78 Z1542 78) 126),(R Z5693 u100 100),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2541 121),(R Z7008 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5287,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z1663 1),(R Z5768 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2640 116),(R (R Z7129 u28 28) u92 92),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3784⟩,⟨⟨(R u71 Z330 71),Z5399,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1911,(R Z5982 u68 68),Z1911,Z1911⟩,⟨(R u116 (R u88 Z2911 88) 116),(R (R Z7538 u31 31) u82 82),(R u116 (R u88 Z2911 88) 116),(R u116 (R u88 Z2911 88) 116)⟩,(R Z4275 u106 106)⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5514 u93 93),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u46 Z2141 46),(R (R (R Z6410 u28 28) u83 83) u92 92),(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u126 Z3206 126),(R Z4769 u12 12)⟩,⟨⟨(R u88 (R u84 Z1221 84) 88),Z5622,(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨Z2402,(R (R (R (R Z6839 u28 28) u31 31) u68 68) u92 92),Z2402,Z2402⟩,Z3501,(R Z4870 u12 12)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5320,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1706,Z5791,Z1706,Z1706⟩,⟨Z2735,(R (R (R (R Z7192 u28 28) u75 75) u80 80) u92 92),Z2735,Z2735⟩,Z3833⟩,⟨⟨(R u1 Z396 1),(R Z5429 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6052 u83 83),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2953 121),(R Z7659 u31 31),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4391 u93 93)⟩,⟨⟨Z883,(R (R Z5544 u93 93) u106 106),Z883,Z883⟩,⟨Z2221,(R (R Z6538 u28 28) u92 92),Z2221,Z2221⟩,Z3318,(R Z4792 u12 12)⟩,⟨⟨(R u121 Z1277 121),Z5641,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2451 u127 127),(R Z6859 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3589,(R Z4901 u12 12)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5348,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1791,Z5825,Z1791,Z1791⟩,⟨(R u126 Z2809 126),(R Z7284 u75 75),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3882⟩,⟨⟨(R Z515 u12 12),(R Z5452 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u71 Z2016 71),(R (R Z6198 u31 31) u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R (R Z7753 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4554 u106 106)⟩,⟨⟨(R Z1070 u93 93),(R Z5570 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2256,Z6610,Z2256,Z2256⟩,Z3372,(R (R Z4820 u12 12) u93 93)⟩,⟨⟨(R (R (R Z1388 u75 75) u83 83) u92 92),(R Z5676 u100 100),(R (R (R Z1388 u75 75) u83 83) u92 92),(R (R (R Z1388 u75 75) u83 83) u92 92)⟩,⟨Z2497,(R (R Z6937 u31 31) u80 80),Z2497,Z2497⟩,Z3645,(R Z5231 u93 93)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R Z5377 u106 106),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1831,Z5850,Z1831,Z1831⟩,⟨Z2855,(R (R (R Z7448 u28 28) u80 80) u92 92),Z2855,Z2855⟩,(R Z4030 u12 12)⟩,⟨⟨(R u78 Z695 78),Z5486,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u102 Z2070 102),(R Z6304 u80 80),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7790 u31 31),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4643⟩,⟨⟨(R u7 Z1141 7),(R Z5594 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2302 46),(R (R Z6722 u31 31) u68 68),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3424,(R (R Z4842 u12 12) u100 100)⟩,⟨⟨Z1584,(R Z5698 u100 100),Z1584,Z1584⟩,⟨(R u121 Z2548 121),(R Z7046 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3697,(R Z5253 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5293,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z1672 1),(R Z5772 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2693 116),(R (R Z7136 u28 28) u92 92),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3803⟩,⟨⟨Z334,Z5404,Z334,Z334⟩,⟨(R u102 Z1953 102),(R (R Z5996 u31 31) u68 68),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u116 Z2921 116),(R (R (R Z7589 u28 28) u83 83) u92 92),(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4295⟩,⟨⟨Z811,(R Z5519 u93 93),Z811,Z811⟩,⟨Z2151,(R Z6430 u83 83),Z2151,Z2151⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4774 u12 12) u106 106)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),Z5627,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u63 Z2420 63),(R (R (R Z6843 u28 28) u68 68) u92 92),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3524,(R Z4877 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5328 u93 93) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1732,Z5802,Z1732,Z1732⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7229 u31 31) u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3854⟩,⟨⟨(R u65 Z431 65),Z5437,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1986 7),Z6070,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R (R (R Z7737 u28 28) u31 31) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4411 u93 93)⟩,⟨⟨Z935,(R (R Z5548 u93 93) u106 106),Z935,Z935⟩,⟨(R Z2239 u75 75),(R (R Z6550 u28 28) u92 92),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3325,(R Z4797 u12 12)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5647,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2455 46),(R Z6880 u68 68),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3596,Z5201⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5354 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1813 u100 100),Z5830,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 Z2816 126),(R (R Z7355 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3886⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u80 80),(R Z5467 u106 106),(R (R (R Z594 u68 68) u75 75) u80 80),(R (R (R Z594 u68 68) u75 75) u80 80)⟩,⟨(R u71 Z2022 71),(R Z6208 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7762 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4582 u106 106)⟩,⟨⟨(R Z1075 u93 93),(R Z5577 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2278,Z6634,Z2278,Z2278⟩,Z3378,(R (R Z4824 u12 12) u93 93)⟩,⟨⟨(R (R (R Z1392 u75 75) u83 83) u92 92),(R Z5682 u100 100),(R (R (R Z1392 u75 75) u83 83) u92 92),(R (R (R Z1392 u75 75) u83 83) u92 92)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R (R Z6961 u28 28) u83 83) u92 92),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3656,(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5385,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1842 u52 52),Z5857,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2873 u127 127),(R (R Z7454 u31 31) u80 80),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4191⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5492,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z2083,(R Z6318 u80 80),Z2083,Z2083⟩,⟨(R u116 Z3105 116),Z7799,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4662⟩,⟨⟨(R u88 (R u71 Z1163 71) 88),(R Z5609 u106 106),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2334,(R (R (R Z6755 u31 31) u68 68) u75 75),Z2334,Z2334⟩,Z3441,(R (R Z4846 u12 12) u100 100)⟩,⟨⟨(R (R Z1603 u93 93) u127 127),(R Z5703 u100 100),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7063,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3719,(R Z5268 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5273 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5758 u106 106),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u116 Z2598 116),(R Z7088 u82 82),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3757⟩,⟨⟨(R u71 Z322 71),Z5391,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1895 u38 38),Z5869,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R (R Z7491 u28 28) u82 82) u83 83) u92 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4219⟩,⟨⟨(R u7 Z714 7),Z5503,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u57 Z2097 57),(R Z6348 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3195 126),Z4685⟩,⟨⟨(R u88 (R u84 Z1209 84) 88),(R Z5614 u106 106),(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨(R Z2345 u110 110),(R (R (R Z6784 u31 31) u68 68) u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3469,(R (R Z4862 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5301,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z1694 65),(R Z5779 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7154,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3824⟩,⟨⟨(R u7 Z341 7),Z5412,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u102 Z1963 102),(R Z6016 u68 68),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2945 57),(R (R (R Z7594 u28 28) u83 83) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4322 u100 100)⟩,⟨⟨(R u65 Z854 65),(R (R Z5526 u93 93) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2198,(R (R Z6456 u28 28) u92 92),Z2198,Z2198⟩,(R u126 Z3302 126),(R Z4781 u12 12)⟩,⟨⟨(R u57 Z1245 57),Z5633,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2432,(R (R Z6849 u31 31) u68 68),Z2432,Z2432⟩,Z3534,(R Z4889 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5340 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1765,Z5809,Z1765,Z1765⟩,⟨Z2769,(R (R (R Z7252 u28 28) u75 75) u92 92),Z2769,Z2769⟩,Z3862⟩,⟨⟨(R u78 Z467 78),(R Z5445 u100 100),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u7 Z1995 7),Z6092,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R (R Z7744 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4474 u100 100) u106 106)⟩,⟨⟨Z1023,(R Z5560 u93 93),Z1023,Z1023⟩,⟨Z2244,(R (R Z6568 u28 28) u92 92),Z2244,Z2244⟩,Z3335,(R Z4809 u12 12)⟩,⟨⟨(R (R Z1340 u82 82) u92 92),(R (R Z5665 u100 100) u106 106),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u46 Z2465 46),(R Z6910 u75 75),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3617,Z5215⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5359 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1819,Z5840,Z1819,Z1819⟩,⟨(R u63 Z2830 63),(R (R (R Z7414 u31 31) u80 80) u83 83),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z3995 u12 12) u93 93)⟩,⟨⟨(R Z621 u14 14),Z5475,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z2048,(R Z6244 u83 83),Z2048,Z2048⟩,⟨(R u121 Z3046 121),(R Z7775 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4610⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5584 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2292 u100 100) u106 106),Z6660,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,Z3386,(R Z4833 u12 12)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R Z5689 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R (R Z6998 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3668,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5282,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1641 88),(R Z5764 u106 106),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2634 u52 52),(R Z7104 u83 83),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3778⟩,⟨⟨(R u71 Z327 71),Z5395,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u102 Z1902 102),(R Z5968 u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R Z7527 u28 28) u82 82) u92 92),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,(R Z4265 u100 100)⟩,⟨⟨(R u71 Z745 71),(R (R Z5511 u93 93) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u121 Z2126 121),(R Z6374 u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3201 126),Z4704⟩,⟨⟨(R u88 Z1217 88),Z5619,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z6814 u68 68) u83 83),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3489,(R (R Z4866 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5314,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z1701 65),(R Z5784 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7167,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3829⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R (R Z5421 u93 93) u106 106),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6036 u75 75),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2949 121),(R (R Z7648 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4375 u93 93) u100 100)⟩,⟨⟨Z871,(R (R Z5530 u93 93) u100 100),Z871,Z871⟩,⟨Z2216,Z6484,Z2216,Z2216⟩,(R u126 Z3306 126),(R (R Z4789 u12 12) u106 106)⟩,⟨⟨(R u121 Z1270 121),Z5638,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2448 u127 127),(R (R Z6855 u31 31) u68 68),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3568,(R Z4896 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5345,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1787,Z5820,Z1787,Z1787⟩,⟨(R u126 Z2803 126),(R (R Z7259 u31 31) u75 75),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3875⟩,⟨⟨(R u78 Z483 78),(R Z5449 u100 100),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u71 Z2010 71),(R (R Z6184 u75 75) u83 83),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7749 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4498 u100 100)⟩,⟨⟨Z1053,(R Z5566 u93 93),Z1053,Z1053⟩,⟨Z2250,(R Z6584 u31 31),Z2250,Z2250⟩,Z3353,(R (R (R Z4816 u12 12) u93 93) u106 106)⟩,⟨⟨(R (R Z1363 u28 28) u31 31),(R Z5673 u100 100),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2485,(R (R Z6933 u80 80) u83 83),Z2485,Z2485⟩,Z3633,(R (R Z5225 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),(R Z5374 u106 106),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1825,Z5845,Z1825,Z1825⟩,⟨Z2848,(R (R (R Z7445 u28 28) u80 80) u92 92),Z2848,Z2848⟩,(R Z4018 u12 12)⟩,⟨⟨(R u78 Z683 78),Z5482,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z2055,Z6272,Z2055,Z2055⟩,⟨(R u121 Z3059 121),(R Z7783 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4631⟩,⟨⟨(R u88 Z1116 88),(R Z5591 u100 100),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u46 Z2297 46),Z6686,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3415,(R (R (R Z4839 u12 12) u100 100) u106 106)⟩,⟨⟨(R u126 Z1544 126),(R Z5694 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),Z7018,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691,(R (R Z5248 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5289,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z1666 1),(R Z5769 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2642 116),(R (R Z7130 u28 28) u92 92),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3787⟩,⟨⟨(R u71 Z331 71),Z5400,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1914,(R Z5984 u68 68),Z1914,Z1914⟩,⟨Z2912,(R Z7558 u82 82),Z2912,Z2912⟩,Z4283⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5515 u93 93),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u46 Z2143 46),(R (R (R Z6412 u28 28) u83 83) u92 92),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u126 Z3208 126),(R (R Z4770 u12 12) u93 93)⟩,⟨⟨(R u88 Z1222 88),Z5623,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u63 Z2404 63),(R (R (R Z6840 u28 28) u68 68) u92 92),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3505,(R Z4872 u12 12)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5321,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1712,Z5794,Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z7193 u31 31) u75 75) u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3835⟩,⟨⟨(R u1 Z398 1),(R Z5431 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1977,Z6056,Z1977,Z1977⟩,⟨(R u121 Z2954 121),(R (R (R Z7733 u28 28) u31 31) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4399 u93 93)⟩,⟨⟨Z884,(R (R Z5545 u93 93) u106 106),Z884,Z884⟩,⟨Z2223,(R (R Z6542 u28 28) u92 92),Z2223,Z2223⟩,Z3319,(R Z4793 u12 12)⟩,⟨⟨(R Z1282 u93 93),Z5643,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2452 u127 127),(R Z6864 u68 68),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3591,Z5195⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5349,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1802,Z5826,Z1802,Z1802⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z7298 u31 31) u80 80),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3883⟩,⟨⟨(R Z518 u12 12),(R Z5464 u106 106),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u71 Z2018 71),(R (R Z6200 u31 31) u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R (R Z7755 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4562 u106 106)⟩,⟨⟨Z1072,(R Z5573 u93 93),Z1072,Z1072⟩,⟨Z2259,Z6614,Z2259,Z2259⟩,Z3373,(R (R Z4821 u12 12) u93 93)⟩,⟨⟨(R (R Z1389 u83 83) u92 92),(R Z5677 u100 100),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R Z2501 u110 110),(R Z6939 u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3647,(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5378 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1833,Z5853,Z1833,Z1833⟩,⟨Z2863,(R (R (R Z7449 u28 28) u80 80) u92 92),Z2863,Z2863⟩,(R Z4035 u12 12)⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5488,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u102 Z2071 102),(R (R (R Z6310 u28 28) u80 80) u92 92),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7791 u31 31),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4650⟩,⟨⟨(R u7 Z1145 7),(R Z5595 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2304 46),(R (R (R Z6738 u28 28) u68 68) u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3425,(R (R Z4843 u12 12) u100 100)⟩,⟨⟨Z1585,(R Z5699 u100 100),Z1585,Z1585⟩,⟨(R u121 Z2550 121),(R Z7048 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3703,(R Z5254 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5294,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z1674 1),(R Z5774 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2694 116),Z7145,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3805⟩,⟨⟨(R u7 Z335 7),Z5405,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u102 Z1954 102),(R Z5998 u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u116 (R u88 Z2923 88) 116),(R (R (R Z7590 u28 28) u83 83) u92 92),(R u116 (R u88 Z2923 88) 116),(R u116 (R u88 Z2923 88) 116)⟩,Z4299⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5522 u93 93) u100 100) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u46 Z2154 46),(R Z6432 u83 83),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4775 u12 12)⟩,⟨⟨(R u88 Z1228 88),Z5628,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2423,(R (R (R Z6844 u28 28) u68 68) u92 92),Z2423,Z2423⟩,Z3527,(R Z4879 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5330 u93 93) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1734 u38 38),Z5804,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2758,(R (R (R (R Z7248 u28 28) u31 31) u75 75) u92 92),Z2758,Z2758⟩,Z3858⟩,⟨⟨Z440,Z5439,Z440,Z440⟩,⟨(R u7 Z1987 7),Z6074,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),(R (R (R Z7740 u28 28) u31 31) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4412 u93 93)⟩,⟨⟨(R Z938 u20 20),(R (R Z5549 u93 93) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2240 u75 75),(R (R Z6552 u28 28) u92 92),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3326,(R (R Z4801 u12 12) u100 100)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z5648,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2456 46),Z6898,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3613,Z5205⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5355 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1814 u100 100),Z5832,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7357 u28 28) u92 92),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R Z3895 u12 12)⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),(R Z5468 u106 106),(R (R (R Z595 u75 75) u80 80) u92 92),(R (R (R Z595 u75 75) u80 80) u92 92)⟩,⟨(R u71 Z2023 71),(R Z6212 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7763 u28 28) u92 92),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4583 u106 106)⟩,⟨⟨Z1076,(R Z5578 u93 93),Z1076,Z1076⟩,⟨Z2287,Z6636,Z2287,Z2287⟩,Z3380,(R (R Z4826 u12 12) u100 100)⟩,⟨⟨(R (R Z1393 u75 75) u83 83),(R Z5683 u100 100),(R (R Z1393 u75 75) u83 83),(R (R Z1393 u75 75) u83 83)⟩,⟨(R (R Z2506 u80 80) u110 110),(R (R (R Z6992 u28 28) u31 31) u92 92),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3661,Z5238⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5386,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1844 u52 52),Z5858,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2875 u127 127),(R (R Z7460 u31 31) u80 80),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4195⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z5496,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u57 Z2086 57),(R Z6322 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3114 116),Z7808,(R u116 Z3114 116),(R u116 Z3114 116)⟩,Z4666⟩,⟨⟨(R u88 (R u71 Z1165 71) 88),(R Z5610 u106 106),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2336,(R (R Z6757 u68 68) u75 75),Z2336,Z2336⟩,Z3443,(R (R Z4847 u12 12) u100 100)⟩,⟨⟨(R Z1604 u127 127),(R Z5705 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7065,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3722,(R Z5269 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5274 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R (R Z1630 u24 24) u30 30) u31 31) u64 64),(R Z5759 u106 106),(R (R (R (R Z1630 u24 24) u30 30) u31 31) u64 64),(R (R (R (R Z1630 u24 24) u30 30) u31 31) u64 64)⟩,⟨(R Z2611 u82 82),(R Z7090 u82 82),(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3763⟩,⟨⟨(R u71 Z324 71),Z5392,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1897,(R Z5954 u68 68),Z1897,Z1897⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z7522 u28 28) u31 31) u82 82) u92 92),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,Z4235⟩,⟨⟨(R u7 Z716 7),Z5504,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2105,(R (R (R Z6362 u28 28) u82 82) u92 92),Z2105,Z2105⟩,(R u126 Z3197 126),Z4687⟩,⟨⟨(R u88 Z1210 88),(R Z5615 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R Z2346 u110 110),(R (R (R (R Z6796 u28 28) u68 68) u82 82) u92 92),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3470,(R (R Z4863 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5305,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z1695 65),(R Z5780 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2703 116),Z7155,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3826⟩,⟨⟨(R u7 Z343 7),Z5413,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u102 Z1966 102),(R Z6018 u68 68),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z2946 57),(R (R (R Z7596 u28 28) u83 83) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4363⟩,⟨⟨(R u65 Z856 65),(R (R Z5527 u93 93) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2207,(R Z6460 u31 31),Z2207,Z2207⟩,(R u126 Z3303 126),(R Z4782 u12 12)⟩,⟨⟨(R u57 Z1248 57),Z5634,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2434,(R (R Z6850 u31 31) u68 68),Z2434,Z2434⟩,Z3563,(R Z4890 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5342 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1767,Z5817,Z1767,Z1767⟩,⟨Z2770,(R (R (R Z7253 u28 28) u75 75) u92 92),Z2770,Z2770⟩,Z3864⟩,⟨⟨(R u78 Z472 78),(R Z5446 u100 100),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u7 Z1996 7),(R Z6136 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R (R Z7745 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4478 u100 100)⟩,⟨⟨Z1032,(R Z5561 u93 93),Z1032,Z1032⟩,⟨Z2245,(R Z6572 u31 31),Z2245,Z2245⟩,Z3341,(R Z4810 u12 12)⟩,⟨⟨Z1341,(R (R Z5666 u100 100) u106 106),Z1341,Z1341⟩,⟨(R u46 Z2467 46),(R Z6916 u75 75),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3619,Z5220⟩⟩,⟨⟨⟨Z247,(R Z5360 u100 100),Z247,Z247⟩,⟨Z1820,Z5841,Z1820,Z1820⟩,⟨Z2832,(R (R Z7418 u80 80) u83 83),Z2832,Z2832⟩,(R (R Z4002 u12 12) u100 100)⟩,⟨⟨(R u78 Z629 78),Z5478,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z2052 u38 38),Z6248,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z3047 121),(R Z7777 u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4614⟩,⟨⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5588 u100 100) u106 106),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R Z2293 u100 100),Z6664,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3388,(R Z4834 u12 12)⟩,⟨⟨(R u126 Z1539 126),(R Z5690 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2524 57),(R Z7002 u31 31),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3670,Z5243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5283,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5765 u106 106),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R Z2635 u52 52),(R (R Z7108 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3780⟩,⟨⟨(R u71 Z328 71),Z5397,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u102 Z1903 102),(R (R Z5974 u68 68) u82 82),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u116 Z2909 116),(R (R Z7532 u31 31) u82 82),(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R Z4266 u100 100)⟩,⟨⟨(R u71 Z746 71),(R Z5512 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u121 Z2128 121),(R Z6382 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3203 126),Z4715⟩,⟨⟨(R u88 (R u84 Z1219 84) 88),Z5620,(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),(R (R (R Z6819 u28 28) u68 68) u92 92),(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,Z3498,(R Z4868 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5315 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z1703 65),(R Z5786 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R (R (R Z7178 u28 28) u75 75) u92 92),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3830⟩,⟨⟨(R u1 Z389 1),(R Z5424 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6044 u80 80),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2951 121),(R (R Z7651 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4383 u93 93) u106 106)⟩,⟨⟨Z873,(R (R Z5542 u93 93) u106 106),Z873,Z873⟩,⟨Z2217,(R (R (R Z6534 u28 28) u31 31) u92 92),Z2217,Z2217⟩,(R Z3315 u127 127),(R Z4790 u12 12)⟩,⟨⟨(R u121 Z1271 121),Z5639,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2449,(R Z6856 u68 68),Z2449,Z2449⟩,Z3570,(R Z4898 u12 12)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5346,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1788,Z5821,Z1788,Z1788⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7262 u31 31) u75 75),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3880⟩,⟨⟨(R Z490 u106 106),(R Z5450 u100 100),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u71 Z2012 71),(R Z6188 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7750 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4502 u100 100)⟩,⟨⟨Z1056,(R Z5568 u93 93),Z1056,Z1056⟩,⟨Z2253,(R Z6592 u31 31),Z2253,Z2253⟩,Z3355,(R (R Z4817 u12 12) u93 93)⟩,⟨⟨(R (R Z1364 u28 28) u31 31),(R Z5674 u100 100),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2486,(R Z6934 u80 80),Z2486,Z2486⟩,Z3642,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5375 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1827,Z5847,Z1827,Z1827⟩,⟨Z2852,(R (R (R Z7446 u28 28) u80 80) u92 92),Z2852,Z2852⟩,(R Z4022 u12 12)⟩,⟨⟨(R u78 Z684 78),Z5483,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u102 Z2058 102),Z6292,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z3060 121),(R Z7787 u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4632⟩,⟨⟨(R Z1127 u82 82),(R Z5592 u100 100),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u46 Z2299 46),Z6708,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3417,(R (R Z4840 u12 12) u100 100)⟩,⟨⟨(R u126 (R u78 Z1545 78) 126),(R Z5695 u100 100),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u121 Z2544 121),Z7023,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3692,(R Z5249 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5290,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z1668 1),(R Z5770 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2645 116),(R (R Z7131 u28 28) u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3789⟩,⟨⟨(R u71 Z332 71),Z5401,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1923,(R (R (R Z5990 u28 28) u68 68) u92 92),Z1923,Z1923⟩,⟨(R u88 Z2914 88),(R (R (R Z7568 u28 28) u83 83) u92 92),(R u88 Z2914 88),(R u88 Z2914 88)⟩,Z4286⟩,⟨⟨(R Z783 u12 12),(R Z5517 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u46 Z2147 46),(R (R Z6416 u31 31) u83 83),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u126 (R Z3210 u110 110) 126),(R Z4771 u12 12)⟩,⟨⟨(R u88 Z1223 88),Z5625,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u63 Z2407 63),(R (R (R Z6841 u28 28) u68 68) u92 92),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3519,(R Z4873 u12 12)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5325,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1720,Z5797,Z1720,Z1720⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7196 u75 75) u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3837⟩,⟨⟨(R u1 Z405 1),Z5435,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1981 7),(R (R Z6062 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R (R (R Z7734 u28 28) u31 31) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4403 u93 93)⟩,⟨⟨(R Z888 u20 20),(R (R Z5546 u93 93) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2237 u75 75),(R (R Z6544 u28 28) u92 92),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3321,(R Z4794 u12 12)⟩,⟨⟨Z1288,Z5644,Z1288,Z1288⟩,⟨(R Z2453 u127 127),(R Z6865 u68 68),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3593,(R Z5196 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5350,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1805,Z5828,Z1805,Z1805⟩,⟨(R u126 Z2813 126),(R Z7301 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3884⟩,⟨⟨Z519,(R Z5465 u106 106),Z519,Z519⟩,⟨(R u71 Z2019 71),(R Z6204 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R (R Z7759 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4571 u106 106)⟩,⟨⟨(R Z1073 u93 93),(R Z5574 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2274,Z6620,Z2274,Z2274⟩,Z3375,(R (R Z4822 u12 12) u93 93)⟩,⟨⟨(R (R Z1390 u75 75) u92 92),(R Z5678 u100 100),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6941 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3649,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5379 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1836,Z5854,Z1836,Z1836⟩,⟨Z2864,(R (R (R Z7450 u28 28) u80 80) u92 92),Z2864,Z2864⟩,(R Z4042 u12 12)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z5489,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u102 Z2072 102),(R (R (R Z6312 u28 28) u80 80) u92 92),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7793 u31 31),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4654⟩,⟨⟨(R u7 Z1148 7),(R Z5596 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,(R Z6741 u68 68),Z2310,Z2310⟩,Z3427,(R (R Z4844 u12 12) u100 100)⟩,⟨⟨(R (R Z1601 u93 93) u127 127),(R Z5700 u100 100),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2551 121),(R Z7050 u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3708,(R Z5255 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5295,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z1675 1),(R Z5775 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7148,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3806⟩,⟨⟨(R u7 Z336 7),Z5406,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u102 Z1957 102),(R Z6002 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2939 57),(R (R (R Z7591 u28 28) u83 83) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4301⟩,⟨⟨(R u1 Z817 1),(R (R Z5523 u93 93) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2160 u58 58),(R Z6436 u83 83),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z4776 u12 12)⟩,⟨⟨(R u88 Z1232 88),Z5629,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2428,(R (R (R Z6845 u28 28) u68 68) u92 92),Z2428,Z2428⟩,Z3528,(R Z4881 u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5333 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u102 Z1744 102),Z5805,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2761,(R (R (R Z7249 u28 28) u75 75) u92 92),Z2761,Z2761⟩,Z3859⟩,⟨⟨Z450,Z5440,Z450,Z450⟩,⟨(R u7 Z1990 7),Z6076,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),(R (R Z7741 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4415 u93 93)⟩,⟨⟨(R Z940 u20 20),(R Z5552 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2241 u75 75),(R (R Z6554 u28 28) u92 92),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3327,(R (R Z4803 u12 12) u106 106)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5650,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2458 46),(R (R Z6902 u75 75) u80 80),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3614,Z5206⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5356 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1815 u100 100),Z5833,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2825,(R Z7367 u31 31),Z2825,Z2825⟩,Z3939⟩,⟨⟨(R (R (R (R Z597 u68 68) u75 75) u80 80) u92 92),(R Z5470 u106 106),(R (R (R (R Z597 u68 68) u75 75) u80 80) u92 92),(R (R (R (R Z597 u68 68) u75 75) u80 80) u92 92)⟩,⟨Z2030,(R Z6216 u75 75),Z2030,Z2030⟩,⟨(R u57 Z3032 57),(R Z7769 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4590⟩,⟨⟨Z1082,(R Z5579 u93 93),Z1082,Z1082⟩,⟨(R (R Z2289 u100 100) u106 106),Z6644,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3382,(R (R Z4828 u12 12) u106 106)⟩,⟨⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5684 u100 100),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2507,(R (R Z6994 u28 28) u92 92),Z2507,Z2507⟩,Z3663,Z5239⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5387,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1871,Z5860,Z1871,Z1871⟩,⟨(R Z2876 u127 127),(R Z7469 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4199 u93 93)⟩,⟨⟨Z705,Z5497,Z705,Z705⟩,⟨(R u57 Z2089 57),(R Z6328 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u92 92),Z7814,(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z4675⟩,⟨⟨(R u71 Z1169 71),(R Z5611 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2339,(R (R (R Z6769 u28 28) u68 68) u92 92),Z2339,Z2339⟩,Z3445,(R (R Z4859 u12 12) u106 106)⟩,⟨⟨(R (R Z1605 u93 93) u127 127),(R Z5754 u106 106),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7075 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3742,(R Z5270 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22494 ok22494)
