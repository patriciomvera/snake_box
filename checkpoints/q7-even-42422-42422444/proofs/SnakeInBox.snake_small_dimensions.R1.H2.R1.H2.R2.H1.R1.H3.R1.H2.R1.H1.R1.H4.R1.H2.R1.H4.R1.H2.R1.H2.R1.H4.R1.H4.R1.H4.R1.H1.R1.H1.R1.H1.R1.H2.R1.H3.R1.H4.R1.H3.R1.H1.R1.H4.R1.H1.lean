import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s43347 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293515) (lf 7305703376888051138596) (lf 90117)) (node (lf 2751766533) (lf 1144050654123114616) (lf 2751766533) (lf 2751766533)) (node (lf 56630151028807) (lf 918839882200645690) (lf 56630151028807) (lf 56630151028807)) (node (lf 136354878750920) (lf 138000521166896) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 79791760605869320014209030) (lf 3408255) (lf 8191264192615101841456) (lf 79791760605869320014209030)) (node (lf 130304007577765) (lf 8412724187497681911832) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939107644646129676) (lf 8486511185782886891584) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023651) (lf 7453223270889304653832) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 1144008872681259052) (lf 14026940557) (lf 14026940557)) (node (lf 169328146415636) (lf 1144026463994478632) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101206673) (lf 1117018059967332442) (lf 15101206673) (lf 15101206673)) (node (lf 9445881521099733975230) (lf 7674593209172499939340) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6107389979) (lf 1116998269764829248) (lf 6107389979) (lf 6107389979)) (node (lf 140200686117047) (lf 9150593961442522431532) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401323098192) (lf 1130525562193559572) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227941) (lf 828747003898052630) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3277151) (lf 891802892078989348) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 774702704831594520) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 112156226453562) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742797) (lf 1130534361105285182) (lf 7315742797) (lf 7315742797))) (node (node (lf 24740152582149) (lf 1116976279532273688) (lf 1071967774337515594) (lf 24740152582149)) (node (lf 3154468903) (lf 864785690750451752) (lf 3154468903) (lf 3154468903)) (node (lf 8707800064226900869260) (lf 1008916274136957000) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114783975) (lf 7453277314084833198088) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 1026920779659116598) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 139646433312808) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 1144037459111002208) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 1071957875780075532) (lf 3219847) (lf 3219847))) (node (node (lf 6375596059) (lf 1008918476045942860) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421873) (lf 1008906378532044854) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 1130496975293464602) (lf 15504007363) (lf 15504007363)) (node (lf 3440941) (lf 7674755344256643710998) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 101166210547750) (lf 2483134469)) (node (lf 1333088032240467976) (lf 864774695634288664) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912455598217) (lf 1117015860944044090) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503584176538449985582) (lf 138002668650576) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 253963) (lf 112159514787880) (lf 253963) (lf 253963)) (node (lf 8781505959783715651750) (lf 1026920777309929512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448519) (lf 9150620998433449492552) (lf 14027448519) (lf 14027448519)) (node (lf 1007723) (lf 7674737322161552801800) (lf 1007723) (lf 1007723))) (node (node (lf 10256632912558071889926) (lf 112155286781963) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136902151184537) (lf 1116987273641410604) (lf 136902151184537) (lf 136902151184537)) (node (lf 104576584816600607743361050) (lf 1130500272620437512) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326217) (lf 828753600833699860) (lf 3326217) (lf 3326217))) (node (node (lf 15101075615) (lf 139646433181703) (lf 15101075615) (lf 15101075615)) (node (lf 5033746499) (lf 8486403093894271664182) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1130512369127571492) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 7305676349792728727578) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 3424633) (lf 792726998811541546) (lf 188423)) (node (lf 26941055131685) (lf 7527172385566955733016) (lf 26941055131685) (lf 26941055131685)) (node (lf 927853687049044106) (lf 900825485704495168) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941681) (lf 7305577260705321746440) (lf 1941681) (lf 1941681))) (node (node (lf 1433735) (lf 864785690750451723) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1026926274868150312) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553310987325458780586000) (lf 8486529206778466173004) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1810621) (lf 6272586616372495335436) (lf 1810621) (lf 1810621))) (node (node (lf 1261056275853246472) (lf 136348502523962) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 35738356244535) (lf 918828888023990316) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424664121374) (lf 138001058463756) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293463) (lf 7453340371076686266388) (lf 3293463) (lf 3293463))) (node (node (lf 3422904355) (lf 1035953267949748324) (lf 3422904355) (lf 3422904355)) (node (lf 13490495683) (lf 1144014369366687798) (lf 13490495683) (lf 13490495683)) (node (lf 15503777959) (lf 1130534359494672422) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 8781559990880253329434) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 855785095276511268) (lf 155659)) (node (lf 88255274378863047984037892) (lf 900803493189976088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736542807803314182) (lf 1035933474257109050) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930564976683) (lf 138001998348358) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 900803497552822404) (lf 83571943735320) (lf 104465953390654) (lf 900803497552822404)) (node (lf 130303739076749) (lf 9371954879332323426328) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 9150611986836148224064) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 828753600028393480) (lf 1859763) (lf 1859763))) (node (node (lf 1450129) (lf 864791188308672523) (lf 1450129) (lf 1450129)) (node (lf 34638307680279) (lf 7114276904) (lf 34638307680279) (lf 34638307680279)) (node (lf 1802388) (lf 1144040757645852762) (lf 1802388) (lf 1802388)) (node (lf 2105599) (lf 7674611223571009454092) (lf 2105599) (lf 2105599))) (node (node (lf 10403070090) (lf 109960223211592) (lf 10403070090) (lf 10403070090)) (node (lf 140200551833759) (lf 9150611975841031946284) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321425) (lf 1130494776001740822) (lf 15101321425) (lf 15101321425)) (node (lf 3260711) (lf 7453223278585886048278) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3440993) (lf 6494019617145101828134) (lf 1335435)) (node (lf 127005875298467) (lf 9150359763266782461976) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 112157300195386) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 138001863344196) (lf 7315497005) (lf 7315497005))) (node (node (lf 95117487743109) (lf 94560953106443) (lf 7674755366246876266558) (lf 95117487743109)) (node (lf 7449468967) (lf 1008900880973791272) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 1117002666804461640) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 882806691161735176) (lf 16577781943) (lf 16577781943))) (node (node (lf 801725406134829203) (lf 100062672109575) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 100617327796375) (lf 819749696221659180) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054346862616) (lf 1144039658134257764) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3318163) (lf 7453376395475658784780) (lf 3318163) (lf 3318163))) (node (node (lf 1302683) (lf 112159515033676) (lf 1302683) (lf 1302683)) (node (lf 12953575601) (lf 1116992771199549494) (lf 12953575601) (lf 12953575601)) (node (lf 55531981545509) (lf 1130511268944838682) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211569) (lf 6125057707475405668378) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3457387) (lf 7453367402570055188518) (lf 9463472261)) (node (lf 58827831877675) (lf 1008889885857628184) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1144039658134208570) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 138004682096728) (lf 16040911023) (lf 16040911023))) (node (node (lf 647199) (lf 125351036780555) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 109955995090984) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972619) (lf 9372062992111659581512) (lf 14966972619) (lf 14966972619)) (node (lf 1007725) (lf 8191264170624869285896) (lf 1007725) (lf 1007725))) (node (node (lf 100615985504407) (lf 9328869434) (lf 100615985504407) (lf 100615985504407)) (node (lf 1116998273120780440) (lf 864785692495446060) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 761947) (lf 1130512367248523272) (lf 761947) (lf 761947)) (node (lf 3293453) (lf 7674593213570546450452) (lf 3293453) (lf 3293453))) (node (node (lf 15101075601) (lf 1026943869403299936) (lf 15101075601) (lf 15101075601)) (node (lf 13356277955) (lf 918834385582129206) (lf 13356277955) (lf 13356277955)) (node (lf 65428391780391) (lf 1130534359360454692) (lf 65428391780391) (lf 65428391780391)) (node (lf 3440955) (lf 8191120065332397817882) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3539321) (lf 7674755355251759988778) (lf 1237127)) (node (lf 59926403964965) (lf 8486403077401597247512) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 8265060184905422045248) (lf 1679437) (lf 1679437)) (node (lf 1712305) (lf 8191020976244990836744) (lf 1712305) (lf 1712305))) (node (node (lf 1695919) (lf 94567328858156) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 109957203165224) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632368042000) (lf 9150621000632472748108) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826975227967) (lf 6125057699778824273932) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10268893321) (lf 139646432919563) (lf 10268893321) (lf 10268893321)) (node (lf 35738356211743) (lf 918828889097732140) (lf 35738356211743) (lf 35738356211743)) (node (lf 17114603743) (lf 1130517865075179532) (lf 17114603743) (lf 17114603743)) (node (lf 3162395) (lf 7453376399873705295892) (lf 3162395) (lf 3162395))) (node (node (lf 12013838499) (lf 1117018061242564708) (lf 12013838499) (lf 12013838499)) (node (lf 13758963909) (lf 9150593966940080570422) (lf 13758963909) (lf 13758963909)) (node (lf 135805189808295) (lf 1130511270018580522) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 7453232293481722200100) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 101166076330020) (lf 548883)) (node (lf 125355869642914) (lf 1026904284635398168) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893181639) (lf 918844280247222330) (lf 13893181639) (lf 13893181639)) (node (lf 58830516477995) (lf 138003608961118) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 221195) (lf 900803497418096664) (lf 107764488273988) (lf 221195)) (node (lf 8707709976289488486540) (lf 9371972893730832941080) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 1144019866924957760) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147495) (lf 7674593206973476683784) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 918834384642424839) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 123152416636968) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716423) (lf 8486529217773582450784) (lf 16577716423) (lf 16577716423)) (node (lf 17249018081) (lf 7453277316283856453644) (lf 17249018081) (lf 17249018081))) (node (node (lf 156132396138508) (lf 1035937874518523976) (lf 156132396138508) (lf 156132396138508)) (node (lf 1144019871287591070) (lf 9371981911925203976236) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1859683) (lf 1130507970141470742) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 7453250300183650320406) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597603) (lf 3391845) (lf 7305703377987562766374) (lf 1597603)) (node (lf 1035927981061849222) (lf 7379517368183718068248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 125351037190202) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 1130517868967493702) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 3892641803) (lf 7674737355146901635140) (lf 918813498284261508)) (node (lf 12819243183) (lf 1116987273641295912) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 1008916274808094792) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 101164197281800) (lf 25233924214) (lf 25233924214))) (node (node (lf 204821) (lf 1116992772206690358) (lf 204821) (lf 204821)) (node (lf 9076653869361651925158) (lf 9150404810258172526636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 1144050653250650218) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 8781559983183671934988) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 125353654517850) (lf 10671579287) (lf 10671579287)) (node (lf 12953559217) (lf 864791190053584950) (lf 12953559217) (lf 12953559217)) (node (lf 13134568224772871192612) (lf 137999044771866) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375413) (lf 7453223280784909303834) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 891803991590617126) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1116976278525132824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 136347495776314) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203773452463) (lf 6493884492663606050824) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187975) (lf 9329000488) (lf 1187975) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 125351036928040) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040845519) (lf 112157300310092) (lf 16040845519) (lf 16040845519)) (node (lf 2056429) (lf 6124985642184786214924) (lf 2056429) (lf 2056429))) (node (node (lf 6715326495144419672198) (lf 125353654517818) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 32439015923739) (lf 7527172396562072010796) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843421) (lf 1130534357481406472) (lf 1843421) (lf 1843421)) (node (lf 3244303) (lf 765693306419363860) (lf 3244303) (lf 3244303))) (node (node (lf 123158188507280) (lf 123152416636939) (lf 123158188507280) (lf 123158188507280)) (node (lf 15235342531) (lf 918834386655871030) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 138001058676774) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162431) (lf 936849887898239002) (lf 3162431) (lf 3162431)))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 1071957878195994672) (lf 22541666230281)) (node (lf 11068262641749675245580) (lf 8412634115505134338072) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921869) (lf 9150503900445091135552) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 6272586614173472079880) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 1026915279751708683) (lf 3288473613) (lf 3288473613)) (node (lf 417827) (lf 109958276907048) (lf 417827) (lf 417827)) (node (lf 15101206735) (lf 9372062994310682837068) (lf 15101206735) (lf 15101206735)) (node (lf 14093884496544902529086) (lf 7305649320498383061004) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393365) (lf 105559156588555) (lf 12416393365) (lf 12416393365)) (node (lf 34638576148511) (lf 1026915279752085548) (lf 34638576148511) (lf 34638576148511)) (node (lf 17114587343) (lf 1130488178797658132) (lf 17114587343) (lf 17114587343)) (node (lf 3293467) (lf 7674755343157132083220) (lf 3293467) (lf 3293467))) (node (node (lf 15235080355) (lf 1117019159478976523) (lf 15235080355) (lf 15235080355)) (node (lf 15369609413) (lf 9371972910223507357750) (lf 15369609413) (lf 15369609413)) (node (lf 15504023753) (lf 138000118513706) (lf 15504023753) (lf 15504023753)) (node (lf 3162439) (lf 828755800930730020) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 7453367401470543560740) (lf 1138821)) (node (lf 125355869642884) (lf 1143997876691861528) (lf 125355869642884) (lf 125355869642884)) (node (lf 15503843527) (lf 1035937872303685690) (lf 15503843527) (lf 15503843527)) (node (lf 109412288167125515646877738) (lf 1130514569895690302) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1269899) (lf 83572212580376) (lf 999907981276201030) (lf 1269899)) (node (lf 3288719403) (lf 1143997876692402200) (lf 3288719403) (lf 3288719403)) (node (lf 121509793800333) (lf 8412634141893413404744) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798647) (lf 7453250292487068925960) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 100064886997046) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957911) (lf 1117018059967332392) (lf 101717107957911) (lf 101717107957911)) (node (lf 14899789974) (lf 1035951066711900256) (lf 14899789974) (lf 14899789974)) (node (lf 17248821441) (lf 891813890684928012) (lf 17248821441) (lf 17248821441))) (node (node (lf 156136825323532) (lf 1117002668079775816) (lf 156136825323532) (lf 156136825323532)) (node (lf 175926223028272) (lf 864791188308705334) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 1130525562327777302) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 7453340372176197894166) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3539301) (lf 882806693175001126) (lf 1409359877)) (node (lf 22542605918217) (lf 8412535036313332006936) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 139646433181754) (lf 14027399367) (lf 14027399367)) (node (lf 69826438324327) (lf 1130517869235929162) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 139275) (lf 109955994943495) (lf 8781560015069509140550) (lf 139275)) (node (lf 16040452267) (lf 900819985864507432) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 1026930673317609544) (lf 6375989319) (lf 6375989319)) (node (lf 17249018041) (lf 7453367386077380771848) (lf 17249018041) (lf 17249018041))) (node (node (lf 83572884127876) (lf 105557411708939) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 94564040261676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 1130488177992351752) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 7453223277486374420500) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 7114276875) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595545776) (lf 7527172402059630149686) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 125909316706469) (lf 1130496975964553252) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506485) (lf 6494019610548032061466) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3391859) (lf 8781559997477323096102) (lf 13221666949)) (node (lf 95669055742090) (lf 8412580072309605793816) (lf 95669055742090) (lf 95669055742090)) (node (lf 99740291233317385855918090) (lf 900825484630753344) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1958097) (lf 7674476113383164837896) (lf 1958097) (lf 1958097))) (node (node (lf 1302667) (lf 819749699509993516) (lf 1302667) (lf 1302667)) (node (lf 11215908654132547092496) (lf 139646432919592) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412365) (lf 8486511192379956658252) (lf 53331750412365) (lf 53331750412365)) (node (lf 2105565) (lf 6051207673089068548108) (lf 2105565) (lf 2105565))) (node (node (lf 48929945346057) (lf 9060565050) (lf 48929945346057) (lf 48929945346057)) (node (lf 11585104749883086422042) (lf 8486403088396713525292) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701915) (lf 1130493675819008012) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 792714904183635988) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 1144037459715145824) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715075) (lf 1026920777310224438) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007335) (lf 1130514568285077542) (lf 15504007335) (lf 15504007335)) (node (lf 3309887) (lf 7453376403172240179226) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79790579942186610048679940) (lf 3506557) (lf 882802289893998640) (lf 79790579942186610048679940)) (node (lf 97318390292621) (lf 1026904284635807768) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 105560230543424) (lf 59928820162573) (lf 59928820162573)) (node (lf 811059) (lf 6493992579054663139336) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 94565113888779) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 1008918473160097832) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 1117015860944044122) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204310257855) (lf 8781388846397831544844) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1269787) (lf 1026926274868150283) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608856825886) (lf 1144008871808548908) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690018385) (lf 1130507970007253012) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473693) (lf 999880487445659668) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 136348770959466) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1116992771199942710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040037) (lf 1130507971886301232) (lf 2040037) (lf 2040037)) (node (lf 3293511) (lf 8781415881189735350308) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 7453277329477995986980) (lf 155653)) (node (lf 6778331173) (lf 819738698689347608) (lf 6778331173) (lf 6778331173)) (node (lf 56630151012419) (lf 105559156588602) (lf 56630151012419) (lf 56630151012419)) (node (lf 61030211084363) (lf 1130525564072607792) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 684626317392527492) (lf 3441023) (lf 8781560002974881234992) (lf 684626317392527492)) (node (lf 103915728511117) (lf 8486511163792654336024) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114897932) (lf 1008911876761583680) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023603) (lf 7674584199774221926408) (lf 2023603) (lf 2023603))) (node (node (lf 1187977) (lf 100059450884103) (lf 1187977) (lf 1187977)) (node (lf 20669825044) (lf 123151745499176) (lf 20669825044) (lf 20669825044)) (node (lf 8265082710607389065360) (lf 1144039658134208602) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445881521099197104318) (lf 828755799320117260) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 50031738740763) (lf 1116998270033264704) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117039) (lf 9371954890327439704108) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025212113) (lf 1130534358286712852) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162407) (lf 7453178242589612261398) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3293535) (lf 7674755351953225105444) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 8412490000317058220056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 1008918473160097850) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 1130512371275055172) (lf 7315742765) (lf 7315742765))) (node (node (lf 3020038157) (lf 1116976279800709144) (lf 114361558040656) (lf 3020038157)) (node (lf 4228243499) (lf 900814488306286632) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898132620) (lf 1026930672914874440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2089207) (lf 7674638242969750470664) (lf 2089207) (lf 2089207))) (node (node (lf 10403111059) (lf 1026920777309929483) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 1144050653250650152) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287234073) (lf 9150621013826612281444) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 7453340366678639755276) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 1026932874555457612) (lf 4228112407) (lf 4228112407)) (node (lf 12953575613) (lf 1026920777309962294) (lf 12953575613) (lf 12953575613)) (node (lf 15504007331) (lf 1130500273828397082) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 909809594007109654) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 999900283486847014) (lf 4630618117)) (node (lf 1333091880732508168) (lf 900803493190123544) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 13490495625) (lf 1144037459110920250) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538181550126) (lf 1130525566220091472) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 385035) (lf 6040125451) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 1035927976698888232) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 9371981927318366765128) (lf 14966989007) (lf 14966989007)) (node (lf 1007707) (lf 891787498916200456) (lf 1007707) (lf 1007707))) (node (node (lf 10256632915856673923078) (lf 112159514787898) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105565532897432) (lf 1144008871808286764) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810525) (lf 138001058430984) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 7231871355800711905300) (lf 3178765) (lf 3178765))) (node (node (lf 12953264273) (lf 139647037456474) (lf 12953264273) (lf 12953264273)) (node (lf 5570617411) (lf 900819988146356278) (lf 5570617411) (lf 5570617411)) (node (lf 61029808365607) (lf 1130514568150859812) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522871) (lf 7453250302382673575962) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3449251) (lf 909828291207708714) (lf 319495)) (node (lf 26941055131661) (lf 900803494398197784) (lf 26941055131661) (lf 26941055131661)) (node (lf 113263389532298) (lf 9150485886046581620800) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906513073) (lf 7453151213295266594824) (lf 15906513073) (lf 15906513073))) (node (node (lf 1695879) (lf 900814488306286603) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 105560230330408) (lf 12953460909) (lf 12953460909)) (node (lf 12396576851988690042896) (lf 1026932872340865100) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153058959399813308) (lf 6493947545257412608012) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 10268893333) (lf 136347495383051) (lf 10268893333) (lf 10268893333)) (node (lf 35738356244527) (lf 8265060173910305767468) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913288357932668928030) (lf 1130507969470382092) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3408153) (lf 7453367392674450538516) (lf 3408153) (lf 3408153))) (node (node (lf 6644129827) (lf 125351439925259) (lf 6644129827) (lf 6644129827)) (node (lf 13758931139) (lf 8412724203990356328502) (lf 13758931139) (lf 13758931139)) (node (lf 131407143526599) (lf 1130500274902138922) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473729) (lf 6272640672762163413028) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 891813892295540772) (lf 286731)) (node (lf 125905692565667) (lf 918817891967893528) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106405347334) (lf 105560230330426) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076801099) (lf 138002266783818) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 900803498022609030) (lf 774702701744422923) (lf 891820490707484740) (lf 900803498022609030)) (node (lf 6936768500368374268044) (lf 8486529178191163850776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 9371972915721065496640) (lf 112713566560397) (lf 112713566560397)) (node (lf 137455464104114) (lf 7231871349203642138632) (lf 137455464104114) (lf 137455464104114))) (node (node (lf 1712273) (lf 864791193341919286) (lf 1712273) (lf 1712273)) (node (lf 34638307581975) (lf 136347495645224) (lf 34638307581975) (lf 34638307581975)) (node (lf 1605780) (lf 136347495776346) (lf 1605780) (lf 1605780)) (node (lf 17249067233) (lf 765688908372852748) (lf 17249067233) (lf 17249067233))) (node (node (lf 86871821664394) (lf 109960491647048) (lf 86871821664394) (lf 86871821664394)) (node (lf 864796144030826654) (lf 9371972904725949218860) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305041) (lf 1130496975025029142) (lf 15101305041) (lf 15101305041)) (node (lf 3309863) (lf 828753600967917590) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3490145) (lf 828755801064947750) (lf 1597579)) (node (lf 127005875364007) (lf 9371720692151699734552) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 1117004865827602490) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941733) (lf 1130525565414785092) (lf 1941733) (lf 1941733))) (node (node (lf 112711552868493) (lf 94567328481320) (lf 909831584239665214) (lf 112711552868493)) (node (lf 7449600047) (lf 1026915279751708712) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 1144024264971337800) (lf 5436465227) (lf 5436465227)) (node (lf 2023607) (lf 891813890416492552) (lf 2023607) (lf 2023607))) (node (node (lf 1220629) (lf 100064618692662) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8264961094718503436332) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248486395928) (lf 9372063007504822370404) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3350935) (lf 7674755338759085572108) (lf 3350935) (lf 3350935))) (node (node (lf 1302679) (lf 1117004867103031372) (lf 1302679) (lf 1302679)) (node (lf 17248559295) (lf 1144014369366425654) (lf 17248559295) (lf 17248559295)) (node (lf 1603340847750594628) (lf 1130512368456482842) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3244337) (lf 6272631660065350516762) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3539307) (lf 7674728331454972461094) (lf 10000343173)) (node (lf 58827831894059) (lf 1026904284635545624) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033081294923) (lf 126450951569466) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114718415) (lf 1130534363252768862) (lf 17114718415) (lf 17114718415))) (node (node (lf 647215) (lf 125353654517800) (lf 647215) (lf 647215)) (node (lf 26941055115281) (lf 112155286781992) (lf 26941055115281) (lf 26941055115281)) (node (lf 16040714443) (lf 1008918473160212556) (lf 16040714443) (lf 16040714443)) (node (lf 893021) (lf 8781559980984648679432) (lf 893021) (lf 893021))) (node (node (lf 12282175639) (lf 123154362794042) (lf 12282175639) (lf 12282175639)) (node (lf 136352328261784) (lf 8412580083304722071596) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321741) (lf 1130514566271811592) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 8781397857995132813332) (lf 3326221) (lf 3326221))) (node (node (lf 105563720712336) (lf 1035951068658057312) (lf 105563720712336) (lf 105563720712336)) (node (lf 13624713411) (lf 8265060179407863906358) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 1130496976098770982) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473723) (lf 7453277323980437848090) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3187075) (lf 909820589123387434) (lf 1368199)) (node (lf 59926403964941) (lf 900803495471939608) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 8412634137495366893632) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153052362329948336) (lf 8781316786604770230280) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 7600842271574581133446) (lf 1008900880973791243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 1008916274136809512) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 9371981929517390020684) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826975096895) (lf 6272631652368769122316) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12416393367) (lf 139647305891898) (lf 12416393367) (lf 12416393367)) (node (lf 69823350956087) (lf 9150503889449974857772) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321375) (lf 137998105247756) (lf 15101321375) (lf 15101321375)) (node (lf 3195163) (lf 7674737328758622568468) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 1144039658134208523) (lf 15235063971) (lf 15235063971)) (node (lf 125907840344261) (lf 8486529194683838267446) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 1130512369530224682) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178821) (lf 7674593222366639472676) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3227993) (lf 1071957877390688292) (lf 548899)) (node (lf 1026915284114751620) (lf 1035911484024356888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486189767) (lf 109957203165242) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133265261609034) (lf 138004682702958) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 352267) (lf 900803493189845003) (lf 909835988728627270) (lf 352267)) (node (lf 8707709974640019669132) (lf 1035911484293300248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 9372062987713613070400) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147447) (lf 747672310840082440) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 918834388602028086) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1117015860944044072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966907031) (lf 1026943867457142880) (lf 14966907031) (lf 14966907031)) (node (lf 17249018049) (lf 792710506137124876) (lf 17249018049) (lf 17249018049))) (node (node (lf 156136825372692) (lf 1035937872303685643) (lf 156136825372692) (lf 156136825372692)) (node (lf 9371810785588483047582) (lf 1116987273641803820) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913040483) (lf 1130512368188047382) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 7453277321781414592534) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 7453277330577507614758) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 7527091320773662916632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614661) (lf 126450683035706) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676909) (lf 138001997561926) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 9328607272) (lf 891820484265033796) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 1144008871808172072) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 9150593976835685220424) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 1071957875511640072) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 172037) (lf 1116992772475125814) (lf 172037) (lf 172037)) (node (lf 9076653869361651925142) (lf 9371765739143089799212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905995) (lf 1130480481410842632) (lf 52232909905995) (lf 52232909905995)) (node (lf 3547567) (lf 828744804740546580) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 126452897726554) (lf 12819095707) (lf 12819095707)) (node (lf 12953526449) (lf 8412580088802280210486) (lf 12953526449) (lf 12953526449)) (node (lf 1603340847750348836) (lf 1130525562596212762) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3391797) (lf 6272640667264605274138) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 7674755353052736733222) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 1143997876692008984) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979607107) (lf 139646433312826) (lf 58829979607107) (lf 58829979607107)) (node (lf 1144045712428351662) (lf 828739306377019400) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1302673) (lf 136348770959400) (lf 1302673) (lf 1302673)) (node (lf 11215841098488869093392) (lf 126450682773544) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092566125297862) (lf 1117004865827717196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056413) (lf 7231790286609372577804) (lf 2056413) (lf 2056413))) (node (node (lf 1253401) (lf 126450682773515) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909034) (lf 900814489514475564) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305037) (lf 1130485979237498892) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 7231916391796985692180) (lf 3260687) (lf 3260687))) (node (node (lf 1008911880251703440) (lf 1117015861950873696) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 15235375299) (lf 9150503894947532996662) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238163494748198) (lf 1130507971215212582) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211583) (lf 101165405241370) (lf 3211583) (lf 3211583)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 7453340386469849055280) (lf 40133852274697)) (node (lf 11068532859376786292772) (lf 918817893981454360) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 42336231399437) (lf 1008911876090445888) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 828747002958528520) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 1026915282369413164) (lf 5435957261) (lf 5435957261)) (node (lf 417811) (lf 1117002666804314152) (lf 417811) (lf 417811)) (node (lf 123709085556937) (lf 1026943867054456922) (lf 123709085556937) (lf 123709085556937)) (node (lf 14093884496544902398014) (lf 7453223273088327909388) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715094446217) (lf 105562445135936) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705591) (lf 1035922479141044268) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587295) (lf 1130494775867523092) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 909808494495481876) (lf 3375389) (lf 3375389))) (node (node (lf 12013887651) (lf 1117019160754192486) (lf 12013887651) (lf 12013887651)) (node (lf 13758931077) (lf 1035927976967716918) (lf 13758931077) (lf 13758931077)) (node (lf 2040039) (lf 1130525563669954602) (lf 2040039) (lf 2040039)) (node (lf 3211591) (lf 7010528450110397169700) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 7674728330355460833316) (lf 1204357)) (node (lf 1368103) (lf 774702702684110872) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 109958276907066) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176132714901618730) (lf 1130517868430622782) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1400971) (lf 1008889888743620632) (lf 936859785516154954) (lf 1400971)) (node (lf 3288719399) (lf 9372062965723380514840) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 918844282260521032) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114800375) (lf 7674611221371986198536) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570256915) (lf 1008906381149601846) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091751) (lf 1144039658134208552) (lf 105015777091751) (lf 105015777091751)) (node (lf 16510599318) (lf 9150621011627589025888) (lf 16510599318) (lf 16510599318)) (node (lf 3162371) (lf 909828289194442764) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 1144024265575612488) (lf 1302559) (lf 1302559)) (node (lf 21475369022) (lf 900819985864540214) (lf 21475369022) (lf 21475369022)) (node (lf 15504023779) (lf 1130534358420930582) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 7453367393773962166294) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 891813892429758502) (lf 2483101701)) (node (lf 26940786663433) (lf 8486322012608304431128) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 1026943867054456890) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324303) (lf 138002265997386) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253969) (lf 109960223064104) (lf 936857580050448454) (lf 253969)) (node (lf 12819226791) (lf 918834384642424872) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 9150611991234194735176) (lf 7449731143) (lf 7449731143)) (node (lf 140754200477880) (lf 7674728314962298044424) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1237015) (lf 105562444922938) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 1008900880973905964) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608357357961290) (lf 1130493675550572552) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227913) (lf 7674584206371291693076) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 9329000538) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 900819987072614454) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 1130500274499485732) (lf 15369543845) (lf 15369543845)) (node (lf 3522869) (lf 828755800259641370) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 936839987864404006) (lf 13221798021)) (node (lf 94569476931722) (lf 864774698452910104) (lf 94569476931722) (lf 94569476931722)) (node (lf 99740291233317385788735498) (lf 8265042170506912530496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958065) (lf 6124985639985762959368) (lf 1958065) (lf 1958065))) (node (node (lf 1433739) (lf 94561892663303) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 900825483422728232) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 1008918473831350348) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105533) (lf 6272568601973985820684) (lf 2105533) (lf 2105533))) (node (node (lf 48929945329673) (lf 7114014731) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 900814490588217388) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 1130494775330652172) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 855785094202769428) (lf 3211543) (lf 3211543))) (node (node (lf 2885984291) (lf 1144037459110920203) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 1035927976699183158) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911047) (lf 1130517866820010022) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 7674755346455666966554) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 7453376415266868084784) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 83569997987864) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 1116998268757950528) (lf 59928551661581) (lf 59928551661581)) (node (lf 679987) (lf 828752500516749320) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 94567328989228) (lf 9731940489) (lf 9731940489)) (node (lf 100067571941522) (lf 1026932871938015272) (lf 100067571941522) (lf 100067571941522)) (node (lf 14027432081) (lf 1144037459110920282) (lf 14027432081) (lf 14027432081)) (node (lf 140203773386943) (lf 6272640659568023879692) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3959676955) (lf 1026926277485690944) (lf 3959676955) (lf 3959676955)) (node (lf 96114251522628260181950494) (lf 8412724198492798189612) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12986944728738600517712) (lf 1130512368053829652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 1071938082557329428) (lf 3490077) (lf 3490077))) (node (node (lf 2751766563) (lf 139646433312779) (lf 2751766563) (lf 2751766563)) (node (lf 1630279) (lf 1144014369366818870) (lf 1630279) (lf 1630279)) (node (lf 1876169) (lf 1130512369932877872) (lf 1876169) (lf 1876169)) (node (lf 3342663) (lf 828759099465662500) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 7674638258362913259556) (lf 286725)) (node (lf 6778363941) (lf 83566776352792) (lf 6778363941) (lf 6778363941)) (node (lf 12027628456416746422278) (lf 1008911876090232890) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030211084331) (lf 1130534360165761072) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 7379382255801213173892) (lf 3539327) (lf 936845485422542896) (lf 7379382255801213173892)) (node (lf 130304007577741) (lf 1008889886529028120) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 9150593972437638709312) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056419) (lf 738665111585325064) (lf 2056419) (lf 2056419))) (node (node (lf 11879456905) (lf 100059450884107) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 125351037190184) (lf 1499191) (lf 1499191)) (node (lf 14832672917) (lf 126450951569498) (lf 14832672917) (lf 14832672917)) (node (lf 9408965512754617893054) (lf 7010528436916257636364) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 85232590957989897410068490) (lf 1144019867797536832) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117023) (lf 8486529189186280128556) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321437) (lf 1130488178931875862) (lf 15101321437) (lf 15101321437)) (node (lf 3211559) (lf 6272631657866327261206) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3318163) (lf 8781559996377811468324) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 8486276976612030644248) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852103) (lf 1026932871938015290) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693645) (lf 1130514570298343492) (lf 7315693645) (lf 7315693645))) (node (node (lf 5167751181) (lf 94560953106439) (lf 130854232637528) (lf 5167751181)) (node (lf 7449468971) (lf 918828887084204072) (lf 7449468971) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 1035937872303833160) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783927) (lf 792708307113869320) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013723795) (lf 1026920779927552054) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 7379517379178834346028) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769369) (lf 9371981942711529554020) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 7674701295563557027852) (lf 3252619) (lf 3252619))) (node (node (lf 6375596055) (lf 1035940071326973963) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 1035927976698921014) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 138001058578458) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522861) (lf 8191264178321450680342) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483200005) (lf 3391851) (lf 1071957877524906022) (lf 2483200005)) (node (lf 1333091880732491784) (lf 918817891968040984) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14027399305) (lf 125351439925306) (lf 14027399305) (lf 14027399305)) (node (lf 17114718439) (lf 1130534362313244752) (lf 17114718439) (lf 17114718439))) (node (node (lf 647179) (lf 9328869416) (lf 647179) (lf 647179)) (node (lf 26941189365801) (lf 100062672109608) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040730831) (lf 1117002666804592712) (lf 16040730831) (lf 16040730831)) (node (lf 1007675) (lf 7674755336560062316552) (lf 1007675) (lf 1007675))) (node (node (lf 10256632915856606773254) (lf 9060433978) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 7379562415175108132908) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 1130507969201946632) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 7305658332095684329492) (lf 3195149) (lf 3195149))) (node (node (lf 15100747921) (lf 139646433181707) (lf 15100747921) (lf 15100747921)) (node (lf 5570650179) (lf 9150485880549023481910) (lf 5570650179) (lf 5570650179)) (node (lf 56631493189671) (lf 1130517866685792292) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359035) (lf 7674611231267590848538) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3473785) (lf 101166478983210) (lf 581639)) (node (lf 59926672416811) (lf 8265042148516679974936) (lf 59926672416811) (lf 59926672416811)) (node (lf 112163810721930) (lf 9371846814931498893376) (lf 112163810721930) (lf 112163810721930)) (node (lf 2105553) (lf 7674512142180183867400) (lf 2105553) (lf 2105553))) (node (node (lf 1433759) (lf 918828887084204043) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 1116998268757737512) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 9150611993433217990732) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2089087) (lf 828747003226963980) (lf 2089087) (lf 2089087))) (node (node (lf 84122774184073) (lf 136348770959418) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244511) (lf 8412634126500250615852) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913288357382577569822) (lf 1130512367516958732) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3424537) (lf 7674728321559367811092) (lf 3424537) (lf 3424537))) (node (node (lf 11208532131) (lf 125353654567012) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 8486511180285328752694) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 138001058709546) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506497) (lf 828753601907441700) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 909828290805055524) (lf 548875)) (node (lf 125905692565637) (lf 83568923836440) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 1116998268757737530) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076801067) (lf 138002669437008) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1138699) (lf 83572212318232) (lf 909834889216999492) (lf 1138699)) (node (lf 8707709976289488486564) (lf 1026904285038542872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849485) (lf 9150620994035402981440) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 7305658325498614562824) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 900819990092513334) (lf 14027202705) (lf 14027202705)) (node (lf 65425170161703) (lf 139646433181736) (lf 65425170161703) (lf 65425170161703)) (node (lf 14765555860) (lf 139646433312858) (lf 14765555860) (lf 14765555860)) (node (lf 17249067201) (lf 828759097855049740) (lf 17249067201) (lf 17249067201))) (node (node (lf 1812111373) (lf 1008916276754251848) (lf 1812111373) (lf 1812111373)) (node (lf 1144019871287656622) (lf 1035922479409578028) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 17248821457) (lf 1130500273559961622) (lf 17248821457) (lf 17248821457)) (node (lf 3326247) (lf 7453232285785140805654) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3514795) (lf 7453250308979743342630) (lf 1335443)) (node (lf 819750800901554310) (lf 819738698957897752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 1144026463994478650) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941709) (lf 1130534361507938372) (lf 1941709) (lf 1941709))) (node (node (lf 112711552835717) (lf 100059182333963) (lf 8191264200311683235902) (lf 112711552835717)) (node (lf 11879702699) (lf 1035922479140667432) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 8412724213885960978504) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 909828288926007304) (lf 2039929) (lf 2039929))) (node (node (lf 1677893651) (lf 100062672109579) (lf 1677893651) (lf 1677893651)) (node (lf 135802505322647) (lf 8412535047308448284716) (lf 135802505322647) (lf 135802505322647)) (node (lf 52233044189259) (lf 1117019159479009382) (lf 52233044189259) (lf 52233044189259)) (node (lf 3416479) (lf 909804096448970764) (lf 3416479) (lf 3416479))) (node (node (lf 1564831) (lf 123151745499147) (lf 1564831) (lf 1564831)) (node (lf 106115557171377) (lf 7379562420672666271798) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603340847750594596) (lf 1130514567479771162) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3309873) (lf 6493992588950267789338) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3162479) (lf 882796792335859750) (lf 11074084997)) (node (lf 58827831861283) (lf 1035911484024504344) (lf 58827831861283) (lf 58827831861283)) (node (lf 50032947060803) (lf 1117019159478976570) (lf 50032947060803) (lf 50032947060803)) (node (lf 17114718383) (lf 6051162634893771505672) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723245044590002182) (lf 126450682626059) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605713) (lf 6040272936) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972615) (lf 1026932871938129996) (lf 14966972615) (lf 14966972615)) (node (lf 208915397443676) (lf 936823495189987336) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12282159251) (lf 123154631229498) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115739) (lf 864785693569187884) (lf 34638576115739) (lf 34638576115739)) (node (lf 794717) (lf 1130517864806744072) (lf 794717) (lf 794717)) (node (lf 3162383) (lf 7231889370199221420052) (lf 3162383) (lf 3162383))) (node (node (lf 123155906756752) (lf 1035951066443415563) (lf 123155906756752) (lf 123155906756752)) (node (lf 15235326147) (lf 8412634131997808754742) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 1130500274633703462) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506491) (lf 855785094605422618) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3219847) (lf 909828291610361904) (lf 1630343)) (node (lf 26941055082509) (lf 9150485864056349065240) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140427) (lf 8486421113790339317824) (lf 51132727140427) (lf 51132727140427)) (node (lf 1007735) (lf 828744803935240200) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 1008900883859898412) (lf 1187857) (lf 1187857)) (node (lf 450611) (lf 1026930672914726952) (lf 450611) (lf 450611)) (node (lf 14027448525) (lf 1117004865827848268) (lf 14027448525) (lf 14027448525)) (node (lf 69826438225983) (lf 828752500785184780) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094462601) (lf 900825487650652224) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956079) (lf 9371864818334892130348) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862863) (lf 1130525561656688652) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244315) (lf 891794095985967124) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 1144039659006836836) (lf 11476983971) (lf 11476983971)) (node (lf 15369576645) (lf 1026920777712959542) (lf 15369576645) (lf 15369576645)) (node (lf 1892581) (lf 1130514568553513002) (lf 1892581) (lf 1892581)) (node (lf 3195205) (lf 747687704002871332) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 7453340379872779288612) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 83569997578264) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503794375) (lf 1008916274136809530) (lf 15503794375) (lf 15503794375)) (node (lf 109412288176133265261609002) (lf 1130511271360757822) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 614411) (lf 900803497686532120) (lf 936857586492899398) (lf 614411)) (node (lf 8707709976289488437388) (lf 9150620972045170425880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301325) (lf 918844281186779208) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800679) (lf 6494019600652427411464) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570207763) (lf 918834384642424843) (lf 5570207763) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 1144037459110920232) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577716375) (lf 9150612004428334268512) (lf 16577716375) (lf 16577716375)) (node (lf 2105569) (lf 855785093665898508) (lf 2105569) (lf 2105569))) (node (node (lf 156136825372684) (lf 109960491778120) (lf 156136825372684) (lf 156136825372684)) (node (lf 1144019320927797406) (lf 1144008871808679980) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7181475939) (lf 1130514567211335702) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 909828289865531414) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3457381) (lf 792724799788285990) (lf 1089541)) (node (lf 8486322024707295297670) (lf 819738701105381400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 7114276922) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 1130525565549002822) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891648401546) (lf 105562176487464) (lf 7674755369545411149892) (lf 918828891648401546)) (node (lf 11745452199) (lf 100059450884136) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 9371954905720602493000) (lf 6375989323) (lf 6375989323)) (node (lf 25233924184) (lf 7453340364479616499720) (lf 25233924184) (lf 25233924184))) (node (node (lf 10268876947) (lf 1144014370239397942) (lf 10268876947) (lf 10268876947)) (node (lf 9076626847213796245654) (lf 900814488306401324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905947) (lf 1130484879457419272) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 7453160227091591118868) (lf 3383707) (lf 3383707))) (node (node (lf 14966579355) (lf 126450683035659) (lf 14966579355) (lf 14966579355)) (node (lf 17248559289) (lf 864791191127326774) (lf 17248559289) (lf 17248559289)) (node (lf 15369789637) (lf 1130534358689366042) (lf 15369789637) (lf 15369789637)) (node (lf 3424565) (lf 828753601236353050) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 909818390100131878) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 7379562404179991855128) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 1144050653250650170) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958125) (lf 7231754255613330292744) (lf 1958125) (lf 1958125))) (node (node (lf 1433745) (lf 139646432772107) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681342992) (lf 7114014760) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 1144026463994593356) (lf 1712209) (lf 1712209)) (node (lf 2056381) (lf 7453151215494289850380) (lf 2056381) (lf 2056381))) (node (node (lf 13745439023113) (lf 126453166161978) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751532957909018) (lf 8265042159511796252716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810637) (lf 1130488178260787212) (lf 1810637) (lf 1810637)) (node (lf 3293455) (lf 7305703368091958116372) (lf 3293455) (lf 3293455))) (node (node (lf 123158188458128) (lf 1117015860944044043) (lf 123158188458128) (lf 123158188458128)) (node (lf 1017924579749298371) (lf 9371864823832450269238) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 13208400242012120989734) (lf 1130511269750145062) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244351) (lf 1071957876719599642) (lf 3244351) (lf 3244351)))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 7453367408067613327408) (lf 40134926016521)) (node (lf 11068532857727317475340) (lf 9150503878454858579992) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551710733) (lf 1026926274868363328) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007715) (lf 7453178234893030866952) (lf 1007715) (lf 1007715))) (node (node (lf 3288473609) (lf 1035922481624170540) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 1144024264971190312) (lf 3959873587) (lf 3959873587)) (node (lf 14027432137) (lf 1035951066443415642) (lf 14027432137) (lf 14027432137)) (node (lf 14093884496544365527102) (lf 7674584201973245181964) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416393353) (lf 1008911876090232843) (lf 12416393353) (lf 12416393353)) (node (lf 69823216705567) (lf 94565114265644) (lf 69823216705567) (lf 69823216705567)) (node (lf 1144037465621381278) (lf 1130496974890811412) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391773) (lf 8191264177221939052564) (lf 3391773) (lf 3391773))) (node (node (lf 15235113123) (lf 1144040757645852683) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 9150620988537844842550) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892553) (lf 1130534359763107882) (lf 1892553) (lf 1892553)) (node (lf 3227975) (lf 7453250307880231714852) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 7453376408669798318116) (lf 1335429)) (node (lf 30239724216359) (lf 7379472332187444281368) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 1117002666804314170) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 138001460691006) (lf 1941613) (lf 1941613))) (node (node (lf 1663115) (lf 1026904286984699928) (lf 111063023157322) (lf 1663115)) (node (lf 4228259887) (lf 819749693805658152) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132676) (lf 9150503904843137646664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2040055) (lf 828759097586614280) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 1008906378532012043) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 1117019159478976552) (lf 105015777091735) (lf 105015777091735)) (node (lf 16510402710) (lf 9371981940512506298464) (lf 16510402710) (lf 16510402710)) (node (lf 3187075) (lf 936849886958714892) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 1144024265844047944) (lf 2080595991) (lf 2080595991)) (node (lf 21475369008) (lf 918834384642457654) (lf 21475369008) (lf 21475369008)) (node (lf 15369789635) (lf 1130493676758532122) (lf 15369789635) (lf 15369789635)) (node (lf 3326251) (lf 7453376400973216923670) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 909828290939273254) (lf 4630585349)) (node (lf 26940786647049) (lf 819738702179123224) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512009) (lf 1035951066443415610) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291535) (lf 1130525565817438282) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385041) (lf 109955994943499) (lf 936859779073704010) (lf 385041)) (node (lf 16040452263) (lf 100061598367784) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 9371972920119112007752) (lf 7449862223) (lf 7449862223)) (node (lf 2056315) (lf 882780299661443080) (lf 2056315) (lf 2056315))) (node (node (lf 84022336846697872777953286) (lf 109960491499578) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184567) (lf 1026915279751823404) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 1130494775062216712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260681) (lf 6272640663966070390804) (lf 3260681) (lf 3260681))) (node (node (lf 12953313433) (lf 136347495645195) (lf 12953313433) (lf 12953313433)) (node (lf 4765294659) (lf 8265042165009354391606) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 138001058660388) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359031) (lf 7010528444612839030810) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 828759099868315690) (lf 7231862348606289805445)) (node (lf 95668988559498) (lf 9150449835259330035736) (lf 95668988559498) (lf 95668988559498)) (node (lf 113813212455107) (lf 8412616123096857378880) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040730801) (lf 6272559592575707807752) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695883) (lf 94561892663307) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 918839882200645672) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395921) (lf 9150593979034708475980) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941725) (lf 7453160222693544607756) (lf 1941725) (lf 1941725))) (node (node (lf 1261056275853262868) (lf 9329000506) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12886450348) (lf 9150485875051465343020) (lf 12886450348) (lf 12886450348)) (node (lf 69825364451359) (lf 1130496974353940492) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227927) (lf 909828289731313684) (lf 3227927) (lf 3227927))) (node (node (lf 3422855203) (lf 1144037459983581280) (lf 3422855203) (lf 3422855203)) (node (lf 11953832472922519257092) (lf 100062672404534) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911015) (lf 137999850078246) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 909811793030365210) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 7674755358550294872112) (lf 79791760605864921497911300)) (node (lf 103915728511141) (lf 1116976278525394968) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 1144019866924826688) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13651140118577370775602) (lf 7231862342004387381256) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1187981) (lf 1116987274916986924) (lf 1187981) (lf 1187981)) (node (lf 20669939748) (lf 112157300195368) (lf 20669939748) (lf 20669939748)) (node (lf 15101206729) (lf 1035953265466703962) (lf 15101206729) (lf 15101206729)) (node (lf 9445881521099734106334) (lf 828753600296828940) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6107160603) (lf 1035933476472012864) (lf 6107160603) (lf 6107160603)) (node (lf 106115691372719) (lf 8486511174787770613804) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457348696) (lf 1130514567077117972) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522845) (lf 6051225692985136201750) (lf 3522845) (lf 3522845))) (node (node (lf 3020234789) (lf 139647305891946) (lf 3020234789) (lf 3020234789)) (node (lf 43435608825923) (lf 9372062982216054931510) (lf 43435608825923) (lf 43435608825923)) (node (lf 16711983305) (lf 1130514568956166192) (lf 16711983305) (lf 16711983305)) (node (lf 3195211) (lf 7010555471708161441828) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 792723700276658212) (lf 548869)) (node (lf 6778298373) (lf 864774695634141208) (lf 6778298373) (lf 6778298373)) (node (lf 98531217785703672605851654) (lf 1026926274868150330) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930565173323) (lf 138001461477438) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 900799099506311300) (lf 9328607239) (lf 909831590682116158) (lf 900799099506311300)) (node (lf 103915460010125) (lf 9150593950447406153752) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301387) (lf 1026926275271098432) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056371) (lf 6272640657369000624136) (lf 2056371) (lf 2056371))) (node (node (lf 14026940553) (lf 100064886734902) (lf 14026940553) (lf 14026940553)) (node (lf 34638307680295) (lf 126450683035688) (lf 34638307680295) (lf 34638307680295)) (node (lf 1802436) (lf 1117019159478976602) (lf 1802436) (lf 1802436)) (node (lf 17249067257) (lf 7453250294686092181516) (lf 17249067257) (lf 17249067257))) (node (node (lf 10604470410) (lf 918844284475113544) (lf 10604470410) (lf 10604470410)) (node (lf 140200551833775) (lf 1026915280154820652) (lf 140200551833775) (lf 140200551833775)) (node (lf 141302345490641) (lf 1130493676490096662) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227943) (lf 828752501456273430) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3408225) (lf 936838888352776228) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 774702705905336344) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1035940071326974010) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 1130517868833275972) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 94567060045864) (lf 7453376422963449479230) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 94564040146984) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898083468) (lf 109958277054536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023655) (lf 855785093397463048) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 1035927978913873974) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 7527091331768779194412) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426767385) (lf 1117018059967381604) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260675) (lf 7453367388276404027404) (lf 3260675) (lf 3260675))) (node (node (lf 6375858207) (lf 1035940073810214988) (lf 6375858207) (lf 6375858207)) (node (lf 12953575609) (lf 100062672142390) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 1130507970409906202) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 8781559988681230073878) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 7453340380972290916390) (lf 4630683653)) (node (lf 1400875) (lf 83568923983896) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 1117018059967332410) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911055) (lf 138003608223832) (lf 16040911055) (lf 16040911055))) (node (node (lf 385055) (lf 123154362794024) (lf 385055) (lf 385055)) (node (lf 35737416622121) (lf 1116992771199516712) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893198023) (lf 1144024264971468872) (lf 13893198023) (lf 13893198023)) (node (lf 2089211) (lf 909801897425715208) (lf 2089211) (lf 2089211))) (node (node (lf 10268893331) (lf 6040272907) (lf 10268893331) (lf 10268893331)) (node (lf 136351858475160) (lf 7527136367765052981292) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241869901) (lf 1130511267736879112) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 7453232284685629177876) (lf 3244301) (lf 3244301))) (node (node (lf 15101075609) (lf 139647305891930) (lf 15101075609) (lf 15101075609)) (node (lf 6644392003) (lf 9371846809433940754486) (lf 6644392003) (lf 6644392003)) (node (lf 65428391780423) (lf 1130525563267301412) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391803) (lf 765696604954247194) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3506553) (lf 7453340383171314171946) (lf 1122439)) (node (lf 24741897609229) (lf 8412616101106624823320) (lf 24741897609229) (lf 24741897609229)) (node (lf 113263322349706) (lf 918839883140268096) (lf 113263322349706) (lf 113263322349706)) (node (lf 2105521) (lf 666607517547266056) (lf 2105521) (lf 2105521))) (node (node (lf 1695903) (lf 918828891312324652) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 918844280247222312) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502259728) (lf 9371972922318135263308) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826975227999) (lf 7453178237092054122508) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 101715094462613) (lf 139647037456442) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956091) (lf 8486421102795223040044) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321423) (lf 1130514566540247052) (lf 15101321423) (lf 15101321423)) (node (lf 3490073) (lf 8781532965983954173972) (lf 3490073) (lf 3490073))) (node (node (lf 11476967587) (lf 1117018059967332363) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 1008906379203444790) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 1130507971483648042) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 7305658340891777351716) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 936849888569327652) (lf 286739)) (node (lf 94569074278532) (lf 1008889885857480728) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512067) (lf 1144019866924613690) (lf 13490512067) (lf 13490512067)) (node (lf 61030076604459) (lf 16845832280) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 864774695634010123) (lf 936856486981271620) (lf 106507)) (node (lf 8707655931444491223180) (lf 9150611964845915668504) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 1116998268758081600) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523817079) (lf 7453232278088559411208) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 900819990360948790) (lf 1204243) (lf 1204243)) (node (lf 65425170161687) (lf 1026943867054456872) (lf 65425170161687) (lf 65425170161687)) (node (lf 14765555860) (lf 1144050653250650202) (lf 14765555860) (lf 14765555860)) (node (lf 2105593) (lf 7010555458514021908492) (lf 2105593) (lf 2105593))) (node (node (lf 6241345549) (lf 1008916277022687304) (lf 6241345549) (lf 6241345549)) (node (lf 1144019871287656606) (lf 9150620983040286703660) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1153045214564942032) (lf 138001058545686) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408169) (lf 828755799991205910) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597587) (lf 3375461) (lf 828759099599880230) (lf 1597587)) (node (lf 1035923583015338118) (lf 7084369463003828371480) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 123151745499194) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941677) (lf 1130514570432561222) (lf 1941677) (lf 1941677))) (node (node (lf 774698310208405636) (lf 100064886702120) (lf 8781560010671462629438) (lf 774698310208405636)) (node (lf 11879702695) (lf 94565113888808) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 8486511190180933402696) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161176) (lf 936849886690279432) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 172051) (lf 100064887128118) (lf 172051) (lf 172051)) (node (lf 7010591510958326464662) (lf 819749697295401004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52233044189211) (lf 9372063008604333998182) (lf 52233044189211) (lf 52233044189211)) (node (lf 3449251) (lf 8191264172823892541452) (lf 3449251) (lf 3449251))) (node (node (lf 1826975) (lf 123154631229530) (lf 1826975) (lf 1826975)) (node (lf 12953559225) (lf 7527136373262611120182) (lf 12953559225) (lf 12953559225)) (node (lf 1603336999258325028) (lf 1130517866014703642) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326257) (lf 828752501724708890) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221568645) (lf 3211631) (lf 7674737338654227218470) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 83569997725720) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 1144040757645852730) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773452495) (lf 6272523563778688778248) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187979) (lf 9060565032) (lf 1187979) (lf 1187979)) (node (lf 35737416572945) (lf 123151745237032) (lf 35737416572945) (lf 35737416572945)) (node (lf 16040714439) (lf 1035940071327088716) (lf 16040714439) (lf 16040714439)) (node (lf 2105595) (lf 8781587002582412951560) (lf 2105595) (lf 2105595))) (node (node (lf 12282224791) (lf 125351036928011) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 9150449846254446313516) (lf 34638576050203) (lf 34638576050203)) (node (lf 761933) (lf 1130525561388253192) (lf 761933) (lf 761933)) (node (lf 3211535) (lf 7453250299084138692628) (lf 3211535) (lf 3211535))) (node (node (lf 123158188507288) (lf 1035951068926492768) (lf 123158188507288) (lf 123158188507288)) (node (lf 13624729795) (lf 8486421108292781178934) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 101166210834470) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522875) (lf 909828290133966874) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3375485) (lf 101166881636400) (lf 1122313)) (node (lf 59926672416805) (lf 9371846792941266337816) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162635) (lf 918839884214009920) (lf 59928820162635) (lf 59928820162635)) (node (lf 974947) (lf 7453160220494521352200) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 1026915282100977708) (lf 1140957193) (lf 1140957193)) (node (lf 483379) (lf 1035937872303685672) (lf 483379) (lf 483379)) (node (lf 14027448521) (lf 1144026463994724428) (lf 14027448521) (lf 14027448521)) (node (lf 14093884496544902529118) (lf 7010501415318493364236) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268876937) (lf 900825483422728203) (lf 10268876937) (lf 10268876937)) (node (lf 34638576148527) (lf 1008900880974168108) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862815) (lf 1130534357749841932) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277083) (lf 8191246162823429537812) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 1117019159478976519) (lf 12013854883) (lf 12013854883)) (node (lf 13490495621) (lf 9150611981338590085174) (lf 13490495621) (lf 13490495621)) (node (lf 16711999717) (lf 1130517867088445482) (lf 16711999717) (lf 16711999717)) (node (lf 3342661) (lf 6494019616045590200356) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 7305793448880598712356) (lf 1106053)) (node (lf 1026915284114751620) (lf 1116976278524985368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777987) (lf 1026930672914726970) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176133265261412394) (lf 1130512370872401982) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1155211) (lf 918817895927611416) (lf 108863999901766) (lf 1155211)) (node (lf 1433647) (lf 1116976278525526040) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 8265060189303468556360) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800631) (lf 828755799051681800) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 918834388870463542) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 125351439925288) (lf 105015777091763) (lf 105015777091763)) (node (lf 16510599366) (lf 9371972933313251541088) (lf 16510599366) (lf 16510599366)) (node (lf 2105537) (lf 882806691430170636) (lf 2105537) (lf 2105537))) (node (node (lf 1279072873453092876) (lf 1117002667811340360) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1581121) (lf 9372062976718496792620) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 1130517865746268182) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 101165136805910) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3506533) (lf 855785095410728998) (lf 872488965)) (node (lf 26940786663461) (lf 8264961083723387158552) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 136347495645242) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 1130534361642156102) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 105557411561483) (lf 936856480538820676) (lf 918828891447050372)) (node (lf 12819226795) (lf 864791188308672552) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 8486529204579442917448) (lf 7449731147) (lf 7449731147)) (node (lf 16712130745) (lf 7305793433487435923464) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268876933) (lf 105562176487482) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 918828887084318764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 1130485978969063432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7453178241490100633620) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 126453166162010) (lf 12819095703) (lf 12819095703)) (node (lf 17248559281) (lf 9150449851752004452406) (lf 17248559281) (lf 17248559281)) (node (lf 15369789605) (lf 1130494776941264932) (lf 15369789605) (lf 15369789605)) (node (lf 3473717) (lf 7453232287984164061210) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 8191264187117543702566) (lf 11074183301)) (node (lf 783720904639398026) (lf 864774697379168280) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291179273090748661770) (lf 7527172407557188288576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105583) (lf 7453115184498247565320) (lf 2105583) (lf 2105583))) (node (node (lf 1695889) (lf 819749693805658123) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681310224) (lf 136347495383080) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 44535523156041) (lf 8412724216084984234060) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105581) (lf 666609716570521612) (lf 2105581) (lf 2105581))) (node (node (lf 48929945346069) (lf 7114014727) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104751532957843482) (lf 8412616112101741101100) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826911) (lf 738667312957390860) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7453277320681902964756) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 1117015862219309152) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1008906378532306998) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 1130512369261789222) (lf 15504007367) (lf 15504007367)) (node (lf 3277119) (lf 7453340374375221149722) (lf 3277119) (lf 3277119)))) (node (node (node (lf 40134926082057) (lf 3473789) (lf 7674728336952530599984) (lf 40134926082057)) (node (lf 97318390292645) (lf 1008889885857890328) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1035933474257322048) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007667) (lf 6272631650169745866760) (lf 1007667) (lf 1007667))) (node (node (lf 5435957257) (lf 94567060553772) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 112156226453544) (lf 12282388643) (lf 12282388643)) (node (lf 15101206733) (lf 123152416637018) (lf 15101206733) (lf 15101206733)) (node (lf 141304358756543) (lf 738667310608580620) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 828746454143238280) (lf 1026926277217255488) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 96111964126363120197550110) (lf 1116987273641672748) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 1130500273425743892) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 936830092259754004) (lf 3440925) (lf 3440925))) (node (node (lf 8338730055520019054755) (lf 136347495776267) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 9371981917422762115126) (lf 15369543813) (lf 15369543813)) (node (lf 16711999689) (lf 138001058758704) (lf 16711999689) (lf 16711999689)) (node (lf 3260743) (lf 765702102512386084) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 7674737337554715590692) (lf 1597573)) (node (lf 56628540153895) (lf 7527046284777389129752) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 1144024264971190330) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742821) (lf 1130525565012131902) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155085) (lf 1035911486239457304) (lf 999910180299456586) (lf 1155085)) (node (lf 7449485359) (lf 94561892663336) (lf 7449485359) (lf 7449485359)) (node (lf 8117504253868195217548) (lf 9371864833728054919240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712130743) (lf 7231916385199915925512) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1008906381418037302) (lf 10403094675) (lf 10403094675)) (node (lf 135802505339063) (lf 136347495776296) (lf 135802505339063) (lf 135802505339063)) (node (lf 135254830006422) (lf 1117015860944126048) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195139) (lf 101164465717260) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 112159514902604) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 100061598400566) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789603) (lf 1130494776270176282) (lf 15369789603) (lf 15369789603)) (node (lf 3375405) (lf 7674737329858134196246) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 936849888703545382) (lf 1409392645)) (node (lf 1333091880732508196) (lf 9371765728147973521432) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14027399365) (lf 123152416636986) (lf 14027399365) (lf 14027399365)) (node (lf 13503516619794991923246) (lf 1130534361910591562) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 109960491499560) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 1008906378532012072) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 1035937872572366920) (lf 14027448523) (lf 14027448523)) (node (lf 1040507) (lf 7453376393276635529224) (lf 1040507) (lf 1040507))) (node (node (lf 10256524826167014998022) (lf 112155286781959) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136901614297241) (lf 94565114003500) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357895706) (lf 1130496974085505032) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293449) (lf 6494001592850987663380) (lf 3293449) (lf 3293449))) (node (node (lf 15100797081) (lf 136348770959450) (lf 15100797081) (lf 15100797081)) (node (lf 5033730115) (lf 8412616117599299239990) (lf 5033730115) (lf 5033730115)) (node (lf 1062975421309026468) (lf 1130507971080994852) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408183) (lf 7231889373497756303386) (lf 3408183) (lf 3408183)))) (node (node (node (lf 73735) (lf 3408249) (lf 7453277332776530870314) (lf 73735)) (node (lf 1417261) (lf 9371810764144247308312) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 8486403099391829803072) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941713) (lf 828743704423596040) (lf 1941713) (lf 1941713))) (node (node (lf 1302663) (lf 94567328596012) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 105559156588584) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 9371954907919625748556) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941693) (lf 6051225687487578062860) (lf 1941693) (lf 1941693))) (node (node (lf 1261056275853262856) (lf 136347495383047) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1564735) (lf 9371846803936382615596) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 1130500272888872972) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 101165002588180) (lf 3277079) (lf 3277079))) (node (node (lf 2886000675) (lf 1035953265466703883) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 1116992771199811638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 1130525563401519142) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 8191264180520473935898) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 909823887658270768) (lf 79791760605869319544422404)) (node (lf 97318390243469) (lf 1143997876692271128) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 8412724209487914467392) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056439) (lf 7305649318299359805448) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 1144008871808172039) (lf 11879456909) (lf 11879456909)) (node (lf 20669939732) (lf 1117004865827602472) (lf 20669939732) (lf 20669939732)) (node (lf 14027399313) (lf 125351439925338) (lf 14027399313) (lf 14027399313)) (node (lf 9445881521099734106302) (lf 7453232280287582666764) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6107127827) (lf 105560230330379) (lf 6107127827) (lf 6107127827)) (node (lf 106115691372703) (lf 1008900881645305900) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348688) (lf 1130517865612050452) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195173) (lf 6272586621870053474326) (lf 3195173) (lf 3195173))) (node (node (lf 55528357437477) (lf 1144050653854679160) (lf 55528357437477) (lf 55528357437477)) (node (lf 56629748359235) (lf 900825483422728250) (lf 56629748359235) (lf 56629748359235)) (node (lf 2040009) (lf 1130517867491098672) (lf 2040009) (lf 2040009)) (node (lf 3244363) (lf 7231916400593078714404) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p43347 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca43c542198cfe2a9c8d38219037606cc7258db50a6e38fc8a5851e8433469c5578a9f115647446fa824b049a1cbc1c7861f0b2a229445388a9154e1b1c55982190d0e19fc1af91ab071a0e4418280d505760ac46f083351c0a08843c387250ea21bd406680f101ea35bc6a891d982ea475e02480828deb1af48dc84510dea184c8eac881238721cc42251a7953e22ac55381b72386469a8e9c78b019a1ca43aa51d1856e09628e5d0e91c9508668e58db5033a366c8e78e128423084400e8218a39f1b1c18e91cd874e0e328e5c19b239302640c351c78132470a8e2c1df0441470e091818aa3830b448dfc0cd0f4e46f6435874ca377014405751b9897212d48dbce37229638fa8dac6c701be03841ca51b38d8e46c606980d5072946be15d91ad83ca08b2397c72f0d8e0e348d5c3a71c2520ee03380888e5f20ec2fc872f172520fe00f8031041d1cbe41d85fb1c921b1c5ae8b970bda2e3c34a85992356220c397883f0b9e10a421284211aa2391471690eb809e43aa8d5c6c7172e1af41af86f0a34728ac6da473590fa1cd4437c86f0d9920ee8d1883aa353040c0414a2b8132062a41dc35f0d8e1af433f90cd172a28ac5af85f11722166434886b110ba1cd441d85cf07f61472515c6c716f22d0c4808e490da6149c5158509026a06248d3c1811b69433634790cca2d719fc20d84cd0a350e3e36386bd06be2e2c1c78b890d1e1bc443e873510ba45aa8d2c31b1c25468e18e8e12a2d71b1c5c588ef8d1e1ac2396c67f0a390e3e3638b8b06be1af41c7872d0dea21f439a87dd231e0e6c5a5472d8d9e19fc2ab86bb063a146a1c7c72d23460e3c5c4472d96e21b1c5c58b7b0ab2392c0dd872d01d215d21c7c6c7071a0e3c0e08394871f1b1c1c68b2d01aa0aec1588de11c0a45ac6f088ef0bee2aac11d8e131aa20d04045438d871e03941c651a3965a1b1c5c5835f0d7a1a5c86651a18e12191437f51758d560cec0a582f7066523ce1f487c38aaa141a399c7330f851cb60dd872d072a1be41c5870d165a2cf45b8917517121a4c479517585ea1b141af86bb0682288c09882ff0f621cd43e2818106a923ce59e872d165a0bd4362835f0302205e1aa87c50e6a217435841f1a2ea1f120f7c1ef03e21a2a396c1bb06be2dec2ab872d1712205c1c0837d17161a3c8cc887d0e6a217447986b2a30715342be48f391de23cc2928a230d56052c28e84cd038603aa40bcb3d0d8a0d7c5bd8557169615345b8818123061cd43e2881706aa19ec29e519f837615d28cec14b0669466e0c08192a3331a3c8bd519790be465643987b2a327218439787e10731464608581d08e631354335472d8d3e23bc47985570e5a052c19f851d0d76133436786d90a0e142402c8435079204d489682f700651cb63988b7b167a288c2918b570e1e1cb28bec6cd0afe45f4438472da31e2d2c34f835f0d760c741cd851d0fbe10d4177872d0a161ecc3f2c12b05fd1cc65bd918f16962cf41af839b0fbe1f94177872d0e621ecc41582ff0afa04ac2a18508a31f1a7c389833d0d75463634786b2a317448401951898e6a1f728c3c6970de5461639a91838fba0e6a8c0c39b062645fe3ee87bd90fe1ef28bec873104d45ee35f86f2a2f31a4c35847b58f6a0e6c39787e0a2ef21f48bac87f0f6145ce17f91238d9a448c3da51718a1245be095916d85da0bfa8b5cb85043e2aaa8b4c62d0dc5459e27d866a9d4f1b1c34d86fe9ce73a9c74b834f1ce51d9e3988766a2cb015c1095163903a20b43e6516190fe205a8afc72f0f820c4a8aec77722b7218c3da515985ce0b7c07546558caa1b8a8abc02d005e16928aac5550c620fc424e51538af621844318828a2a31a5c1b58310a29f019c0828082a29b048409c445f879e117a8a5c09d098e0f3c233514982c6047409c5147827200b410a514585a6450e3c1914190d61e9a89fc0d301ae15d4351851c8fa321ac3e8513d8d8e1c3489dc35b0dc544e606b80e7039944de895851ca26b01b4353841aa267019c081816f010944c63fb912f90a21d7a896c41b0bbf175c2ef868aa25706bc3518574a25303740718032a24f16cc892c6cd1066448e4318874a24307a40f5868aa23f02746a7911d8992119a88dc1710271446608181ab02d2072a88bc4d101d544562a984a2a2271a0428d44e589561392888c5590afd443e08181ab02d20732886c10300ce05d4041510b8d8e43a487951098aa6129a0eac0d101be07420e7c1d501a6073a883c067088a021a882c69b0d75440e07281d0a2031b1c62950ff80ce041404350fd80ce110c04350fb89c243e63f890f790d6202222fc09d098e117a87ac67f0a35161e2c6858b0dc5160e2c385830dc543ce6a585371a9d43c60d781cb039a1c642c286e2a1df146c28c86a721d9439e04e83cb21cd43b6260806d08660f2420d50eb80ce041c2208086a1d306bc2c484c30ae9439e24284bf08bd4396366839910e221cc3ef50e38d26149435950e18a8e1b0c227862121bf14ec366881721bb21fc43750db8572096230bc6c30c42113c30b50d98d6216b486bc85f106321cc41850d58d9a1e8c42a8876a1a7154c37150d18d86151c2278540a19f151429e50cd8d621bc4865c85d219321fc43e50c78a421ad2862c6930d65430e33982fca1831b1417a836106a542fe0f682b50469) (q (ReplayFast.packedGroup 6 0x4ade11b823b1a7536e613682631b714ad61d392b38206072a958c16d01054a8642d873aa51f352c8a58d48a4af018c11d928ea3b3473c3d6925723b21b4436786c71b124a840d292331bbd495e04680910126367c6e581b324ad476607680f51a7a019c8ec52a18f5a3624950821925560a7c36383a7071a0c1491c52af80c204fa956c60f1bb14aae25b84bb1bb2452c6eb523980c248e28ecc0f501e234f48ec8d5aa543043c08b92a0a55303e406652a785fa07c41aa52a590fe1f12951c0f501e2489c37a8d32a54347746cf529f81ce0e5294ec09d2296118c6b284891c614a6e17e9299a32e1ac294bc8a701da03e407a80f11bde34fc6ae81ad074e019c0ba8049010a025c059929589e6074a949c1b3239149063ca924105a54a461308d58a267012c899528f807201e2946c7b305f94a2e36386870cfe06b48f2833507294a266ec85cb1c5d4a1e92180a68e8b21b43a251bfa37e0b4a942c305238943766cf8dad0b96452c6d547358cfa1b3486e88568de71cd437952839c62144c72152819aca144c6b6511d8b5a19f488e882ea4f3025493c80630a2637cc36381a1250203348e08751072e1c941c68787060a089293cc06901da03e407a80f11bde34fc93c8d5ca50306dc2898df30a6e068404a806304be1c8406680ed01ea03c469f92251ab91c8612f809500c61b1c3a787510e421c943fe8787044a088c182801323660e5422a80db08d2029405a8d5ca4ff024c03181df24ba49f6128878524f721b43ca527982d2012421d8084a46b48d43c3527780c6497293acdd91a96497407a9144a4e71d344358742a4e30154059526f81e249b613682d2a44b025c912522d806e1ca403e82230e6e004c38e87f1080d1bd625f86f48eaf12dc25d8e2e8e571fec066872b0ead1ca63c1878b0e3a1ca439b87f9245949ae3a880cca4d303343a687510e3a1c9439b87f5245b48b403e526790b61fd2931c1b7238e1b1c1c88395072e0c1416b87a70e3a1d343c180cd044a498a932c06300ca375a931c1831b3d49860eb825ca4bf473c708525d83be088a92dc5cb24b11bd604b86f4a4b30f04206525794560adc92ac02d04b9494e0318221238a075c6f182b704b9494625b84bb242f37f48a58dfa9ac3452c71a47ad8f5a47f445392171ac23792927c75d0279491e087811723ba368291fcdab229636b26b0d23f04321eb490b91fd05761b1c0d68395060a0cac9238d60a49b01e4001813ca497013488352479b1e01ac922819d022e01840788263054a024c923924b01d612a491c524b8da21b3c924c10b0cd5491e04e88fb0c1e382a922d1c91b49490e3a2924190da1ea291fd2171bed487e04e84bf01d5485e15d91e48f5b0aec035921703ca487c0d687aca43b4874066523d90b61d7291dc75d246b216c3a8521d8ea6482e897813c8f5b0aec07e921703ca014c04b921300d608643638391072a03ac1cb832b2392487412f922b045e48d46fb81e500d6178490587ad1b1d48e60668751246f1c943ae81448f5b0184254867f0f5a130c28f47ad853e489c16ac0cd0eaa0b5439487aca46b363c0ce8da4a46743a43355231a45e36cc0d28d84a45f06740d08d98a45b001c203520ba416021a915c09101263682913c0f901ea353290ec1e500a6083a90bc2bb012e484c03582190daa1b443638687051a48740d68391072a0e5c18d832b01fa03ac8e49217237604a49138de51b1e37dc6d282a5033a024425480970d0a01848e080f901ea38346a18049097e1304059912909260f52914cda1033a362a913cdf7244e36f28ddc0972375489e1308de4a43721ac3ac52178d8e0aec1ca831b2436012490b5225809202ba8f1c06123c5488e0a98082a44303348ded1bd0e6d487e18d822ca43b007490dc6d50da20aec04b9213051a486607e80aea42f36f46fb823d1a852b4e363824915b218e456952158d8e2abc55986391559484e0f6825ca42310cc1fc52018d8e0e9418d838c849b0c141cb9206843308648f58e048433093410c86d50da20b0c14682b723ca384a8d2c29b00c61b1c06691c10ea20e5c392838d0f0e0c14110424d835a46948e48db52402086413d8df51c260e9c8e78d9b033a09328d2d201043209fc7028053234a378411d8d51221a384a8d2c06b057607948d2822ca41f067409e520d85760cd2905c5f10429482638e8759027d481e1689143044148164358782a407019c0415201843247ac8fe51ff90da1daa8fec6d50da247ee148829501360adc8fb51f9852a47de0f3825ca3eb21ac3f851f3895a01940d080cd0ea247c639291ef8fea10128f6c86d0e9d47ae0d686c7056247a61d483908433086470951b58d0e19fc034806b066a46d210cc21923c9479e06982e8a3cb1b1c0d683a70721478e08b91e1819a1d448efc7250eba04fa8eec1b31455086610c88a71bea035406d82b11c0a09841318dc91ade476e02980aea3a304740a851ab82e6020a8d3c75f10a21e22397c13d00f21d644358736843346ac70983a51c0a06b410c872f0d8e08446e482371bc2469c18d8394a35706b43638391234f086439782bb056237847028237042237228d1c0850876145a88ec87f10ad229e04d91d08deb1224231424d849a043c08b91a2871f027488e424d80c21b1c1c68391060a0a5c15d81451bc21d840ef82210497) (ReplayFast.packedGroup 6 0x23ba8d5c2af235946265d381870616256464892f50d66086c3e28da51ae2367c1d992f71b460af496c822d1a72079411e8d9c8f8b257497f421b8da646120c3c7c504364bf46d3895d030e04ec0da90f484371f14359895d12b2086c468c6d30a11086e36a86d1256a36944688da3231236740fe82370436367c14682bb2425462695a88d11b4646cc8d780571b3e08ec8d58d3891a31b1c1d2838c8f8b1f144689189248a0e9c5da53058376146a922c7c51b4a06cc92247c59c0e4bf44689189176a1b1c5fd86bd05de0d543e2887f0f62217417f88ef17f20d0451e81571c394c0e12891dfa3be1e5a8ecd1d91b994bee2f08232903321cc40c518985ea1af41aa87c510fe1ec436982ff230b04ac28448d18d661af43638397071a4bf409d88d105ea0d543e287cf10fe1fa43d8885d110a45e48c2918905fa080c2fc8d28a3131af417a83550f92218c3e087c510fe1ec4359918922a208dc17e51858d7a1b1c69891870cfe4612468c6c717f60e5c1c692fd027619fc4688bf907361f9c3f48885233246162ab851a95c748f43cb48d18d661af417783550f8a21fc3d882fd040617e45f6487da30a1f12359cad50d662b8c3638b2106ce0e6c43e87de8d671acc4688da7074e3692468c8d125fd1ace97d813b15aa1b1c59088d10d0e19fc1af8373158a0ccc19d833d07662c7c97f86b290c3218c43046b395aa0bbc3638b210d1e1b5435e86d11b464c0c359885f10e61ecc3e382fd06b207e41308247051a2aba981ca1525f6233c369852702b22bc469c850707de46a2980c75501994bf66d391c71b214bee56a82ef25fa4be417f930102d64bea980c8d11b0a4bfe0d48186a5fb4be43638b2115aa0bbc35e87b110fe1f141aa836715c6442c56287bb0fd221a446886d3067a0cec58f8a150d1e1acc292852716222bc4284850703820fbc0c391491b094bee0988a14a5f3363c977d1c71b4921f643987c710f9450617782fe90fb2b5435e887c99230e5c64892ef22011e4e3c9914105a14bde6da86c70d9e1b4488086ed246636ca93ec1df24fa471297acc9118154bce6cf8da70d0e19fc6c28339061632445d352f1874a3692648c6c725e20d841b98c90a5e31b1c5fd836717694626885839923121f12977c36b174d4bb68e2836b05ad4bae17782fca5d3386425b8e20a5c7026497152e783660e52971c25b04b200b40728a2aa57306a48e451c78362471a931c099007235e490ac11f0311442e17a837306a9229607e91ba90fb0bbc1aa481790fe21f48cc408985860d7c342867f0d7a1b1c36786d10436022410c87ad053e498c5598a9f154e2abc45488a5242a4ae431d85eb1562452c347866b0bea4b8c88582ef102d442e0c191bf01ea442a972cda10c1e36b2971d1b50da6040c043804b009e1432931c2c301121eb410d8dd1046e08ec6de8d4302060b0c36786d1249619aa16ac10302d2020a044c21b0d0e19fc36382bf035a0e5416a833524c6374411b823b1b7a350c0268169011143ce8798d38a4c7229c0d6867f0d0e1b1c15f839504360b5419a91c724564b741c88397236a2acc54f8aa711562294971865301d6170407681c924c615d42ad81811b654b8e25484cb098a134497091c101f2390c71c85371b5d4b860c1855d1b650b5615f86c7035a0e5410d91b5114e0cac2ee8653045e12a426284d1005a477491592310d8e0e541958391072e363c0308de51c1a0a6407c82d4a5bf131407552dd85320a6c6e552db89a215d2923c0611be6491c0d28144a5b3012c04452d78d8e06dc18e8394a5ab03ec91252b5823e477210dc2c304364ad48ec421b84364ad615f91e4a54f1b1c1a0833f0719022603386c70106022406b85f50ca5473603481b7254d4696363865309520b528a2c2bf0536018c36381df234a12a432985c1228a497210dd1cd256a086a963c4bf0cd54ad60cd9296a54f0c740a8529782ea4ad2948c1752351473e17792a684374734060819b0536018c45386c704362dd45578b3f172a08ec95b81830aba34fc69c81df14560944016801b005e043c08f87970426447c69a885b0b76352c3918d47077e011c00a421ba39a086445391cf23ca036c074821b252648a210dc29b0436018c342867f0c1e4a4411d92150b8249d62f5914b24e94a460cd8d371a9606742338d39005e28aa8e6c2190536018c45391cf258e054c94891cd25aa08ec0ba81711a6e34fc69a809303be044409e875f10a21e6496b825125464a5a905d20b25af018c3a98789019a18f411352d5a58e4a4410c829b0436018c342867f242a2abc45485eb0c76452c8df8175252d4736363830523994b4e12892d1819a47b43ca52cf90d61e4a948c21906be1b1c5598b43046e4a44599838d05ea0d045cb869325354a463638b9516861af419f8b9705de0bf43dd87b10fd221fc41c88690f8a1ac41a9866f0d2218145c885ad0bda2e2a6dccdb925223572398c6d10d9e1cc2966c0fb01054b260338107088a022a392cded229637aa38ec063053e03343a887250f0e1d3438e87a725914b2e04d82b704b2097412f81d723494b2636391c5060a0e341cb82d6a58f06b48f283a701aa072a962c063238a08942e58deaa58748d48e252c190b61e1a95fcd8b1aea34fc95ec15502794aee07a80f11a654a5e07a92970c1e352a95cc5f32429))) (q (ReplayFast.packedGroup 6 0x4a8403e53d3a6ae37ec32e8e30a7a335b437a8e42a79f35bc37a8e44a79b37cc6ae8def0a6e1bd46f653cb9b36388408b93c9869e06129e3cd911b2a4f169cc845aa78748046f253558dda4d529e0c549069e1af4363860f0a724e640f0cc5304a6095422b86e903c14efe6cc85371b294ef67258537236d4eee6cd84b71b294ee69928deb26ae4eca9dbd3b705460a9470b93571c414ede9928de71bd64d5c9a953b590b61c8a9d9c725096e37d29d6d35327594ec670b8e1f229614dc70c53af8e4a14dc6f953ad9bce0a94710539d88ce4e741e58e148acb1bb42b253ab88d2118a9d4c5ed04294e9e11982e9060a0e5c1bb52f980be03343a988510fae1d4442d87f50e9e21b43ca8423077a101c2e0822f0466075c182824f25f20dda6c0cd81031a35b29d2c21b25ca36d222dc60f08b54d4e1519352a747155c9d0c3fb273f19fc28f539d8ea2216c3fa83bb0062017c2119351080d4e6e9008e1083c74a8440641e183c607843148734a6af1b1c9ab539985460d3c0088013030a114c12a526980be49a29cbc72b08154ad61dd83cb256a10129cac26116850c3e18783090e694e4e8a58e3ca49f216c92747578eae38dc2598e3ea72309846f3538f8e9a03329c6d359053a379a87ac1ab21e94e2e9158da103be474a91fc4b5097248fa9c4c5db1bf54e1e9c382a90556374a9c3cde1054e38826b0cd611c794e1612f82d2a6eb1cdc9ba53838dda14dc2b253818d8e379c6f686ed0a6e34229bfc6bd0d8e1bb41a78c3906f6314c29b85350a5e18343028dd9061b0c341838734a6fb183c61a50f5835e43d28e9d1d304454dee0cd936e844b450c1124dbd9bca4c846de53798c1e379a9bbc2611ac6476c6df5143a2860b5a9bac41b083a01f29b9c87310b3216433e537184424dbe3c588250ec20512426c84d0f154db60ef834f04be093a9b5c1af1b654d36363934d06c20dac61c53698d8e2ec463e837318054d9e02f8239007601e29b2c34f06ed4d8e07380e50d8e17cc3295221a4420202904d2090e6d4d862178e1ca6bf10c470e535d8b82194a9adcdf5264237229acc2a3053237e29abc5e70ca54d563078e3ca6a70aac6fa53518b8208ba9a7c5dd0ca51cbe02f924d104a1e2c110800f000a1cba926c05f0e7e1d8492651b9897a46e291ad23504494d363638be106ce2e7a9a4c8510fad4d1e066874d10d61e9c16b52f9872e097c1744d779bf20c2c6c64d738d0e19fc0a980711ae608ec11c8d771b7a37dc9908de5268e036c07080e501d20ac41598e070662384c9a48d8f25f205441a7802d003600bc2338e0b041e183c16d934b9922302a9a3d3211bca0a840ef815300be1a1c33f91eb0212381c19893471b1e4d260ac8e0ea3db0ef42568015019a47b438f5347812604ec03481ab25f205440cf834f005a009c00d80eb0952083c066825f268b1d541279343904a1e6a9a0cdbb1bc647de04d91f69aef35cc3568d76a6774cec6da532183ce4c826bbc2390476054c9948d76a6770d3c6fa4d7782a636ec6bb8df9074e0d2a6bbc153267604c46bb533b86be1a1c33f8057068e4cd68a483389ae7054c3568dd11ae64cec99a811d2652373411e8db72237015c88d533f83ce0a4299ec2ad1b954cee8f591e5057e476299cc11d23994cde3ed87faa66b054c343867f06720d1a999c09704f20962998c469016135ce0988d72a65f49cc066532d80a609ec0f3820ea6571d3c066532987660d2a993cde3069e37e2992c09b25e94c8e97b839ca643026c13b825aa63f0b8c148531d830229e298dc17106954c660c68d62a62f4a843a35315822e04f2989c06b23554c46049824ea51b21cc946530b85920e7210dd2b90435462636a86d1052a0a4c156825c8f8f2204359c8730f8d1906428879884374c2c10d8d71231219046d1821b1ae21acc369823d047636746cf805703ca0854987c5bb0a0d1ece42f88730f664502985c21b1ae205c46d24641843635c4320806700960414984c16f0105190669c864125e219040c386870cfe4c241d98332a613086c6b88163023a1acc9858d9f04724c22985c18706423692982c80f25e71f6c3a546419b624bcc9858640a5e719fc36382b1072206dc98246419b62086c6b881870d661a1c33f8da7021219041988d9f25e608e408e81672613367402b8138909b20943a4464180be061c157930f2612190403d81591b4a0c846c246418e76216c406873710d62134334865b1b5e36d415584b10c82139c37685771b6606bc0e8530f806e00ec6aa8d9d261b03fc13f82e8a61303dc984530b88624c263348daea60f025c07f827f23b54bfe8f58da2a5ef21843f052f583da0ad412e52d990be23ba95ac4231b51061e36981870a1149168e390f4a42b0abc11652138d6246f6366885f10e621c23c8c8550f21440633f851692b303348de807a830f061c3e2c0992429061e0c38c9125ea25640b18d85025636941a087c50d8e44045fd8bf923530bbc8d782fea2031f140c386c705ea0dcc1878d3115334a6417f49598f8a061c4ac8d85153244048c4cd3900ce012c8d4510182b236c254cc6c7147a0dcc54c495980d204748c447c592b244043e28d8511a204740b1918983560542880c8d12312061c4ae8c9125ea44046288341242a3692880c187174e0c2488087e5235f1eec3f491ad90d2) (q (ReplayFast.packedGroup 6 0x47cc9ba537f81ea03bc6fe93331acd4bee13285371c7e46e40d0809100be38e407b92fb052e03343a988510fae4fdc6f6937f1c320aec15893ff9bb237f411d871ca6ff1b3c368937f055e19aa9bfc53726fe38fa9fbc6cf0da20ab433552fb8a6e38e407b82651c7e14bc29a91b90342024487a805f25f64dd46f682a5019a1d3c3a8875310da216c42887950f0e1f5c9d8806b27ee38649fed1eb0f594fde71f86c70d9e1b441a786ed12d603ac084866aa7630a9487a86c71bb24ec470c839507220c149eb53b19bb2077c15281a101221af41a786ed049e09541bd86230c1a0c329bac05f01364bd412e8dd9004600c40eb81e70552370c066823900761d348e9886b0b824dd494452fb8a6e38e407b82651c7e46e40d0809121ea017c36380e309a60fec8f98ded054a03343a8875310b621443c387d725f64ec41ca8391060a4f5c6ec831b1c154f5e02f91c50476382c1d28dfca5f714dc71f82a503420d3c376837b060a4bec9bfc1a1054a4dfa8f9c0e301ba099429b8e3f2372068404890f500be1b1c97a825d1bb200b40eb81e70552370c066823900761d343a8886b10b61cdc3c380790442054c1828151072a4efc1858e1884cb024487a805f030247cc132809d2296132c23193df08ce38d42348df307760f2c715803d08464f5c72186f51ada03bc9ed829705660af47018ddf04c6077c11d824f00fa4f969508796a7b7027426593e4a7af024402f80f7095a43e414b82b3057a0afc7018ddf1c3e08ec0cf93d4a1f312b407b86c70ca6170427190f927cd099632c91f31c7a14c429c81810122017c35e8e4301ee12ac9eb829705660af415f82b91c06377c70f8df30476077c0cf80cd0e9e1d44436885b0f2a1e1c8df8255238a0994308830ca7af47cc71e8e43095603dc87a805f0d8e4f5c9ed8df327ee031c0cf922f1c3e0e541c891eb060a0cac1cb8e031bbe4fee11d9142a7ef1b1c32985c123e638f49fe8e1f27ee4fec9f1c4ab00be0f049f153fd8d8e194c2e084ab01ee024402f82a3019a1d3c3a8886d10b61dac3ca87f527324f9c9fdc5db1c694f9e02f93e3884e101a9edd1f31c8603dc04890f500be026c97a825904ba377c12f802303ce03ac6e382e50472380c14d817d237d4f5e8f98e3d1c86037406b84cf1c6a0f0421393db1c3e4f8c6f993d727ce48ba8a1d14323894f5e87a86c70722109c8f98e3d01ee0604048805f27ae0a6470193f9874a38429ebc4ab27ad4fde71e84ab01ee024402f87f510b61d44066829927eb47ac70153e39c8603dc048805f25ea09746ef81d703ce371c11c803b00fa1cdc435871b02ff05fc00a53dba3e6133c71a842701ae037425580f70302024402f819f26a237cc15193d7819a1d343a7886b10da20243ca84e308d2113c235847104a638ac6b6927184be49c29a8c05f25ea09746ef81e7054e4f5c6e351f38cb247ca945c0f501de357a8f9d28b057e0a5c07480db0a6e4d449d88e191c36119c1dd91f2a6a34a2c15e82b3052e03a406d852f0a6a14dc0d081810122017c9a893db2296118c233846907760f2c9f18ddb1bfe38c4713823b01ea12e401e842327ab4f5406653e38342024402f80f7095e47cc0668e230e9a10b49eec86b1012138a9edc05f0d7a38e46fe8dd901ee12bc0ef823b019a474c3a6874f0ea221ac436885b0f4e1e543c382d304aa0884311859906194d4694582b901c214dc0d093daa517196487a86d30da24fd4945809d27b94a2e36393f50ca64d4429b8e1927c6177494553f5a6a214dc33f84cf09964f8c28f53efa3d637f29a8c65926a14fb604e93e588ce00949f253e18136097401193e0a6a343d436986d126a2027426593dd88c6119c01293f6a6a34f7415193ef0a6e06840c0809100be1b1c9df8e3901ee12bc066874d0e9e1d44435886d10b620243ca87f50f0e4d4432985c127ea38bc9ab8dd90616077c11353519c7212bc07b80dd01c64d429eec537034202449ee93ed013a132c0128466a7df14dc0c090f50daa1b4403493ef098a19749f093e51bda37f408580eb012e359c148826311bd4f9604e93e508c54f8636a86d10136096412e80eb03ce4f829f7c069030243d436986d127da0a8c9f7809d0996118c23393f781d60f2c07e84a6a7df14dc0d0809100be1b1c71c80f7095e03343a8885b0fea4fbc32985c127ea176c71753f5895e4fce02f842708154fbe04885371c7203dc0d0805f095e03343a8885b0fea1d3c43687950e9a21ac404806901ba4d4606b84cf1c5e109c9a893ef049d4fc60088404a6a3017c0eb801303be101c9a88dd8a7df1b4c368825f27de02bc05a805509394fbe71c84af0da61b1c36884a31ace0294616855909c14fb629b81a101224f749ef93dba7b61c929eece391bda12bc04d92f504ba4f640eb81e727b94fae01280eaa7d3098404453e7a5ae38429f1ce19057e4f8a9f2c4fb01d54f8e96b8e0aa7c3040414a53df81360ae412e80310996119a9eec05f0d8e38bc71c8dd91b86133c07b84af054e08e432985c123a54f6e25c8537012243d436986d127b20274265846308ce00c41dd83cb094e4f6c07e91f301d60ae46f753d980be37b471c809b25ea0ae407b93d8a3e7024407b842723e54f6e14b829d01d6097407f8de2a7b309742138dd903ce0a9c6e193d7819a08e401d93d58ea2) (ReplayFast.packedGroup 6 0x96412e825f0046079c14a9413099a505607e80eaa8271d3443587a7055637ec11d82d29ab30aac048819f00be03343a8885b0f0e1fd41fd8d591bb24a246fe823b0446004c2064d598122017c066875110b61fd41e085c91ab21012a08c09b0e9a21ac39b805f04ba079c6db803b047a01f46acc4291bb917261e0805f019a1d4442d87f50b91113604d809100be033413290f5055a4c84970825904ba097c01181d71ab2503c2268e2ea81f1334a06c10901d511363a7886d0e3e1d3443587430122017c6e08d65007611326acc09100be03343a7886d0e3e356401d939b1bb20f040bf539b80be172c11c91d29ab31d3c436871f0122017c6e18d59078200dc0bf525b855602440cf805f019a1d4442d87f51bda372c92d8deb0a264e6a92dc05f24b5502613285c306be1a1c33f8df51c7e026c97a8de128121d5c22885130672366c1858181174d50266fa809b25ea37841af9387033e024402f80cd0ea2216c3fa94091c6e144c1868d9aa8130f04a04940b88523922a04c05f0809501e3a8885b0f0e1d3443587371bea026c97a8de106be4e1c87a805f26b60ab411c81d926ce09741108153004600b4182830b02a2366a2e1c6c709a2170ca02c2bd269d170e268819f0cb64f442e194010a26497c6e58df11bc6362c0ac823b28070c2c3975401a7f238bc25586591c614fe625984ad27b3196471c53d1853a0a9c6e645c38cb613440cf809100be1b1c066875110b61fd43c385c3278237ac71582b926b94f06268819f0122144c92f8dcb27370c346c5525f8d8e0ae42ed86529c57017c6eb8deb1bf6026c15c825d0476075c11145c38d8e134402f83790782103420285c10852194c15c8df086f319649ec430d822e0c2c91c426584ca0c342e1914b1c6a0de4715852f1c3e4e6c92f922ea737392c9cd82a50976024402f81df2782172ca0091d28a5f38ac048819f069e14ba715c0ef01ee4f42297ce4b054a452c71a84bb013a017c066874d10d61d0c2978e030e62390c37a84bf275635b2297d14b1c56392c71a84bb054a017c066874d10d61d4442d87f527f201ac3a988510fae1d3c4368795101243d415792471c8614bc9f385c1045e08cc0eb830504aa18e41bd452f813a0eec29753f99c9638d425d805f1bbe172c205437984ca0c3472585c3229638d425d809d012237cc97a8ddf0552172c1bc8dc71c3e067c9fc4379861a37cc2e180f506f20ab470153f9813a4bd46ef8e2b229638d49fc9269280308ec7014e2ba29638d421184271c56439c72153f9a29638d404e90f5055a4d4492384271c85170e18685c301ea380c07b86691c854fd62f593338b96312a970c2ad2665170e132830d1c9638f425b85c31c3e371c6f9860f25c24e6e6ef939b0f594b86132830d1c96371c6f9809102f21b1c9e08e0304762c8438e92e115a94f0687a86c705624fe41c84dc7a1ea017c363809b25ea0adc4538ddf04ba0e541c8825f0552075c0f38305072e371c11c82210f0621ac3d382d127e9170e132830d1c9612dc048805f033e0aac066874f10da1dac3ca87fd0b864c949e08df28b8709941868e4b096e02440cf805f055603343a7886d0f2a377c2e18df30c1e0d3c0ef82548b870c346ef82651c9612dc048819f00be0aac06685310a725004701823b0b8517262e5840c8b87026c15580cd0ea2216c3c386bd237e097c12d81d703ce474c1108dc70b92170c183826f0e69500604d874f10da1c7c3a6886b0e860c34048805f055a4ccc12c825d1ada097c0eb8037089b0c3c226817ea757098c9d553ff819a1d3443588090ea2216c3fa809d084e138c2348405077611929d5d3ab061d4ff601d807ca7d747646e853cd9c2e0e441d28e08a76343d43638e219ba638841c8537f860a0e52923c09d248d4b5e1e580ff094d491e25f810d27d6119a8f9c3950656147a710c3a51ba1314e10c8e2092cf1d7487a86c7072a0c149238d8b25ae3792186c67f061a452c28b460d8d9e1b44335453580be378471b8e051c5a08ec01e842300f914be232846909c50de604e90f501da03d407780f7279a097401180eb097e37fc9998d68861f00dc053430d8a6e09948dc81a1012238fc4b391f31bda0c3470c82bb05624fbc9ff430d8a6e47cc6f68967052e03541328e3f0a5e14d48dc81a1012243d402f86bd0d8e0d3c3768c530c0a183418682af1bfa03d4066875310a21f5c410837b06f20e5c705830f277e05ac0e985770ac50c3613285371c7e1bb48f98ded069e259c14b80e12372068404890f500be1b1c6ec81df061a03349bf830506164efc705816b14a6054408e8e3b02b635f29bfc35f00be1a1c33f86c717560dec19c83310faa05ac42d8a530f0e01c4110430d8a6e376436386ed069e314c30686050a5e14d40d086bd0ea621443eb830d06f54bee0b581caa3e709948dc80910342259c14b805f0a6e0ab46fe80f5019a1d34435873701b64bd46ec823b1c7e0adc70c86ed25f6190c2e0928921da389401e807d085e38ea321c0cd0eaa2094429864292cf4bec13285371c7e14bc29a91b90342024487a805f23e637b4152937f12ce38649f780cd0e9e1d443a9886d10b621443ca87870fae4ff49d853ef81ea4fba4b3cded0d8e0d3c376896b12ce4fde08580eaa6ff4bec9bac4c1220147ce13285371c7e46e40d0809126fe)))) (q (q (ReplayFast.packedGroup 6 0x5fc07680f501de03dca0293f5069e502404b83c3089a504c94e90e9279d5066185860f174d4f3e1af85570d0e19fc71c928321be376c19c830b0cb62e9c3078e44889b130c2668e30878709940bf80ef01ee502404b80f5280a4fd41a780ed21ea01bc342867f07f61134a09865b07864f3c2f586f508c6376c24585cb09ca111c60c541380d60abc075444d84ca132422654098d8e43a46b443c38d8e196c8748e391c8a183c1e154058d8e43a46ff53f58d8e43a49eccd6925c237ba274cdf525c235ba226c17f01ee03bc07a80bf04ca017c2618d771c7237fc6b483c125c237bc1a7860f03c221b43f9840500ea2b520f0c76b0f2a1ff40f043c387f61a1433f93f51bb505fe13283c30892452c264817f089a13a4a0b87838d8e12c4a0291b689d3027413284c908ce0f2c8a58e230d8e43d42ba857708c611a46eb87830cb637eca04823b007a017c216807d0e76216c40684e88f0702742648463229611248db84b109ee38c2226c17f04ca1b1c1e184c9089a12ec25693d9280a009604e84c908ce0f2c1dd802f004a1b1c87a857508c6196c27b82a3012243d402f8ddb1bfe389c0ef823b007a108c03e873710d61c6c3c18015238a044c08b83051afe365c0a881671c194f661328e298d8e43a4722417f84ca1b1c87a83c3099215d42bb809d08ce0f2c1dd846308d2452c22682a3033e024402f80cd0e9a1d44435885b0e8620243fa875d1c52388c01e817f1b1238ec6fd8e41253a098c0534e41885a138271dc09d08ce0f2c01284630da20abc92380eb01fe44220bfc3c3013a099426484670796452c1dd844d054602440cf805f019a1d4442d87f51c52388c01e874f10da1c7c0ef817e9c53017c20284e58852108c71443c3889a0d3c0cf82650122017c36383c3095213947208e2f0a26365471d811702b204fc3af88510f324f649ab8e3f0962504a9abc2bd26ad4f666ca82a306be1a1c33f86c71bb20ce40ef830b04aa2eac397863b047638fc32d8dfc9c83099422683c309ca1b1c87a84a90aea0d3c25b84ab089611446148e4127b213dc72253d9857a4f62720c6c721ea12a42ba835f0aae1a1c33f86c7282e144c19c8c911816071c8748a4f21be056472054178d8e50268748e30a7b31b1c32984f70bb638c2272c3fb096612b49ec875687871134151819f04ca024402f80cd0e9e1d44436885b0ed61e543fe875d078613940f08e2f0a26365408b813f02b238ea272c3c3089a0a8c048819f00be03343a8885b0eba09942e6884527b63624272830d1c5e144c6ca53db8d8e5012422c05f108a045c09f81591c91139613286c721ea17342ba8577089a0a8c048819f00be03343a8885b0eba1d3c43687950e9a21ac404834f0aae36240ef8255089e0c3442284e50cb2437e9418d969ab3017c2e091d304764e22422ce370a26366a186c19f01220c322e6c4cd09a238da1e1c44d054602440cf805f019a1d4442d87f50e9e21b43fe87950ed60d3c13285570d7a17340f0860507861012302c4291c750f0e3ca809100260f0c12a85490c0a437a0f0c34f0546067c04886bd0d8e14e429893990c1e07822e6c2650d8e17344228e3f09a25012422c44d054602440cf805f019a1d4442d87f50e9e21b43ca876b2732505c15e93da8b9b502422682a30122067c02f80cd0ea2216c3c3874f10da1e541a782650aae1af43638d591bb237f40ef823b04aa093c92e86230b32184c2e6884510e622043778ad89ab311341518091033e017c066875110b61fd43a7886d0f2a1dac123835f04ca4e646ac92870582101421486591c81505e22682a30122067c02f80cd0ea2216c3fa874f10da1e543b58265273235649435409a812196c71f5409889a0a8c048819f00be03343a8885b0fea1d3c43687950ed609949cc8d59250e0acc9edd40b08094a1e02f86c71aee101420684290b82194c7244d77898613447224d5980be3562226c19f04ca02442268449013a452c264846308ce11a401883cb1aee375497a93df04ba096c156825f27b646dc6eb8dfb1c4612c411d803d253a4a1ca0b53dba29612ec2568e2d279e14d401e9317014d375636384490e4a12b48748dee9aef132404e846707960eec012803122960d7c02f8d7725ea4f7c12e9387055a03343a6875110d6216c39b87f50a6a3754a0c8dd69bab017c202840d0846172c6ea4d778d8e43d426485750aee027423383cb0776118c234844900be1c946f48d7708461fc43fa886b10b620243a884e1019a37bc14b93db26a5113613286c72812113425884b7282743a471c444da8120aac0cf82650122017c066875110b61fd43ae844d264a37b49c293fd9bd6144c6c58117027e05646f85385a64a0f046bbc05f080a10a46f84d59884e1012226d4090556067c132925b089a3564132819f0556024402f80cd0ea2216c3ae8d771b13017c6eb85131b12045c09f81591bb935de04d82ab00be03343a8885b0eba1d3443587a706be504c07094190a26050c11d8d771b0f4e1412d4d778ea2216c3c3874d10d61cdc02f803103ae079c11182210b820c2c8b58d87083a4ff20a1c05f1aee38046c681590285506604d875110b61e1c3a6886b0f4e1cdc15590f500be37ec11d941704be096c01681d703ce08846e0830506164d9c6c9815302a1505e15582d2a827026c87a86d50da2) (q (ReplayFast.packedGroup 6 0x67c9c380cd272e37043a9885110424f3c9a88431033e12a4723c5651c8d4e5e3a7886d0f2a1dac0cf8091236e501c9cc9396a79f067c25493899bbe15946f05351a7124d429cbc74f10da1ff425480d701ba05fc04891b708aa11a423584711c5a35bc02a80b0a6a3452c3a9885110421d3c43687fd02fe4d44a03834f0822304a9a8c19f095203a406e817f012215949a88e3d08b637ca9c4c74f10da1dac3a6886b0e6e067c06b817f012243d402f8007002201ec03e818502a608e41a78dbd26db0ecc0e54dc182fe1b1c71a8dd71c6e1bb461c834f1bd64c846e0823916194bce0cf84a901d2037404884cb099e38bc6eb82a7019a1d343a7886b10da1d0c3b587950ffa388c22a800727324a266f592e104b2359412f80a69c470a9c06b80dd012211a423584711c46359497080551bd64db40594c27833e024402f8007273201f46f58239264237021bcc09100be12b421383790cb64e1c9448e1f0342309a944c3790cb64e1c21384ad0122017c0cf8c27819a1d4442d87f50e611fee6e592e11ab51cc61fd840508160eec1e0941d251238fa1bcc427095a024402f83791c3e374c0d0865b18a64e1c2e593968e3b358c9708de686f312b41fd84d50122017c0cf8379270e134c066875110b61fd43a6886b10121cdc06b80dd084e12b487a805f080a0eec003846500f611a40a984e10aee07321bcc4cb033e03a406e8427095a024402f8409019a0a8c15383791b960f049708259080a356c12f87fb08e24bcc187440980be1d3c3a8886d10b61dac3fa840504cb067c0bf809100220f040c2834f06f105fe132817f081203d407b87af23d65012204c6c7184e1024a12938905764d3c3d644098e62102413286c70aae508c9e7942521d202446ed8dff1c62437c11d914b033a38e425b871d259637baa12c73104ca05fca0d53cfa84618dc204817f1c2e4f3c8a592e8a8471cc42048c2702fe314c32d93892842376c6ff829b0449508632c8c52a71309940bf87af0e63309c0bf873127b6314c25894210f5a37e414f9388a8431cc415791eb02fe309c204873127b6314c25893b727111cc626a817f0d9e1b443988c5309624f3c8f5866aa79f4e1c9c4c40904ca05fc048805f2443385c2898d911c3a045c0ce815923c11cc62048c270d8e196c39882970ca6176c9c4829b1bad1cc60bf8c270cb610241128e170e62452c2558e18844b43d402f86c7057e0e441ca8653072e0c142e085db2712375c11d82248e631024132817f0122017c6e98e171bf208ec2898d911c3a06740ac8431244110261328c2702fe4f3c398840927b61eb43d753ed819a1d343a8886b10b61cdc3fa807b1c4f001c2024409a79e0994363840921d218323d7c6c72845102639893cf21ea309c0bf9429284212cc20484290846181470e809d08ce0afc1e593ed1c4d102661393cf0e620994363817f284a50a487a805f0d8e194c2e086591c36376c6ff9427072208ec20483970f5d50a632c8ddb053637faa10c731279e1b1c87a8c2702fe017ca1084291c3a0afc1c88653072e170432c94271bb637fc206823b0f5f1fec16b87db0f5d509e1dd83c1283a38e2a10c731279e309c048805f284203343a6875110d6216c39b87f5080a0eec00383c1283a01f46fe823b1bb150860bf82650d8e060ca029421284b0afca11d0e91c35508636386530bea1964564823b1bb51cc69e782650d8e43d461385750aee05fc39893f5884e12b402f93f5057e4f0c20283bb0782507470c53cf84ca05fc9e7941aa83f0cac1ca5409a64a1b1c33f8de7072a0cac28e53cfa81243d413286c7184e15d471d817f279e47ac70c53cf80be309c13286c721ea15d42bb8427095a4f3a9fac4ad0d8e194c2e093f4a8371b1c87491eb1c3550260bf8c270cb6314c25d809121ea5024a0d805f1bba1fd442d875102fa03326eec4bb07f6017c6ee83bb0782507494486050815507604e8466a8371b1c14b82a505524e1c1c88dcb1bb60e9404d810d236b46d40754ddd8976017c202840d0852172c6ee540982fe196c62994090b9647ac6e9540980be309c13286c721ea15d42bb817f0cb6314c21384bb27eb4f0c20553cf87824f3620293c38fe221ac8f8c80909cd309e13286cf0da2130c268866b21ea1b1c074817f04ca13349e6826509a2130c36786d10cd643d436380e902fe09942618c271c360e441d28e0c984f099426884c30d9e1b44613866a9c43109c02f937e984f05fc13284c91c42309c70c92011c15309e0c08e2102fe09942688c53184e0a9421384a901d2038c048805f0782183c9e1822f03ae09548f88796a787109c2fa8c1aa76303343a8885b0fea109c9bfc3c1080938860bf8265184e132407490f50d8e4dfc7108e1907220e947054e2184ca134433f84cd0d0a17ac0bf8c5301d243d4363860f1896172c710537f82fe09942688c53184e0a9426484a901d2024487a805f0d8e060c066875110b61fd43c393b103be172c9f1822726fe3862613c26509a2130c36786d1184e19aa616c29f05523732613c17f184e4c949e18de6984f05fc13284d118a6132426684c301d2037487a86850cfe17ac0c08c27078630b497091eb1bcd30b60bf91eb1ac50f0e36986d1013e11c425183c2984f1b1c6f68e1904b20b8c1c843c38d8e30a46168639184d05fe13290f50d8e) (ReplayFast.packedGroup 6 0x49849d1840b8816381a930c09100be033426a83fb0aae134c21380d701ba0de4157806b02fe1b1c91a834f18724be460986ed1c5a0f2c1f48464a46b1d4c428882102fe1594a03440b855e01ac19082330b82102a714c379264a05fc048805f0d7a1b1c26884cb099e48847148e171bd638d4717834f054630d461c80cd0c121844375874f10da1dac3ca87fd030a4e64613cc2708a948860cf81a11c3d38a6048805f2442033471492350546381a91ac379264a38a46f252219c52132c21384091c0d38a626784d106f20abc035867f0c8e08cc190851e84cb1d4442d87f50e9e21b43b593e327ce099470c4dc78cba38321bcd1eb06f1370600280789387371c6f949b3a46a0332398c2a12389171604d937913750de61bc85c50cd2386a2e2c37902fe43d4343867f0d8e1714398865b1366505c8a5851306724eec71492ab06162f8431d8bdc936712a436390f50aea05fc0bc83fb09761d5c722809d08c6491c87384f3055a139499d8c128e6312a432d91b91c9612ec25b9393286517160cf83790122017c2e289b30cb64e1c066875110b61fd43ae87311bba36242e283791366067c048805f0cb64e1c066875110b61fd43ae87311bba1b1c2ab830d21d2437a398c05f108a502c39849b382fe1a1433f86c701ba03a426184cd09a213246bb844d1bb638e42f585cb1a0a30cc684860f06ce496c63b82e304b117161bc817f21ea1b1c6e0865b0b8a377c6ed8de10dda043461c89c3138e03ac1a7933c8b8b067c048805f06f2370432d9387019a1d4c428882102fe1b1c2e283fb229626cc910834f186a4d5461c522180da43d49108e431be604347195221833e05fc2b249b3833e024402f80cd0e9e21b43fe87950ed605fc7229407236e04341a781df273211544a4824f08d2029412f80b51add17169c3817f21ea1a1433f86c70bd650cc2e285cb136630cc684834f0dda50bc6f945c58e9e21b43ca876b033e05fc04886bd0d8e392ca03834f03be30d461c8185049e30cc37581130236046412f86230b8a1cd46c1818f114a35ba6e0c19f06f205fc048805f0d8e0374074865b270e03343a6886b0e6e48846e084c11c86376c72286ed18720d3c6f7932104ba371400e802d26ce054c09881391afd48860cf809100be03343a98851104205fc342867f07f617ac9c4819f0122017c066875110b61e1c07480dd02fe1b1c71085cb186634241a783730dda37cc93082269c434dd47224dbd9872061422a86090c221bac613c54f0236046439a43799b7a309c6e98379012243d402f86c725e615d432d8577270e488421393c31c414bce0bf8091099a13442648e1718a638642e583c127c6509c3f9928990da1ff2613cc271b7b12b425884ab0cb646da613c19f06f205fc04890f500be36f432d9387019a1d3c3a8886d10b61dac3ca87fd0fea1d747108c27108a3624036914b0a260c349e3942f24b538ce04d82ad01d5309e36390f50cb602440cf805f019a1d4442d87f51c421d3c43687fd0f2a1dac3a6886b10121cdc2ba85771bae38dc719843109c211a46138e2f1c4702742314c2782fe0244613847108b635949708dea9c43017c21387309b7b067c1bc809100be133426884c9270e03343a8885b0fea36f46eb8e211bb136f6048819f00be03343a7886d0ffa1e543a6886b0e86132426680e901ba05fc6de84270b9a38bc711845908aa183c00392889b7b02440cf805f019a1d3c43687fd0f2a1dac3a6886b0e6e134426684c902fe36f47178e23184e11526dec091033e017c066875110b61fd43a7886d0ed605fc6de834f24d34fc40c24dbd8122067c02f80cd0ea2216c3fa940724b6172c990926927c608e46e1437989aa05fc048805f06f2391c6de8e1f1ba6385c0d0914b1c32196c9c38c53019a1d343a7886b10da1cdc3fe942726be5092723c4af095635826ded2f306f205fc87a86c70cb64e1ca19806d1b7a377c6f086ed1872271c1a78dcb055a50326ded14b0122067c02f80cd0e9e21b43fe817f0d8e36f42188e4726a20d3c61c94231c914d463a9885110421d3c43687fd033e05fc04893cf280d391e048819f00be03343a9885110421d3c436876b02fe00440c2834f1c8e501a6ded14b0e9e21b43fe876b0e9a21ac39b819f02fe024402f86c71b7a4d441a78c39030a000c03d8153286a508e22d9422a86b43d4a1a8e12a6a3452c036875310a220843a7886d0ffa067c0bf809121ea501c9a886ed0ac215e4a178df09b7b1d3c436876b0e9a21ac39b819f02fe024487a805f000e004403d807d030a054c11c834f1b7a50d6084936ca8671b1c71a8e370dda30e44e1834f1bd650be156942ea863017c066874d10d61cdc03e800523a550be04d8259285b0b94075542982120732979c37902fe024402f86bd0d8e037407484a925e6387c70b81a12296133c70c938718a603343a6874f10d621b43a1876b0f2a1ff4a1380070022004c1e283c7030a50a46f383510c1e343412884590dce18a4a15c46d0e6950a697082591ac6097c23880a6a84f116c22a8de708e24b846b15425a296386402f86d30da20eec00383bf00fa385411c8dbf086a16ec02d930709460fe2a11c6ed1c794f3e26a86d30d8e1b449a886ed0ac2136c22a8cd50e4a4b8425153519c7a37cc22a92e108e235b2979c37900be05fc97984a90122))) (q (ReplayFast.packedGroup 6 0x9961e282d9084e024402f86c7019a0f1c9ef82b926ba09921e3c09100be03343a8885b0f0e1d3c436876b0e9a21ac3d3873702fe372c6f3823b00fa000c002818504420d8416b43c586f237e46f193df07890b6626a83790d9e1b4433582d901d243d436384d1078e4884a0f922e878f134416c80e907f643d433f86c723e6132c1bc809100be0f1c9ac80cd0ea2216c3fa842700be10249bf8e18878f132c16c9325084e0f1a16cc4d506f21b3c36882d90cd538ee6fc8e211c0930b69c38c2d04310b66074837921ea017c36384d105b2031c0d092211bbe380c1c8839504760e5c1828845228637ca422c0e901ba097412c81d704be481a16cc37905b2091c42292dd1b6f0a846e6484585b243d436380e9108a0e5418283910996024402f80cd0ea2216c3c38db727ae37626dbc09100be4ec216cc0e921ea1b1c4228391072e132c06e842706f2024402f8e3b04ba09640f3825f234a48d414d8db7007608f403e873b10b61eac16c523581d20de402f8dcd1bfa4d041e0803b0472480603e873710d61fc420251a581d2037487a86c707220e5c71d825904be132c02f80cd0ea2216c3fa8787240246948e085c104764f8c6ec5201a1ea1b1c0748395060a03746e693410472494a71dc05f1bc6372c14d823b268d309e1a78acc908b132c07480dd084e0de4048805f184e211412e81e7078a374c6fc8dbf053608ec01d93d4878b109c1bc809100be4f441e24c278996035c06e842706f2024402f9359019a1d34435880909c610242348dd31c3237e4238846b047646fc6b192711c29211626583c786f2024402f8de31bce0a741e2c40901990de60bf90f50d8e0b0c1bc806b264a0abc1e284a9078e21149dc93d32372309c62984b70ffe043407589c70c7626ea613d1b902fe43d4373834f282e2524a074845878e12a415783fb096612e43ff92470cba1d5a3ffc6c71c8638e471d8574878f12a436384ad096212ac72391b70aea4d5c71d8e2e878b0f141e3819f23d6506c91043c7a3d60f1c1e28379055e4c9403582c302fe024487a805f089a4f4c9db80cd0ea2216c3ae9201108a1ffc61352019c36314c086924724c203aa3ffc34f1c4225243ff4c278d8e37d46f38def0dda04344e380ea889b11346138dc71c12480471086e6a403386c2608e169c431b1c1a786ed187138266138e45098238da6e3cdef098237aa613c4c5099e38c21e3c3c506f20abc04890f50d8e0fec1e3835f072a48041828dc70432309c08b9409054a48e2302c6050199309e1e3837921ea1b1c157839506560f14992817f0122017c6cb8d8b248e0a946ca80cd08161816944874e878f0f141bc82af264a05fc04890f500be1b1c1e3865b275a03343a7875110da216c3fe87f5184e3884704852f0aea38ec97986050782102c9434e218122017c1bc9325055e0f141e3865b275a0334035817f21ea1b1c91a834f1872252437687ff81d6043472243c7878a0de4992809100be0f1c3ff93ad019a388470d84c31c3d38863a7886d0ffa0f143ff8379264a05fc04892f90a5e130c2648d77081638e23ffc4d1098a390a1e3c3c506f20abc992817f012243d402f83c7275a03343a7886d0ffa1ffc613cde71c36314c923840b1c311ffe048805f019a155c1e2817f0d8e48d41a78c390dda38821e3c0910d7a1b1c26584c51c72386c6f783c105460d3c0668c3518721d3c30486110dd621b43b587fd184e06121e2c379055e01ac0bf90f5078e0f1408480eb02f625221e2d1eb078e0de4157806b02fe024487a805f0ffe4edc066875110b61d741e293db108a314c70f8e172296503c930c5c51c312116157932500d605fc87a86c70dce15d44228e3b1c520d3c61a89490c1e503c7174e2980be4ff2373ce351be6392c8a5834f26fa38f21e2c09100be0f1c1bc82af0ffe4edc066874f10da1ff4992817f0d7a1b1c32d86e71bce314c70b914b078a38623ffc3c706f24c940bf809121ea017c36384270ffe196c9d680cd0e9e21b43fe8e091bce314c70f840b0aea38ec70c4e098ea2216c3fa874f10da1ff43b58379264a05fc04890f500be1b1c29785751c7610149798011279114be0bf80911c9637cc297840b1c791ffe1e38379055e4c94035817f0122017c32d93ad019a1d3c43687fd0dce379c629840b1c3202749ce46e7878e0de4157932500d605fc0bc90f50d8e04240758949138e1bb499d43c7a3d60f1a236c4cf1c11102e1e0845a878f102c1e3819f2442133470b43c788160de49928e29275a05fc048805f0d7a1b1c066874f10da1ff43ff8de71c2e314c8a584cd1c32387c1e2c60f284e30d46868459078a0f1c1a886e708da11bc39a47ff86f24c9471493ad0122017c066875310a22084205817f0d8e4e5c2b287ff069e30d461c860f0c7230cc2f08e35099238ba3ffcdf3099a37aa205ce2906f205fc048805f084e49840cf819d2442314c6c884c91c320f04a1387ff10b61fd4205526186f24c9471493ad02fe024402f80cd24c21d3c43687fd267a387c62984c91c320f04a13533d86f24c9471493ad0122017c066875310a21f5c3a8885b0fea1d3c43687950ed6498406b82af00d605fc97c834f030a004400793e7049e170412f93a6a5f34c946f984c925e71d4442d87f5264a4e146f65261884e38a41bc809100be03343a8885b0fea) (q (ReplayFast.packedGroup 6 0x43a42b2852e82870464112809100be046c1bc8003264a4e34066874f10da1e543b586c7057a099429a81431c3514d608c817f01220d3c4a48185001e044c127825f04c6098432c8d7f1ad237149ed805701ae02ba132c2bd264a1b1c6f78143898a4d3a001c119044a046c0bf809100be050c9c380cd0e9a1d3c3a8886b10da216c39b87a70ed61e543fe87870a6a09940018e1b1c2e374c629914b0476386492e845b0b820efc8768e14800705fc08c8247089a4e1c1128091069e30d40c2800f049e098c94e800313674ab46f0400382320894048817f069e0614001810f128a1b1c61c90f500be08ec8e2925d00f20c146f4815302a24f2a132c53502320894048805f02864e1c066874d10d61cdc08d82651c36385c6e98de7047626cc8768e15007a4d8403e49b3813617046b942658a6a0464112809100be050c9c380cd0ea62144410875110b61d740bf82651bc2362461342658a6a0464112809100be050c9c380cd0e9a21ac3d3811b06f205fc363823b0c1a377404d89b30b8209945868de98c7230d41b382d684cb046c11d809100be03343a6886b0e6e46dc71b826521da01f4716842f1c91377629a814302320de40bf90f50d8e0b046fa87251bd61134224806d24b61b9c37689c727ed26ce04d80cd0e9a21ac3d389b323a60c140eb934d04b61e0e12f82d08a6b0464112809100be050c9c380cd0ea2216c3c3874f10da1e543b5874d10d61cdc08d837907f618343c18535069e374c629823b0b96497229ac67f0d0a17ac1bc817f01221b1c61a8c3912920614619800f022618e41278d830a6a097c13180591ade36de08080ae8f07050c9c38119044a046c048805f0f06374c6f38c530476026c2e58d73a3a635660eb825b04be46fa3c1c11902860894048805f270e03343a8885b0fea046c3c18de11b9621646ee4c278aca377a42cc0e928211e0e0bf8119028619fc34283fb0bd60894048805f270e03343a8885b0f0e1d3443587a7023608ec3c1809b237e0b5c12f934d04b60c140eb82208f070fec3638df5258a172c61983731a1111b602f80cd0ea2216c3c3874d10d61e9c11d92ec844b067c3d792208287050c32c811b023205fc6ed846d1c35050e32c811b0232376c6f78e1b054e026c15c825d04b2067c0eb825f0285046e08c837902fe43d43638dff0236089470287ad1b9a0f146fd921709821bac6f1860f186a34345848351047237dc21c8ca700ee29ec9538d0b235e0bf2375c2b727c10f163d68dcd1c0a1b54342867f0da20fec2e585eb1a0a30cc5838239078a091c30782491bfa2dcc37a8290878b378c15b934082370de40bf809100be37e40cf82251c0a0aac066874f0ea21d4c436885b10a21dac3ca87fd0eba20841e28dfb242e046c99293c51bc5046e6fc8e05033e05fc6e6811b0aca380a1e2c3791bf2067c048805f044a381415580cd0ea2216c3fa811902fe1bac9928de3078a10a470046eb9c0a37fc20484c31bb908961bc81190cb237fa08cc37902fe1a1c33f81190952032c25684b10956391c8db8783044a485c42c914b0a2638646ec86eb0b85216625884ad095646dc723817f1bae385c717823b27be309c6ea46eb867236542e7c34f06162e7a236c23b184d046626a83790d9e1b4408c866a878f08ec9f542658122017c066874f10da1ff40bf8035000e001401b8455028635bc234825f016d050e048805f019a1d4442d878702fe08ec8e08221060a4d3208dc5130285046613290f50d8e046415f839502364f6c18d846c82370de408d83c7044a4b7414d925f1bad0f1e87a86c7057e0e54182809100be13442678dd71c6a08ec14d81a1259603349618dea823737ec267925f26ae08946db8de2823309941bc817f0122017c35e86c710b20f1c99293db271a134426584cf244238bc71a8e171bd603341a7874f186a30e443686090c221bac3b587950ffa4e640c2845502360464a1543c784ca0f1c0cf819d2442385c2898d90878f099442c8d7306f2024402f86c7078e385c6e9925f04760a6c6f381df1ab2194c06d80d5237e097c1319376878f099442c863706f205fc048805f0d7a1b1c14e80cd0e9e21b43b583c7069e30d461c8185001e046c08c8de91866166434a85cf1c4f4dcc41e4de98bb635646eb43c786f2024402f826510b20a74066875110b61e1c6b98e271bd60f1c03685db083a10b420d83c91bd1389e36382b924be194c2e08e2a9ae705fc048805f01ba03a426884cf2442375c70b82a7047603343a6875110d6216c3d38787237e0b5c12f934d04b20c148e28dea90b318dc1bc817f0122017c35e86c71bf237ec0cf914b099e497c6fe93571bc64c9c6e693d103be30d461c8d59019a1844619874f0d2a21b42e7876b107a0614439811b02322162132c4d506f21b3c36882650cd510261fd867f0d0a17ac3638df91b9a381470182d98dda172c684426585b2109c0bf86bd0d8e18dc132835f057e194c2fa85f319564334654426585b24f6c87a86c704ca067c91085750aee4fd2132c42706f2024402f826526b203343a6874f0ea221ac436885b0e6e1dac3fa83c508120d3c6e9823b1c4e01f2204c17f0122017c6098185000601f403d85ff1ae630da1e2c09100be0de49ac80cd0ea2216c3fa874f10da1dac123817f264e49a2132c379078a09949e8829b1ba5) (ReplayFast.packedGroup 6 0x1736001802504ca046432d93870c75099607480e301ba000c10d90f50b9a503c26482650c1e38ba31dc0f7095203a406e90f500be17148e3818b005a043c08f825d02fe11248a587251bae364c6bd80930616055490e417f8952000c10d805f02fe024c066875110b61d7431d860f1bb236543908d7c8c77017c6cd8d830e4237820bfc4a901d2037402f806f02fe372c6c580950616033491d92be8b8b03dc25480e901ba000c10d805f1b5636d48a592e51b5a4c849708259012a36746aa825f019a00ec2389273014d009607480e301ba196c001821b21ea17148e3818b005a047c12e93530c7608bc2e086eb09921ffc21380f7095203a406e805f004a05fc6ca8d7d012600e40aa89588dd7196c37585c48c7703a406e90f5031600b412e811f021e471c001821b0d0e19fc19c86eb099218ec3ffc1a31b363654395c60f1b1518ee9a980f70952000c10d805f0c76183404980cd0ea2216c3ae89b300be172c6cd8d830e430c2c95e463b87f619fc34285eb01ee12a407480dd00be1b1c0128e3f1bb205fc6ca8d7d03be024c31d46eba38e4e8231dc30b02aa482c5fb460d9bea172c6e545c581ee12a4001821b00be36d415585c5264a48ac97284c902324ffa2e2c0031b6a0aac21380f70952086c6cf85cb0b8a4b94264852e8b8b000c02f932125c236746aa8239245914be0018db51b3e172c1fd867f0d0a17ac15580f70952017c36381191b661bb44fa80cd0ea2216c3fa93f288b336bc8e3851e88130a9c6e543c7a6ae47246d543c5800643d407b91c91b5d0de68fa87368287000c87a8da71bce02640a14265800643d46d581431bd505fe00190f51b5a37b40a1d255031504660d181a71b32471c6d940cb819a4f743a6402580be025439593e2800743d40bf800301da03d407b802501964a2c6ff80970dea4fbc08c8219078a37ec26086eb1bc6183c0a18b0882330afc26291e52369032e8f58025800603dc07a817f004a032c08c94051c76380a0a1c0750872329a08dcdd318a61a1433f85eb1c2e172c68240cba1ea05fc00180f501de03dc01280cb0d8e046494594051bf238146f180971c064bd437684091bf62c34001817f0d8e01d421c8caa823343d40bf800301ea03bc07b80250cd2032e342867f0d8e37fc70d8e4527b20d3c7108c351872390c30786391c7230cc8a584c90ffe17aa012c00301ee03d40bf90f5004a131432e811b1bf20d3c0658dfb159a000c0bf80750872304a065c0250cba0fec00180f501ee50148804025800603dc07780f501da05fc87a8dff1c3635a49ec82b3069e025c4a280eb09a2133c880400382fe43d41bc80030952032c012811904321eb41e3852f09764aac37593b30476116208cc65906f204640018025028612a4064817f012237fc9ed8ddb0476451456682491611050e31b835f095243d408d942102850096001817f0d8e099401291b90a5e17141a78c35187218ec8e545c5800600948dc811925d2314c70f914b0976505a012c6590049170e1318b38804b099400184a9023205fc343867f1c364f6c1a78ddb004a38c48a58e39096a437c941830b06722e7a012c00309524f6c08c84b3097238e40128e428a6b4d349b4426580061b1c13291b90a5e14d425d84b721d2358229ac6c7239514be00191b90232391472184bb096e505c8a58e38878f49447024265800605e46f382650e4a112425a85c31be5099625c93f91baa37ca0bcc4a927be497ca00411b9bfe378c15c93e080070de40bf811b0006099410c87ad185a05e41e3845980be01bc342867f0d8e2b345868b090c7209243079275160d05e61bc800304ca1eb46168219023604640bf809102f243d402f86850cfe1b1c0a184590dd6372c11d8b0d161218e458385eb07f61c9493c9229019a1c848df44598232046c001814306f209943d68c2d0432024402f84c308b203340d089c288b343d4363800301d20e541828391072e046408d81430982130c1bc82650f5a30b43a8885b12ce113442c8dd6889b017c11d8844828737bc15b814284cb000c08d811921ea1b1c15f839504ca0a642268659060a02446ed832b1b2e045c0ce9238889b046c132829921ea1b1c001840b857e0e541828391072e017c9fd426580060afc08d81190cb2050e87a86c7072a0c141c8839700be37bc04d92f5114e09746ed825f03ae08ec14d92068007046c08c837902fe024402f822500064c949c680cd0e9e21b43b587950ffa050c132840b089a386c6298e17229638642e2860f08b61164009846904a2097c1318d63020202d2226c44d271a0894048834f186a25240c2860d001e044c08b824f04be098c130929d0a5e4f1c710860f0dce144c717440b84ca050c08c82250122017c08d837900064c949c680cd0e9e21b43fe874d10d61d0c0bf85351c36314c2058e19013a1bd425f93ab1ac514d6132814302320894048805f02360de40019325271a03343a8885b0fea1d3c43687950ed605fc363834f186a30e44a481850022003c089824f04be098c130860d0a5e18e4206452f9b0635bc6e480571b6d09960a18119044a024402f811b06f2000c992938d019a1d4c42888210ea2216c3ae8de704ca37d40bf8e290aca1b9a132c003264a04646f78de7028637d4112809100be046c1bc938d019a1d4c42888210e9e21b43fe817f0d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x43d43638d9f1b4603246d082b707220e5412e8397060a00c422684668193062c0018da31b3e08ec126914b1b56112414b80c90176031c012821b00be1a1433f83c7043217ac86e8ad3155a49748fe87290dea109c6d743c7852e02ec063802521ea1b1c205424da572062c14b80bb018e009400190f500be1b1c6cf8da304760f1c04d88a7056e097412f8391072a075c12643c780060a5c05d80c7004a43d4363817f0816368216bc3c50f590a5e87a91c921ea00941e3846325720a5c0c5914b004a000c02f86850cfe367c6d58da304760a6c16b82190bd612ec2e5938b119a4b2a14bd0f52392009414b90f508c71b1c15d83950636000c6d24297852e0f1e95c80f5004a000c97f4297a1ea0f1c8e4802521ea1b1c14b83910006367c14d92f11b450f1e95c818b004a0d7c0018da31b5a367c1e384b7095650846d743c78476000c6d68095004a43d402f86c7019a4b2c3a8817f1b42216c15f8787250a0e520c5c025000643d4343867f0d8e0ac41c88395074a4bbc19a414389a24f6a012c003004a4ae46d34025804a000c87a805f0d8e050c04e914b03164c9413283c5078e02ec0648119099215d4a0e84630e5a0eec1e58469238e36ac2728589080a36bc3f890f70a650f1e8a5809d000643d433f83c70a5a36aa1e3d14b013a43d433f852f08da0f1a299c42709c50f1e001805f078d14be001805f238e0f1e6d1922b1b6a03d425d80cd0ea2216c3fa83c7256a50721e3c6cf0da24b1a1e2c4cb27b5062e0a1914b004a000c02f818b0176032408c84c9283a1cb41dd83cb238e36a46d18dab1b3e139401e823b2401062e01293d10286452c04e8449000643d41e392171b56375c07a91c7031608ec08f83c4878f00940a1914b013a43d433f83c70a5b471c236c18b005e119c264851e878f4f4416b84490006017c6da8da31b3e437425d80f504760f1ca0e83cb1b52108ca1887290016088a1e3c003097e13242978dae85af452c00190f500be132c9ef941d005e0f2c5158da91b4636ac6cf922b007a108c07a823b00fa1cdc435874d019a12b432c8dae8287050c1e38143270e009416b92b9000636d40bf8da31b5a36ac6cf8095096e11b40d181190a263612236c23b01ea026c001805f019a1d343a8875310d6216c42887370f4e1e1c410846d1b0a0c2c6ac822088db08ec07a809b0006144c6d986ed08da00b46c3446d80da026c001805f08da4d9c03c8d9d006a00f40f38033079236a2236c00321ea144c6d9806d00be054c0a883050442158c6d880050a4601f216bc14305ae0f1e99292b902fd0c1e3958d9a85af00940a1938725720fec3ab80030d8e1b3c3688db51b5a367c16b923302310b5e04a80031b4603d42e44143800643d40a182d7078e0b5c0a1802521ea4724183445995422a7c1b38ab2878b364c1e28d7a860f4f440018da31b5a36ac6cf80f504760c1c2898d851b62068c18581590e5d0c1e0018dab24be36840ef821b0c12184404a8da3047603d402f86bd0d8e04646d9923f23a60334236875110b61e1c8df91c504921a641838c390a6614b439a42d7a1ea472416b43c58616055439742d78286000c6d693db078212cc01280031b4603d416b8db10d8e43d42ba85770006017c2148405278643a46d742d78006367c11d83c5057236840ef84b3012a0a7407a821b00be1b1c08c80cd0e9a1d44435885b0f4e20243c3865905a60b5c1108daf04920dac21384e3089e30e21e2c3c10006086c36386530bea19646d7842721f2113c5744265a6b24e346f14143804a13440a191c70cfe133c28f41438006134408c84c5078a133c254805f1b4636b46d78dab053a02549d840258006086c87a805f0cb600946d392fd18a602640c59263005e047c6bc81550286024c152860f1c32452c2338e17095212fc26483c51c36387c21381a512b1050e0128143055a379a012c65b21ea1b4c368802508b24c9415791c904ca05fc26a809d08c6119c96b941288b3009400190f508b2171404e914b08ce36ac017818a8b8b116432d802521ea472400190f51b5605fc036942e88b3196c012800321ea017c22c8449013a118c2338469005e0eec1e58a2b1b5236d486e803d084612ec20684d38fe221ac3f583dc88b343d432d938723920fec3ab800300be36d46cf8dad02fe172c1e09321081a36743fc81d9047220943c5822282ff000c9d240258cb6000c10d90f501d2009422c811902fe4c949a984d31c12371c30785cd1c5e130471c44d381d2038c32d932504ca471c06e90f5031600b4087845909520fec90a830509a6491c1e28d971bde024c91c44d38cd2134a132c003043643d46d78db5248e4b920bfc003004a116408c80e901ba196c10d90f5270e099470485c5238e062c016810f023e09746e3860f02fe17368a592471c6105fe0bf83c5098238ba2e2cdaf098236aa22cc0e901ba000c10d90f5098635dc2648daf1c72062c307802d04ba37ba132c67f07f60094074800321ea0994923845884cb000c08c865b270e43d48e484a901d20374001821b1b6a367c6d692e5012a4c84970825d1b3a35540eb80ef2735009625480e901c6037432d800321ea017c07b802504ca04642e6932526a617148e3818b005a043c08f822f0c7611248a587251b2635ec0498155019a48543a88305249d18ee26a85e109a5) (q (ReplayFast.packedGroup 6 0x4a02297c4ab069e040c0318067033e02440798471019a0c3459b874d04c6099c4358d8d1b7620240b4804d09c21074042452da7a2067c0488de31aba37bc6f880f109d312ac06693c10ea237ac42d8467878210948f742d980c64f440cf830708ce0d3c0ef84e51c8612ac16c44e5860e012429b846da21a0fea16cc1030122380c07c82d90199119e02480671be6114e29b83fb078f05d496643078daa1b4c368829109460c1c1a7840b078e37fc72182630a6e2ce2205c6d50da20a446af8d6d0a6e2ce46dc83fb0813013488643fb8daa1a1c33f86cf06620ee429a43c788e22cdc61082630a6e380a183c6d50da20a44343867f0d8e378c6ae8df31bde14dc2388b61184233546dc8373009a44341988bc885b31d3c4368795049e060e12f922482874f440cf8091000634f46a68d3f1a82018c07c84ab069e077c066874f10da1e54127825f04c609846998d3b012e014c90c40a18cfe02840a1936b0aae06ac28d41438142050c0d586870cfe0ce40018d451c0e05d41d983428287060c05080e501b2000c343867f0cb60c1c6a58dd902860ce46ca830b078e0b646f643c79c7e1b1c1a78bab0dda06bc71e4307814206bc18343c38c1e4d2a183c6870cfe050c19c865b03060fec05080e501b20c1c12e83c3069b000c3638d3d1a6e35448798d4f06160f1a183c34d069e114c183434d9bea372c6c5830b08110c1e5d38b9f0c1e4ef216cc3c304b909361858117054e018c0ef8306830702840d7939f028706ac05040c7849a37ca050c0030142026c156825d018e34e41e180a101360ab412e80230006031c69c810501d6196c6da8d9f1b5a369c97086d30d0e1a1433f86c70da217ac6d585cb02860ce46c2830b09d22fdc25186ed098636ca0a1c0c7000634e4050809b055a09740c18da4818f028404d82ad04ba000c0638d450786028412380c70e3a4c846df80411ba6018c32d92e918a63864048809b055a09740eb8e170782172c0a18d91022e005438f886d0fe649620a1c67f00063514050809b055a097401680230d0e11b2063c0910cb6028404d82ad04ba008c12c825f25c24c840cf80c7069a0b640a143c3820a008c00e843d010d050e00181431a950d3608684c101d50b66050809b055a097401180c7003a04140758411010d050e0018d51096e34f40318142830704140c140c7833e024432d93870142026c156825d00464b84343867f0eae0d3419c84e508ce031c6ec8d951c72359c079830c818f1b4436992e10946026c99082ad04b2097c12e80230122067c16c867f0d0a17ac93281d7048e102c29683c3018e37421e1c6d10da6128c363830b1b2e354c6c984710786172c1b98cea8a5b4b8412386c709d214bc3fd852d1bb513a62748bda8a5f1b1c2e58e311aca14b62388bd10c722f52274cbf3089e2f3a205c0911b363914274935b1c6e045c20544e58122067c33f834d0a3d0b663ab92650006352c0a1846705b10d3633f865b0eae4994050809b055a0974016802304b2097c97093210d0e4404233834d08db04140c1833102d20542233c10d08c7130c07542d98cfe1a142f580030d8e34f46a88d4921e60b646a7440b8782010423880f3014e00549da8746869b000c0a18d4a8307008c00e92b08287000c69e8d4d1a7634cc153804108e203cc08dd32f014d0286342867f0142196c9d2819f033a488470c8dd31bce314c6c885130c1e17ac70b811b0b96060c62540a1a456000c0a1865b274a0d340508d451c0e031e08283b302ea072a050c6870cfe0ce406386c7069e02846ec8d951c7e018c0ef811706162eac5d38639060f4dbc11340a18d0e19fc19c80c7069e102c08280a1060e37843078c9108c63742183c34f06160c1c6c78c9108c70ecc6054453889a1b9c29a8e210766384a226c537277e0c2c6ef40a1869e240c4838b9f174e1144183860f08a6045c6f081df061a05143af88510e4e1e6400a824f006a028412f80af1add102e0018d3d1a6e50646a8434d8cb64e94343867f02860ce406386c71bce37b46e58d8b1bea0c2c25b834d07f6102418690e9000634fc08280670da61b446f780f31aba0124205849d086e021a205c049012e041405844098d8e37cc9d783c78dda2f821a6cdf50d0a19fc35e86c71bd617ac3068ba517b62fdc5f9834d0a7214c4374860b0c061cd216bc6870cfe0ce40018d3d1a6e351487985ce8287050c32d93a5065644640b480690d0e19fc16b432b80061a1433f8d3d1a8a352c6a8834f0c1e30d487985130bd64ccc6a442d787660cc414bc15100360b520c5c7fd0f2a1dac29b80030d7a1b1c69e8d4503be0d3c9cc8dbd04a9050e03480c72456000c3638d3f1bda372c031865b1bea12dc0b4817f019a050c0018d3f02d204146d080690da61b3c6f9824d011610ec2c7910e82ff37b46fa84b71b96018c3a8875310b621443fa882102fe062c6f9417f9bda37d425b817f1b41050e87481431bdd09366fa86850cfe37ac2f5860d2701086e0b280828317144c6f583c10c1a10320bfd3831bcd050e0798d5d0193012496640c7818e0a8c1508dd2818f10246f340258a6e3842007c24f001e077c0c28dd90a6e377a001c02523d6031c00182d70049031e95c8025000643d436382bb072a0cac99282972462050c0bf4003a572093404e818b052e02ec06380250006) (ReplayFast.packedGroup 6 0x194c3d382b927220b4a127cdd31c3e14dc7038df9000635142048dbf046e09346fc8dbf0daa1b446f3828d04c22a9a0bfc2b90ca50096033804d010d003e01280a10d9e1b443639233001d03261a783c2818f14e42988734801f00940508003001e352c71f8e3d0dda031c1268e0a818f000c6a5817f0812382a007c0c9004a0284001824f05ae003c0638d4f1c2209360818067013605d4204832b0105031e25b93d1033e1a1c33f85370dda0fec29a8339035605ac88c8091018e075e07e81ca818f1b1c4e081d72576035406681d30ea615dc42888210ac1003e050802505ae032412786870cfe0c1c0638ddf1be60b641a7860f0816093461a8c91078e003a063c0a1004a032412786870cfe14dc71083fb0a6a372c06383c783560ce2183c0031a7e43cc7108d4e85af380c16b8537060e0fea127d3d1033e000c343867f1aa238146f08e4b0206018c8dc853707f614d40ba8409060a0ce46e481ab03b208dc0e982210aee1e2c41288230abd032601280a127a2067c04880030daa1b3c1cb83b90192352c6ec8dfd1c7a019c20480632372370c11b834d0582359a0bfcdc31bfa1b5436386d11bda0a341a7939481931b3c05086d50772009400186c702fe03241e38d3d1bbe019c29b86ed13820b0412743c781920c1c031824f0a5a000c8798d4f0dda1b1c586932d256d093e25b830701364f440cf80910daa1b440eb80e101aa093c0ba8409052a096c00e8082869b09b407891c0849f000c8798d4f257603343a9885110421592064c307072e4f440cf809100063544725806702ea10248dc824f019235ba127cdc901e209b412743078136000c6a0810302ea1024183832b803a01248c4825a860f000c9018d4082ff1b3c05086d50772009400182d7089a05fc0638d3d1b96377c272840b001e38820bfc6cf01421b541dc80250d0e19fc36880d303560ce4183834d08120a3491240c78142009416b844d096e1a1c33f817f018e0ce4296834c858301241e340c7896e05fc07e8097004a0284160806901d6031c195834f0c1e0b640078c34818f000c69f80c709820b620bfc06301420b5c01293d1033e0244183840b1aba03c40bf80cc889b000c36a86d11aa237d499d8e4b081214dc1468dc904c22ce216bc0031a8237346f1856305b1093e6f08dc900c608dc8e0424d9806302c29b860f1c95075e04d86d50da247e412c4179898619aa0a1c34f01221e540f0824f04c635ba012c0a100061b54368814301360ae412c825d003a008c0f3829502f200946a583c71c1505e636886d50142050c04d82b904b209740f3829501fa075c01193d10d8e039c32985c1049a112c0d580031a7a4adc69b80630446045c185937a804b1b4436a80a10286026c15c825904ba079c14a80fd004600749e8819f012205e407584c509a2133c93282d7089a0f1c01283fa889b0ae404d825d03ce096412f80031a7a489c95b91be85af000c6a084531c050936011801d0006062c6a04143833e1b1c0a180e501ce194c2e082d71bb237b40d5824d1b290b5e363814301ce039432980d301be06ac0d78307089a112c16b444d81a6037c001844b1a7d0c1e050844d08160b5c2b18306889b1b5436882910d0e19fc19c80031a7e378c6e58df31b1614dc18583fb165210246dc444b8092062e2fa8086828702849e8819f0122000c0a18d4b1bb237b403181df069e062c024910d1c150b3607c84af0199062e6f68dfd0006352c36a86d30d8e1b441488d6704c603c459c824f16861e54436874f019a156c71e90e91c72128c2568b371c5e135c23b8b35086e38920a1c0a10d8e050c87484e90ac6102c0c5804908da003e0248563069e042c36390e927a2067c04886d50da214dc6ef8063001e21b43a787850fa6112c0668451089a0b341678e11238a10241b5828d16851136033834f02161b1c874819f18164d94227844d180205a494a808488a3019c08586c721d21b5433f86cf077205d48d1444b8d8e43a436984b308a2112c71a8c290876124c899850c801f02443b587950306003a0c5c34f0d8e43a405093d1033e02440018d3d05ae43cc6a7806303be0fec25a818b02d621b43a787850fa603342e2853518060c1416791c48b8b01a41a7819f01220e5c9b2830502a2043c0c2876f10a21e6412782cb1599102e1a780a127a2067c04886d50da20a442e1840b04c603c459c88db167e14dc2288ddf019a077c9a245c3800643cc2e18d328ac70d3c08586c721d2000c36a86d11a82380c033853707f625240ba8409051a36ec59c82671abe012405988f3010913a636390e927a2067c0018d3f1bc6372c6f98063096a14dc1fd84e90a5b012488644e9800634fc0ba86c721d237cc08580911aba03c4066875310a220840e685770abd119e3a980cc82db05b496641438142050c2338dcb069e13a4024910d1ba113a66e68dcb1bb61b5436986d10522128c6ad847104c62cda272c4e51bbd119e050814327a2067c048806305b2119c02484e9069e077c96a825f0a5a093c886879b104a1d54706853389564aa2296d10d1bed13a69e8819f0122378c6f78df101f213a2233c4d10d8e15d42bb855700c64f4436a86d30da20a44251852d069e119c6ff8d6904c62cfc59c852f889e2cda233c063033e0244255852f1abe35ac07c80cd061a1d446a9885b08ce))) (q (ReplayFast.packedGroup 6 0x67c816834f01f60a748ef845a827f0f0c09f904720e63f5c8338eb51f3213a40ac90aa89d3045c0ce81df01220a6c031846d1ec203f48dd825f260511b608b819d07f703d4031920924ad0b3604883fa827f0f0c1669033205a3a3c7db8f8d069e067c08b805f053a03f422d879710b61d7409f445b8126025c12a825303b6097c8ed8fe888a711640cf80f500be0d3c049829d262a1d643af875d10d6214442d873708a61e643ea825305924d92229c05f01264934412879b1b820952226d239028a156c3b0834d06f50b361e18063054e113416b830b1f063e4c7378f910122067c1a781df04aa1e5c3ca885b10da1cec3a787a9059a3e9407a80fd035e114c1cb81cb02a605c492b8f3488a703d411d82a705a2097c4528f351f46056c92b42cd81ea033416684bd1f4219647d3445180a204e2226c2a700c6113473a8fcb1f863e0c07a823b0126077c0d191c50e5e1e1c0aa885b1e6e1e5c452825f04a1113615380630122067c226834f03be09543cb879510b621b43ae87870fa647149b282d9072e11447c9931502a60d0a228c19f00c6116a226c19f054e113482f43c388a611441e19033205a3a3c7db8f8d1dfe0a74049834f033e045c13182530f2e216c3ae805f027f04fc22cc15920a90f0e18583c31f051146229845108a602440cf8459206640b47478f8d1dfe0a741a7805f022e098c236825288b3067c0488063054e116482f8f93069e077c272c117098b0954236d2370f2d11661538063033e024422c834f03be09543cb885b0eba1e1c8e2845b847639bc08b814488b30a9c0cf844d9f223a6411d844c88a7411c8398fd720ce3ad4791829b0122077c11d80f504c6490412844519f6e39d47e58ee71f86018c153823b011e098c93e43fb830a0fec12a444d81ea104e397840b82b241aa1fdc6410edd0f0e04882a706163e4c7378f911dba08ec07a834f03be098c9208254869b20943ec4307854e018c0cf9365060e4712195c6d90dc20ee2183c78710b61f5216cd06d04763ab216bd03d05830c2c7ca42658fb6200a10dc04d229d0786025821a828747ac00740c990d61da2007c00f019206d492240c9a392003a050c0031a85020e2ff8344801f003c99280c91b5a4e940508dab00ca12cc0a18da31b4e36940018d3902064c946d082a3245601ac0ba84090106367400d80350092013c130834d1aaa36a46c280f108e6068c08d41438192003c992865b274903260648e070192003c0018d45020601ac0ba80830096012498c8d7881930b64007806b0d0e19fc183814303c2446419982650192384a132c2bd00d61a1c33f83330bba08ca0f0c1030da61b3c0ba808b039e072c0d784450b1d050e183810305b2003c99282c104ca067c915806b0daa1b3c1cb83b902ea10240458083003a006c025804906560d341fd830526ca1f643eb87d3104a2144436877110021e640a18d7d031a359a0a1c19f0d8e0f0c9cc90e905ae050c22d93ca828707847028dc903b6050a1fdc06b068e17dc11843c3833e360429b8e2127950d3603581ab06420542195c307001e01ac08186cf05821b541dc81750106007415e834c860f0b641a782c1001e4c94183800f07860074195430780061b1c36786d11aa248cc183432ba64a0cac07e80970daa1b441e181e5051a02ba1e1c2bd00d60d362ee822e8657000c6a08d4b0daa1b4c36386d1052234cc2e1826321d22cfc59c84a30a5d0b66007932500d637940018d3f020605d419580828583003c992806b0daa1a1c33f86d10212196c9d682d905820f0c1a6829300920b5404181750666384c1fd80c98192382a1fdc00f00d6196c99293ad05b20b04343867f0daa0f0c368834d0526012416a8109010605d419982af0466021c04b81bd2826104c396434d82120abc03586870cfe0ba41fd83b3003a4854117833302d217d404542c1869e0abc0cf9325245601ac00186c71a96354425b83070c1e06bc8748c3512ba0784a07886d1a921d3c42783c10582000c6a680f31a663544307895d096e0424157806b069a0ba412f82530c7e1e6c2e08825045e200400e933108ad0f0e20483c287f70ecc08482af00d61a1c33f82d50666062c11943c7835603aa1e1c06b0d0e19fc02691ab05aa0cca1a6c0030766350a16cc00f264a000c69f82d90657012c0248d75031a357216cc003264a34fc084806b010605d46f242d7895612dc72242c18eae033403289570c1e38da126c4150a39046696882548143133c9ab400f8142003c6d6811905824e946d28003049a34e2160cd9f1b4e4f4416081af000634e46d2817525650b0636381af09a215d46d885771b4643a46d780f90956000c69c810300c602546d386d50d9e0e5c1dc84091b3a08dc16081a31b0a144c16c8daa8583000c69c91c1069a097c9128d548233003c6d680950142369c6cf93d1023236946d180031a721b5436386d1081209346ce8da1051a08dc13084588233369c08c8da300c636cc91f80031a72019c36a86cf072e0ee42048d9d046e0d341608d54849f026c86d400f81421b1c36786d1001e386416b9233049d0b5e6e98df90006351412781af0f5e387416b8dbf0812381a16bc6c709a215d42bb80f90956018c04882d7033a36442898e1705b30f0421293cc85af08dc0ec80f909560a6c03186c70a66474c3a685c110d6) (q (ReplayFast.packedGroup 6 0x11322b0c2990ac1046e047811a90ef018c8e946f38d7e1bca43ac06d225921ce07b8e40861b0a9c186487180da45aa436c6bf219921ae02b91468897019c225418b80ce062a431c10523ad0c3e047830e90b70a8493f48598d8a473a42bc6c52215215600190f290a7015c10748518f5a4762424c6bf230d01f602f807c80f3017c03c407f80be01fa03dc05f00f5020602f80808c371b0430d46198d82186230ac6c10c29184e36086128a7f1b0c29f453b8d8614ea110c0630441029e04780a684a3024c128418581220612203c065080d115e04a8456880b0194202440d80ca1032113c063044d088e0318222828b01840a2414180c2050209ec0610279115604a845484ab024c12a46ef8d7e1bba1a9c6c506a5150636185408a7b1b0c29e48458d86433a1acc6c506b10d5e362835686ab1b141aa46f18d7e1bc2129c09304a5078603481e08f83218c3e0476590c61d92419c863106520b643988448eeb21cc3ba472390b61c8a409c85b10251e0642d87808fd321ac9c7471b90d61c6a3f3c7e90fcd1f3e3f487ce8f771fa43dd47a58fd21e923bec7e90ef920ae416882a903b20b440e4807905a201a3bdc82d0ef5210e42a884890832154420480590aa201241ac855106919f643f867c901f21fc42147db8fb6203a3f7c7db0fdd20964128852902b214440a471f90da1c7a3f6c86d0fd91dfe436877e8d9b21ec366484f90f21b32422c8710d99208e43b86cc8e4f21d4366467d90ae19f200ac72700291c8e39180148e3f1c7c00a471b8e360052410c34f033e0a8c1bb4803856e0972398c0630e611ffe08b8061241d1ff607d804924051fee035921485ab019c16a47f5835a4a5a3f8c69d0d751f6636391a08faf015c8a647d580b643f205bc097016d02ce04b80b2845b01ac1164461813a1182232c09d08c908d60358234846301ac118422f80d608ba119c06b0465097604d825c84af026c12b42598136096212dc09b04b51c1636387048e071b1c38146ff8d8e1bfa37ec6c70df91c063638700883701b420d415180d20542042c0670109022e033808a8163025c05840af812e02ba05ac0970169021e0338086831302640c447af8892050a3d1c003251d1e6e0b393388f2b013487f4793820e492a3c5c06b217d1e1e0018d508f07000c6a74771800635323b7c0031a951dae0018d488ed3000c6a3475f800635023a8c0031a7d1d3e0018d3c8e77000c69d472d800634d2390c0031a6518ee0018d3886d3000c6a2413f8e161b8a066c13f019a0da22b0c79304a10da67eb87551ec20da40c68f2286d31d440b59086852f01a402482d4819b04fc14b8561019a3f2c788863b20da04b603481ab02d60542066c0cd1f863c1c3aa810f831a3d3a066c75503560a740348093019a3cdc7db8e751dce00e403181df01ea08ec13182510f2e1e5442d886d0e761e1c3d4872b238a0b440a9812d06d205440178720819b024c3aa81ab053a01a41a7875903be09543cb885b019a05440a9816b0e59033614e8093069e077c12a879510da1d3c3cb885b0f0e1cec3918063033e00bc087875d01ea08ec066925d095217043af818d0072005403e8403083a106c794475f8b8212a476a8037002a01f4201841d08363da23aece63031a395a3acceff0eaf06347a34755835601a40b191d08ac304fc2b0906d0e4b01a40d5816b0e49158609f85610ea21d4e0b590628ea306ac034815100361c723a6c7b70e6b21543d1456181260a7414b813f0ac2077c394815302d6058c396885b0f2e09541a78fce8e5b1cec7568f5d0e5703d492b4729835601a4392c15100361ba224bc4970b0d1c860ef806301261e5c3ca885b10da1c8c39d87870e9e005403e925d019a0ffc20e85c10952106c7ec471d81fa025c05880af03961b9c31a86eb86b60a32374c0fd012e02c405781cd039618d438c85532275158614b813f1d1e3edc2b0864182d640f22b0c1ab01fa01a40a8864103561582320c01b0c8208f43744641803603d407e864103b61ba67f486e781fa025c05880af039a072c31a82870e32434a320c01b069e024c14e809704aa1e5443680af0f521e0a31dc11d031a3d5a14bc297027d184631a828c8c1b098c78d429780d206ac0b482968b9f09443ca886d0f520b442b0c3970395131613182611de505b681e804900d205b209fc13f098a411c8398fd70a62419a0c1c0fb030514c62988f230ac2405402685c9a21a421a2b0c29b0122077c13182510f2a21b43d480f1046e0b4a298c06700924a4484344c58a623f2c819905f1f2602440cf834f022e018c15381df06161312298c29d0a62170c2e48fc31f22067c08b830b0b9a3fd402685608b9b018c0ec823726e1172614e809303be17147c18edd069e09543ca886d0f523e5413180f1081205d47c4823705a20e5c1a145c58616077c0498063053a1394773826304a21e5c42d8787238a08dc299c533009a3ec2272c30b0346077c0498063053a0d3c27245c380ce3edc77f818d1e8e040c02593088a630f0c29885628acb18d424e45638092158688690628a6314c429a455f809203ec03392228a6b0124299c06725223f3a298c1df01260a741a782550f2e216c3ae804901f6019c911852f0a5a3e52297c19f00c60c2c98a43c387863eda274c06123bd0f0e02480fb00ce488c7c6811700c2) (ReplayFast.packedGroup 6 0x13943cb4d43851e00d42af8ead1a8303f40d681531a7f0e9c0e54d3d871a0e2c3518d39857e1bf269bc2210c830c141a1456184a215843cb83972582088418283431d590a3e01a828f01e2190469b8e56880f0ef42034d3781e21fd478d4641851e03b43ab80350c8234e40298d371a77097c0574d37806a1d5c3208d3901f23b1405d80ed03be0a641288797247a256475644978162125c0e849598ede06b41d3871d1cc6044c69b8d0512b2161c0e94d398ede06b40ef82991d0209841288797258208841828d391cc61c747564d3985323a0413082510f2e48f405d81131d5a34d469bc16b255e39ba69ac3a70685190601a81ad01f203b40248641226605bc05887f5039a13cc84d4641830619043ab4d338d461bf2320c1df053209443cb923d01761ff40b481751eba3e5408992ae851f1d5c01a8641051d309e08e8150851f077c14c828f1cae098c1288797247a4b0411083050eba1d54737860d833a045c957428f865e270c204860d02d23c6c13181df05320a3a306c409020606b40ef809303960e5c30685609387077c2628cea851f09443cb923d184d0a2e14786df051519063ab80350c82077c04981ad01fa229412f8561072e072c0b781711d591ade0ef829904c2270a320c7570d6e1902682c05301fa0a1c057464181fa341412f82610c823a02682c1df19d70a644e146b783061ada648d1250b61312e39891a70ffd30ce15f80ea8d6f1d5c0ef829904a21e5c91e852d0d6d30b67cd8fa121da3e7235bc0491eba044c16a86b71f29309e7ae8f950f57044c35bc19d255d0c7e21a887485a321ac3eb85b70d160c7c35b8346800b0a6404982d10ac21eac00292a100f12f562189054979f076c01d8ad384a24f9403c47a789d209423abc299006a1e9c77f826301e22b4c747903d179e05c43ab4bcf874e3bfc01b805f035a024c3ac879b1f1a0d0c0ce830520aa05643ff875b225e1d1439e8467014e01ec26b81cb0216414a569c32f0ead270e920825092cf1b343f3839a8f4f00d40d689670f4e270c7a3903d15a63fa402983051bb20c7418f83170a5a3e34747815501ea00e43ff912f0e7a01ec20e9055085e10c48249053138216ec24983f895a708f481e852d1d1d270e6ec871d207927061e6868a936706843f44967806a37640b68e8f0f4e08f47f486b92079256602989588d730e9c02980fd035a02bc05881d105120a1c2a986e30d720d124acc2890c5a02ca3d3c7a72079255e38391048f4f05b474780f5006a06b46ec87a71e8e1c760b8871c8f4f25140b587a71f1925161d380fd11b706b40e548cd8e161a8c2b486fc8f4f00e4089819d02aa1e2603c85cd8e6e486c95741d98f7a1ec20b6c52d207903363c08796806b003c066816d006a07647e5905f1e2241cc0ef818d1eae0a8c1a78305033e09543cc934906ee0e5c3cb92c104420cbc16c8ea102e208e4801931b066f1a7c02b87d726690cbe081816f0096480a0ecc16d065e076411b823b1fea418c2048e9883b3003c066816d065e3f0c01a8f07066e076483144138216140a0ecc1d9082603c490287a7053649b20ecc29b060a08840ec84139fea06342988f4e866f419c0cf830505a63e4408b83371d3208ec18280f10536067c08b833708263a622e2c789225e051219bc29b081217347fa432f82da0a6c01a800f019a0c140ef8337065e3b9c13182510f2e4b04110823704763ec47e784091ce90cbe0ef829b065e1e5c3cc92c12692088411b823b0b8a3ad480a804d05a9171611d823710420e5c88c8e8105b21d74298c11d22350cde0b681df053600d400780cd060a0b4c19b8fd71dce3e0c13185c504a239d43cb823b09cb4b04398433783be0a6c1978797247a4b04110823b066e14c475a4337847608dc0cf8337078639ba19bc40909ca3e22197c25504a20d3c1318f22806b05b400780cd065e00d419b4753823a1ba60b38138866f3a84182905f03be41cc1518fcb069e09543cb92c1044208e4801805320da003c19b81ab02d61ba219bc19f20be0d3c15181df04aa1e5c91e83c31f2500d6197816d001e033419b8fc3006a3a62228c101015d00d607a823b053611443a9829b047603d422881ab060a003c01a81d91fea21fe02986e6806b06ac38e8f4f04760a6c110824b0e7e00d443dc15b20d51c76028871c806b03d411d8079006a1c72228d067033e0c147c8872f02a605547a7845105f221e63558338866f05b4197800f066e03323e9c25524f61f4a19bc1df05360c1419b8eb504761cc43c2824b24f61cfc128825f114a3d8439587a982b642aa19bc305001e0cdc0d587a9046e08ec74082d900a605ac38e47a981fa077c14d87310f0a49ec12a8251069e097c1308fb10c83014c057433783be0a6c19b823b1cea39bc1a7819f022e170e12a845b8f2e114e91e8144866f077c14d87310f0a092c93d825504a20d3c12f8e751f06229407a81a3249a055479b432f8092003c066910d05aa0b4e1978683066d05b600780cd060a3edc823902d20660d3c151819f02da3bfc3ac826301e2094c3cb927b247a1ea481e85c31d1e0f0c7c6811d22363fa411e82d28787045c0a2416da08e40b4819800f019a0c140b68e8f1f6e114c7c686411f6e114c7c681ab033e0d3c07e82a30396116c1cb879926920dda0b6d047206605b41e1444d834e)))) (q (q (ReplayFast.packedGroup 6 0x67c816834f054605b474787a71dfe03bc01b805f01223764002818d1e8e04243e8807b083a076c7f486b9128a0ba412f828104fa094c93d934326561d24254830f08d2135c82985870a05251600283b320791ae60849047033e0d3c151805f01ca0acc82c86b912b2072c0e8817102c6415416b843106f6414c376858920ad1ae6823819f054602449a4894508cd076e077805f03b6099c12a927b26864cac3a4830f09ae1ae23e8c109031a3d1c823819f069e0a8c077805f01221cdc96787d10fd2094c12f894512b20ba24e1c58903a125661cb83b310420c143aa82d6928b12a408480e50566416425884bd20a6415c2c490e92256074443fc70d0dfd1e9e0b68e8f000a4c1c7f4903d205a076c07f8fb7076619a482980f710fe411c158828905d23e3432d825f033a045c82c82a50f4d21fe9838fe903b60a8c1a782550f2e4a849838fe9007601ec3348bd520a51d660dd838a87f71554371416d9f6e05b41fd46b98cd2414a1fdc32f0eb1075e0dd81d6819b076c12880cd041100d61de8404800b001401a906c865b170420d4035800a00d483142d1865a0c9c34541d7857e445a01ac00503ae3f3a002c035000a0fec8198fcb1e221fd475080ef006e06347ab879b1f26067416886b902b241fa168c1711bfa08e4168900290f70bbc1a947898f363b523abc5550a110fee1fd8005006a1d5c7e18ee703be098c07887f51cea08ec675475787f6001401a81d71e0e1fd474c875708163e443cd887b1e9d1d5e3fa8e9904760e9c07887571f220c740b583428eaf00dc03c8737243618321fdcfb70eae40b2002c0350a5a1dbc002903307f63a8238ec2fd232a1f7c1cc46b9822e1e222e6c25f0f4d11b6890821487f73f2c048905f035a03f41d382890e3a3e4c7ab819d02aa00e41fd85cd047211b48014015a25e00522e6c091033a0fec08b86b90b9a01fa35cc87f00aa1ae243fc0fd0162124c35cd07f085e41d2332c4c10a05197e332865f0dc50fee07e82a100c6025c83e80f707f601ec39b87e90d7212b4036907a87f741f4218907e800b14b43b78035000a40b474c83fb0e3a3d3a42dc5cd26cd1c760d6871c87f73f0c08982891f2206740aa83fa85130e9c07e81ad25f50a1e14482870dc51ffe080849501611f56952886e800b03f4002473f842e158601883f8800b1f5429687ff0ac2054c3ea852d000a39d44e181711f621cfc0298d3a8fff08ec0eb8e748ac3158401a47d58eae3eda35cc4af0d7206ec84046b9895212c407582bf2105102625484af095a12c47648ebf1d9606ec0368c3285b305cc901428f9a720e2a0ebc757006a00140eb823b03be0a64204832f05b20e9c14781710f360d0c1288e6f060a1e5c229c19d022e114a204c4090d6f3c6c262c18d1eb910263fa875c851f098c26284091cad075e0d680fd051e0e9c0eb815303950a3e07e823703be018c14c809305b24034024832f05aa021c3c987d51eba3e5421e909b211a044c0ce909301f2011c8f641d781fa06b411d823703be0e9c0eb828f059705c40e541d7874e03f40d6829901760b2c07c82510f2e48f40eb81751d022564762428f874e08ec11b894502ea05ac7408e631cde044c1478ec501fa06b43b7846d9a0a014c24b428f833a08dc11d8e810ede0e9c0d680630532024c1478ecb057e1ae418287ff225e0e4423386fb095e3b22147c0630532024c25891e0800b00141478757006a11b406a810b01ea077c42d86b710fe3c6a35bcd3501ea077c14c83a70f3621fc0d6806301263cac76e819d07220e2c182873104964c0425784b10d6e3cba69ac1df1a6a350676a815b1e5934d607a887f84c633aa42dc0f503be0a6443f885a95a701e401b8f1a90ff06b407a8299074e088439b8079010200dc79584311e5908860ef92050442173e182838a88db001414780f50eae077c14c803508da173c0a9817110b73c6c320c263006e2b4a2e7c1ad03be173c3208f1b0f363b74395c1591e5919060ef81ad0b9e3c6c1d3879b1dba190462546b78df63cc2236c005051e1d5c39581530d6e054c0b5873f04c63b542368edc8e7f077c14c885b04a217043cb92a11a851cae01a81ad000a0a3c3ab81df0b9e3b5443f83050e62092c39f872b1e36055418e8edc90ff1d5c0ef828f006a06b42e780051a6a3c6a2e7c0f50532024c13185ce8d6f077c14c8f1b1eba098c39593e504a100161478757006a00146a08153035a03d400186b710fe40326a5d121042d351e950807c9a7f05647b94d37899e1b9e1e4841a800b06b407a81df05321b9c69b80531a0a34fc6a388a504be001412883970f2e4a840408d4981fa000c84e84970862426a6a3c6e71a7e34dc02980fd03be0a647ae8d470e5534fe69b805301fa03d40ef829902e235243c2824b24f61cfc128872b010234fc12f8f73086202cc2498f709a9303f40ef829924ee17046a18d478e6e4b3c69d82509a8703d439580811a7e3dcc21884291ee243b47b44d37938640344e1817102d63ce42368f888dcf06b43738d369a7f03d43958079007a3d8a373c05300061b9a69bc945201a270e07a829904c22f3a2b0c1ad1a7d0a3e3ab8035051e350c0a9856101e2395c78d81df05320e9c20484c504a21e5c9608d368ac3054c0ef82990126270c72b82630ac1270e0a9810313863516026920289cb) (q (ReplayFast.packedGroup 6 0xe412987891db9094e1d282b1261a0a247c4417b8542077c031817b06ea08e41298109080112a621a841a88030ac4049840126024d0c128825f07520ba2200c6690cb6426c25890a084a704241d282b10006024c174825f04a21e5c93d934325424cac3a484a9080200dc187807b08d2135c0c6841d074a06b40e581711e723dc413e8252880319a432d8f2b09623cc21bac17b06ea0ac415083a9035a0ff6110873715a50dd60ef82a10802094412f82b1074a223417480d304420e2c39b830500f2312c01b8edc866f01a40db80ea82f70ac415083a9035a0cdc39b8221047205ea19bc3a905624d9c0bd4325a60e40320bdc0ff0542077c0498063261a0ba412f86690cb609448118bd5204904f616a81db0542077c002817b1fae1cbc09e819b034e068c7ef8f8302120cdc39b92cf04aa09441b2837106ea097c7e78667076605ac1748a2f14be0acc19286fe866f0424773803700f63f3c1d9816b065a16240e9413d85aa05ec00281db0e5e04f2196cfdb08623f7209ecfd710b63f3c11c8fb11dce00dc150809300c60cb409e807b0e6e1fa4334865b1fb612c47f0432d87660cda09ecfcf02123b9c01b8f370d72107415081df0126018c1858111027a1d6c3b0912f0e3e092c23383bb07fa089c254832d1fb1216e77380370542077c200940300f209547c18737240a1cc41b08fcf076605ac503472f9fae218c42d8c2d0e6e4d9c3974c2d8542077c90292cf0e620dc412a48639fae216c15094031f060a840498063260e3ec49b387370fd2218c5e7c6691fb5218e25684af1fb2144c7ef485b84721cbe9838fb08d73100c7c145c98d461c2c2b4870082f70014084817a860f10c403d87410fb6139a0bdc2d503b605ec11c8005060e172480a90871e460ecc0c68f61066f05c498d8337068517260ed82a103be0d3c12a8797247a14bc3cc934925824a8400282d502f608e418386b912b2172438dcf951dba05c401b834300f60c147d18227086210a421785c118591ae635c86b7080706ac20146b99dba10260c68f34860f1ae415081df069e09543cb923d0a5e102418346e783720542204c1ab260e4034201c3b325f50c1e9838f8882f70b540ed82a103be0014183819f08063c8c01b817a8807067c15081df081222947b0803902f701e439b92cf02f60952183c00503b60b5418382a103be100c2008255069e3c8c01b80790e6e48143988305031a1d547b044018542024c031879724f64a84960932b00f2020493b84a9007a00dc20e84010b823c9c3738f28880700140ed82d5060e1cbc1508409012e01a415081df0126018c0d588a51ec2044c01c80790e6e48143f4871b24ee12a420180eb214e0acc8578513097a42b2397c2a103be024c031834f04aa1e5c93d930725424b04995936700f2020493b84a9007a107420085c120321b9c80e43078542077c1838f99069e09543cb92a126ce01e47c4803710c51ae69839014860f0a8435c872f0616421c08b885b202a0c1418393071e4606347b084c582e20d0a183c397098a3e6418383b30581218e9838edc898b0a84397830b0766421a204c25f04fe2f3c80a42d583b6001416a8409098a39d232ec4bd095e3f8432e8fda85b3041416c44c58fea3f3a204c109098a102473788631d592f5693d84b12655218e0db83a525f5102675684090a670e940d682cb0eb910261d2819d05620a840ef809300c6102424bc863265510260d680970ede0ac4254840901d63b1400b8497050602ba262c5330fea0cbc2624945831a072c0b78f5c911b06dc15883a5063a0e2a16cc04b05b114ce29982971e3605a4886801b239914ce0d682b10fea3e5415081df00c606742998f1a90c70ba493d825f04a114ce0338093012e4b54075825f09524b4a16ac0050212076c00282d51fae39d429a8ee70a663e0c88c87d187663f3a299c30b034614cc1978f368a670a840ef8111027a1d6c93d825104ce14ca16ac1db000a13a416a47a78a8a1c9a274c09f0542077c0c684e91d6a1d741a782550f2e1e6491e93490a5e256473785c98356058c0e544e989d23d8402585c889d30a840ef834f04aa1e5c3cc923d269214bc2749119076625647ae44e9865e3cd20c1c4e903060942186c06702e6218a16ac30d03b60a840ef809300c60b5475a8e57069e067c04b82550f2e49ec91e932b0a5e12a473783c780d20f1a16ac1db0542077c049806300ce0b54791834f033e09543cb927b247a4cac29784a91dba06ac0b4888d01d50b5615081df0126018c96a804904be09443cb927b247a0b5488c910d210e14bc7ca42d58092025c03387fd05aa06f407584a926561ae60cf819d1f310c3618681da89e748f4297430d800a0acc07282a103be024c03187d103a21ae42c4830d1d6a3b2c764834f033e12f408c430d800a0acc07281d10b1244642798f231e623cbc76e84bd061913ce024808709e602c235cc0e50396074400282b3012625143d38bd51d6a1ae47654bd58aee0acc96a804904be0a1404380b104a2107423485530f3a12743ed843709c212c425690b8928b42a4762834f223205d416982d7174d1f4616d83b31e364b5475647a781263c8c79886b9869e067c258811883b700147db87a71dfe076c0c68f4702120ea40d681cb02e240f2331c0e90a05094e08485030cc6161a0edcfb7208e) (ReplayFast.packedGroup 6 0x3cc0c18fda821f001405e80ed0806043c05e80bb01da046403f8153000a0ecc0b6832f1cde236c08b82ca82db05b479a818d04a905b60a9816d04421d720b6c09f0a5a116410d410f821e02f408c827d0009043e05e811900fe00140878ead0abe0b02087c16d01e602ec0a9821b04aa044c08781ad03b60b2e15081df1d6a0d3c18585c284fb09f412942c1a13603cc78d427d817603b415081df05b20ecc7378ec5022e03cc72b88a50596097c75a82510616116a12ace6f0a5a3b7210dce630a5a3b52087c0ed02a64db205ec11900fe054c00280bd0fa20ddc08480e5035a06ac0d78fd71f063f7c32e82a103be018c04981a3092d02f60028669000a01fc08c810f058204240a9827d017905162d2868a817b054c18681090542077c031809306ee03940cd81ab035e02f4854821b215902f615081df00c60d3c05e82550f2e48f4204811706160512186c2a103be0ecc1869086859b04244528051050a02c42aa83b6858304240a982cd089a06ac16083a903950b06166844d035604240018153210e072c16086b6859b04240a983b311b60b3226bc4d71a7e3cd2166c3b30212054c0e5819b035606bc16684d782aa056c7d142cd8542077c03180931ec23cd41668f74889b11347ca43778212072a160c1df05420d3c12a87992692067c1cb8377060a1ca4160444d82aa3d72204cfa1095e3e92196c0e50395043e08c82a103be01fc0a980050212043c204832f1cea0cb40e582a103be018c049819b035a06ac0d78eb51cde3b24166c34f022e0c2c22682cc881310247318ead0212100c737845982ae3b1a204c40902a608847e7440982a608843fe86b6844304241d981cf09fa022a087c0050212046415081df00c601fc0a98221065e39d4762810f03960cb61d48eb5061b0d3c3e9895885af15a42c74221800a046403f82211d5a001403f811904423f3c002807f02320884151c55f0d6d09f61d488da8443054c11081db1ce908861d9816d0212077c031815303b6043c0e5421b895e125a087c19b035a06bc75a810f1d91076e084852d04360ecc0e581cf01ca06bc17487150c5e0a4c370858e82db3b147ed8f71213614b40c68f2a827b0f443454119a07a001403f816d1d1e042420184591f19043e25780bd81260a8c1a7811880ff0014087807f017a3a6407b866920d102f603f810f017a3c1c0799069027a1114899413d80fe3f0c13e80bd8ac601fe0878005027a03dc5e7810f027a03bc07b800500fe19a4795407f821e04f407b80bd01da076c002830d065a0b5c1588051075206b445282cb04420a0c13f900d0e6e00ec6a4807e865b08e4452827f0cd2408a16bc30d021e04f407b800303b602f400281df114a097c142828304a21e5c91e92c10e620c143aa832d08020b5c8434401876605c41fec587039d0cb6854852f1f410c36087813d01ee076c002830d065a08e433484d6865b03dc07683fd213601bc0d683a90562025c07681cb03a2162c2c68177066e13ac05a828505060cb21fec09707fa0ac40d683a903a213c446780ea87fb0a240d683a905623e842e78c4a861b043c09e81db061a00121dbc3b707621b8a1bac1df069e1c9412a830509c90c3607680bd01ee19a418643258982106a186c1df21520d3c12a8797247a14bc7d08403213504f6087813d1cea03b429a8ee701e63f6c7e7818382ea1114045413d821e03b40ed8005027a0c940c1832f0a663ab20c1c32503063ab407683a50595060e07681e1017a02ec18681df1f2a045c0c1432d9c161b8a192c3250eba1fd40d683a901da251478d4325817602f407683251cc63ab41d481130562077c1448e6f0b9a0ba2192c0ed00ce025c15881ad01d60ea402481d125aa02c42a9828509d643f424e4253865e3ab209ec1db021e02f4076800509d2094c09e8f1b052e3ab209ec1df027a0c92129c1df08060c942968f2304a63b72192c1df1d6a39bc129c34f0a5e2b8c12a417b89ca095209ecf1b25aa097c1288797210e13cc7ca410f83b6001409e8253021e05ec83142d58c961bf20bdc2d5074a0ac40bd82391fea4c34783818d1f8505ee0bd82d59e9e0e9408482cb835a0b2a0bdcfc302f63f0c16a82891f210b5601c80790e6e486c3d5410f827a418c09e8fc303b6094c00282d504723fd49838f07021e0c941d9817126361f5c1a1869f0671043e7fa93071e0e043c7e142d59f86419c0cf82a728063e4416a8f07064b06347a7816702120ecc0d581ca85ab419c1538fc3033e500c7c880ff08050a060c6832f1e9d09f60bd8f4e84a704f40028e9920c63f0c16c8f4f0a5a05ee0c68f06827b076c00281df05420b5409e82b102f6094c7e783a51dce00dc08482e90cd2097c196825127ca01ea129c17b0562094c11c8fb11f9e0e94986425382f63f3c15882a1074a4c347d8936704a61cdc0cd822084a70ac4150809300c64d9c39b87e9044219740dd8fde82f70ac4001817b033606841ba823904a6403484f810907520ba413e82810cce1b8c2c281d084a70e940bd819d06ea08e412982b102120ba412f840303be0a84128879725824a8476e871b0811094e129832486eb10041ba817b03360ac415083a907f910061ba817b08020c9226bd307204510060cd82b105424d9c39b83a904410dd60bd819d03360ac415083a504421cdc9b38079006e))) (q (q (ReplayFast.packedGroup 6 0x1a8c11a86fe9adb1b143ea8358846b18dc49982f501b6025c04d80290fb208d44f989f90b3235b46b788fd06b635ce31782909adf188c12483590c2a210c3e54d6d8136026417188d31ada087c7d94d6d91fa357612489f89a7724cc1b98a0093fb0d043f84973937e24646a883610fe20d044b94935904620d42d54901926a34e406c80271aba34ec1af85430db205446b782ef1ae635b46bb8d7506e624044fe809b013205ac7dd4d77830235aa6bac6c511b2355436687cf06b227f612489fc9adb0d7c6b64d7382d60caa6b7cd3901b234ec1af80cf1217242c2e481d0930b210c30a49359a76357469c8d611ade242e4c2893506ce242a4c2c36106e626126b7c0971aba1b74370809b052234ec1af86d91adb1a8c32d86fe93fb24bc1b989fc9ad7271c1b989189ad3166c3454d67803200a410a4d65881618526b1c7330d61358637086dd012e026c98f4d3b9a72357469d8d60937706044dd4d6185de150c09d86c5105a1b343df87cf06aa06046b089189a831b144164d3b9a7235746a086e10dba04ec04b809b1a760bd43498d6305220c4c3df91950d660bf41aa8353030209a44744d639a820ea40964d3b8dc21b7404b809b1aaa4c7c46c412d8eaa009c0968097013234ea6b0c6930625312e3628c4a9a83357469c8d411216150c36289670dc21b7404b809b1aaa23641488293058607e41cc87df1abf46549754d419a72350434982f51ab304ec6ac4d5d8eaa14226a0cd39123204ec6a089729ab7036406781d09a870d7c6a147338e6621a26acc18106aa457c3e44d558c4624ba6a9c2ef22e535461b0897306e61c344e34d4f806e01ec98b830e9a87026c04c8fd320ca0d3c8444d418d260bd41b091809a7f15243664d399a8234fc06c802702a235344b289070d26025c04c81c70eaa253469c854d1a85353634e8d498e261aea6a1c521127a142c1f4894907da250c36189510c4a484a6a0c02701b205ac0a84d3f9276241c06c80db0716033c04b80990eaa07442e4896b06d634ee7e68f15031a3d6a69ccf5f1fa6063478f4d35856a07b41174d05855e2f52675c14b0a0e146c28e84cd0951312e311824910de4a941a94c3383e607d43454c2d81260a649804bd583ca08ba254c3c909512f3e08483b305d12b8e0848ad3835a03aa52fc109035e03aa517d091085a428a503c04d0109205e40b885c93eb435c35849a580d226924f8c5950b61277e1ed844f216927368de90c48307060c20249c39ea2183c7bd49b586861aea4d2c06d0a31264e26786fc92b314dc22a49538c1e115a4a2c2b10715236e415884e919f026c15b80ea90c70aec116485b81aa0e2a3fcc06123c11fd602d87d78b7608523e9c05b00651f462b4838c8f571684354868a8f5316fc3188633016d158e07480d7045e007404344c7898e158a3cfc1b3056e0e2a059c0ff01651e6e8ad87e08f330ac41ca4797843e40da3c4c5930b591d762c9911c8803154437143758aa2141a151c375054610021bac7cd06e90a8e2a789a511e60a8a2b1c3cf08350a8e151812b06ea1f242b189528e9320cc42345cd8c561b8a23fc2ed0f760bf2151c9930b9a27c415189f50122025404789b50a12150c2aa8551134a273426d852f1036201423f86250bf2277a398c5590a8a15f2166c61f05991cbe33c85aa8e570d9c1ab472987e21432392c14b0e371aac28f47058d560cca35cc3ed0a151ade38c858e8cbb0bb41b583128c83208c42186188b9f203c3cf45cd854627d434786b110be1acc1ba45c387e216fa08fc11f145516363e48563a2b645022afc6ab02960cca29ac67b05fd14ce355814b0a3514be2ac853e8a5b19ec1ac44f38e2e1b8a151c7090545139627282fe89d3167c2ce803289cb19cc35742a3854626d21bac09101260dd226bc2dd28590a8e151881f0efa024404784978a920652204c64d01d50a8e15189cd0ad21544204858e88b74bdc1cd44098546273427b89a50a9e10244da44598e6a1f2a226c6a30e01102e421882288130a8c4e685510122025429f85570d46145c2c790ed0a0d1006047877b01220652151c95308021b2c048809305de0a8c1ac92a50ee510062a6840088071b3433686ae88030244049895307fb1b1443782ef254a0d621bac953061b0bbc1ac42d983ce095a166c09501260a22165d1bd0d5d0b062a682a38122023c0ca42898b2a1862142c2b725cd092e35187048447018c3fc9267049649ac00582228507025ca0a42818036083a13ece270ba1095602a80b084a7388ca0e83cb2211088602b82148437042c4e141dba4361d0a0c1c37900f505ee02480b082db18d425241198d461bfa08bc105021f013c87e40bd82ce054203fc0f504760a840ef864080e303cc0218477014d0016002807f00e2418c08480bd08063e4205ec0bd08163a6205ecfc320c614b41408f0680e301fc0028119017a043c03880f701de045c0b6800302a605ec78d82cd114a0a1414183fc82f705b47ae815b213905b6001816d1dce060c79b815b1fb905b600182a103be05b40c1872b1dba1e6c3aa8f23060a0d3c0bd4183914a0a14141840082db135c6a0800305420a241ba87a91ec1045e795909b0006045c7d081592179045e7ed82a105120dd4854410f822e043c1294117821e3f3c087807f05463ab2087c0bd021e03b473a852d1dce) (ReplayFast.packedGroup 6 0x2946ae809701363c0a18fc3b505ea028c18f89d713f226fc2a288fd0c4609244df81811ad923b61af87d98d421f62474c35f0dfd23661b98c4a915f09b478148ab83023eea1dac0a312660c7e11a8d4c84d7236c2be40a3846a0c7c051826a86e3154c6b0426b9232060404d809906e23eea051c12d046a0c7c051826b135e15441da86291ac234e21dac551076a35844f643b58d8a1b343dd9141038e0ed2135c0db012e026c01480990a92060417a86c51f763b947c0826b0d9a1f3c1aa830b045a3ed2305c5690d46146a279c6cd0f760814975436f8c5234e2051c31f0d8a026c04c854d01463554366877d123206041b78fc706e30924497436f8a9a148448788f3122e0466052819481470c7c11a812d0a9a1b1405186270d9a1f3c17a811913760d546a185210c150466362862710de203c17a82490b2a312c6b6861506be060431b8d6b1aa20462051c6930a9a1b1404e8097011a026c04c84f3109e20b4415885f21c61abc290860b05ea15341248c4b1f763e3c781906306e20dbc05191e3095612d42bf460b812e02644ca89bb11e6182c77244f3813a025c30e86290c4634e44f2855507e212921cfc82d10be1ad218fc23501b600a4474822d1156236409680db01b2027404d809903023eec7e78f811f6a087c18588f51f9a0e543228fd50c1e23ea11acd3b063e08d41cf88af10da236406d8029045a2f3c6bf83af11561b1404e80190052026427988ed0e321b8c47481811ac218ac47388fb0426113c7db8fb1046e3f2a6b0c62d1ac113ce2a68d830c3a13ca6c1c693242535fe34986c50a8615544738d73242535e642f86b09aef0bfc6bac7bb10d21aba5e7c0db10da2f3a6b9c62111f535be8ad82fe93db153c2a4899e93c3025c00c809b00520854149491f812e026c148828b0c66359a485c5ad118b20d43db48af873e237c436c35b012e026c1718d7287670bb409882fe873f0c7c11a8d3b025a036c01483b3120e08b4436839f129a15348bc885f105a2266360895c849b1a9c126486d8c4625721cfc7191166097c04b8019005215444a488990dc60e7c1d6820f03fa21b46ba8d611286029476c830b1dd12266459825f013a025c00c80290c5618b44ae89510426250c0ff80a5089e3bca446c5510a111f5625b86428c1702944d443b5826222621d9c12d111a0ed4305801907660e9c8868d7f03022312305c02904be006410787d501b600a4116825f019e006404d8fe3115e3fbc11d860b1ced22be06d8bce8fab036c014822d04be026c3ea88af1d0e08f45e79028915f036c04d8bcf1b091f5600c910c8c1717ec04343b5911a0ed409680db005208b412f801904261f54305890b1249182e12f80290032084c06d822d0c1622bc485cd6f10db026c1d3890a8c17189c04d809d0dba1b6406d8029045a033c00c809903fe3eac7fa8fe31ff226ec30585ad10721e9413982c3047639dc883866a8fab097c0148019042622341da812d063e08d406d80d9013618dc3ea891f13c221b41ca89ed03fe3fca4f0c25f00520064109809b13c207fc1d38ff293c3249434982f506a61f243e08311043e19144f0491f84be00a400c821306be35bc00c865b221a360a3eac25f0052006410980db045a1b1404d88af11960bd431387d506a60d7c6b7890a8fab150c3ea48c186e621b2446c0db04be2f3c12f8097003200a41d3888d069e247c1078d74911b097c00c80291af10ed6096831f04be34ec00c83b3074e44344608d7f1aee0ed44464d7f81b600a4116809b01323dfc7d98fb91f7a39c41858d7e918323046c3c1c7068d361611c82371d29360e06d8029045a026c7f18fef121639dc6bfc23b115d247e13382611e1d0ed61d783b50dc60064014862b042523061d783b5074e036c014822d123e35fc460491f8d8a22bc48f8d550a9a07f46c0d12325d5230612f80190052083c04b809b121635bc37186311182029477d8edb06163c126bfc249137535f63578d7b9abe217a6bccd77041e22326bbc0970132099c1308ee29aeb3bbc1318ffc9adf07f410288ca918307f44604d61813a025c27b84a29ab316542d64d3b81b6036404e86c7072a003a69cc623135125ce227861292173fcc7c2830b1fc50c7e014802705f60d040968027003204e406e802b0a121a74285851d0da60c7a11ac12d12ca25cc11a4901889e1862446c0970136026476f8fab04c63eb211ac88d046a234c0fe8858911b08d449980db00520264480822d11a607f4446490184be0064014820e846b24cc06d8019005223f41ad823506e6280411688d3120208543198d612279240604b809b01320a4c31989e9040622367d4830b1ef908d61ad80970136234c42c81f904060a4c31989e8825b036404b80270136054469c8901046a242c0968d3b111a0d0446989bf030221640fc81fd051623f269dc90b01b6036469c8901046a04b41ca870d0d46353449989bf05ea15240c083550f9a207469d86710d3214f44f985570c8a1bf269dcd39046a24044858d4d12660bd46ac89be862704ec1894079806e01e24fec70d0e01242e11a89011a72009c06c815101b60e2c0b58713121525ce0c089be921702644df81811f991c4e38787f0846b34e406c80cf06be242c4808d39046a1c4c3868d3a846b34e406c802702a224044b9818106be27f449983731402)) (q (ReplayFast.packedGroup 6 0x38c68ae83029c5f1a6c3804e218d7e1a3c1654d4781ee351a241c54f0905361607b8d849bbb01046ee4ae385622b8a297c5450a5d36d62a2911088ab12ac22a49f18c3e27c26a4c3411a91178e35185e29b570dac4244da1820202c210dc1af0435112e07d844a861f03bc18740038006447a6cfc091012a36b48a58dab012636849928d9f27be36d4342867f1c4138563868e149bf317646fc4e2d8e221fc26b9c6291ae522663628898922f1c2448b49fd809227f2715c3411a991ffe02887fe9c531c1c7534e278122024c1864e2589a20ae40754e218b9617ac1514e1fa2ba0bfa70ec20504e9386e09583029c3321843584e17840622a2443c8870ea938561c08d429c2707fc31387889c230abc1194e0d805a006c10a4183a7da0004006818290ff1a8c43f4e0b83ca08c2704c1010169381e26881bb0df615d2702c70b0e0105ee07d817a842716ec0f382129c072a6c03b8b22823f06d408f4e0181e612c408d4dff8a92466a6fec68b138237ee2d180329bc71c5c3354455877e11ac22a4d5d8bb635726d4cda90476378a18cc01f027102f608e8319017937e6340868503de0abc1174df780aa02ba269c42b08ee010c25683bd09a635b26fac04f088602126f9c1cd120e072a48cc6910b26246435847818e8e1e0410448db91b616026f8c20f0b7d30b69889343185901fe03f80e29bdf1c24371407f80fe37b6095888c9bd7054c06f80d1039537a608892ae9bcf06949574de5892a197a6f1c2392001378631182ca9bbf15542874ddd84da029a6e3c7bb060526964d28eab085e422a4d2c42908423aa203fc07f0aae26926c4c427214518fe218909480ff377c31f8429084e01fc6ee8dc72145246e31382050606222646285b28c7f01fc6ef806d00d2008c48d8d891bc210bc21890b1212a3e7c31f8159203e05c44444de180da371c84b491b923601fc2c48de099d71aac6754de180da371c84c4ddf80fe37746e38dde902f205c4774dc782e2371a6efc06d00ce3aac75884251d5d377648d85891349376e94c916c9baf4fa43a847af8f5e1dba6eacec508e639626e1cd752281276611c900e938719cc17f491b9386365c4e98dc31b36276435588ef1236369e42f919522d93626036806b20a2369c827407f80fe01b40338e611b123dac2188f6c9b1301b403f8f6f0b12270c03f806700da39840358f450cd2376c7aa407f9baa10a421189c3083a375c6c480670e5a01fa6edc23b118d362621184271eca376c6c48f3a9bb701ac7a48239118d375e6ea8429084e3de42c48f769bab270c0338e691bae3754033806b1cb601b403486591cd6172c4e586a70a39375e0338dd69bb31abc33e885c9baf16246eace67084a39926cac7f724ce44bc9358009255d270e2bb80e381c6037c03680690a32370c2ba48f78b2a187c2d6484d8d02147231fc5bb0441121e3538d9a84af4654181407f81c60344281865900fe01ac7a18f670b960aa425d846901c2008c12b8f63078218fc307825d1e99095e0358f430cd23d4c11d80f51ece0aa423480e10046121c244865f1da6375412b8f4d04c649dc426830e80ff19a42428493091e197c47b8f7301c2008c6ea82571b2a054c7ac8ed7138601fc7a84dd581be03446ea48f781be03440358f3f1da223dc6eac35b03a123de0358f4b1e8e038401182571e7a098c30788f69ba7108c8474d898b763622394c5550e51373634786ee911308e44444dcb8d6a219c41591829b930d9c8cc4dc78042005c09c4dc5878211526e1c6a31b353706946885e9b7f080c97547b38f661ad26decdb71d5536ee3da91409b7315143794db7884e10b48454db38e6e47d42024db18c6644f26d7c6330dc51c76176871c92ef080c4bb4da99fce08f48184da780da01ac033842508623a326d1c23704723a926cec8c505f9366e03680690a3936663f683dc9b2f01b4034869d0a3917162e282269b2b037c06881cc9b270dac42483991b231f9c4424d8fa32a0bfa6c6d15b1051362e11d82391ff5362600b80230429361639e87f7084e1014003807a9aff1aac09e4d6d877a10842024d4789c2351c4064d6b809203ec0424d61a252106a6aec4cf08350b5638482d49aab122c6a8c3cb08c1350e35286fe904b07bc116463f88ae18fc4128800878706741e14d3b81fa02ba69cc3d30d152f3e00e813893fb03ec043460b88b61ad22f1c569119a172438586c7111a182c2c78755064e145c28390ed0bc61a2a4f6c8231086184a40dc843103526ee1299114932b203c3d8491990be20c42d549178c8a1a8437e490f8d561a2a402c6251009241e38c913a91f7012c41d48f58b2a16aa46fc6ab0a3522ce352838113f920161ed85aa890718a40528823100a120a443c6ab0a2d1f562a285590a7519861b5839a8aff015405b43b59d1240e4211903a863f40ac81e860f20890c2e43680a2846b1c9c8ad82fc843b155c2bf418b8a42153416540a3846a028c46f8907025a036c0678097003200a411688b3063e087410f8955031617b44a8821303fe39ec77680ef1f0e02647d7809d201a2554443890701b60364046830b20120e540ce86e50c8a1f54809431f91be027404b8019013600a48158efd207a098c133902f1fca198433482130b76128481f903908d6250a051c235063e1c643f8831f014608d447e83711356) (ReplayFast.packedGroup 6 0x1a2a87ccd7b11dd42ae8558ed4a1ef2c4c10f8d1aa1eb01a406f839105a543ce7208dcc88bb4454129845d071d438e28e86e70a2d437e2ca88049fdf08147f746138b2a184a86ec3d7123141ae2b4891685af1c2c16b44f9a0d621ba275c4f909d603aa86dc2ed21b61422818c6c10a8e40c286dc12b22e53fa67f485ac9bf71a9c34585a18b4237ea86bc3e30a191cfe02d873ea1ab19ec29e45b18c4e16c27bcc5950c3e3de22d8c2050e4e20cc8ad830305fa04ac33c85b10a19356630f8d58a1a3016c6a550cf8c4e187c5c950cd8ab229f2861c0f909c542fe3848700a17b1c2437f50b98e12350a616c299185937663498dd89ab31abc86b8d58a16b1c248b44f71840a3dc27e6c2031f9942be33888448b630f5c2d850ad9b5642ae8bb8f509adf165430a46f39ade1bca3d0c2050f4209d27adc2031eb542a619f86ba9f0b1b047c250a78f4a20e2851c6c30d822dd2850c2051eb1427e36186c119fd26164118595130942663cd82fea1270c0c3b1d1950ec5174610f85d09037206c3094235840a08d2845c90b05f911f6227847ca11307f457650838af211f25c3c10301152d965b28b86a103146c28e84cd0ae941fe0738502a0fb18dc1af8e28a0f713247115075897e388a839c44907ae1272835d1610a79236e26d88daa0d307f458650678d7e1b04698506589921182831c5570e01417e8a986aea0b3052c43c500d8d824032201c4030f760bf433b86730595415e82b86210c462d8a82bccdb0c522dfa82ac2ed0d260c42829c75521dd41461648398912301fc4484bf78d1e1a4c3488bf6a09f0d7c38050498d861b0468550478d861b0463c50338d861b045ee440390d2100a772cee5094940c6437916121a137be3158deea0531a3c6bb5025a04a18843118b6ca04b2e543148cee91b7148c46d45358a6a14f2811d0230c42188c5b55023972618a467647e58cf61f9280ec1fd05f940662cf859b1ac11f963f2850c9d1b448410747a19d1a1e8280ac203155d403635f86c31a1940260fe8f509ffb20b43ef839c9bfb1a846fe4ff982620c0a7fac3cb08c93d763838f5c9fe71a3c3498bfa9f533ea433686771aed3fbe7b588ee9fd319cc6ce4fe79d021ad27f1c7770efa456c366867705fd3f7e3138fde9fc308141018aa89fbf081423f4fdd8d52168c3454fdb840a080c5584fd78a9a152467c4fd580ee05827e9c4db0af53f361028aa69f8f188c5b84fbda2b620cc1808fa10b61387e17681311c3e065a7dcc3cb1f5b01641fc4fab8a9a32127d4c2cb1adf1c9c3398d6e9f4f1a4c6ed4fa583fa2c3a7d1d0d90ce63ad27bac61f1ee93e861eb812b0a193e7e2a7854d19b93e6e2a68f9a9f3b15342a78c689f37153c66b4f998a9a153c66f4f9580b6015c28643d38c560f4a71fc62b1c46119425f84cb1c7e0f4a7c9c62f1c7d3e3e8c986b09f1b1a449094f4b8c423d2a38ec36b0e393e262a68e3693eb187c4fa88f49ef718847504f4b9e9647547bd4f878c4e20b2550c20504062a827c2d12511e93e063dd90c29efb20cc3f04f7b8c721a543774dd985da37627bcc1ff21b13dde0c684809eeb188c5a54f618aa63d827b9c85f0262095a7b8c20315653dbe3db88350f113db617686990cf93dae42f919505fa19e486c4d698d5635a27b4c109065a0ba27b3c2051b8337048624f658ef6064a7b1d15b138721844e14f6189ee163a7aec69b0df93d6e1768f599eb21edc17e4f598b2a20d42d64f578d32484a7aac6370cd53d4e1028f5185da0bf27a7c2050d7e371e6e386cc9e9b208c4218f4a96cb187c5b243d38062007c1e94f4b8b3218e4309410d821a0ba223fc47f0d992e1e5c386270c4a2da25c3cb870c52338a5b2c6230c422d927a4d0d504e937c6052884f100e12021e9c3d3079637c27a3c07f12193d1602980b09e630bb47984f438c3e38da79fc20315c93cf6161828c9e77187c6354f398ce61ac2753c36b1d4d3cde310861f19c93cd634886b09e6307e417e4f2f897e132c3354f2d84061e22795c62512313ca61018f278d82165430f8f23a24a16b26e0c2ed1b813c7e15f866a9c43187c71049ed8d82165430f89ec9e2b166c353868a9e2315542428506910f221c28c4ee38d8e3b8a787d14105fe0bb45d14f0591e61802781ce810d5d3bfe8cb86b49df73bbc656852715013bbe290852514cd3b96a0e84ed094d3b8e351868a889b1c242264edf8e0e38ba76ec07f13353b6e03f899692db01fc4b64ed983020c32144c61f05113b5e99186ae9dab1a5c1b586f09da70f4ca0e4ed18e1a1bf2765c6a70a2d3b2635385ea9af31b042cc869126e635e26a9c6c51aa5390672088829d8f051c0194ec5a2ee1bc275fc82b0b013ad66e086b49d4f1ed48b64ea18d7e38da74cc8610d693a3e416872710be456c4e1c9c30d613a368ad83029d0f1ec417e4e8184ae217a73ad32311dd39c61af88168e37053438d4e6f829a04a2735c05b042939967328d1e9cd345b4733c79b073939962ac8d0a9cc3156440b4e5b873a4bdc3584a2f945e3ac2725c61f18fd392600f82148047008c070825c83e30c340f892ea9c8f166431c861a9c8b1eec17f4da79b4e431222dc45b21890fd61fa8e43841a16fa720c86111dd38fe1718de29c7b1c9c71dd15b22d938e602d82949c6f20b496c46418d82190271ac68f21b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e9634992991ea12dee7f08fa516f54aee33c82fca4a7494c03d52b5a3ea2042959d28715050de61bc922aa56318e454b52958c4e4a52957d1f50fd54ab625690fba1f648aa955c49304a94aa60d18de8a43303dc90c4f858c3e3e12953c57105a94a761028a8ea44b011c91246a98d520ce294bc2ef218309241ac4f3d840643e22e8c6990ba10e661b090c10732091c79e48e98c6e23a294ac2051ed54a467418429203d158600e8560a51f060442c5269a4d21422943c5ed1502283c2f98a87250e4a2e1018f6aa50f17b4540861f150941e62169078a50b15541f885068567134415952838d4615cc380473386e61a4c4c6873311dd263610f898ca5030bc417f527f8daa1b441468dd6a4fb07941104fef8d1e189c7f7527b837a0e046a181c3081149e6355814b0a3949de2ac8dcca4eb1b743708290a4e72cf41018a9ea4e3466c1e5800e8dd314243748506a4db1a3c4fa526b911a1544934c0590a0d0d4e1b982f506a5498e077807ca15f0ae412e46ef8ab243248b090af0ddd36466c88660a4c3080c0fe8b2ca4bf27a410288fc8f03010413687811bb9497601d807a864708cc117832303dd496e0168138a4b300ac1fc5257a2420882374c11d00b21ba292ad2b90c75494e39e88150a51494601b807aa49f0294514510580364412926c2f506a91bce35f86f2842f016c01983e7042d492e04980911dc1441601783f89bf300c4017910490ef1fbc3a542b5820606ac0e941ed83da0ad41164013801a004c43b4d059bf234142df5241879641922bdc4bd096215ea375c62f0dd5005618a924100c200527f4c2bd04653dae7b5866f1fd13dae7b586b0a48f4bac59b52458956138a10bc05b042d4906188831503464aba91fc6830a3548f661d837317c548ee31b8f92a473152441652378a9e3a82892c595106a210c89285aca46b016c785514f8d2e453a79bcf371a4e189467651e9835a47a2919c05f27a948c60f78230a45f06946f4522d897235b2231c10700ce06ec231522b89660f042025229835605ac0e643a387560e8c3715225877a10841ee49d393a61f7a911c62f2279418e1af9062a0530bbc8145221a2ba064a90ec361139542a62a5882c93a71acc4e5489d9e5622724e5c2ef06a927262929206931b0bd4188467d8d8a0bbc33e494ba32a1b14177867d105a150c3f248c7918e252c4e9807f0bfe26324a5c07f131a17ec4e490a913961a44358885f232a36fc4a551259ade07e4123828ca15301fc2fa898c8bcf179c8924d85895a3612309c61f0c2535be30f8d6e9bdf1b1c6f743f58c6a0fd247ac61f11e9170e31885c29bbb03c46ee4e2f8e0e38ba6cac69f0e2242a2250c0611b29127e25086dd093d4866216803d00f5485e2a387268bc715442f14e2f8d361bf415f8e2ea42b1a8432886fea41f042c96f492f9bfe45748a0492b8ad21a8c2a8870b125e24ac37e8e059c0a0b5415f81ad01d6482e085858ea4130bbc903c1311aed10263258408a13315b416a42b38566297a7cbc385070603aa7afd09922a505567af8eb102aa3e5a16dc29505260b6c12e52058ab22122901c04f1075480604b809d094947e60a6884ca3e7053428e91efa2d6146a8f6c14d066947ae17783670f6904a6341812888a7114c3b6489b98be18e463048959136148429288949137226c293898ea3cf1aac28e51e586c21ed28f1c465001d4786324825ca3bf0be4515515fa2be324a8edce23001d476683f8574a3af18ac14982950b7e0b742cf825ca3ab445c33551d385260a5416e825ca217083c0f2910aa3a309241fe4ec586ce3b149754273849209ca4cac249228618564ca861481131d7c0448720a39f0bbc8e751ab9bda4502830c3f1094d3fde36186c518713fc6314862318513c4e314862318dd22be82e88af1fe13c2e04e91aa9def3bdc8308f1304ce401a77bcef704c209b47854ef79dee098c7fb51cf86ce0d526ebc75f001e375c39d42e9819e036c17451cb866241641a551c587a611828dcc0e9237147061248352a0ff034c83f51bd81ca479a8dcc0d705d146de1e9941c8113229c04482630ea146d60f3825a836306c40918150a35f035407485030cd50a060168280a3570f2c01948178aae205a8d3c4650b3a0f2c2df51a5a2ee0afc94f51a385c60a52763c0691d8d468688b8de29baf229c6eb519d8c1e09428cdd41d001d133e2678518a32718a457c47b58f6a0bf28c4ceb120de08ec82051878296442c3829181857608ba8bbc2bf0ca545ae266841a847308e45cb465d8d2e19728afcc5506c22ff28a9c3670735453e7a881d90cb945367978e22a28f2bcc58984db15fd447635491290d154406880911ca28b0d9c5cd4e9d8792358246dc54b11b5362e74e8e7b1b163f9211fc1fd047d450e0fe92eaa27706ec28c512d81aa034c1c842399a62092462a40cd807608e4066512985ee44a287ac06b01c243d2895c0e70835445e06a80d70ca53a7688b8e9ca2530be401944c38986140a892c2bd045d447e1a580a0a237152c88d511d981a0dcc5db511b89b616023e3c36722f61f1c1ab511998a218e46265117847a08dc74451118d560be434548799c0e15d40dc8878a2171aac8ce510782960b4a74ed02f1b163a72882c2fb1381060e0328182a2030dac1b38ba8a1ff31ec2ac8c8491071f0444150fd8242) (q (ReplayFast.packedGroup 6 0x492a8c5c10125550b6e1ad82daa16718bc8e94f598c3e3d624dac70f136921e62688878a143188c8504e1d8c4e38723d0c6270f4142c61ad91a2a033167480c4fdd85ee3f7284ac211042a079c93a4ec381fa0952760c4330cc93af602b918a9d7701541e5848b07f11bb615c82d88c87069c37686429d6f3adc75e8429084a108475d4eb79d863adc217842b1d813ade85884311d6d3b0e76190b29b7b36f484a4f618e2a3d829c9c2bb046548461e49210a723208c416883510be1ac433786730b5645cc9c7c3d70256142a6e5c5251b954e3633d8354a71702f43f8498d8d3226329c4c6451c29455e31782e322ae468a121c21f04850b5699b82d4a70b04dc1f7850aa707384c7be930a83ef08a40fb413f8aa604fa9c0c59b0b85116e1b0845aa6ff14cc829c88d20a60dd24a2c4f70c5a1c540df81c508121bf4125866b0d4a25129bec0551a754dee97b9152a6f31ba428e50bb81561172761cec321754c8e1ad8717264507ae0f585b704410c062d688c506014dde0c08d0ea6eb187c3138b4ca6e7168c12e5371a15e0a2a99ec6292581414e829858ea5af4b5c09e4d498a3a0474871430185de0c022b1c69f067e1c3c35d433386660cd415d8562879b1a6c6a440bd8a12141c02c83f9005e0f341e583c90a2e14740dc8167239a054405e800f121d4ce62c987570aaa04ac28383d7267945fe8bf8310a217052c41f93392252442a9b7c78f04814db61019368a6d712b4271536990461b3441a87bb25754d9e31382051062465495dd2bb0b59057e030805f02bd4d96284812b1d294d863f391529af735ec8c6535f867e1fc29aed28b1591455e10882150c5e4cfa7e9c54b1fa52f3e18c85a522ae2f3a9adcf9725f210222eec5dd1fd1193e32786fca3331a4494d50d5a3322204359881921aa0d52993c4c9264d254e25b89529d733aec2388eb8a6b3027c13188ae865b0354196535781fa02d29aad41d093d0a3e1478700817f1fcc39c8405017e01ea9a9c36106e631924acc4390cc912d625a895890b706b442d81d08ceb1c9c33a85aaa6a318943108d28a69f01446d0534d81fa4d2e02880b0a17b1a8c85e5347a2022ff299ec203267a0c0a9a2c04d10754cd636282caa1b306ec3ec50d38c5a1c5486944018e2a1002668c6250c3e33424c2c61f13093cce1f98dde9bfb19d486c48c7a6824cd43488cf5118e1f624d7c6c70a1249e42838137026a105c8948dfc918f4d0458193410d2233d49a393450c3a1a4c9a08bd7266a0e241c389af118e3ccc34686270c4a2dbc6658709254e135c8b38178a68f4d043488cf525164d162f68cf2a6834cd479988cca66b1a3c339866f19f64cd46818b0d04060bf43db8835266616ba99ec8c50b5d4cee20b851ca673015c0268176a66b1a3c34885ed1a113cce799868f0d22342468685ed0d1e340c3478b0d0c3e19cc1018f58a6670f5c1ba4f338c8a3cca998c63505160a5437093df09454cbe0989172a65b129c251932787965072799c6910bc633d218cc02f063139b636b86df077105560aa93271e66056c736532782b2055c72f532385c60ee2761cebd085a3b0a990d099038a03aa73bc2ef0c3e081494b82491cee387298fc2ed240d37c63148df09e9318a4052854f1e914c6e1f48ddea63318cc2df5315a2464022989c24906a52b4e25781a70fd10afe15f8ad2a623122c7fa4953877e254a97ec48901691446288912080fb00f4216807c8df71bec8bb52f383da4c4c14945e9884e01f22b1c1ef045d101e043856325e50b56256841f080d088e1e482d48027088c009840c8bcb17942f4868aa33b15e497e42a5854a4672986c41f00694c26619825ca277178411741b7836e44ea981c0f724650f1e08483c68b8b04f420d40098012002c2e25301887a17842b1841a8fa727043e94377835a0dda03ec0f700f942de07c84e69d9b10dc027458d8b1a272a16ac4351ab905e638480eb081205e416a4ebd9d9a3af421390b69d9b107c2118ecca5eb1b0497a4c8b8c4e18945b64c4997e2322c1b08c48a5ff4bfc5d98373180d4bfe1b583671745457e880915ea5fb12bc1834705a2521c1297dc14f11bd4be63849282a5eb1b0c3628c34a5e7007c20d4d4f81de353a183c0f7060d4bc61a587048023004420252ef8b16104a976c1b523914ba60938a2aa28b0dac8a252e795422b82972c62516a14b86082804f809e021a818c10501153c1e310903093cb189431089e4934318c44d04dab8492027404b809b013202947838ee1089e06044ae498f8a8e15144c38371131d26862aa83f12401267e6d589a10a8a267a6d5c5470a9626ba6c8cd911b554b7e1f685069037113c310881b0a754b761c085c8a2c7458c2a04fcf83023f3a7afc54d12cd3a561778f5e9ca315343628ffc9c9f46547a84e4d9c9e3a5472682611ca13a5613182671cf139de0c683009c9f393c73b826d1d293a061018e8111dd4b5e018802f05f54b4e09a814702ed4b4636086210a9e20b2722c61f1eb538ce47a89f5107219cc722402385260a540118e32a59f1b2c945413f8d8e04fa966c5490a9a30ba965c54d19f54b1e2a6854918e5390e31983f71c854b1614992c381fe02c2097c2f3025e0bfa960c54d10594afe1b389d322a54af698b830ea53306b4382528da51a19e42d74fe18c4a3daa0a0c1110281) (ReplayFast.packedGroup 6 0x3c416b83c31876187c61f49199bba490c93743c385ae03c49428c230c4230fa0edc3c922d503c616b92cd098a0d6c37086d501e2300c361891903b6369c5cc41db85ae4b3426286d50dc20d6c0788c030d8624647d4893b126e097c182893f18121a4478186af1aee217c43393b50eea1d9c41581db1482142409a813709d2302a0edc16102ba064c0cc858101ee00ec1e1847903b524fe36a86e106b603c4601893b126e3f7449e8a41127e155c6e5493f9b96245c2ac8c0e927b142493c93410792141a48cc93b126e149429085090a0e29045ff83d711e64b7c1f08c01180e4d043128f2b21b630247ee8b9881e30b5c96684c5123203c41ce8ed70fbe19cc6c740f189ca0a741618fa90db61b7c12f86b51fce217c43381f90eea20ac0c98199230616040cf809f008203c426a84af08f2046c49f93310cd5246616b92cd0dc2148448c8899127a2e9447992df0586250c4a886251ff9246626289190586270c1ce49198dc214942908a4d05ae038c26289190736270e3ef87e1232a270a526c50707ae142402c8a43027223cc96f811d148a292c795824d14992e9616b92cd0dc2026c04b8899127a0a2c47992df03f2250c4a8862526d124661af86e10a0e0f5c28482d7259a13141ad86d51cea3a640cc809f1e121a9c351900d1ec64b7c78082a721b624645d24f63a28a307a784c1350daa37e475e934118660a2a780c6e111e64b7c7808c250c423112780c6251e113a667b187769ceb04dc3559279275a0f243449399268139062928dff1d321dda6e6c1ad2505157e9bf91c90366157a6cdc01924b1274e1b3896a904f209c3ef839b20c615f2414c9d3073515764148861218d156e0988a428a77156486a44c58dc2461216bcded0a7644042ae836105ea1b6c1ad82d71e0213142ad82ff0f624a949268e9526ed2eae17a82ff12071eec43491788abb1b6c88084c506b60b5c780853b1bda15747538c548abb37b42adcfa70a7737b488082d706b613146cd8ba90db63c045d5896b05ae0d6c88084c51b362e7c36d8f01175640345d4853b0aba156c73a8ba9175646b45d58ba9173e15243be87bb03320c0c96c890300820db412f80f102364b445d3453b9c82373496c8549232a206441682ff0cf614ea6cdc6db1e024e546cd520d83024afa780c6a30ad21c040d6828e9b372f842a481811bda4882262c2d706b638b4262888c8a7714ec3018ba6929315ac97d42d7a5320b5c28084f70d5649ac1ba92f70a3a0e462f6921085af4a644a4835b0dc21b6c36f858f05ae155c2b58391273e1aac935888d1b3604ac8a4851d082e3c04894920d138d4e7e4a49101272b37b474a529986b61b8436d86df2532052c0a7920b0ad2159c9ca80d50a020b948fc5395a5324bde0a5814f0dc21b7c36a8df2a5331aac28d856706ea12a428e51f98ca619aa877c097051525ae1cd92f711dd252636d86d50dc225249af896b21dd47a6312936ca1df4d7c71686ab24d622341ba8d9b0dd2146c6248319086a159c89488749deb49ac09c496b8dc21b5436f80cf01b237ca4a4cef512ca25242a4896b21de25724b5cea10bc625aa877c62106e2250a379cc3718aa311c62885490c3e1bca77ad1f906b63bd406891e903953bd61ad8ef521de07141a550efa1de47e41ad81cb0ace1c14075523f8ce24382877cef506b61b8436d858f274e43ba8fccef506b606fc1a54ef59dea15ac0a7923f25313bd69ca86ab06b61b8436a86db241615a487a926b111a0dd418c8139275a44a408e91f91dea0cca9cac6d502961aac935888d06ea366c09a93ad0b424e52880c6d506b64e7c9da86db0dc24eac446812b06ea178c93582ff0f621eec9528869276e4ee463d898322014ee617f87bb10d21ee43bd88ef1bfe31f29dbcc0f11de30329dac2eb05da0bbc4878b98a203324c4c08181139644049d6d111121e04e49d69128a76731749d8c61f18c14ebe4638a98909b45ac426539f911a49ac8a4868106ea146c4268567273d4eb61e49278a7570dd434e8e2d18921ba421a83c90a3617cc8b553a782d606ac90553a58d5a0d1286ac1810a924352906c1810a691c1606d814b24d622341ba927902e20f2438251e982963c7e355806d0a391c168948704872347a478f83909a7b0bb43498ded1aed1f463e88d3c8e0b1aac906870480f303bc03c53a388e212ac08d45358a92064c3bb877322b6458429a53a18a9206040989220a417482c0e5539f8bae12a2877d0ef06e913961cd87df0fc2465443084e4a44348848a0539d85da14249cdc12b153109ae292826aa73307bc82c53978a9a308a0edc1db014d3bd636a8ef4a72b1a241994f5985de080c7ac5379a6be073a97fc0f102354ba635686009e4b187c6774f098c3e30a2780c6d50bca0ce2725ce4b1905302e603861f181538ee71d87769deb179419a4e59911a073a624c69d26f21fc2237c1b325d10a9e97f8c48819b1a0c3439308800b18a43128621000a11d42378f091e4a39647808ef5054e03324c9c57113254dfe0938188a68304d409b8032a61b15449bf42738c4609ca861c4b121854aae2a681949b8b12cc6e252a7895a4c32931c5772681435e2aa90d6811347f4044525181de4942375c2e30dd548be01b9262856b05a415a51e9856247a20abc157245d42c631790b0a4971a8c95351a3811e))) (q (ReplayFast.packedGroup 6 0xdac76e406b80fe01ac4c88797117525b62ff8f468e4b01b4392856921e924de38a84fd0cd5163e2a8858e916b25b42fa897d1a4226042fd88b512ee466417789369aef15246a04d69847a3a4a690c5ff12d91e964178839254a1e943dd8e7699631a443498ac2990b019c034817699030adc0664c7f8206013c28741d983b20c52624c6a308ea1472617c38925f1303e9ad8f9721793036238830e981723d4604c7490c25301e02580868acb05ec96a85530ac93006078828c9387183c83642618a121b4c2f241e584c23bb2026c04d1386021c06a8bd503ca4ea25d5c08f012a3b9a4a9c46912a52e96255847109c24c140534a4d8aa2143a520d3410a15270e02681e50bf608524d9c4b109cd262638785f30179260e0d7858e92f71c2c7024961893209524afc05304290a86280866a84a3077c150825088c3132c2304407887a4c042f08031080e035411749518136389249fc091136524ee2c982030b5d213686290cb1da92116426911288ff1afc23f48298e1219ac37e8107088a130a413c6ff05661c0240ec4a31bee1272402c80519ca18a45c448058c4e18945b546efa19e2e243118d268a6b080c7b78dbe898b07e497542ff8b26201216bc387242905f6870844f210503c616b80f10dde05f462086e1230a25ea0bec2d706b614d40e786ef01e205f4370850705fe0bb45d4857d04390bfe37085090256141c37780f112ca258426282d71fae05f467582ff17521ee47538e690ef6315416181990d46027c78445358dc20b5c0be86ef098a03c47eb82ef0a6a341c585881d14fa33ac5ef8699043e0d843ea481d85de1b1437081310ec645cc65492df11e633446804535898a4e840c080f10dde05f41ad86e10db621f441492bf06be20749a386a30a692076355853519d62a6a29ac7010aae461429a47d5a2fe0e6a379d195104d13160be80f105ae0d6c37086d50db61bcc2628c848de70d6c0be80f10dc21b5436d86f3098a31ea379c0f10dde0d6c37086f325be318c3ea83f118e2136c1f383f702fa30340c08c8d1302260c572876314ba08742848bb7068a4d0409a821f041606247da8fd10f1638446d0828a8fab1b8428346f381e21bbc1ad8c8902fa1bcc3128f0518e11bce37786c302fa0d6c0788c8d0b26303417782d7258e1b843938f3f1f791bbe36d86d50dc205f426246e9a28236342c046df8406422a262c4c50dbd14f60c0887c898b4d7c34e8507189213146fc853c8dbf14242838c49098a0c6429ec43522d502f62ff85f90179131634e893a88f306248e491c7005e039c20d851e817b1a742838c490fe21ba405e83e323dd0db637086df26590d56359881906aa19ec422417d86b603c42f9817d181a31ec0c082d7190a3f5c23c8c9306da0d6c60686c507fa213c437881d0dde14bc3078c8e88f30d6c07885f302fa303463d818105de1b1416b8fd706da21bc95288ed06a90db6647861f0bda32220bec0f10be613144a8817d17523a9c8b6893f18a905f62f980f112a230dc36182d7188225944b084c51fae1b5412f853d14a2262462a817d0f721eec3bd882b0d9a06643988db50a4611e460e88f3185505f661b8c550ab214d40be86c312be0c0c17f867b05d635a46238c510de6081c30f836d109e3f8c8be881d033203cc9d187d4931317cc07889510daa3f7461b86c305ae31042628fd70d4e1b6c49f830305fe07e41758d69188e314430f882d1ebe3f8c3ef835f03320e7437f809f05864dc24a8c4c501e217cc4c48e9512a12626262892e92f724bc67c49519a1e450449fd1950fbe23b41cd493b8fe21ba428d487d86c221f490e4763826245043b186098a463f5229ec6e10daa3f7449e44758d460f244c9841a843b141c93c81db0a6503c610e80f105de1b1426282d70db645043d89161254a0f0c8d48a990ce21a344638549030245cc1aa830d0a7a15041af85570c121c0469043c3a2821eec43490c6843b03c426283c308ea2eac10e457d886a49e210ed141232a1f7c3dc882b0ef60bbc36286e10daa1b6c2a6839b22a637fc8b9819906be08744c4898b177632ac35587010aae15f429285090a0e39d4531421d8dc21b6c96f88f319a22f643558d03199a1c0423c821c88eb0f0c07882ef0d8a131416b835b258e11d48b993b3098a03c48a087b1254a0b5c1ad92c705de1b148b986e10daa141c28488f301c62eac49d893f18ea25ec720818114b20d541af8e74927f189430f8c6e92772ecc3128bae88eb0b5c1ad92c701e20bbc36284c50dc245cc96f928518ae188463043c385ae0d6c1e1847518b60d6c16b80f1098a17c4640869105de2a6223ac3c305ae03c426291410f7621a423a8181194217c479a8cf488eb11d426280f105de4eba23ac4c501e245043d892a505de0d541af91cf061a45841e186c505ae1b8436d854922e64b7c65a86a30e02155c29f860919610f0e07882ef0d8a131416b835b0db60f0c63f8cad19e615240c0914122e61ec43dc9161254a1dec1aa921d239e065c1af8be31a2e1aac38085570a7e11d44798cd687870b5c1ad83c31c9603c426282d722821ee43dd877b10d23cd449d8dff19e924ee26280f122821ec495283c30c3e0b5c49d81810bea328249dc2ef239e0d541af87d91a410f0e07882ef098a354c54c8549118d03c626282d7259a03c461786c31d1e) (q (ReplayFast.packedGroup 6 0x257a44ecc3304b51b7e7ac8b5a8a7b37dc551430187fa0c0444f44879736306c7228ac8860317cc2f18709090e4d7c29e85f31c4a1b7c712889d15d232546528a63040618942c98300913b0ddc9d08a6123d2282236fc377182247a456444878e1217cc243853d8aaa02f2243c5f30bc6227445d898f0a7a164c48682f50dbe121a4c7c8bb1c4a0ddc5ff8c13182a304460d844f1ebe41f44f6448786ee2b6c2438aea8a7b14f462f494595d23d64653490d97362ee45e08ab90c4a14d244fcc5d0e12178c1fe8c171946060443e9379177d0ff61fe889e89e70b9c8b343fd921a0ff427c81d5121a0ff4363870906b6034445d43fd83aa13cc1fe85e3121a07541bb8945194215345dd8fdf16a525161bb92231776150c6c143fd83aa0ff4279c38113350ff64a2890d06ee0ff40c0854909e621bc952924d06be1f647ab83771fbe2d62279c37709e62c921fec1d5128a1c24363862f06b6488c1fd854303020b8c1ad862f07f925169ae890d921a25145ab862319712516363870903aa243430e835b07f63262486cc1703aa0ddc2f18cad121a2d5c2a6886f254a2514651497d8e1225f24a2c181252e32e2486c7090d8e18bc1ad82e32446328c1fd854303020ff61fe82470dd60a44476c0fd1e8907560ea889f99761c2436385e3113e1874313862516ba3a6464e489f983a0ddc659854d0d9a1eec6df8af284d7153490941d58e121b1c0ea8c5d168a4a2c56d41d58e121b1c69b81d50c3a09ac75c890c84d71b1c384861d1d3222ea0eacd3704d60754363870906ba39d41bb882d10be3cd44a28d81040a2d544768b5883ab09ac69b86c706ee0d748698e57105a217c79a935d1b0208145a981d516b109ae69b826b113e0ddc416885f1e6a25149458aef06ee0754574494586ee305460c88ed91da3d7a135cd3704d63a1c4c78e57112325142b6c56d11213a1e1bb86cd0f7646ac9ae4d3784d63a1c69b4eb986ba0fea743cc171d0e04ac4978ca29d0f1d5c64ccc990c4232e2734c181194534de60b82ef06ee178c656854d1ebe45cc1af836102561f6485e8bbf0a1634dc93c426b84d61c243638a671cd228743178e870c4a298474cc0f107f53a1e9458a089cd34a545334b458c4e39a40788b449ceb150c8b48e249cd3187431283fb18ad09ae2f1837704d632ec6598c1d0a9a04c417791730de7187c662426b8bc609ac2a68549194109ae2f186f304d62ffc62d81310a4a1eca135c7090d8e39d431786a301e209ac1fd862518224e8464a46f382a6178c3848c5d195a39a460b81310d461bcc8a04e758d4613e4135c70906ee20b44b3885f06be3cd43ec8701195e155c1354e6b849235ba4c7c98f13150c06098830092f704c474746fd92f61bf2734ccbb1dde32b272bc5490a9e325244fc54d113d39562a68bbc9c97153460a4e418a92304a712c54f0a9a325a702c0d5220537fe06b80e7039537ee2b880ea9bef2bb45648af11bd70bbc8504dd98e1a0ea44134dd599322ee47ad8c9a9b77299c5188e4514d536d66da8dbb08e211ac78b4dbba11a11dc78d40e181c2375423584771cad36d678e909b08e6423a327c6a30ae2193a6cbd1dd250628aa6c7c7e51bb136366fc83f89a7708145514d21a24239aa642c1c90811266e3ec860092a3492c4cd40b581fe02d2462c8c51275005e00b895092f7005c4bd4a41802e290249ec01712791c1600b8704981f005c75e4827802e209a605c01726812b8e00b910a928b005c4a249af802e26ba2d0c0170b41297e00b8dfa93ff005c990499b802e303a4cbc017243d1f4e00b87d29323005c91a42bf802e0afa0bcc01702f1260600b911c89d3005c274497d802e49ea10bc017042d25de00b8f9692e7005c9074409802e1022159c017056525b600b8f0a89d7005c2754931802e44a2493c01714bd233e00b88ce9243005c57144d7802e135a141c0170505075e00b81d69227005c8ac40eb802e03aa019c0170065243631392e49177189430f8c9a916b04c46dd48a18c6a44f244fd28b15d522765dd8ae91c8a329a44bc2030b260bb47b68e868a7b14f45e04891802e0dc427b862d0e1215bc26b866b217610223cbc78915dd07562a4886f254a060448b87d90aae0d7c9c681d48b9f097485782b70dfd0a2670e85cf05111c962a984f70c5a3d8422e80fd1a76207400f838e89f3189c30f8b5a890f0d847af44058d46413a1c9c44f18150dde36286c1183507562a484f883a718c4884415587c61f0a071c3a906ed038675c8e5481bf0ef41ee40d18c5a0fea05dc693263d019e3108972802f005c07140218c5e100200bc551002e019c01081390a11020e0988a9880cf071c033407f895a1012033c0d100cd01a6310921280cf01fc03380691b2e265a036c6c3242d01ae05d807a80cf020c0334069a74a019e033806b1bd601a445080e30aa223cc1ba848725be225c1eb889d113d01a60ea806d24f2037c0338c8502561544036806925be23cc283851d090e0f5c3468a9905da24844898f2b124d037e64281d500d604ac45a85e30e4a27fc753893080cf019c068c0691e3d019e03f890d116a037c068806900ce038444881d302aa04ac8b691950fbe0e6c2f1836b1335038603f890d00d2019c0bb812b00d63e9c76d406b80d6255c87a406b916a038406f85ff12ae0e4c4b685f300d6) (ReplayFast.packedGroup 6 0x28f45628e0f1769296e1a480bb14b6285434986af10ba1ef442f9195149e0d847c74b4795fa01b45844ab7a32a1ece1018f5086933f7c1a486b510be46549688a330f6628e42aa83f10bda1f9451d8d7905de28b23d9cfa314050d263d98fdf06922adc5a38e0f8d6a21a43f388670ece217c8ca839d173304c45cc8302968f1b0454e8623168e0e7a55bcab70d6a217c43488310fce383c93088f726162cb2707cac1252a2a7255bcab71f462eca1a4c6ad0692073c3178e0e973308f40b047b39fbe04c43d98b989f47165430f82031f453e3e3498f511f1e08dc82a4adda5a22b7229dc53b10bd383e0788e0ea11b188455250839c2208cc7f491ae9c1f383c20042e58c5e035417280cd051941f626b828c9fbf1a4c357885f232a45b40958e588b531a4c357885f106223d430f91950d8216a26fdc54d073d2da61ba83d711ea3f7a5a3d2851dcd1dfe5bf911b16d109fe3118621168d062e36086931c4a3e6413f818a8ae715cc6fd42098efe0822196c32d050541b63118621164d363e2a58d829b03188c96045a99b06150c2d44cbd9fe22cfa2d4cdc107ae16a46c74cb98b3632e2279c62d09e50ca634183288dfb1a8c37e42a18e2a0a824d9c0f9136525263368d808013030c004456b929215aa4c9c6a313251c2e05e8cbc8adf1c2c2b74bab81222eaa6b2c6c11ac937f634e938a9be3153c6f849858d8226126c0c6c91bf9206e16193588013030400445ab8a8e206a2cbc6c51b010f661ec85970b55418e0988a38a0bf007c05680591dc9414e2a48c38a09f15249654ffd801e452c993851e9fc740341cf4fdf8a922f627e8cd8317c53ef62a68b2a9f531484293928699b715342a78cda9f2f10543538d490a1515c643f857112ed3dd61f683749edf15447ad484d8a9e339a36bc6d70db60a3213fc639109902ce13f80b29dbb153c76e4f6d8a9e152457b4f678a9e2f3270fc6bf1c3d34ce2b98d329b730d6c3178db90dd50cde35180eb066e15cc28d4f638d8a1b0456a4f5b8d4e10546a485089eaf15342a78bca8c87153c2a68af8897b12f43214f4d9e9a2cb430f8b2e9e9b188c3138bec9e8f4dd47ba8c869e7f188c6944f1f8c462bf278dc54f18d53c2e07e8290993706041ac4b5199362d443108b5a9937188c3148c9a9e1318d41fd456b8ad62432782c10105213c06080918b0f8602c2777cc0b0a113b9e2a7854917913b762a48ccc9db70d4c6224ed58f621ef48a84ebd8c46474275cc08924e13a1e6dc828c9ceb369c5f84e618e2e0ee40de891293ff38ec38486a50ade27fa72bd1df0671390607f934a855f34d41574e3b870e193485c4df787ce37da710c633120d387e3608b20855f08bc157828c9bef166c1fb89809bab15242a78cce85a7372409c414986760dfc0a482d29b931aac8f9418b8316153c66c418b8d96062a6ddd07f232136e67a282909af724c44874d378d56234265cc59d108932b627d84ed01d5328e06b80e703a115be35283890ade1c0208cc621089e3d32089d18320c60e6a065c5250d5e21a43f388671056217c3ba88610a9a460c2c08ed7073612bc07c81a7053a46fc065932b0c52029408c91ff266a01b40cc81130309326631290a8992f450c5824c65971602946734c5b81a6035c2ba4c5986b6455a468c8d10d1530463d780888097012c28644ef89de13fc07543298652147a5ffc0f105252d662aa85090a0e0f8c605495f851a257c1484b45829a04e2531cb65105927b634785450ab2417a4a2d26b07f20dd245dc8b309a23852440c6c51f0d205e0a691e68dfb15a438586fc8fbb1afc3608d288de7105493c453d8a9e2ee229dd19507fb45bc446435586e648142ac818106aa22021e6c301183a32ec05e8cc90de62f141bb83cd19510c0618083fd0fba14f440b894513da22ec1b9871706ee060429d83cd0c4a187c3138c97030e2d541ad80d093db0dcc656853b1945251638b8377182e3054725852514863f7c59a82e306b6304c730835f07722b240b8928b0eae1894608481786020ff43ee89450e2e0dcc40b890c928b305c72092d906ee20b430f8c1a8a7b463442f86b3128a0dcc92681810a7a39a24a2cc171c82388460d490d8aa2414a3eec3fd0d2602f41bb8cbd0fba32d42a68a6324251f7605e8c1f111a24340958cab0a9238ec0c94301817a0c043ee89ed128a25ac62e8c5b0a9a4ec475049458fba02f4180894512d631745a2855721aa31625a2c3771ec2315c31283cd18b125165ff8c171c8225124f6c0bd13da307a531c61f198d27b6632890d10f91f7605e830106ee2f1c5df8b9b175a1f745de8f5f0c3e2f0a3eed1530fbe1f748648dc90aae3d845dc86250a9e35024cdc625246d263e4309178928b0ddc6c889670aae18947b08c10921b0604655453d86e6463442f86b31af63d9c43d81f90a7a2d4a45dcf3d15d11b7e30f91248a7b091c37543fd817a2f1c5df83fd1735121e2ac8db8879b06042a483cc87fb3cf455c43cd90de4a9442b430186022eb4180935317fd0c067b18361228a2f1a05ec3fd0602463c45d83fd06020f3438485f3017a150c2aa853d1b762d946ea890d1336121c4a2898f0dbd266e60b8b571946263e05281811c3d24361fe85f30e1202f42aa890d177d22ee180830b07fa1a6c363862f06b60b8c4a880d526121bac44fc2912242)))) (q (q (ReplayFast.packedGroup 6 0x18fe31f8eaf084a3aaa31fc4290c7d24a631883fa924b041c045491595fe113c585472f8e5e4242488c2491ac9224631a8df28f5736dc20f8ea88f1f03a494f472f9d62108c84b46fda3020cd20c3c181030d09163c782448ceb13a46bd46138a9e1524633460b9062470c47a90730c25117627b845d1ec115762a48cf4834f1eac2d0898082271a9485f40838226020c5da81a712562fec47788690fce454c5d342a78e5e2a620d3c2a708d2044c0418be7176a15540d3852111e62f0a0d3c54d125224b435a860b10ce21a441587e70b02460c1ce84af01f2069c14e932b0e8a461433a42a78106044c5f38bd1054e15742fd8bc28abb14842ae911a854f020c0898bd117ce2fb4312854d20664e420c5c3d71be1046e2fd89fc8107044c041811b0d824a14446812b1dce3a3c30e818b20d9020e04185430236044c15389250dfa2fc4477885f10622da2153c11b111a38cc1ba40838226046c48886c1109e187c7a68083022624945d9889117e20a9c4b5491187321b04427cded1d1d1dfe4d087290b8604d409b84e888cf4bac5cf411b8236044c0bec54d0a922f5a08dc11b250a046c089817d08ce2f8c7c2873187ae1f0a233c52108ce187c4798bbe88cf1dfc0eac8f3017905f608d86c10d6a217c8ca839f0c3e1d5c0958f0e8237044c7ab811303aa1b0408d906d24260e7c3388e8f02561ae428583d702fa2ee42908bca82fb1b040be8b2b17ae113c6f8411b8226075408d84670e622f2c29086b917711cc63608621109e484c74788070ce21ae428583d702fa2f5c2278f771e0d05f63608621109e201c290817d1775119e360812b1d1e18845e585210bf62ee21bdc12b0d71046e12f81130d820e7c35a862110be219c4348baf17962454488877510561f9c8c1839b073a16042578abb034e0a74167846715a64d243a186750266046c9558bc903021cc41bd46758d6a217c3ba8fe71bba06620eac1131eae044c3608399073e19d40ea877f8d823d6c1fed38f1d1d0756360872710c21ac434886ad07fa075233ac6c10732208c41a85211fa2437c5e543fd8d8217d45f5936d15850e6630f86211799044e1768693153204ac44681130d260bb454c812b07fa0e643948cda8733044c1cc83fd0d261ac443082ed153204ac42f91951ea219d4433882b139a1dfc1378e5a8eff2dfc39486b916a214843bf49cd8d26044c358885f232a0e646c190a320121b0c5844675969a1ca46378f1300da31e21fec2ed0d262a64095875707322d941fe456b8d62217c43088310ce90e662b583988fa304ac3ab46078d8a360a1ccc3990d261ac442f919522da04ac28580f10d26181c3198fa503f2396c161845a8733044c30383fd0732044c34986b110be465467187b315f90e6634986b110be1acc0788fa503f221a43f3861d0732189462243fd8d261ac442f919522da04ac34986b110be465441888610a160ff41eb8d830cea427a303c53b0226320c3038c6f0d261ac41768a9910ce04ac41586b918c2148488d4607822631bc64386250a9e1a4c82392128ba3026c04b82928b5307e47d24113822615ae2aa8a5a8317062c1ba43498c5e27820c5cff50315044e29d811284ff04ac7d3418b81e21c54200856b0fa2003a089c6c10226062c34986b110be465413f852120ae0ff46c1427f8d261ac442f919507fa298c6c185fb16a1062e360818b0d261ac442f919507fa360c30e80f11f4a45b472d81f902560b0c22d850a83173e7408986c10d26062c13f806918d109fe36085212426188463585fb18ad062e7ce86c10d260d22089c27f0316431443487e710ce20ac42f91950d821a4c1fe82cb22da415c09585090cc21b6481286a302250ff62a1917083171ab41fe834504fe17ec34980f10d8217b40c582cb0c6603c4862885f232a3e948b681f90256469c285909d0c06429432d845b9d860a520c5c5431bde062a1fec27f0d8216a47cd89cd08b62a1213fcf9d07fa09fc36089cc87fb3e741fe86330d821a4c35686af10be219442082cb0c4237041a28add03f2469c2f6909d18da180c30385d087fb1a4c1fe4a858c3e18846124a7b8d0642bc64086fe947f188459b4a3d8a9233ca51dcead1d66183c74b4a3593fa045c14a4a338a9e360a29ec6c11b010ff6357885f1f3a1b0441692d11e750d2630f921281070d2429e8083147a149c2928bc317ce23cc2a883751ede2f4496f83d717e63cac5f640838d2614f404186b110be46541a483fd0d261ac44308a850a4229ac4798a330bf62a32519ca730c4a29cc0368a7a8a7b2b1429e86c1069228d49428a330c42153c9098ea10d2228fc51d85e31f5228c41f68f96946b2b1429e8349147228d4348868f147628fc2f18fa9146e28c42a68f971c1f0f5c7c24a358c3e1b049098549146914f61a485250a4e2b1470792851f1e15442f192df178e14f47bd8bb89f1f4a143608bbd1eae2f2c1f686211f2e484c3488be49c1f0d242928527158a383c1ba85e307ae3e3c5df926d178d3e3e1ba83d70bc623cc7b78bf70d6227d442f92d11799383e3608be3177a383c30f85431f0a484c1eb86911f2e2f927adcea11f0a2fc2719c12b07ae38ca707cbe3177a187c7ad850721ba2f926bcc5571ec1287e3118621143d2b160e7853b8d2614ec35840838d260bb40414a5b8d264e721a4c34914b6) (q (ReplayFast.packedGroup 6 0x200a22dc33b0c661c5c50f432b838e1602002c015000a116c557838106560b4a557c71708b62abc3158a1e955f00542c0845b800a005422d88e5802a06f419188cd8aa2087222dc38106560872191c6ab02964202002c01506761ab438b88cd11ca2abc56c88bb11661a941c08e3b0d8e18ac19d845b0e2e37bc97a81b325de4d5c878810306463bdc5d78abb000a2a9222dc259049e035422d4ad98dc20054169c50924d20b4a557c015067618ac38b88e5143f260489c841323f1239600a833b0b0123363158f2f2389230651f9209143d175651f86230c52450c57e4581911a49ac169c31905a515ee4c0825c88b703a42818de2880b052c65c4403981228aa18ac1311489090e1ad845a84032ee43108bc283f723340518c84802b17ec00a4105820a0a5200ac015010604ce85880759d864d34285401580ea230400a85ed026614845a88b24826717b403a80151182415c5924075918200542f68cb10c861ac442f80750a420ddc78e40759e46175441640158806005459386b510be4b445974015880600542c08b610a96428c6c1401588062abc09988c120ae2d442f686930d5e217c8ca8f5103f6080436582ed10ba1ef4433882b10ca1e44161840511ca2d9c10f8243076604bc82a831500ea005415581a30af61fe2202c0830e2e1012201caaf15b2230435a840310be18a48ca8b2a95b31a4c6ba9008955f23042f68cb10d5e217c55786431ec62b622eac6c5159d04ce4608f1f0bda04cc2ea8b25964a2d8c33686910d263d5c7004b638d62217c8ca9009203a3d5c33b92128bab04cc2ea858116c62d866fd86c316c12d8e09985d50b02152c09985d521460e7a2c0c5ed11822d8c2c0854f1ae517560998f1f1182100a2c0c6910d262f92201c6b5232e100a099c13316a22304290905687ff14845a841339e3e2d4404186b510be4654795886710561b2c38b85ed0c56230482b840511ca2d9c593869105da376c7a880bb025e04cc0fd80150c6e378c26a8580802b087c42e87bd10ca21042ea83ff0029101635a8867105617b431084db1fa6155c5c68b2f0d6a21743de8b75043e27b482a840520493cae31490091657450c5ce4b25965614841bb8e251b062c92595cb2b16c6153c6c186c316dd100e0fe90091eae100a78fc8c10bda32c43218f1f1ec6484a78fc5ed19621ac442f88c1155f3c8c78f908d155d3c7e364933d1e3d3c8e8c98aa89e3b2bac551933d15cd2b661cf8d83157e148455c48c18bf6230478e8551020a022c0278ad9010d3c764608083038e18ac2a886ad068e0ede05083b695b304dc28748c18106071c0418719170e178c56c88c09d634044758823d20dd2b662c4890c91831ab41a3862b01061c646f1858f0c6e17742ab8d8b21e6230458693a115b132160e08c849e2718cc14a4ee58d62217c8ca8ee5242538066c18be50a422f0235bc4d10d6d01e695e807885530aa47004f0783fa3e92773c103009d3b968b68ee69c3319b470c4ead8d561a2c28e831d001d3aae473934b01aa0972754cabd16122c3455393131599289e812839e943f287c5134ea59a6a362a751c6250c4e2c9a74fc6250c4e2a926e5c5591b953a5e34786bf1dba2d949094cbd8d1e1afc477921310be3a4c7c38625154928fe65e8ff1147d3a4e555862915f53a462a793969d17196475b4e5b9856113c61b44eb850613aa5d7cef715762eba719ca7d089e29d2704caff014a2ac26f8ca111b962c3a6e9c6c7216933966728d01089e349a6decc71191e113c63d4a37843e28da0a2d121028936de17a90c09897092462588e91ac902ce02980b29b571b1c61985ce9b471c341c192149b13153c2a48cd29b0307fc7914d7b82561ca205ac0b51c1219aa51ec54d147935ce99a8b3a9ad3153468f44eb89d6445267ac54d1701336e06780849917153c67445e993f2259447e89ab1b5626fa0dac24f114e1bfa0d9d1c9036606d438044518066047428d40af9dca014422880af093a035c769403b807617a2641cc8b1905332e3378f22819303240c242a1a22e0a8264ecd1517de34ac6448d010ab23642641cce70c522e2a640c54d150d31b66628c9d089e32a262ad11918a9239e962828c86df0dbc6b988e698d315242a68cca98cf04f428e4987813a025c6da8986939b1b4c368800f24e227324e1c9c3063d315e2dd860097cf2f9c28d4a038846407a2d0c6a70b4217aa4f0ca0313c1298e5318c57085e10c483b4c579d4610ac74f4a6394c63a92604c1b50a31245648a8b1e97e70f2489a4beb900649fa5f3c0e7184d2ed60d792da9767141c36e85be96ff2dfc50b8521141d2ebe5548dfb15612dfe293852316252da67fa800f23fa46cc7a24b4da56e1d3a562c62b0b3e16fa31fc63f15892b0e5618e8895bb3adc05e44a58aaa12924d2c551120d056682081591f151cbe4d2872e94334c0c91980ef1e39280e5018e91085e412a501c43108563a2a460ca17140a280c4608a18958b425c6c48eb0958740ec213903e95772aec6d18e850476401a55dd0351ad23fb2542ce85204e109c8104a63a0f242124f0c9e11d2528ee8058427201d2786826842d20b505e61c181789387270c11d8a3a938741744e19070939b129c711498181aa03940e6496b9cfe3a0c20f8e7c925b302447b492b8ee21da420f876a8f5736f43d58dd31d5d) (ReplayFast.packedGroup 6 0x2522309c01503f23f82195c35f022500562be88c1002a338c360861319ce28cc3808cd71f36268c42686a50c3a2d94078832a909b484c3818dfb0d2204c42908ce114e21bcc54847018afa230400a86130bc6339a309c1f5118200542be8c6b118223bc9bd8c248afb0054460909f12f626a446588c1002a3e6c750884d0c2607d404187030262274c1cd835f02561aac909839f0ce2148428585090e161b6438085570afa2a348708a7893a7344c54086c10a66484c2ab923f19e5232e00a88c1111a04ac46549a992f607d404186ab002a230430e862113ca2d9407889a913a62134195d24b0e1230bc19549d393a631124d4c5e3111a34a409591a9188925ee0fa88c1002a3c6c0418c870c4225ec29985570c421b0463a923f242525ee4bd8a588c8703c41ae45818b02474a309c7df0fc2386441640158c260054945864314f500565448a331182187430f801516ca26a467787090d4a03c4617924b0655005630f8a8903ea23bc43487e70029184e3098a89146629cc2f18551154a152466a4a738c3e26a46778c2913fe29cc9d08cd0954b15ac7d087028c272a240fa88ef10d21f9c5528ea111de21a43f385490c26454c6104aa58c3e0052548c0bd193d07fe0ff82749513153c3128a7b8ad64e3c3814a3383ea020a49ac8670a423afa2b5c56b0cde19b449a4a27825606040cb4a1f89aa48ea4cdc4cd233d25ee0988702922305ec12a844691973b74381ce8f0cda19dc54c46078e321c0c73685891bc507ce0f98a7a8a1f00bc6e441f78b4607da279c71709e512f68a5814282331b0408c43fd855612f218ac2e31b710a9e8998c7e83f71a8c76841f5854e07ec37583150c9a42bc06681f51dc50c56858886d1f2604044a841fb854e230418a81fb07fa4e245b2850f0c863d8c94a8f8d155907ee0fd83151182232c47286430c0d232e465928a8c0f4a5454f86071539240e17682ef1569232e48889031d450c5615388c107fa0c544598557271225ec465897d1be125ee7cd8b65213e484c36686730d221eec80e8b84862b23041fe8f9b062a2394568860715810c564608f9b062a1a4c5e68b2d24c22e8c3148596862b23045b28f9b24262d8c18a43fd854e4b740fdc1fb054d0c563628b3c854f0a9c18a88c112f63e6458d8b011c3e2c849a883fd1f0925ee460884d25164d44792484d9f32339c3ee8d1726a237ec6c192130a4214945f886910e162134548494b93ea217c42e884f87ae252a153c99b062a40341538b010c4a213a153c97b054d213e2a7884e909b1bcc6924315943e23bc42f86b3054e23043758247109a28cc5448625144e3cf418a8e80946723bc42f86b3232a28cc8a0830d02624c72519ca4b1876372c618484d943e21345198a899d424a2c3214a33909a0a9c375824711de217c359861f0c4a289c79e8c28944f2b2c76c8af6909b0a9c858817b0dd6091c1718a1f11de217c35988c11f363a84992884d184a3b64666484d8c42213458b833b1b15287e153835b0c5e42c40bd8a1f080225ec92a8acb03022bda50fc99b054e23bc430885f0c4a25ec9688b4693370a9c858817b0c5e0d6c460840112f6495456881811609261e7c986370dbd25ee1ad862f05c61bac8588401264a05ec5a6875e909b188476d8bec854f2304153884d19064a549458ab2929325246659212909b0a9c4608fef13362a94287cb6525150a9e46082a7130e21346328b8b163607f464193571aae3bb419d897b15210a9e15388c10a1e287c4728a891fde1afc5548aa51b1e2a72287c50f144e2a22287ce97155d0a9e50f88c11512239434788ef0a1e217c1eb8831197a223476e812b054d287e50f8ad911824a54101894919062ccc5198b6c95b3287c4608aaf97e23c1c5c5450f8aa21a3c35f850f02563b92544cab3252a2c6a513cb0f15f6152c65e4a1f930e23bc42f919512224a2a4c3c8c11d2d24463d98ea291cb3a7c74948cd8f56261a194c5e1065123062f68004912b03cc5d2458180a23aaa00acc6f22a630a2002c5fb000a00542c0845b039d16062a8821d0b010cae6d5907c85970d742e64243a38e395a099c6390b322442002c5fb026617b4195801504861b1c00282cb1182225416983ff25ea150c46648c1802a17b422d432b802a4b74121c24305c60caa254c52111810ffe1f38dc90ba90cae00a86ab0bda0cac073814f197214742548bb28657005400283ff065617b416985430da640343558895059642040a685d5119b142c0958e8e9183149c54445d587ee0f9c33a445b8a6649e40a5916b19720f9c5d943ff865600542f6833b0a6649e410e8323099a1b841dbc0d906fe3982195c015065615442f682d2865717b44664243802a0cac2f682428657001400a83b707fe225419582d30dba1b6450f432b8b360cac5d943ff876e0054446926b06ea160409c802706550ede00a83ad837a071c19142cb87fe415a002c5ed000a0b8c00280150baa230400282e7011618ac16583ad0a860eda1d6cfe3204a1a3c22d42cb8e2e18ac1d283ad1c7e403400786e30a860b2c3478a2685970b2c22dceff08b52306002801511ca175632d8e1488b7175446040058bda0012195d2031fea375c6fb41f785ee07da002c015000a18cc1ad828d052a090c70a88b311760ae40d7828284870cac22d863306b60a349918243158a))) (q (q (ReplayFast.packedGroup 6 0x2e3c0dc8bf51a0e060469682491b6e116470e458f8a9a04c459083b2874b0e943628c4c874b2e3c31484f51a3615348918b8f03720e945fa44f5838e341c54a8131125e31321d6c6290e4d0e968048b1c837327cc0dc897d07590dfe0de8322837331340dc8c8b152a04c48a087b90ef60b7c0c9437d8a92165a0dccb1d189a34b40dc8b8f049207f416f81f0837306e4626932306762a54098892f1a0d06e61be837f070206e46968c4d13e618b465684f5171e09242c78de3074a341c8e488aa8b1f31346968b8f049234bc4f9911722ee075c265881d05be154c68391c91a3615647e444f586be313437581f910b20b7e0c08d06837334b462689f3048e06e41af837f06fa229c43d8cad0f921f2c7c9915b108618dc8a08d6f02561ca469141b98d5618b438b81b905be0ae46f184f709ea346c660858f07724c8c36a889c8b1f313419d8b1d0ec62a520dcc717264a096412e80cd06b64c8c00e833902d6452454a910d02621cb478441b58e2e4c9471d81f3117622cc2e781b5067206e40f3828321610ff62df86d10d1508ee2fc80bc81c308ec07043518e2a163a18ac01d24b50c06809907104da3c82152cfdb045909968668a9a845b2c640fe8b88820f3cfc5c54089803e00ac01886c7020e0c04116874f0112003c3b787af071a46cc3c788030ea249fc0ef894b107e0afc12f87510f0e0a942dd879d0ed209944a9831481131d3c03186c7003e00bc0188449229625b43d1892b0dea1c843348659011e1d7c044878725460da42e583fd21d21e0a116c6c70d9e1b44992823110c61fec11687510b820da4007875f1e5e039415e80930892453495187870cd61e8c27b80650aea0ff43c143018602007c08386bd0d8e00bc0188733079a17cc118874f151a2ba45df8ab917862f1c5e0861f0c721a543c3865b26c642bc3af8a2b0ea208dc31d83510eba24b429c8bba95d3007c083803104621d3c5748cb715de391465f4ae9951a1b1c10f8af115ea18e41b98c53234a0da2546cb9b1592087c60c41078d8e27f404380d7020e46c44e647338bf232a45468c088603007c1808c0906021b1c3998b9b183e31bc7d381f9165e156a399c18106021b1c5dd8cab15d21ccc2f68ca498131a1436386cf24aa302404385ed222d31be47790f910be393c5cd4c458d9a3e04909488383f243e2424c6970622220c42441d985da087c0ec9008932b188c4ca498d988a4c8a3a6c3731319185631182490c2a4502139c2c903fa09cc3a69142950b2a149488431084a39fa635ce7918d34004214900698cb006466d410f8206043a2c1c58323b131161a381c306890836106820b006530a650b8d7d1409309656d8d9115e926463459121024e2642604c5fb0c5630242df90eb022e19aa604c7930f2a19aa226d07b08992fee1ad8b4697a33304664863919892d2e55092e703fa2d2a32bc05b00aa474a32ac6570ca92ee61018d3a8c8f191c2f544a3812e02742514baf9a0e2f7c10f8b0a8233151c08c48c5918a36fa5d3c38d001d182e27b87150aa618b4305866a974b28a41248a5087170354069838a90e712ac235887289731d5c12a441f883e4daa008d21b23ea12e40088de6971b06b40d78ede970b18bc3fe81050115198e06a866296db4e4c7f48e2896cf3c6472984231e2d0016394800496c74a74514404b810a37d40254b618c6634d41178d0501aa3a1a593cb270b7d0ea61ad83a9168d2d36319859f041616fa5a3cf0b1d0d2b6656c8cea968744845484ad58d562b5259ec2f91cdd074e0e484f707e2074c8dd87288267188c0994b3389b645f2597c77f11812cae56c821c964f01742744b2589ee0db2590d15d03312c5e2a68b129603189c7a74afd9b2a037406c89570aea14ca57dc6bf0d8a2d0a56ccfdd12792b5617c91ec956b0c6486b4ab39a721192557c75707f2142a556c59319212a961418290884f405c80d842712d52a4661988e6951b060460e4a898a9e31a2540c5491419179e70a838122ea441c2f3927881bf4abc06f4a7b8136025c1484a73820e129a538cee702ed28ce479855504390e261c48cac93cb0394073865293a7026c87749a9868e1eaa4c3cc0f129700c47244857842207d2426c6271b0116be1eb85ae830f061c0414251a686094236fc0f11e11061e36f884d129618d42aa913d030e215c30f884d0aaa413c552494b8dbe21342aa88570c3e4a544a586931f7a2a924a5c8570dbe4a5430f86c1129609ac59d46df909a155442b81870dbe18d489e884d0aaa187c552905312961524931494b8b2a187c4a586b08dbf178c36f460b8c6e182a432c35b0c6a0b8c27a898690af061c42688570c6a155489e8bfb1fe64e7242bd295165e40547d246df830e1b7c7b88fa48dbf4a54599418791de217c418818711ee07e442b835b109a18d443282e321621b7c05686371e023e4a0c3c84d10ae23bc42f86b3232a061c7d287b303f21bac123835315a9061e38b835b1e122e9c0c38bdc9347361c991498187d20dd24a4c61f2581215e477885f0d66169c4a489811aee060442b8f4c93031b9479e8ea8929323bc42f86b30d1e1b9435f89490a923e1c750897b8c3e2cfa4a4cb39186a3de475448cb8a9215345b744efa64617d443681ad130244e427786531f252136309801503f23dac30f8fa517a11c06312801503f2) (ReplayFast.packedGroup 6 0x1d148228c0d014e048c81e4213821240bc06980d501ae0a0c77e81031d120aa4085903f00ae01646c58fe5207248bc136931700e101fe12f826304e500ee085903f007640e410981031d12486439b91f524364a9c81d85131f1601fc30690371f6a4aa414c4213820600ec81c810b207e3a2413b903b01ae034c06a82831dfa11dc10942778a26056201dc10b207e00ec25884ad04ee4112139d2e3205500ee820803b00c2040c744827302b2056c19387551e8109ce01d8e8900ff018415480d701a603541418efd24a21cdc90d807f1f1618342378fb480ff018419381250dce07140e1885a8077018434486830552042c81f80d701aa033c6e8903701fa3bf408189271d1240bc14e904104e6067c0d18fb51f16144c81d829b24a21cdc8fa807f24560eec81e9065132211a401d429b82b60a663e28f4084e73a2401b808f00c20aa407692331b1607a43fa407da38e3e2a030c2bf02063a248208061021640fc03e903905320564269827285330a6406780d700c20354493902f02063a241548d4f04be09b413182d91fc901f614c80cf01ae018406a8927205e040c74482a9053601f46a742c5895640f214dc299019e035c03080d5124e040c7449041021640fc6e8815902b63d0408e85150a262704607803b20750a66030810b207e11a42388477207a490481c4213821640fc076841f101a499c953403ba05e3f9401d93171bb9077e2dd8d8a80c3042c81f904300c215e4820407d84be09b41318fe52056016c1094061a086018481d80fd1dfa040c084807d05be40f203ec1031d1200dc084902f00fa042c81f84af055203b40ef84e11a8e202c6c58745061e097c131822483bf042c81f80d708d211dc6a89038824711a423b8461079640e203ed04506d2023c032810b207e12bc15480ed053e26cc40487e915a624fc0d2903703be3ed201dce891b1600ec7f24061821640fc82184af00c20c3481e83cf05363bf407d80ff1d1240bc14f829902464114815880d08c24a84055848b0dda40e46c5807c8537410c085903f095e0a6c3a587db02450a6e821806105360c3481e810b207e12bc1b483cf05520a7c0919045101a11849508469245e0b14187430d821640fc257835910164a241868369821240ba186c10b207e0a7414f9037208a0c3422a853725263ed21acc2a9021640fc07684e108e23bf407f90b7205d018603082bf81fa3bf2091c2a9021640fc07684e680c3042c81f9043095e0aa4076808f02463e2c03081a5057d048e047810b207e410c25780ed01ae03540678103078e3a24817805f06b224fc5698fb5024640da1acc2a9021640fc076880909c226cc23b9045061b088c81c42df9d1200dc817810b207e12bc15480d508e222546a3825f04c6362c16cc2d920550afe3f4880909c20a4e234847105250aa6085903f208210c414dc1031d110a4e22f903c84ef088c81d42738a2640ea128cd4f1bba097c1318fe5044b1bb481542198cb241120efcf8b0247048c8ee41b98e0e1a6c7ae87590dfd05b67be8e12823747ec1dc40f9a5162b3a031ce3b01d50136608800e80831b4c234863304be01349928041041609dc2dd827b100642bc0b684a7270e11248a584d50f261e8c932876924aa1d7c39087870976010c11292fe8083013499292b91b3e1b5434386850cfe11a4319825f07fa0fac1f28a3524aa1cec3a7806301f20a5439087af008212149ef80030ee21e1c0d082a881f34c943a78063013611a498880ab092609e4007876f0ee21d7c25580f905363d543c38d5d03ae1dac3c183c1096a0684302404d8d0a0fd436a8633009a0a4c3d486112622050a026c6d50da618cc2dd81b90b761b1c234825f260e013437a879321d2003c3b492550ea21dbc3c186590f5a0efc25a82190e9e20043078250809b02ac98386330da616ec900825f093a09cc026811b2296499422492550ea21d7c3b887a3244e1d3c3c384ad03be132c15f8369069e067c61642738c6609ca026c3c5009a1e1a139d3071ea906e61488669094d044e62681b9191a044c5fa82df10f9044e089854d0749044e696845919d21884139825f061a34bc0dc8c8d0d8a27bc15183591a363d7c72886cd06be0d8c1b287bb0226155c8be84db09b2137466091bf0bf636fc691445984e60c3469787090d8e1b7a139cb8f0372323458e82731a590e961ac8d1a861b06e464693610d8a116436683a5061a33a21d2c555074911662a183a583724d94646435986b20d7c0dc8c8d189a0d9c2e48d2e86b331341ac87b123550d6695282df13950c363108d2c85eb476c37141b9989a341c0dc8bf5074a0bd41868d2f06e618cc0c0835510b2346c0fc8f75134a42c44fe9254861b1c5c1d282f50c660d6c0dc8bf513e61b1c7848d0703020c343e4915b076645b49758a95025607e42fd850b0dd61a8c1fb83e7189230cc763430d85c61a5c18642f59a4611641d28d070c5e0b8c0dc8bf505ea06042e783590d2f091c5fd45cf83722fd43e4915b0f662c7227ac69706e6121a22ccd231a5a187c22c8d1b1302180222cc1b917ea0e941ad87171e121b1c69783730d2e121c68343a5971e31341d28d231bd634b21d2c3a519d2116404f862d0aaa0fc425384fb03722fd462682f509ea346c2a68b8f13e634b446c89511a5d11661d28ce908b24a146914459989a)) (q (ReplayFast.packedGroup 6 0x3b6076801f20c903b60088efd006e02c2021ce8901ee01f2008c449002203b482181af008603be8e48fb48087001c0c68f408023452c008403f806e3b32008d041207600fc81c90e7207e1094008403fa076410408f803b1f16001c7a0805f1b9e0ef421080ef008600fc0088d6d0976086208fc41d088a004201fc03f0fe61fdc3f6881507ba14a42a5847b22f903be0ab91312459004681d9041000e3d0402f903f01e606347da91c71f1603bc08f90430af2004208fc4c9226d03be02f857700224bb48214011895a00448f8403b82d200ea076ce8901de01f203fc48908bd01f6820903d000e3d04744803900be01f48ce903e80fb41040038f411d1200e402f8037097e01fc03e8503083a01ec39b91f5087e00dc8209039245a256481d407d800e3d0401c805f0912121477e9039085e01ec39b818d24363ed40ab807c80ff3a2403f85772082001c7a0803900be40e4217925281030de403d407f887e001c01b84f10a12123c2a88502807b48640f18872800f00f41ba807f207e001c81d904121d63a24214807f207e43ac744918b1dfa017c928873d102a410401e857700be14a203fc0072076410421284ad007a15dc01b807f0796055481e82551dfa03cc076407fa076410421284ad007a15dc02f85291022204c8fa880d245640f444384c920ca35542348efd01e61382003c0071d1210dc8994007807a001c81f84f721da01641c84007800e3bf4149805f208210c492887410fb61ce43a280ef007a15dc27084b10956411481e809d04a201fc8174007a082017c01b91bb2696462c2458469207e40f425581591d1203dc218811f101a202c950928924ba01ec0408fe5000e4c1c13d84570446270a0acc059006e10dc043411fa31640fc01b934b208200f42bb80f7086211a424582c509c1037e1768ed522d901c6300866903bd012e2da90fc807b04ac02f8071207e410401e804b1f16056c0b18e8901ee037c2948811102a486c39e860d24a24974718819081bf037c81d815907921414038903f02c63a2407b9041007a012c7c5815b00be00dc6e88579208606bc08f8fb50c1a44bc39e925124ba3bf47f280970a223bbc0e6415982c63a24038903f00963e2c02f903924321cdc90d815882c700f401b8c0682b700dc215843120723a2402c8086809700f48208071207e00dc0ad842b086240e4744850502ca012a0add04100e240fc06f903b007a017c28990430af2058c53240dfa08201c481f803702b6037c2bc9043035e058c0e6415b80e240fc01e8f8b02b644cc744415b80be361489781598c1a1f147da40dfa08201c481f8425007a017c532852902ca20546c28e88807b01c401e903b11e61074820903f00be00dc9a58efd008640e41f084431d12361408e8815207a14a42bc90652085010e953804308ee037a01ec8f3083a40fc02f8037087a10d47449039007a486422f934b0e7240f46da87ed02b101e690c846b077e366439c4071806e01c403c86650986221a03cc07902b640f420e9039077e017c28387ff1dfa010c23983dd0fd61fbc8fa87412456494481d843b1d11056e8208071006e12fc281807908be141c3ff8efd2076107481c805f088a1964744904524a212ec39b91f51ad901e621f807882474ad4295407980e200dc760903b2082016402f907f0cc6265c81e8da11dfa04740438e8880e300dc6e8846900e20554091903b09821f0c24983e900b212441f88efd226a0fec0788d4b010e3f9402f8e890cd240bc6c5826d00f105661df83dc8247410402f87c309260fa42428efd207a44cc744811d88520f042598db324a101c62aa86db1ba2197a02fc03702a6017c74481590356073402f8e8902b241040ad8f4102a6047477a405f80be40fc222812280c305ec44892d480bf017c0a987fd1d1201840a98037031206ac1ba81cc80c3017c01b8dd100e201847a0407182a64d344528499093608946f9405f80be01c40c4c1591d11017e02f903902a600dc6fa40ed88e243ea038cefd0356054c0768c271e8206c403840ed9dfa03b47a08ad5031201c2076c05f207201648a440e39ace261a02fc153006e017c20e842d01163a2202fcefd08ee0f5c26a815301da068402f80e30425017e0a980e3206e01fc744805f08ee03cc271880904e601fc079808f09aa09dc82282ab0fd2068c0cf8f8b238e3ed213bc2b306a109ce0a98e89285208960d58158842740dc04c809b013a3ed4815849f069e250a0d0c0ed1d1240bc77e81a108ee1d1c406830f1bba430c12f82631fca089482241a19d12054c950922f1b1601847a0805702723d0408e815881db03b477e412382a600ea076c153006e022c21e904109a640ea03fc4b1095e411415990428077022c01bc0d701a6035414181091dfa40bc01d8f41006e01fc038c18d1f6900de091874701a6035406b82831dfa040c7448037021640fc0768071181a029c81c903d08d23542091c03b1e82034c06a80d705063bf40818e8905524a84928806182b6410201dc0d301aa035c1418efd02063a2401b803b2086018434182a9021640fc0678dd102421f147da81a10426048c0f48c0f0776085410785a70b76097c81c847700e221dc1ef412381a6035406b82831dfa023c0818e89006e0424817810b207e00ec82184af055203b46c58fe5245e28641368739053e) (ReplayFast.packedGroup 6 0x5a459d803b18861a3c6ac8c3e82d33fbc9b38c4310be4e2435786911879058e2f98c3b01f22b3c99c8c3c82b7080c1649367048903e607c8c1518762b3c611862507b6310c10185b3106a1afc748882281f3305461d8c2301f22e84567815987b6189410188890f6503e607c8c410e0e305461d8c2307b6189456782030b6620e43dd830302624d7c52440f9984630ec31280f882ab05540418c4082ab31045d081551e0e2cea0aacc411742087c3498d6320aa0d7c2e0894d007e05520abc203159d055662081871876310c477885f232a2e846ed8f51025607e4002414386961bf20a0cd0104062c2a091cfd7265d047e2e188c0823b11a42be41118aaa262207bce33152d03d6310859681e727cc500863913f100de01b883f064903be1e9838e802f005c2dd837481db30746628b5d15e616644ca40bf936e269c4aa85470b2d01fe72d8c50802f17e400b4037864a43b407a4017817e03b403f8037038e06fc0e285ed0e2a161407784d1008a03dc00b9357139a0b2a00bc5ed018e0acc00b80f281ef17b401b81bf01da03bc0e28017018e0acc3158c010e4903ce3158c0081df01fc38a862b0cd600dc0df856701e603ba07ac3d10b7d03ce1b884d70e4903be38a807f0c5619ac01b8585038e41ec0a186430b9903b62b480bf80fe0d4204cc59d0b7d01fe01b85890e2a4c3201bc037265201fc01b8f6901e200dc084862b0bf6022c04c407f80fe00dc0848df5076218ac04cc0a1080101fe01b83b10c5616fc3428400806f18ac2fd8099039201fc04580bf118200dc076932303a503b605083a280ff18ac38a83a7075e03b403f85cd0d0a003c2df8ff509163cbc12940ed8c561c5427b84f10b160bd205fc5fb0132072404585ed022607043158715017e03b433584f70b16028471083a3016a03bc8e48d8b1a6a03cc62a8bd11ce6380c03b92b081e741c4809823d1d6503be58f8b23156218e418040ed8bda02642fd81c90116044c31b80ed05720af43758d8b163e285c5588ad70b3204c430a40ed813207042f680bf018e25cc03f86b70ca5031e06d80dd0ca502fe05f8c8525ba0c2a05fc6c70c561c5433586070b160e8a04cc7150c56026433592c9069602843218586813317b404c80bf0a0201fc06985690e2a482a05fc5ed01321c546e681ca813318ac15089e5039502069278a7480ff16141a8407d83f2005203dc3f107d2180203cd261153a0814560406b9ee22c6c0fe8b8a80cb03fc8ea40619c761c24316866b0712350a02fc21f000d01262dc850c808f04c472f40438b52230201fd323068e00f60e1895080770b8c317835b070222ec45986a51c7606bc0da8aa4807310bc2188fff21da401201bc553002900d60788f12802315c40fd4007800e11a401d9039006a00dc219903f0022010c81e400780be00fc7448037083a001c7a08039006a00ec81c8433207e03dc03d87410fb60044922903c807700dc20e80071e8200fc7448039006a004481e805f00f210e481f4037808e00ec81f8011207a00d41119045096e00fc7449041086200dc8218579007900de01f8049006a001c01b81af0a2605dc0e640498aee00fc744803b207e004481e80350446411425b80071e8200e402f8307208100ee01a84c1000e00ea01fc035007e011e003850a80771d5c4468412806b00d481d8011207a001c7a0805f008e40fc01d910f1d122b0c01c80f7010100ee023903f006a06ac81d8011207a00dc6e88577009205a40308efd01e611c4956841d007501860bd806109321592024c047207e004481e903b09663a24561803c808f011c003858b0a11011e01a8011207a40ec1e080071e82017c01b910f1d1200e4820811d08523bf491580bf23161fdc3f69039102a4894234852b1e8a15f201ec011207a001c7a0805f007203dc01e807b20721d043ed84e108d2010e2388ec31df900d601a8011207a40ec035875b2512371402190430a6e4ae47da4043a076004481e83c109663e2c01a8047081a01ac3ad928908ae16646e28761069a17049158037035e010c00b902b0092011481b806525da3ed2032c3970c6e004481e8dcf0a72208434c830904f9011626886fa808740ec008903d078212cc7c58035008e1034035875b2512115c2cc8dc52456107402180071e8204440328095006e373c82285c70c0600947f280450e3e077497680c71f69012610d8049207d01ae7c580071e82017c6f4860d033603ba023c0071e820444008903d078212cc02f80370fe61fdc944912f08ae05046f3860d25520c148218fb5206e02640eb831f0f3e0a141d586f91b55010e7c5903b002240f40038f4100be3a2401c804300d648aa021ce89207610a48204035800e3d047c58011207a40ec259805f08d2010c81c84731dfa05ec74483b5008e00d4035c7f7266e44bc3a0806b1bd1010e03e903f08d240ec01b80431dfa01fc74484410a3202ce2c484c280ff004481e805f023a4102021c04300fb11a4008903d08e211ac77e8ec32071012621290408087462c81f401180223bf4021804901da410c820805f006e02c4244848b207e40e421585790a52001c7a088112436055c08f404381da410c0088efd20821124744807d008603d481f902f091201fc059903b0852017c8c580152072048c916411f852e3e2a076c00700223bf4076848b1bbd))))) (q (q (q (ReplayFast.packedGroup 6 0x916101806c847b4a14460422994da0ddc036822914de1b1c05e87090bda005c5348a650d2209ac3118621143a1b7c530422991de1a3c42f822914aa1c5c11e8a65002e067c30f8595040638d211ed2d114c20ddc135853d0c3e28740df819e845323bc9bd8a42841718942a5936c83db20c4101928c8097016418c813900963eb2036ca8100da285c0f68a1104161c0450542258a121b643f8420b940a01b450b81ed14221b14177820b0ad645cc111c3d70256377a105c1ed0416284210cc62726d1084e10286270b2d082e30f8a1483db005c2fc8a0f03da2dfc942809f14161ae42a5812b142e2854310870283db285c35a885f232a07b450b8a051852370c100c1f902561ca446041ed8d22284c2cd81ed023d01b60368111141501b62fc8a110be6284c2ff809f0c4a0bfc419806d141907b62628a04835306a419641e9867e2bf20e9c54703a5078e08092fc8167042c05941df87da0ffa0ebd2ed08f1074e310847c839718b422e40898112478a04fc1cb1572027c56d81d315ea032c0ef935f03ae28220efc70f0195077636c86cf1655072e04f8adb03a62bd4065869d184a19842ab87e10a361f0409d865c813f032c715809f15d6032c8c78ab914120ecc3d892a50f6e20d400b85f3033e2bbc2c981dd03962ee42d641cb83a62bd40e586eb048e0d4c56441dd802e067c30f8af0813f032c8c78ab9141204c40e98af5039615342c7809f0bf242c40cf8b011545072e0e581d38476032a0e5c1d301962bd40e58ab9067e0cf45048adb03af04c474a8ac88397032c2fc80cb03f23d443db8835033e26242aa81cb0c4a2b9a0e9c7130195072e06585f30f2d06d62fc819e81970ddc57980cb15ce2bc431080150a9e07e462240cb836a032a0e2c017033d032e57980cb15ea23bc56d937b1591032e0658aeb002e02f2065c57715e64a142aa8aeb117e02f40cf8af5030e032c2928a090d5614cc519893d0296155c17b82291ce20ce2065c0bd15ea23bc433882b0d1e067c0c38aeb15b622e445e91830196155c2998a08836b2bcc0da8af5017a17b457786910d62217c42e855507e246540e241b595e61a3c477885f10ba46540da819f0aaa0fc40e2cac90fca06c20dacaf311de217c3478377252a2a8c17181b515d62bc430f826a836b182c57840418d9e01020d8d2eb0cfa07e42c8811e8343067c0d08a31002e2ef42fc85ed178a2fdc2929209173506865e3819f002e17e45e28e5511de217c8ca8b2f03f20c0c095872906ee080471b419f982e0684385819f18ba0d9c45a8a670ac62efc0cf8c5d1cd221f20cfc1a1033e4bac3d887bd231e06843858bbf15da1d342f98cb6833f067c38581b1177e0dcc0fc82e321621bac57689fd048e07b443d8d8b0f920d048ad83b314cd06c60fc833d15da17cc0fe8b5705c642c437589fd1d4906863858cbb21f246a40fc812b0eae00520cfd08916ad038687b8be880cf019c2fc85ed17d22c4c089869905da087c070835f06221efc359819f0b761bac123887b01f1067e17185ed00ce17e45f481131626087c0cf80e103421b1c8d28850834317b42fc811317d21a64589821f05da0d7c18887bf2386465438b835b1ea207e467c89290dd64c6466e82470b22063468f40e18bf217b40338be902262c4c10f819f068e068438b835b131a05c40ba874f1b5e142c2dd89612161019e2f681b10e2e0b8c43686330bf6019c7c980e1038207d42818959041616ec2db8f2f07aa2902070c1b10d5a13ec4c681f503f23e940e24067836a06c435680e1131a0d7c8d981c50c6e1a4438b835b165e24a40fc8f511ac61edc82a8843043e2c0c57c8067162107161af8b2f01f22f5c0fc928e81c319642fd81a105c607040fa8f4503f216ec0128fa5157e2ef45e58e8b13c2298c26380e083831c5c0dfc35b008224a20dacbe5036216a459741b18d5a0b8c1ad8347264617b42fd9393033e06c40da8be5195e2a0c34981be836b06d451b8a0e836b1a442fd81b5157e2bac0dfc527263d06d610f8bbd0a4e4622033c59900cd06c69a28b848343382c3c586ea833f4c8c9c98006833706048b1872a831b18844804189947639ea0bbc6db00b201448eb41699cd623a48e041579ad6022c9018a7281f303e42ff8c4102d205dc61d815701f23cd42fa8c3c82ef17ec07c416981f205a42fd8c3a82d303e42ff8c41025603e498d86131845058e03e8f6a82ab015485940f981f230540aa816318822b3c0b48c3d0d221abc433876702ee07e446080050efe04ac7ea8a4882ef058c620815502d230f434886af10be4654181812b01f2058c620815502d230f434886af10be30fc39492d1184505a62f680f882ab055462081638bf203e20aac0f9182a25342938a49250a308c4608e9102aa14249348507026a13a41f3820d18162cec0f486291dc63a84621415582c603e494288c1129a1b4c0aa8f1503d20bec01785bb148105560b186ad187a0554567416381f24a1446081f9129a1aac0a5927919724c3c369890f2242444417585d505fa29043dd841710d23cd461e40f9929a30ec07c81631882061c0b48a4916b2155417b821d029649e429989af0452266c354415790be055c12b4169982a058c620852702d2301435a885f10d21f9c4338767232a0e745cc8ace82d3058c6208c150a4e30ec0c38acf0406) (q (ReplayFast.packedGroup 6 0x36bc35580ad1e2a0ccc0a6890f0b3e461c09c805702ed0b9636992df0d0a390c02080ad1a6e141c7fa800f02063ab425e81dfa69a47f2081c0a10206021a0aac0ad02aa0b941f883e707da077c36786850fe217bc7fa800f1d5a0c7443841df85ca18cc0aa80ad01e2243c78a85b90ba2077a172c0ad0d560b9417c814b26be07a419f83350d9e07bc49e42f985ca1424934815505ef07cc09c42e582aa02b435580f10dba1b4c2aa8505121e270416f8fdd0bee195c55742df8b4a05140f5c01d1521055605680f10a0e1f0c28586dd0db21b4c9af890f062a07ac2c040ad8d120be40aa82e51c8602b428386d90a164d7c09c4149a0f6388c26582de815b0b940aa86891c8602b417c8306815b0c34344815505ca18cc2df81f9015a0dd417b82eb0d0e03c493c85330a16141c2ab84cd02561b642f6806916c20c8c2c189e5029219ac161832515321a3c3488cc3189e0f0c68e432582260c946388c8f192636f47a543259cce0bf2186c5fb05c90c1e09c850a815b055417c82f701590b960aa82f905ee1a1c35580f10f86142c28380e30dba1602056c5550c6a48040568b590272377a0aac15505ee0be4183809700661a1c2ea894b07c603c417280b0860f03c40aa82f70fae42ca0aac2f701e2016c0aa40ad81e218d40568f3300ae474a16fc2f705f200cc20b83290b41041626b8294810b35ac082808485a70f8428542d1995208a49d08c1c8287053417c802d0d56050c97841f3827a0b4428786ab005e009c00d802d08a2053428e84cd05a607cc4018e0d050216f41f883a885a70be401786ab23363c5492b41f383e60b440a686ab0a3a143c1698d6b05be38342f7834a85a70b440f982d3003600bc0a686ab0a3a143c17c845f07f23c549a2804c85a7006c01683f104290b460f9814d005e006c013802d0d5620ec16891050a3a114426682d30da21b5425e919b283a200c4af8dd685a7053435582f90a3a15542ef82d285bf0be456a80a10bc90b460f9801b1076053401786ab0a0a14741698cb905bd07ce0178027005a302a09ec14d0d5610d428e406980d2011436381098b6a44442ea4045827a0424022844d045e01a40f985b7060e018e02b850a808b07cc2f68063027a18ac38486a50d8e0c3433585b7008a0b4428f430d8e1201a492586a5057d08be2ce83d483e717ec084813d0bda018c31585bf0bf207cc1c086a5158a1a241179279028508be0a581ce83e71a9431585bf0d1217e44608e3b0bda042c85c9059239618dc01d80ed170e3ada085c22f17aa2b12031c0690216018a09ec06900c617b4315924b0e1217ec35286c708ea106c018801f0b3a04f42df820f01e20c940f9830c864b1c2403485ed0bf6492c20d8031003e18ac23a859d0b7e083c07886c71b5e30bc26b8e3b0cd642bc1419274821338ec617810924960a0a18fc6231ac904260348e3b185e32b4031924b02120fc418f40ed81da044a18fc62b1c761a943639355094e127c3708d3907a603341484069934201a205fc0f123a501a644c85fb133e0c7c2fc85ed00d202fc4eb89ab1332236c2cb88a303f2116a18fc36f01e2247c06780190bf6021c04b862b0052474c92585030056009c38486a50b6e17b42dd865b1ac21bfc46683171dc502fe4cf8899118207e49098691017d01a64cf895512ca25744a1869100d10c6636691730f760bbc1818ad703fa2d0207dc0fb088d0c363348f04860f1b1c35289310d150bfe6a6834105fe463c3ab869d06320c546a488f30f860fcc9428b8704420c1c2eb82de85ff17cc2fc8d4d0682463c34e85ff060e142c09281db220a158417f4307860e3522184c2471935049687181250a390b7e18a8419027243f48a584bd17d6466a092c12505bd076634c81d885ff0bfc74e42df805e006c16f850a83b7142c28e81db0a350c1e18c841b22d62f9a180d2d708350bfe00d801f2256054217ac31500b2114216fc8d10b6a2aba16cc7fd1a8a0a52162c2c500bd0b2e2a18506858b4e4c70883b8857f248441342bd98da30747e78ca8823718bc38b82e302360cbc9a680a107f50ace8a080f885572ad405742a9881203ac37f82b10cd50a864ec8eae853f362c3d5809e8537264c2e241b98cb638a415881b885330bb4856836b1b2608dc4244297a5d603e2149cb2d030e2cc2139c6210d82151c2058616848b025c5ac817a835337fc0d4420b808601b413980f9048a294c35f85f91496082c0888a4484e709440214245848a178c07c42458086293c2a6806d1e5217e45254043848a292c0218a5314a2293c139801701f10916528824505260a6452842458c262912021ca510086292c12282968533291c2a487d10e05018e9258c2f00c50a5e7b582938c3e293a021ca5100864a1446081f904fb21848ad8f3905f9010e528827d008628b41768693050b4e6c394404384fa28b40218a5084fb291c361801701f2151413e8a1b0e4e188c527427d802e00ec0e742778b261ecc101890a84e709cc3108277002a220c522427784e6187c96c853d0d66465413b88ef10d21f9c13e8a4b25d6454c0fc8a590dd6091c76c8a7884fb4b648ca853d04e6187c13b85770382073a13bca2314364bac10091a884e71b047c4426da70200120b6c16d20a1094e401833884a315444c4422994d6290c114819f1eb201b2114c5f90451) (ReplayFast.packedGroup 6 0x49a46c6850681af1b1c078870d1e122d1a06ac2fb09d23b8a054c6c701e202a43868f090d4636ac31782e3168d02a62f181ce80ff03c4317924b020900ce2aa8dd28047008c01983ef07da23cc7618c5880cb4cfc14a402381e2008c0108029039d00ce2fd850b006600a4435403380520dd40e782e301e2141c36e88f301aa142a014c02311e603c49c280290a0e142c36e86d9006601fc53d80a914822d3406b829503d61ffc9a586a30d4e019206bc8ed212903569a6829481531b74078840f045e252c14a87ff01f6244203fc2e3270a23cc96180290a0e1b7400180f125e602a403f84150a1600cc04185ff068a044c6da8aff00be2f4a054c43900ff19a4014850b02de111a019d07508be41ec71184470a32035c0f0402991e600a40198ec3216100ce4798ff5006600a405483ed07ae4e14011800301e201fc619862f11cd01fe00a869d0d461a9c03f811280670f841f680f100660d24777403380524e1447980f10dba239c36e91d304ba03544b0402980460fb49c2846d0052051c09a92b9025100a635386a30d3a1a344798ff525ea000c01180a9005207e41f083ed07ae4e1401981e701e63cdc089811700ff457c1a29087122a3394462807e822f1a9c34e811311e6362435183ed07ae000c0e38aad022d02b631780ac822f2fbc68a8d011a5613d462340f3a5ea061c0418edd24261874056c2e317f500a61f083ed07ae23cc0148027025a093405680f30616020a079c69d0d4603cc4d589e9137e0e4c4fc40ad85f60512054c3ed270a008c05486a308da23cc05486a307da008c00180f1015a10441a4811701aa0e2c98486ea822f095419b82b1056e0a2a056c0a90d46145c37b851d270a23cc0788dab11ce1b748a48508815323cc0018435036e02b43c780a8815b02b421a81b700061e3c1c681c70ae902b621a81b7110e0fb49c288f3000614248d8879904aa4252054d1b10f320954467828a804723cc00180f10da21b1c33f86850d0e1b4c46885071fea003c3c791b3015a4d2c14a80a9004502b67fa800f0d8e2da43cc80a98f5e10dc0db40038d5602b4024800300aa02a4342886b11a102a600180ad0092015403180a90d563482054c5070a161b4c02b890f179e2d141264063809205dc00180a900b6018a054c0a900921aac23680028153015400180490d561a1436980a9022e191c09e927d0a19045e00180550da601249a280a1022e49f418d92710a19045e00180550da602a40568049022e00bc9a280310d0a1b1c36886ab01e217ac32d90af04420a44446850d1d7621e40eb851e822f1b4c7ca8685022e04f4a0e8ead020504f634286ab01ae281c050864706360c847fe41178da61a1435583750a1a045c93e8646822f1b1c355919b283a467c38d851f268a075a054c6d3082e106428380030da63e54368804901e20fe405484a30cd229ea054d19b0d8e02a48cf868500aa02b435582f511a102a600186d31f2a015417b888c80ab000c02480ad01e249e429984cd00aa02a420b81170da21b1c25e919b233e507453d81bb128a1c142754117a4f2105c35591211ace38343e98a40815314cc93c84cd043a106c3698d7e80ab14cc93c84cd0296000c02480ad0d5623cc126840f028a1a1425e919b03be2342001c0a924f2000c21a80548007000c054814b015a1aac078850b0a0e04dc36e86d30ba2239c6338c331815015600180a90a6649e42668049015a03c42b091051b360f2449e8c0b006645ac36e826100aa41644908294800702a493c814b015a1aac47986350f861d5c1f9800302e6101c19a40a98152045c09e850724d20bda09ec0a9022e23cc35580f10dba1b4c0f5411791e6012405686ab01e21424169850b1a6e1b7436983ef027a174452f82de8153046c024815501e202a436886d30a1a05340d38295022e447a0d3c14d1ad6447a0a6c6d105c60a546b58ebb01420e9c00740a98c5e03c408d80a917fe0a3407f814d01e2199c784414d84aa142a054c0f10ba2069c056890f0bb23f740a68a5f015209e48e940a981e202b408d888d0d560a540548803067248a4198414d8d56053412941a7809205de0aa8600823718bc078811b041a02b40d3890f00920abc0bb85df0b4905de0bb80ad034e243c10685a310890abe0bb91e6841b02b40d381770d56319a0d3c17701e2021400186d30a0d000e07885d1009202b4355851d11be0f242ab84cd22d60fe40d386c7097a466c001828d056e467c0dd84ea834f07cc0d3405980b20bda0f5c1eb0b01075e05091cd001d0736213896b085a280a0bbc0f1168a046e00e811a829f155482f411b80a2474a024c0ad05ca243c2fd8405023618cc07885d1009205342ce867524d6053c2cf91d301520732024c0ad05ca3c5448785fb080a046c07886330092167c0aa86ab06960abc12986ea823702b4172890f0bf601242ce8f1502aa0d2c08d817710da08320bbc6ab03ae2cf208dc0490bf602b4172890f0a6232e2024c0ad05ca243c2cf863301e2012447986b90b6e1602024c0ad05ca243c2cf8f1501e2461c024855102ee046c0e7417781e202b4172890f0b3e3c548c386ab0666053402485510aaa05dc2ea850a82ef18cc00c80cf01ba31942e890190a0616e446640498d5602b41728f1506660534487863301e205dc28680490ba217520bbc2e501e2))) (q (ReplayFast.packedGroup 6 0x2a4082839701061ac434882a30d4a014c01781e7264a46d48fb90af100609ec07280e904862eac093d14b1da63b22017c709005d02368e38817080500be05486b10d220a8c3638091012a023c049864f005e3b847e18287107e5072017c0a9020a0e5c04186b10d220a8c32786a50d8e471c6cb81270a3a00bc20a887480a702a4082839701061ac434882a30d4a1b6416b91f7036602a4082839701061ac434882a30d4a1b1c0468091012a023c0498ee11f86014c2468149156504160548129028e04140bc814c820b02a40a88129020a061c08b88ef025a27ea0a8c147015205440bb8179815204a44778147020a27ac096d389025905de1018205015204a4477810511aa00ec45441478252051c054416f8bda0a8a0b2c1f9165d05460c38129029b248c34986b10151051e2f6812d9e6a0a8a094c105025a217c359814523861acc1668128828b389c4a7413d81a20052096c85f1032024404a812d028a005c07c813d0076051c4b4414590be1acc713412d90321acc09681451c4e024404a8969002e019c0a3c52f128d05163598e27027b237400b80f90a7a256a096c6b3232a04b471388dd120a4024458412d8e1a470c3598091012a024c6d8812d0b221a046d581290c32186c31086370dfe3b441af92ed06ae468c7e1848d128104b63598e27232a02a44828f5103f2047a094ce2712b5045e47b8749059904160488093020a045c4ba80170251045e0fc8117025325e410188b6822f02a42bb8b2f039d04160f88938815304b408b8129111e04c408b812d028e25d40828117025a22dc05488e1002e04f42f98979054605148538e12828f045c09688b70252223c05488e1020a0244047854d032e1ddc3bc87650e6a04f40a289790bfa18244b7413d822e04b405488e1020a189c0a84129822e04b445b8117025a04a448480a911c20414047809320121edc39a8164822f045c0548105027a23ac16087770eca051c4458131115218242ff88e2828f02a408b88a90152045c082870f028e4d7c46b41478152045c09e88eb05821ddc8ad81050f6617e4478413d822e02a408280b9018a0304061801711e204f44458d9511ae17cc45482a30f66080c10f86990b261edc41a8791108224ec12085d30846060a09ec1170152005c4788091011e04c40c8877722b6385c1814117827a02440478117032a152446141178eee456c09e8117115a04147a985f9119104f60fe82c9011e024c13887350fc64c2a08bc1050bf2045c10281fd1191045e08281170be602a41088105012a023c04982a3027a3bac7798d351dd2093c77c85cb1de217fc263413d81520844094812d012202540a3813d03523ec209ec0a925aa078c09e41478bfe041209ec08f01263aec26381cd1126067c09887a08253158c08240a981aa04140a3812913b61c4409e80a88253051c09489ad0a9204b44ba81050122025404980f906ce1cac0cd87c90ce219ec3e087c70d3a000c2ab851b06262472094c091011e04a4425877d0f9e125c0968091012605344b84129820a1c440b78129012202544dc85490a7e155c001890c82530254049812882df041404a8093103e1f3c094812d0122024c4bf872b12b502a62a880a8828f04b416087730a9a051a08bc5f9020b041408b89d482cb38740a8c5f912f1051e0488093254a051c4b889c5029b1cac4a34147a54a45840488095012614bc2a0852d12d104f695c8d9e825b0bfc0968105827a27dc166810510950516047809303fd04f600b89e6825b04b417f8117937a1514048808f022e0652082c7cf020904b617f89d48253391c2f982a2822f1dcc95281059c4e258a07dc33b0bcd03ce3ec8d1881cf0e14171862f02f1021e8a0820a80eb005c1ba805b1ec24c9c073405b80b6008c03a8fb901ce000c02d875500ea008c0718519194644da03ac02300b644cc095807501aa000c1ba8dbb039e04dc0b882cb01e6061c0cf8087145e36d42908cd681e7419c64e810501e603ec5e28ea718c503ce5f480f319b904165fe80f319e103ee07d855921fe3a9c5ef40fb81f62f4c3128b3281f7364463880f38c4a38f2073c0d5000603c45d38020810f117c39781650a3244fc04340e387923eb206bc0f10041016e44680230a16038c02d8ca301e5016e4468ca300060d142858023220a000c03a888d01c6039c0a885611b3636ec70282b5078e016c06b8aae81cf039c0d580f38a322fcc28d40e3835e223406a8c5b03a1035e1e4863f0799035635186c7000603c401382ff0e0e02a436e8dab0d8e06e42fc889f051902a60788f09004636bc6fe405b81e2007c9348a410dba38e2013c0a90d461b1c07880e3004e00740198b42804f009c00180d700b6025c07186a30d8e008c078824516b203cc2858a41269e07ac06a92d715b903ce04b8b591d85035e35186c7013630cc6d586d90a0e37e4777405b81c61a8c3638023000603c45ff829122421e5406b850b0eae016c6c685b9068a3b8c96982fa81c718d407940d7826e1a8c3639121042a035600181350d461b1c89082fb0b6e3b8a013c6a30d8e008c00180f10e1a3c246d580f3227a035c5ff92752242009c09b813501c60c2c06a40278d461b1c890850b00b636342dc8ee305f6009c6ec40d78d8e03c43868f0901e6035c1708e410972142a079c6a30d8e008c00186dd0c66) (q (ReplayFast.packedGroup 6 0x189c3c488390f760c0c97585a704220bfc8038957067e300c16481311419021604286e501aa03045538fcd0b4e084401f841d12ae0cfc5108077170e3a12060c6e5007e255c19f8a210a46178c5b740858dca03545538fcd0b4e084401c8593007e17cc5b68b29156e1a64042821f107a174c2148fec80df1c1c34d86c7053500e62f982ff01aa1b9401f85a718ee2dcc1028211160e056c164806f200e00e463540b9a1b2245a057c0650af5003634d90990ada00341b88b8d1c5e03aa054d24b0d8e4be418081b681270bfc4da408f8fe20bfc1a1403f805e00fc04980bd0bfe342c6808b0b011e3f5c7944095906a3cb458540938bf608ec654407d8c460bbc625403f8d5a01f40298093131617b46528691012a032c79a885d0f7a00ec5dd82ed043e0c441af803e812b014c2f68ca50d221ab45a986b10196217c0fe919525d6304a049c07d0bf6014e04980bd00a6061c01d929511962a9c7948b7480a723cc00a81f91512333467f909f00a5024e00b80bd011f13f42b4835080fb023c03e80bd18263254460801703f232842a585970c42329a03ec09300fa17ec618407d80fa4bac3dd8869012a231c3584095a5d61eec434809305de020c3588eb50d2214942fd8a790de633f2049ccd102c5023e04781d48123080c56f408f8bf6304c2f682ef194a1a44142408d84220052043cf5108cd0206358885f232a0c0c6bd86b110be46549758c3525a2308203dc18f04e900be0188d0f005e17fc655403180622de403d92951a0501ee0178cab06f601ec0178cab06061eec43486b10d2217c4684407b806241a45bc40538c423112018c02f004632aa017c053161a00bc68786b510be465403d8d03040600c203dc02f1a1e014c35a885f232a01ec798807b005e343c02986b510be465446083b30efe29fa03dc02f1a1e10745f085ed01022304318811f000a1dfc03d85550b3a046c0574081805e343c02986b510be46540fc8031a5d630e2017c5f3161a00bc03b803114fd00be3878081005e17e46818d09161a021610f8ab704064dba040c5f91a062c341018a7f0bf2340c7fc87b7106a23dc686405380a6343c2908cfb111a0dd409583d70102061c48d800316f1014e0298031961a00c45f085f91a0605640888cd48063271c34f833f0061014e5868a7f00ee149c2918d0f19f60bfc0298081802e340a029ce2d18fa2c341a1800302b62de2018c6bb0d9e1b6456c402fa6be2f82009c8af1036099c7fd400b801629d40168a87152e004c5478595005e2a6c53e80f704ca152c31086c110de190487091610ce214bc243834f008500be00580f7004e00bc0058080805f004c0138a29152e2a3c5d282888027004c0138a7d152e002c53a8a9b023200ba009ca9714522e940058a75152e1b040098f48801700b454b800b14ba00c454d871700a62a3c2f68c810226166431c81bf14522e9418f4053952e187c0058a5d04160bbc01686c11902208c36687350f761f3c73b8a2906b6165c17181f914fa0c243084031801629742aa88a114522a5c451820b00622a3c5b187a511ed00c655a89512496507427d9154805b00b4514805301ee29d454b86c103160dd2016c05301ee29f4016800b14ba18bc4d292b90416060431d8dad02f6119401882da80a7010c6f6805314522a5c53e81810a924a5c7b287cc80a718d40058a5d06b637b4016871913023c2495c8a7d030235c431d814f010900b60fc805310721eec0164053802e2a3c54b81f9266627c2017c5ed022500b6975820a801b140431780ab1375002e0058a7d0d862a5c0168a8f0c3e152436687bb1bda021a005ca97005a2a3c30f8a7d0d86152436687e7072e002c0068469073a0a742aa91850d9a1df46e3819904062462016c017072e073a009c1fd142d00361cd8a5c80172a3c54b861f150e29d42a586c10d9a1eec2ca805b16c60c0c9c78c9080030004006800b015100360068001015201f408b400d80020034166884710661cc447a400d81520004005d29511f202a408283970006020a000c0a9001600044fd88ef10be1dd44f1801705822742005c0010152002c423886111de1ac44f5869102dd002e054800100160a8c2f689eb25b2041404880930d661cac4a7400b8152025404986911c8e1ac44f5885f002e1dd416089da800300040548105072e020c004c01700d10006000885f0d660512000c0a9020a0e5c04186b10d220a8c35680b9001a031406080c30122024c017800103ee004c004913b00163eec7e08321069610347bf81530941002e0548105072e02340414009815204141cb80830d621a4418280950126002c8e3808d22963e44004902c801702a4082839701060c1400580c30122025404780931dc23f0c7d9931122961bd41138fbf1f823f1416a878c802702a4082839701061ac434882a30d4a024404a809301ca03a41c386510456090c0938fc2800302a4082839701061a949928001002603941c382428027471c992825d019a00b48ee833880034c9401780a9020a0e5c04186b10d220a8c182801304b24dcc000914b27be3b22000c25f001600040618091012a2eac7d88fb704f2089c7e58785046e0822009c0a9020a0e5c04186b10d220a8c18280b9018a03040618091012a03a41c382ad0ca2092c0938fb11f963edc00482371f06004c2898fd8805f) (ReplayFast.packedGroup 6 0x465407a410b9f4a08047d340f59c4a45bc39440e181ce0384065819f06ee042c029800910be21748ca882d16a203d4347810f0c460fc42aa87e503622cd2087c19f16b6027c0fe8e1b0e51042e073819f06ee020c1cb80eb0d26484c3588b5110be46547a8916d03f204ac13640f5998e188c5af40cb81ce0ddc0c3805310c2032c393800309f1032e06580e681df067c065d2cf019503b62a68b5481d7068400d8bac81d307f406540e781ce03845ae40e7983a32a40738017196615140c08ebd1989039e654819f0c4e08141be40e1800e000c1e640d3801202c205fc82d0d9203a205ad0a3252a427a058c01b0105010644b86c904ed004e457801303ca3c3200dc01b00d20102002c6312702047c3bf8555000a0fc415540998d8648e200dc01b0083010401180f3008101c65bd829680834ba403880410fb20c2c3228da30d42005442b91f706b618bc1718f931e0a039a020c07125d20c2c32286a10e1a193c0204071a7124ba2022c88d1df5010638686ff09e625da01acf5125d62e72000c1a50001001e0588069006a16ec00b8007008a020a003c0b1002e01a42f685f9006a010404c8f9f022607e47058345000e01c45d48bd301ea2fe2058c5f900d200d40fc85ed0006382c1a28083000e044c0388bfd176e47ac5d440998b760112020c003008217e4034803503f217b47058345000e020c0898071176e03c45d482ef0f6a457c3848f0880e3087c1768ae523ca2b5a01ad285000617e403483450c66005c2f685fb0162026403892e113fa00d2058cd350bba08cc70886d7235d01c62fd8017118217e42f68099000e038403880d5016101c60038113043e01c45e28bd309b60a82058c8c1002e17e42f680e100d22b1c5728b231b2215645d740998bf617b45a68231176616742fc8069068a02644fe8017118236ec05a800702262ebc05887090cce1b5c6c58247163e2bfc591863904e502d632d8d5d053d02c604c86330cd6390428540998c662d3405f4069800601a2032ce87215e0074058806480d301a47c980b50bf20264991834702e2142a04cc099056e47dc0348f93016a2d3404c80170bf60d6c31990b10b7e1a146f2866304b902d62dd918b216101a62fc806901aa026415c9323035a0e52051c9fd216101a606a80990bda0ae400b80690f1e05fa034c34710da26345da81bd00d10266171863303822fea034d229099e03aa02bd0090f364c2a025c6c30f4d00f61028218806f006c00b806901064a142fc90231f3e412401b893311fa4c5446940378c5600dc01e83e7013100f6351801700d217b42fd80370bf2492c00d841b007a35246058ac50a0a190c6f7403d8bf6492c2f6841b250a471400d801700d2020c35183450a16076c28b91c70436043c31f82bc806f1a8c36391210502015c10b850a8037006c2da83ed0bda17e462b811f07e200dc00d83ed0bda00f43848475002e01a43518124807b006c1f683f10d8e00f4351804a807b006c1f885f90b6a0fb42f68c57023e00de2f4803c8037005c08c801b0c961a8c8db80690146254406985fb006e142c00b80690c9618dc2f6862b0bf2196402b85bf158a23042ce8a4101da106c47d89a880af015c0944037995a455200dc01b1c2a028c2fc8017023217b4085862b0e121a8c9258d3312a207ec48984f30bf603bc4148de3016a00dc11781290b7e230409341298d8e3a32093c59f0b6e29041a382d11b1638245b3401b9c2a028c2fc8017023217b4085862b0e12007400d801f024e1a0437f838524962544520891309e60d1c41480b5000e16dc59388c11b1604ac5d7892f15ad049e70a801d00360bec771411b9afa28fc1cf41198706193443f411780a6217c4168ea11fed03ce479885680a7014c38a80f3022e154c27b862d1ec2072c4c1856705061924115866b024e0b749be849c822f045c029801700060dd439f8014822f17d4079c0f300a6005c358869111de3494358869111de4a540018b9081e7178c029c6b50d621a4433986710cda19bc08c8117070222cc70a938900d2155c31b811b017a014c079852501f61ac4348867315262a2c00190a1144903ce0798d110c3e16ac8508cd916fa157443288228237045c08c93890d621a4435a85210a4e273c4be92b2822f046435a88ef0252000c096811b022e12a41148525196904b609486b10d2223bc20e85f50259046635a86b10cda23bc08c800302524a1411e81f9027a14845c18cdf1f3209f41d6413d823204a4358869111de04b408c8129047a07e494280030d6219b447785f1193e413c13e83ad16bd04b62fd8cc28253000c35a86b10d2223bc0948521025a17d45c892951a4904b60cf929516bd04a668b92951705046e4ee85211339046600180690d8e1ac434681050e121b1c1ae813c822f0cec571823c820b448486891650a1503de318906081d3311433686772535000600087f881cb000439140cd800246fa062cced16d6092461540c382a60dd4060c88d010b49ac17b406f9a5634541aa8c46807300e417f80d50e0e1a6c17491b9057d00e601c859305fe03547e680850c4e01bc84582ed17624e0c55e406f8182255c19f86e5007e10742f980d51f9a00e404286270f1220e43dd82fd05d601bc97585a704220bfc2f18c0301860b24634815a818728342918b02818303547e68039010a)))) (q (q (ReplayFast.packedGroup 6 0x30c2006c02f00720034666862119fd023e024802d1b2a4d841b38695110a45ec2ab8f61011e02143128bc8811f1a541b382ef011d00061018000811f087c3ea402d807e00c40248251005902068ca883104ae0bf409586790b5e2932018c0810062061c002805310be4d9c02486ad00ea2ce2040c0490062061c039c05310be46548d540318092005c024808100a621a40028c75007e29e44d88c3126c227fc018403f809201cc020803f11e600540fc8f7501023dcc02940878bf231d2042c5f917b100fe03980410bfe01cc01f800518f604c474a8c3680fb005c68040738092001403e807500fa01cc0428d01000a31ec5bb8b0b00ee056a042c017009101ce09880490aee231c2938073010e3c0c2728ed70d5e02ec904920703f2217c43382f105e604743ba91950ece2e640ae8781034602140c840878092001400b8c7480e7149c0248577118e04c40c380531b86217c43388310eea46549b382570ece04bc94081f9040e04740af816102ba01cc04380e507b21b2c0cc8193014e06740648742810f1d1c3b6830f032206740c2408588a6061203ec0490aa21c440a9808500fa023a042c88d009101f604285068093038401786bf0092024404385f900fa29dc53c854d007a0554510407d81c200bc03e81311d2a03e4024807d01c200bc0988e95012a03a40208acd0262080c849860881d317fc024409582623a5404a40e18092021c2fc86e5007200fc6798a79160a1d8c04a4091800a021c024869d1369021e03e80490bf2021c2b18bd905da17e458285f319fa1a6410f87d506c20252043c0490e1e4d7c04391950fbe012401c802f00fa1984017807d22a62e7a043c09101c2021c1018abc81c3189402487b302222bda048c04900fa02440be854d0f662c0a048c039005e1afc36687270fce20cc01c802f0cc22af42f98f2d17b501f6002809100fa295a048c005009217e463a8039005e1afc9638c790c3e04c40488dc680fb001402485f918ea00e401786bf258e31e430f86cd0f761c3c9af8adf0f662ec2024c005009231cc63d8005010631e4029885f0a7a000c5a44049800a012467c808300a6038403e802e81c3034c002808300a6217442f8cf7118e33cc30f89f50b2a213c07c407da6f603e2024c07d186e01f407080050106014c42f8c350a7a012459c40e1800a020c029885f00fa4bd461a8949186101f603e81f901c23f5c2cb80e79a16187c3108d01250a334a070d2eb0f7621a40028053010501f607092eb0f7621a403e8053047a020203ec0e11fae01f42cb80e71a010386070814100fb3f5c2f6811301d200bc3848d0b0b321a8c03e800716ed03a69b083670d2a2214378917b0c723992070c23d0102014c9bd80e10a4200fa070c05310d21f9c433882b26f6460c1cd802f0aae0caa040c0050186061c5ec407b830e24d40294005800a020407082ff00f6014c0748b6f10be4654581914301f1020607482ff00f6038400d802f002e0204029885f232a3fbc64b8c3081d3000c070408196e22ce479e8aa6800b15dc17f807b003600bc0708081022e000c46580051fde28f2040c2ff00f6006c01780e100a6217c3658003000a020461a8b75110233fa040c6cb0d7e3d0c7e3400585fe01ec00d802f0d1e02040fc8005002902562fc8c3080f72c2c03d80691a02080c61b8095038e002c09891410f6e20d447b8d0a812b01ec070803b012a340461b82ef209203a400580e7024503a61bf80e081cf187c685409580d201ee03d811316ee038461b80951a02002400b802f1fae04cc685409580f6044c5bb8627040a4bac04a87b680f72ddc61b80e7002e3404313820525d61edc3d88735254a342c124929700f6165a073cc371fae17b41098d0081c30384073818717b2042c679801b005e3e9447780eb03f2217c37586b3048e03a2085c0e701c2061c5ec8fa70262071c53c40eb96e2006c017868f0fba3e94477826b10be09a435980e986a630c2073c0e105fe2f7c6808b0b1c8a342a070c2ff01c22f7c1768069002e2ddc7eb8037005e30dc46c8d0a81c3006c017868f0d7e01a400b85fb0082042c0be8bd716522f742908de0819714842fd804081870c1404140bd8856010204fc16b0a39010606580410186027c070918f18bd027e04f804101c2306204fc041018617e405e819f013e36fc8ca87df22a617cc66140cb818617cc0208bc10196317c075819f01d2330c04f82ed06d6080c3da40418196010434a80e7021e030c04f85f9033e080c7948c611d8a306a087c0c30bf2067c04f80410b8218e444d8c1b040647aa06fc5c10589010606181b501d2331c07383770c3e208c41a8f2d013d000610f871d2156010414c914f01be0b1c167863d022a000207ac695043e0bb4077c36b0fa903b61b5896681d717e406140e98476030a073c6cb0186039c2fc819f04ee027a073c6cb018617e40cf80e71736027c796820310721eec1818e4b1b2a156a073c0c30bf2067c177809f0d963cb41018d9c81c317cc06140cb85fe030e07380cb01c207141bb85a7030e02f4029885f10d220b430f80c3198e08a40e38c6126c2306a070c0e701de005c065c0e70196067c070810b01d2000c72a40e98196067c07080e701d6014c42f91951c4a03b4394812b01d20c0a075c0cb033e03840738083072e03ac34986b110be) (q (ReplayFast.packedGroup 6 0x148338d3e802f005401380170bf6347c0209285002a2e4c628800520ce33b481180a509b61b34241877d07ae142c5138000804f00542a7928519d9001600a80050052097c01b4005802a3144177904900ae009c5c985e31ad20012014c0271725006e00a80090ddd005600080310a9200a400d8015250a00ba018c07b003500be034805310be465446081f925d6403451f882c8053006c0178031009600a42fd80410106014c433876710be465435687290bda01cc09580f9060618240fc845b0085012e041805310be46540038073147d00c6041805310be00bc00d8031118207e46af8e9100a602fc42f4031802a020c029885f006240344164031803600bc041805310be4654394812b0a9a0aca017c0170037006c046804b0072006c00a88f3006200ba025c03900363a845b285550096461400d8b6511de217c8ca83030e4a2dea025c00116ca23cc02088ef10ce20ac2ac8521230500e62a480008063014c43080390fba041c393401b8006008c017401581a602c4352801b0d8e00c42a8856f0096005406b821080974264384862d1ba613dc1b88b2506ba02ac154403181a600c4058805310be465406a807080630354058805310c20004025803700362d942aa806e805300e40188ad105de019c02a8b1b0d1e2724508806d00a600a2036c03900622b4402a8b1b10be4dec8ca8ae125d645040fc812b0eae07d202ac067006200e42a68ad100362b840618ac100a6217c43491951a821f9c9759141073a04c41378a1100aa2aaa018c5fb0062014c42f9195047a07e4181812b00ce01cc433882b008201b4394911b159501ce97581f9047901b6065806780e6019c029885f232a01e415980f902624bac0b2806c80f3005c039c06700722c3c0398ad080cf01e400d806700fa2aa455f80f9162a240c1b9898f0f924704588407d802e01f2033c07900ce005c01788f30101019e03c803900ce2c3a040c1f503f200e47d28ac080fb03cc017407980f201ee2fd803080f300e40618ac08073061c00192950b4e00e40c3885700a6217c8ca807924e61f448a040798072169c0c3885700a6217c8ca92eb04ae2a7c11181ec8073061c029885f232a01f497580390d8a326403c88f300820d742aa8dd3154215340c3805310be465497582030a4221a43f3886710564a549b0839b230623fc1ce807b06ca0d8c25784df019901f61ae818700a600e42bb885f01021b1c38480d100f902060c3805300724a5442f8afb12f64b0203ec5a7252a02d407c8c99166d00e60c3805310d200e41ae807d0102187409f861f0c4e169c7a38b9526c22cfa040c18700a6217c04c800080fb061c029885f232a20c400a81f900f2189495d4079830e00540fc805310be465441892bb0c4e491a01cc5a7030e00e40294029805e00a4479808c80df0d746e9405780de01f464481c700ad01be02b806f00fa322419d86ab188e00042af81811b4a0154082822d1f5d01be03c8bef00de000203ecc4700f200049068d2a80f3349c62380010a92060475e80d51711015e5478c4727420002024c62f0b0a161c1a8404587b6074a01fcdc71c7a01e201cc85f232a01c2018c02f006218ac01c803f07e2155439491bb01ee3c44252403f805e005c02088c10b76000401f85210a1604ac49780f8807f00bc00b8031006e2304544900d03f217b45fb811a8073020c38b802f006200dc2f6862b05ce445c9244031800e00be0418031030e01040178527008a09fc51c402f805e061c00d80391bda39d201cc02f0062463442f8d3d232a061c8318f0e8063071c017c02f0aaa0104284812b0002061c00d80310a4203e468b923d03021632018c12b030e006c6d38bf120522e8a017c857030e01040178031002a07e401c85211f4a2f8a01cc01503f2006c0c380391b822fc201cc01503f2061c8c6885f232a3d445f18bcd09b627b400040318036061c2aa803114b62fc2018c04100620004290918d10ba43244f68a1f24ed00c60178555030e296c5f1402f830e006c017853b17e100be29d802f0c6a00042a98907030e2e8c0c0925521f207e4051402f830e006c3ee801503f23e945f68f6707323112016c3e707ee24c2006c5230081001631382348003012400085e3005d0006024801700620004680802d1b2a02142f98cfd0d322c1410f82ed01de0032000c049001a00040168031000a2c2c6ca8039157a00bc70f80ed02223db2002c001006200fc002811304ee015c5ef4005800a015e101803f006226fc006802d009227fc040802f0fbe454c61b4005807e080c0188bdf0f6646543ef803117be0004024800508fe41ac01740058062003402480051b124c2c7b08b770ada457c1cd403f84060034000802d0092365401c85f3005e1afc01f8bdb01da42b46bc8dd4807f01240168d95000209dc29a8b9e801b000401680310092001463d8d951762005c2f98c7518ee09dc56f4001805a01240028001001a365401f807d0c4e31d45ec8057160901f6000803f009200b40068d95000a2dc45948b49007217cc0178b7301ea2a9a01fc0010bf20036018804916ee189c03e4001806200140008c7b010e001430f8c78800300c407385f9009200340168d95000200fc2f98cfd17b6189414c8d79199d0006024800d000200fe582861f1611000601680491b2a00fc0478b9f0002) (ReplayFast.packedGroup 6 0x7c0058f95268a214c014c555000200e400b825b08ca04c40168037002e39740298e62801b00e41fb801d0016005c12d804f00522494334805d025600b401b8e4d00fa019c00686e8805b00bc31180e480530fdc2f6862b007200a4053802d00ba04ac0724055802e3b3c74d8639016100b6002802c809f002c26a802902620062016d0312342022a00cc0a700720392007c035001e0fdc00c801d003e290493581ce801f003c72c80350d56000c016812103e6013c2cd828107f9013e016800f028500b609c800f805a04d4007402d80aa00d40a58cb9111a142c69b8d5b0059003e0028055006a49e429984cd00064a1405b80590da612f483d8507001e3ae4896804e80b3015401a814b19721aac34582eb015604ac01c9285000601642ea8bb303f2029c6e3405986de45ca02ac5fb006b015436c8551006a000c06b80550aaa000c05f801500021b0c2a1936880ab142402a850700b207a49af9279086a077202bc103165501562848005015600e400180150b6200e409580670192354a029c44f0189012603682770105011602580a501210046008805a806300c4241802e807b023c03786bf007901062128040808710a4020403b885e010201bc077008100ae21880408053155407b40138d4e4cea002c0050025006e7c2801680130f6c0204005800a002401b80d5001200142f187090bfe038400b801501ae006c6a18e151e4e0d7c06680cb02da034200dc0d500561b1c32a835d0bfe0354004801501ae0014070801b0f1220e43dd86a50e1200a44be8042805703540048543007617fc00b802b0029010e1818131001500ee0028009006f178c3848601006b4d7c8c781ce8053005c00a80730052014a015c0d71e4d004e009869b0126004c2ff802b0d36001438486c70fe202a4147809f25ae45aa019c17102d6076a015c2ff002500a610292eb0f6e1ec442192a505de05a2009c0d5000a038400b8599006e005406b80c91216004a010c1fd00be012a009c01325d6010a009ce4525d60152002c5e3122e1f6400980210bda00a41c085f5008200ac2f980bf002a084406b80050002028c83d859511ee20bc41b8839101e201c3dd803507b6113c0c680452006120413180d302b20a4a015c0290be60042014c0130e12191401085ed005218bc2f9802b0cd6245c2f185f50986040406780150172001479381f900fd00ae2f180a28053004c2f18029133e17cc05d80151e4e0012014c5f50052008432280130fb2245c2f18709005600cc33586dd054d00ce3318462805717cc06b80130422008448b85e3016601042f9900f0312034c2f08d8a805308443ec86c70be617d406b834b068a010418b802902ea177c5424029802617d40598916804317d492580290bda17cc00a80130bc6028c3ec80010d860104161835f0172135c48980bf01ae449c1ed80208053010400985e3003200ac04e80cf01ba140c00085f30bda025400b8099002a0fe426d89de802718b438486c71d32004a012ce0f002d004e3ec8013056200a401983a1237204341b640138c5a1c2436383fb0c5a1c2432285f30bda005405c866b002e165436085e3002632b404a8d670102274c00080730a8a2132009c62d0e1219142f980b90cd613b43ec84fb119e005c2f68015005217d41c18e3b068a00ec0128013051600bc7ac8066807718b438486450be638ec3ec8383068a0aec05c866b09da13ec46785ed005203c410880131b1600ba014c62d0fb202e432287090d8e025c2f685f3002a112c01480610cd632b424a84890cbe0e0c15d82b7068a005c4e18903214203c40174029812e1f6448b82b101fe15ca013c4db00810086872808c80230044031835b004e008400889a305c647f44fe83a70141009e00882e300d21c5c3178027005219ac30085db1c0e3b2a014c2e300220d6c38b802701aa00043c791b1233e140c78492b923fa1bd44fe8854804f4c8c1a381710eae4c8c008834702e2070c1ad80690e2e18bc05680890dc6180401390b112c2142a013c1e723c23e4c33191f68023005c47980271f2613fc014886d002100a6171835b0c5e009c7c984ff1d0e091c49b80a30bea01a400a898501c218e40618f590105009e31782e30052070c0134029805206b41d387170c5e0b8c1ad886d0076102416c80a10dc60124277403b86b6072407e80af168d00a62fa93230052070c88b803b068d00a6171862f004f0d6c0324017804e005c03a802900060212014c027010e001401480b51b21005600a8056818b0054062400b802a002a072c0150631038600a811281af005415240d3802a451a068c015162d033600a8cf4819700547d540c9802a1bba061c01518a902fe00a88048177005492f40b5802a3992058c015047102ae00a9066814f005481140a3802a3e7a04cc0151355025600a89d6812300545e9408f802a2daa046c01518e1021e00a8c8e810b00545fc4083802a2c8a040c01511a501f600a8b8080f700545a74079802a2e5a039c01511f901c600a8be880df0054678406d802a2ff2033c0151681015600a8ba880a700544b2404b802a2cc2021c01515ad00c600a8afe805f00545584029802a34c2013c0150002009c68f8005002e3144698835500062fe2013c01518a200044978131038e002a00bc001002a2e4c00b8057040a314497587bb0dde))) (q (q (ReplayFast.packedGroup 4 0x36006800f80061a74049800f01e204dc2fc869d000618bc4c481110e260d2436985051686059c52092d70a39003e4c4800f025617e400185430002155436188e5007d003e128800305fe17e4002801d0026003a00ecb4b16f601ac9308d910ab20002009c0050d3a0bfc8de91b90e26059c2ba851a801f003c0b98712801f17e4108869d00061cec009800f003a17cc918401d800a17fc34e8d8b02ce146c28e84cd003a1f0c8ec401d8bfe17e400e40138bf208442ff869d0026362c55d8167005602f428e8e7d003b044407140138e7604dc2ff869d000648c441281ef01b6302c00984170ea6402c0208eb0801f17fc74190270076406c2828988801b0bfc00183430449000e01a85f9000614cc93c84cd001e0cec0e380fb001a141c37083b70ae90036001800f01f600d40e3853324f2133419d814b07da0fdc538850500ae03642ba4003806a000c005800d07da0fc41f39203003a15fc014801f08ca0132014c0050136033c06e85ed012a026404080c70a060384013803700a9007e0848034803b0304006c0350c56000c3558035001a00742df859b0a16003401a81390bf6143a00ec281041e04e489086d30a19003601a85fb24d600d41fb801f003a002c0078003000a02ac017800d25aa0144014850c805f000c00e80050156) (ReplayFast.packedGroup 3 0x15fc2dd83d70bda0384002888d000629c409d801d0032007c03c804b0ab20a6406f807a803f07640fe80451dd9006603881d900f9002e00b83d7000e003c00680130e522234001800b24060d1c00086c3003a00dc02340178a16004e00b8013261d005e0068017000e006200bc00d0bda038431580050072004c095800f00060fc43bf8ac500160d1c00380170156055c118802d006e008473d40198256006200ec0d30061006600280ab0031004e0068555000e000436185430256029c072400f8bf617d4006800501c2000c4798023017e005406b803900921afc893938f007d00362ff800f044a00342f9869d0065)) (q (ReplayFast.packedGroup 2 0x2234394862b0bda002c28486d9210600640008007001a005c2dd83d7000a0d1400e80790096007c03e401d8d8600740388091004e120a00ec6c3003a038410f81fd20121edc3c8823f04820b0c0e18fed0056010c7f589591b51007e1aa80668033004c005850900021b0c37086d9000e003c0068729002e) (ReplayFast.packedGroup 1 0x6003401c8001002a00943e14003801a00040078011000a005401c803d00120034000801b00290006001800f0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43347 : (runProg 6 (evenMask 217) (s43347,get4 s43347 0) p43347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h78 h80 h84 h90 h93 h106 h107 h108 h109 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s43347 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,Z7515,(R u1 Z4 1)⟩,⟨(R u26 Z878 26),Z4732,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1771,(R Z5510 u93 93),Z1771,Z1771⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6520 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z166,Z3882,Z7720,Z166⟩,⟨Z1115,Z4883,Z1115,Z1115⟩,⟨Z1949,Z5633,Z1949,Z1949⟩,⟨(R u121 Z2955 121),Z6800,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4252,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5147 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u120 Z2076 120),(R Z5826 u109 109),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3260,Z6966,Z3260,Z3260⟩⟩,⟨⟨(R u14 Z609 14),Z4462,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1586,Z5296,Z1586,Z1586⟩,⟨(R (R Z2480 u16 16) u64 64),Z6160,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3491,(R Z7178 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3754,(R Z7548 u108 108),(R u65 Z25 65)⟩,⟨Z938,(R Z4776 u109 109),Z938,Z938⟩,⟨Z1820,(R (R Z5534 u93 93) u109 109),Z1820,Z1820⟩,⟨(R u62 Z2780 62),Z6600,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z259,Z4042,(R Z7758 u28 28),Z259⟩,⟨(R u7 Z1141 7),(R Z5060 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1973,(R Z5680 u109 109),Z1973,Z1973⟩,⟨(R u121 Z3055 121),Z6833,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4346,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,(R (R Z5189 u84 84) u117 117),Z1375,Z1375⟩,⟨Z2259,(R Z5849 u117 117),Z2259,Z2259⟩,⟨Z3320,(R Z7000 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z720 7),Z4528,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1634,(R Z5424 u93 93),Z1634,Z1634⟩,⟨(R u121 Z2547 121),Z6248,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3530,Z7278,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R (R Z7593 u28 28) u108 108),(R u1 Z41 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4813 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1857,(R Z5570 u93 93),Z1857,Z1857⟩,⟨(R Z2849 u56 56),(R Z6676 u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4148 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1177,(R Z5096 u84 84),Z1177,Z1177⟩,⟨(R u71 Z2010 71),Z5700,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6864,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4379 u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1439,(R Z5233 u93 93),Z1439,Z1439⟩,⟨Z2320,Z5988,Z2320,Z2320⟩,⟨Z3359,(R Z7097 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z794 80),(R Z4645 u109 109),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u1 Z1672 1),Z5449,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6376,Z2613,Z2613⟩,⟨Z3575,Z7336,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R Z7639 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z4838,Z1077,Z1077⟩,⟨(R Z1920 u117 117),(R Z5594 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6741,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4203,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z5121 u84 84),Z1222,Z1222⟩,⟨Z2052,Z5738,Z2052,Z2052⟩,⟨(R u126 Z3209 126),Z6920,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4414 u93 93),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1554,(R Z5260 u109 109),Z1554,Z1554⟩,⟨Z2425,(R Z6064 u28 28),Z2425,Z2425⟩,⟨Z3428,Z7139,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z828 1),Z4676,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u106 Z1740 106),(R Z5487 u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u116 Z2649 116),Z6448,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3616,Z7387,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R Z7522 u28 28),(R u1 Z12 1)⟩,⟨Z887,(R Z4756 u84 84),Z887,Z887⟩,⟨(R Z1789 u43 43),(R Z5516 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2729,(R Z6544 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R Z191 u84 84),(R Z3978 u84 84),(R (R Z7737 u28 28) u108 108),(R Z191 u84 84)⟩,⟨Z1121,Z4888,Z1121,Z1121⟩,⟨Z1954,Z5641,Z1954,Z1954⟩,⟨(R u121 Z2962 121),(R Z6808 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4319,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1353,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1353,Z1353⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122),(R Z5831 u109 109),(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6977,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z4482 u109 109),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1598,Z5301,Z1598,Z1598⟩,⟨(R u80 Z2489 80),Z6184,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3503,Z7209,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,Z7567,(R u65 Z29 65)⟩,⟨Z958,Z4782,Z958,Z958⟩,⟨Z1827,(R (R Z5538 u93 93) u117 117),Z1827,Z1827⟩,⟨(R u62 Z2792 62),(R Z6616 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z285,(R Z4123 u84 84),Z7782,Z285⟩,⟨(R u7 Z1148 7),(R Z5066 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R Z5685 u109 109),Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R Z6840 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4353 u117 117),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1381,(R Z5214 u109 109),Z1381,Z1381⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z5859 u117 117),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨Z3326,Z7016,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4540 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1640 80),(R Z5429 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2570,Z6264,Z2570,Z2570⟩,⟨Z3546,Z7307,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3806,Z7606,(R u65 Z62 65)⟩,⟨Z1032,(R Z4819 u93 93),Z1032,Z1032⟩,⟨Z1871,(R Z5576 u93 93),Z1871,Z1871⟩,⟨(R u120 Z2858 120),(R Z6700 u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4167 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R (R Z5103 u84 84) u93 93),Z1193,Z1193⟩,⟨(R u71 Z2018 71),Z5707,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3181 62),Z6871,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z525,(R (R Z4392 u93 93) u109 109),Z525,Z525⟩,⟨(R Z1445 u84 84),(R Z5239 u109 109),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6004,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3378,Z7102,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z804 80),Z4650,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1689 65),(R Z5456 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2631,Z6400,Z2631,Z2631⟩,⟨Z3593,Z7340,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,Z7673,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1083,Z4844,Z1083,Z1083⟩,⟨Z1924,Z5601,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6745,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4224 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R (R Z5130 u84 84) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2056 u56 56),Z5745,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3229,Z6946,Z3229,Z3229⟩⟩,⟨⟨(R u80 Z577 80),(R Z4419 u93 93),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1559,(R Z5264 u117 117),Z1559,Z1559⟩,⟨(R u107 Z2433 107),Z6084,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3441,Z7152,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z845 65),Z4688,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1749 106),Z5492,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2659,Z6464,Z2659,Z2659⟩,⟨Z3620,Z7495,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R (R Z7527 u28 28) u108 108),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4762 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1796 107),(R Z5521 u93 93),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2738,(R Z6560 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4002,(R (R Z7744 u28 28) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,Z4893,Z1126,Z1126⟩,⟨Z1962,(R Z5649 u117 117),Z1962,Z1962⟩,⟨(R u57 Z3020 57),Z6813,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4325,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R (R Z5174 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2232 107),Z5838,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3302 126),Z6986,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z4494,(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R Z1603 u93 93),Z5306,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2507,Z6200,Z2507,Z2507⟩,⟨Z3512,Z7232,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,Z7581,(R u65 Z33 65)⟩,⟨(R Z967 u84 84),Z4801,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,(R (R Z5560 u93 93) u109 109),Z1836,Z1836⟩,⟨(R u126 Z2815 126),Z6636,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4135 u84 84) u93 93),Z7798,(R Z295 u78 78)⟩,⟨(R u71 Z1163 71),(R Z5071 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),(R Z5689 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6844 u28 28) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4362,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1389,Z5220,Z1389,Z1389⟩,⟨Z2304,(R Z5871 u117 117),Z2304,Z2304⟩,⟨Z3337,Z7026,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z742 71),(R Z4628 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1646 80),(R Z5435 u109 109),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2585 u58 58),(R Z6280 u108 108),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3563,Z7314,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R Z7614 u108 108),(R u65 Z66 65)⟩,⟨Z1046,(R Z4824 u93 93),Z1046,Z1046⟩,⟨Z1885,(R (R Z5582 u93 93) u117 117),Z1885,Z1885⟩,⟨Z2869,Z6720,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4176 u84 84) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1203,(R (R Z5109 u84 84) u93 93),Z1203,Z1203⟩,⟨(R u71 Z2023 71),(R (R Z5728 u109 109) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3197 126),Z6888,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z540,(R Z4400 u93 93),Z540,Z540⟩,⟨Z1464,Z5247,Z1464,Z1464⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6028,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3385,(R Z7114 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R Z808 u78 78) 80),(R Z4659 u117 117),(R u80 (R Z808 u78 78) 80),(R u80 (R Z808 u78 78) 80)⟩,⟨(R u65 Z1701 65),(R Z5460 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),(R Z6412 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3606,(R Z7357 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z158,Z3874,(R Z7696 u28 28),Z158⟩,⟨(R Z1097 u30 30),Z4853,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1928,Z5606,Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z6767,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4231,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5134 u84 84) u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u120 Z2064 120),Z5752,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3233 u64 64),Z6952,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4439 u109 109),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1565,(R Z5286 u109 109),Z1565,Z1565⟩,⟨(R u107 Z2444 107),Z6108,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3447,Z7158,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z853 65),Z4703,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1755 106),Z5498,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u116 Z2695 116),(R Z6480 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3642,(R Z7502 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z7540,(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4767 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),(R Z5527 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2744,Z6580,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4020 u109 109),(R Z7751 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4900 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1968,Z5657,Z1968,Z1968⟩,⟨(R u57 Z3033 57),Z6823,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4340 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1370,(R Z5181 u84 84),Z1370,Z1370⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R Z5843 u117 117),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,⟨(R u126 Z3306 126),(R Z6994 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4508,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5418 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6224,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,Z7259,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3783,(R Z7589 u28 28),(R u1 Z37 1)⟩,⟨Z973,Z4807,Z973,Z973⟩,⟨(R u116 Z1850 116),(R (R Z5565 u93 93) u109 109),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2836,Z6656,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z302 7),(R Z4141 u84 84),Z7822,(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R Z5090 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),(R Z5694 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3115 116),Z6857,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4371 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1393,(R (R Z5227 u93 93) u109 109),Z1393,Z1393⟩,⟨Z2313,Z5968,Z2313,Z2313⟩,⟨Z3352,Z7089,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4635 u109 109) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1654,Z5443,Z1654,Z1654⟩,⟨Z2596,Z6356,Z2596,Z2596⟩,⟨Z3569,Z7332,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,Z7622,(R u65 Z70 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4832,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1895,(R Z5590 u109 109),Z1895,Z1895⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6726,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4196,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1208 u56 56),(R (R Z5114 u84 84) u93 93),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2032,Z5733,Z2032,Z2032⟩,⟨(R u126 Z3202 126),Z6903,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z555,(R (R Z4406 u93 93) u117 117),Z555,Z555⟩,⟨(R Z1472 u30 30),Z5253,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2404,Z6048,Z2404,Z2404⟩,⟨Z3422,(R Z7124 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),Z4670,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1715,(R Z5482 u109 109),Z1715,Z1715⟩,⟨(R u116 Z2643 116),Z6428,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3611,Z7377,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z162,Z3878,(R Z7708 u108 108),Z162⟩,⟨Z1105,(R Z4877 u109 109),Z1105,Z1105⟩,⟨Z1940,(R (R Z5628 u109 109) u117 117),Z1940,Z1940⟩,⟨(R u57 Z2946 57),Z6795,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4239 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z5141 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2071,(R Z5821 u109 109),Z2071,Z2071⟩,⟨Z3256,Z6958,Z3256,Z3256⟩⟩,⟨⟨Z599,Z4447,Z599,Z599⟩,⟨Z1577,(R Z5291 u109 109),Z1577,Z1577⟩,⟨Z2459,Z6136,Z2459,Z2459⟩,⟨Z3455,(R Z7167 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z864,(R Z4716 u117 117),Z864,Z864⟩,⟨Z1761,(R Z5504 u117 117),Z1761,Z1761⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6500,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3649,Z7511,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z7516,(R u1 Z5 1)⟩,⟨(R u26 Z879 26),(R Z4753 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1777,(R (R Z5513 u93 93) u109 109),Z1777,Z1777⟩,⟨Z2722,Z6524,Z2722,Z2722⟩⟩,⟨⟨(R Z188 u84 84),Z3883,Z7722,(R Z188 u84 84)⟩,⟨Z1116,Z4884,Z1116,Z1116⟩,⟨Z1950,(R Z5634 u117 117),Z1950,Z1950⟩,⟨(R u121 Z2957 121),Z6801,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4313 u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5165 u84 84) u109 109),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2078,(R Z5827 u109 109),Z2078,Z2078⟩,⟨Z3261,(R Z6972 u28 28),Z3261,Z3261⟩⟩,⟨⟨Z615,Z4464,Z615,Z615⟩,⟨Z1588,Z5297,Z1588,Z1588⟩,⟨Z2482,Z6168,Z2482,Z2482⟩,⟨Z3498,Z7182,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3755,Z7552,(R u65 Z26 65)⟩,⟨Z940,Z4778,Z940,Z940⟩,⟨Z1822,(R Z5535 u93 93),Z1822,Z1822⟩,⟨(R u62 Z2781 62),Z6604,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u14 Z261 14),Z4044,(R (R Z7759 u28 28) u108 108),(R u14 Z261 14)⟩,⟨(R u7 Z1143 7),(R Z5061 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1974,(R Z5681 u109 109),Z1974,Z1974⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6834,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4347,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,(R Z5192 u84 84),Z1376,Z1376⟩,⟨Z2260,Z5855,Z2260,Z2260⟩,⟨Z3321,Z7003,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),Z4532,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1635 80),(R Z5425 u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2548 121),Z6252,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,(R Z7279 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,(R Z7594 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4814 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u116 Z1860 116),(R Z5571 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2850 u56 56),Z6680,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4159 u84 84) u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R Z5097 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2012 71),Z5701,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6865 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4380 u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5234 u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2348,(R Z5992 u28 28),Z2348,Z2348⟩,⟨Z3372,Z7099,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z801 80),(R Z4646 u109 109),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u1 Z1674 1),(R Z5450 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2626,Z6380,Z2626,Z2626⟩,⟨Z3579,Z7337,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R Z7646 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z4841 u109 109),Z1079,Z1079⟩,⟨(R (R Z1921 u109 109) u117 117),Z5596,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u120 Z2920 120),Z6742,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4207,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),(R (R Z5123 u84 84) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2053 u56 56),(R Z5739 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R Z3210 u122 122) 126),Z6921,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4415 u93 93),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1555,Z5261,Z1555,Z1555⟩,⟨(R Z2426 u43 43),Z6068,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3433,Z7146,Z3433,Z3433⟩⟩,⟨⟨(R u1 Z830 1),(R Z4679 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u106 Z1743 106),Z5488,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2651,Z6452,Z2651,Z2651⟩,⟨Z3617,Z7489,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R Z7524 u28 28),(R u1 Z13 1)⟩,⟨Z897,(R Z4757 u84 84),Z897,Z897⟩,⟨(R Z1790 u43 43),(R (R Z5517 u93 93) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2731,(R Z6548 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R Z192 u84 84),Z3983,(R Z7741 u28 28),(R Z192 u84 84)⟩,⟨Z1123,Z4889,Z1123,Z1123⟩,⟨Z1957,Z5642,Z1957,Z1957⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u122 122),Z6810,(R (R u121 (R Z2964 u105 105) 121) u122 122),(R (R u121 (R Z2964 u105 105) 121) u122 122)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4320,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1358,(R (R Z5170 u84 84) u109 109),Z1358,Z1358⟩,⟨(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122),(R (R Z5833 u109 109) u117 117),(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122)⟩,⟨(R u126 Z3293 126),(R Z6978 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4484 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1600 u93 93),Z5302,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u80 Z2495 80),Z6188,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3505,(R Z7217 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R Z7568 u28 28),(R u65 Z30 65)⟩,⟨Z961,Z4783,Z961,Z961⟩,⟨Z1829,(R Z5540 u93 93),Z1829,Z1829⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6620,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z289,(R Z4124 u84 84),(R Z7783 u108 108),Z289⟩,⟨(R u7 Z1149 7),(R Z5067 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R Z5686 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z440,(R Z4354 u117 117),Z440,Z440⟩,⟨Z1384,Z5215,Z1384,Z1384⟩,⟨(R (R Z2266 u42 42) u43 43),Z5862,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨Z3328,Z7022,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4548,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1642 80),(R Z5430 u93 93),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6268,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3547,Z7308,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3809,Z7607,(R u65 Z63 65)⟩,⟨Z1038,(R Z4820 u93 93),Z1038,Z1038⟩,⟨Z1873,(R (R Z5577 u93 93) u117 117),Z1873,Z1873⟩,⟨(R u120 Z2859 120),Z6708,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4168 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1194,(R (R Z5104 u84 84) u93 93),Z1194,Z1194⟩,⟨(R u71 Z2019 71),(R Z5725 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3191 62),Z6873,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4394 u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5241,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2362 62),Z6008,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z7106,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R Z805 u78 78) 80),Z4654,(R u80 (R Z805 u78 78) 80),(R u80 (R Z805 u78 78) 80)⟩,⟨(R u65 Z1692 65),Z5457,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6404,Z2632,Z2632⟩,⟨Z3594,Z7347,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R Z7674 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R Z4845 u117 117),Z1086,Z1086⟩,⟨Z1925,Z5602,Z1925,Z1925⟩,⟨(R u120 Z2928 120),Z6747,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4227,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R Z5131 u84 84),Z1235,Z1235⟩,⟨Z2058,Z5746,Z2058,Z2058⟩,⟨Z3230,Z6947,Z3230,Z3230⟩⟩,⟨⟨(R u80 Z578 80),(R Z4420 u93 93),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1560,Z5266,Z1560,Z1560⟩,⟨(R u107 Z2434 107),(R Z6088 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3443,Z7153,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z847 65),Z4691,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1750,Z5494,Z1750,Z1750⟩,⟨Z2665,Z6468,Z2665,Z2665⟩,⟨Z3632,Z7496,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3727,(R Z7530 u28 28),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R Z4763 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1797,(R (R Z5524 u93 93) u109 109),Z1797,Z1797⟩,⟨Z2740,(R Z6568 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4003,(R Z7748 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R Z4894 u117 117),Z1127,Z1127⟩,⟨Z1963,Z5652,Z1963,Z1963⟩,⟨(R u57 Z3022 57),(R Z6814 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4326,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z5176 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2233 107),(R Z5839 u117 117),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3303 126),(R Z6988 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4495,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1604,(R Z5308 u117 117),Z1604,Z1604⟩,⟨(R u57 Z2509 57),Z6208,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,Z7242,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,Z7582,(R u65 Z34 65)⟩,⟨(R Z968 u84 84),Z4802,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1845,(R (R Z5561 u93 93) u109 109),Z1845,Z1845⟩,⟨(R u126 Z2816 126),(R Z6640 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z296,(R (R Z4136 u84 84) u93 93),(R Z7799 u108 108),Z296⟩,⟨(R u71 Z1165 71),(R Z5072 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z5691,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6847 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4364,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1390,Z5221,Z1390,Z1390⟩,⟨Z2306,Z5956,Z2306,Z2306⟩,⟨Z3339,(R Z7043 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),(R Z4630 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1649 80),Z5437,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6284,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3564,Z7320,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,Z7618,(R u65 Z67 65)⟩,⟨Z1047,(R Z4825 u93 93),Z1047,Z1047⟩,⟨Z1888,(R (R Z5583 u93 93) u117 117),Z1888,Z1888⟩,⟨(R Z2877 u117 117),(R Z6721 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4184 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R (R Z5110 u84 84) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2024,(R Z5730 u109 109),Z2024,Z2024⟩,⟨(R u126 Z3198 126),Z6893,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z546,(R Z4403 u93 93),Z546,Z546⟩,⟨(R Z1469 u30 30),(R Z5250 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2388 126),Z6036,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z7120,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z809 80),Z4666,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u65 Z1704 65),Z5462,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2637 u52 52),Z6416,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3608,(R (R Z7358 u28 28) u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z159,Z3875,Z7699,Z159⟩,⟨(R Z1098 u30 30),(R Z4855 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1931,(R Z5625 u109 109),Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z6769 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4232,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5136 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2067,(R Z5817 u109 109),Z2067,Z2067⟩,⟨(R Z3234 u64 64),Z6953,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z586,(R Z4440 u109 109),Z586,Z586⟩,⟨Z1566,(R Z5287 u109 109),Z1566,Z1566⟩,⟨(R u107 Z2446 107),Z6120,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3451,(R Z7159 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z854 65),Z4704,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1756 106),(R Z5499 u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6484,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3644,Z7503,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,Z7541,(R u65 Z21 65)⟩,⟨Z917,(R Z4770 u93 93),Z917,Z917⟩,⟨Z1814,(R (R Z5528 u93 93) u117 117),Z1814,Z1814⟩,⟨Z2745,Z6584,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4024,(R Z7754 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z4903,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,(R Z5659 u117 117),Z1969,Z1969⟩,⟨(R u121 Z3045 121),Z6824,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4342,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1372,(R Z5182 u84 84),Z1372,Z1372⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),Z5845,(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,⟨Z3317,(R Z6995 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z705,Z4510,Z705,Z705⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5419 u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6232,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,Z7266,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,(R Z7590 u28 28),(R u1 Z38 1)⟩,⟨Z976,Z4808,Z976,Z976⟩,⟨Z1851,(R Z5566 u93 93),Z1851,Z1851⟩,⟨Z2839,(R Z6660 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z304 7),(R Z4142 u84 84),(R Z7823 u108 108),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z5091 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z5696,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6858,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z493,(R Z4372 u93 93),Z493,Z493⟩,⟨Z1426,(R Z5228 u93 93),Z1426,Z1426⟩,⟨Z2316,Z5976,Z2316,Z2316⟩,⟨Z3353,Z7090,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4636 u109 109) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R Z5446 u109 109),Z1659,Z1659⟩,⟨(R u116 Z2602 116),Z6360,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3570,(R Z7333 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R Z7623 u108 108),(R u65 Z71 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4834 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1897,Z5591,Z1897,Z1897⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6735,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4197 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5115 u84 84),Z1210,Z1210⟩,⟨Z2041,(R Z5734 u117 117),Z2041,Z2041⟩,⟨(R u126 Z3203 126),Z6905,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z561,(R (R Z4407 u93 93) u117 117),Z561,Z561⟩,⟨(R u126 Z1541 126),(R Z5254 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,Z6052,Z2415,Z2415⟩,⟨Z3424,(R Z7128 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z817 1),Z4671,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z5483 u109 109),Z1724,Z1724⟩,⟨(R u116 Z2645 116),Z6432,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3613,Z7383,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z163,Z3879,Z7712,Z163⟩,⟨Z1108,(R (R Z4879 u109 109) u117 117),Z1108,Z1108⟩,⟨Z1943,(R Z5630 u109 109),Z1943,Z1943⟩,⟨(R u57 Z2947 57),(R Z6796 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4240 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5142 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u120 Z2072 120),(R Z5822 u109 109),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3257,Z6959,Z3257,Z3257⟩⟩,⟨⟨(R u14 Z602 14),Z4448,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1579,Z5292,Z1579,Z1579⟩,⟨(R Z2475 u64 64),Z6144,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3456,(R Z7169 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u26 Z866 26),(R Z4719 u117 117),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1765,(R Z5505 u117 117),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6508,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3651,(R Z7512 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,Z7517,(R u1 Z6 1)⟩,⟨(R u26 Z882 26),(R (R Z4754 u84 84) u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1787 u43 43),(R Z5514 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2723,Z6532,Z2723,Z2723⟩⟩,⟨⟨Z189,Z3886,(R Z7723 u108 108),Z189⟩,⟨Z1118,(R Z4885 u117 117),Z1118,Z1118⟩,⟨Z1951,Z5636,Z1951,Z1951⟩,⟨(R u121 Z2958 121),(R Z6802 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4315 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R (R Z5166 u84 84) u109 109),Z1341,Z1341⟩,⟨(R u106 Z2180 106),(R (R Z5828 u109 109) u117 117),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3263,Z6973,Z3263,Z3263⟩⟩,⟨⟨Z625,Z4468,Z625,Z625⟩,⟨Z1589,Z5298,Z1589,Z1589⟩,⟨(R u80 Z2484 80),Z6172,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3500,Z7203,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z7556,(R u65 Z27 65)⟩,⟨Z942,Z4779,Z942,Z942⟩,⟨Z1823,(R Z5536 u93 93),Z1823,Z1823⟩,⟨(R u62 Z2789 62),Z6608,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4121 u84 84),(R (R Z7765 u28 28) u108 108),(R u14 Z267 14)⟩,⟨(R u7 Z1145 7),(R Z5062 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1975,(R Z5682 u109 109),Z1975,Z1975⟩,⟨(R u121 Z3057 121),(R Z6835 u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4348,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,Z5210,Z1377,Z1377⟩,⟨Z2261,Z5856,Z2261,Z2261⟩,⟨Z3322,Z7004,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z723 7),Z4535,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R Z5426 u93 93),Z1637,Z1637⟩,⟨(R Z2556 u117 117),(R Z6256 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3534,Z7280,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,(R Z7596 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4815 u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u116 Z1863 116),(R (R Z5573 u93 93) u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 Z2856 120),Z6688,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4160 u84 84) u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1183,(R (R Z5098 u84 84) u117 117),Z1183,Z1183⟩,⟨(R u71 Z2013 71),(R Z5703 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6869,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4390 u93 93) u109 109),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5235,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),Z5996,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,Z7100,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z802 80),(R Z4647 u109 109),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u1 Z1677 1),Z5452,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2629,Z6384,Z2629,Z2629⟩,⟨Z3589,Z7338,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R (R Z7648 u28 28) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,Z4842,Z1080,Z1080⟩,⟨(R (R Z1922 u109 109) u117 117),Z5597,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6743,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4211,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),(R Z5125 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2054 u56 56),Z5741,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3211,(R Z6922 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z574,(R Z4416 u93 93),Z574,Z574⟩,⟨Z1556,Z5262,Z1556,Z1556⟩,⟨(R Z2427 u43 43),Z6076,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3434,Z7147,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z840 65),(R Z4680 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,Z5489,Z1744,Z1744⟩,⟨Z2655,(R Z6456 u28 28),Z2655,Z2655⟩,⟨Z3618,(R Z7491 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R Z7525 u28 28),(R u1 Z14 1)⟩,⟨Z909,(R (R Z4760 u84 84) u109 109),Z909,Z909⟩,⟨(R Z1791 u43 43),(R Z5519 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2732,(R Z6552 u28 28),Z2732,Z2732⟩⟩,⟨⟨Z194,(R Z3996 u93 93),(R Z7742 u28 28),Z194⟩,⟨Z1124,(R Z4890 u117 117),Z1124,Z1124⟩,⟨Z1959,Z5645,Z1959,Z1959⟩,⟨Z3018,Z6811,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z370 71),Z4322,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1359,(R (R Z5171 u84 84) u109 109),Z1359,Z1359⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R Z5834 u109 109) u117 117),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨(R u126 Z3294 126),(R Z6982 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u14 Z657 14),Z4486,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1601 u93 93),(R Z5303 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u80 Z2500 80),Z6192,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3506,Z7221,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7572,(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R Z4799 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1831,(R Z5541 u93 93),Z1831,Z1831⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6628,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z292,(R Z4131 u84 84),Z7784,Z292⟩,⟨(R u71 Z1158 71),(R Z5068 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z5687,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z6842 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z441 14),(R Z4355 u117 117),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1386,Z5216,Z1386,Z1386⟩,⟨Z2297,(R Z5864 u117 117),Z2297,Z2297⟩,⟨Z3331,(R Z7023 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4623 u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1643,Z5431,Z1643,Z1643⟩,⟨(R (R Z2582 u52 52) u58 58),Z6272,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3550,Z7309,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R Z7608 u108 108),(R u65 Z64 65)⟩,⟨Z1041,(R Z4821 u93 93),Z1041,Z1041⟩,⟨Z1876,(R Z5579 u93 93),Z1876,Z1876⟩,⟨(R u120 Z2860 120),Z6717,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4171 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1196,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1196,Z1196⟩,⟨(R u71 Z2021 71),(R Z5726 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6874 u108 108),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4396 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1459,(R Z5243 u117 117),Z1459,Z1459⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6012,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3382,Z7110,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),Z4655,(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨(R u65 Z1695 65),Z5458,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,Z6408,Z2633,Z2633⟩,⟨Z3595,(R Z7353 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R Z7691 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z4847,Z1088,Z1088⟩,⟨Z1926,Z5603,Z1926,Z1926⟩,⟨(R u57 Z2938 57),(R Z6754 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z334,Z4228,Z334,Z334⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5132 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u120 Z2059 120),(R Z5748 u117 117),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3231,(R Z6949 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z580,Z4422,Z580,Z580⟩,⟨Z1562,Z5267,Z1562,Z1562⟩,⟨Z2435,Z6092,Z2435,Z2435⟩,⟨Z3445,(R Z7154 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),Z4692,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1752 106),(R Z5495 u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6472,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3633,(R Z7497 u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z7533,(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4764 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),(R Z5525 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2741,Z6572,Z2741,Z2741⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4004,(R Z7749 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,Z4896,Z1128,Z1128⟩,⟨Z1965,(R Z5655 u109 109),Z1965,Z1965⟩,⟨(R u57 Z3029 57),Z6818,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4327,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1365 u28 28),(R Z5177 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2234 107),Z5841,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6992 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z4500 u117 117),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R Z1605 u93 93),(R Z5309 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2512 57),Z6212,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,(R Z7251 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3780,(R Z7584 u108 108),Z35⟩,⟨Z969,(R Z4805 u109 109),Z969,Z969⟩,⟨(R u116 Z1847 116),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2818 126),Z6644,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4138 u84 84),Z7803,(R Z297 u78 78)⟩,⟨(R u71 Z1167 71),(R (R Z5088 u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5692,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6850,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z470 106),Z4368,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1391,(R Z5223 u93 93),Z1391,Z1391⟩,⟨Z2308,Z5960,Z2308,Z2308⟩,⟨Z3341,Z7047,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z746 71),(R Z4631 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u80 Z1651 80),(R Z5439 u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2589 116),Z6292,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3566,(R Z7322 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R Z7619 u108 108),(R u65 Z68 65)⟩,⟨Z1049,Z4826,Z1049,Z1049⟩,⟨Z1893,(R Z5586 u93 93),Z1893,Z1893⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6723,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4187 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2030,(R Z5731 u109 109),Z2030,Z2030⟩,⟨(R u126 Z3199 126),Z6895,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z548,(R Z4404 u93 93),Z548,Z548⟩,⟨(R Z1470 u30 30),Z5251,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6040,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3388,Z7121,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R Z810 u78 78) 80),Z4667,(R u80 (R Z810 u78 78) 80),(R u80 (R Z810 u78 78) 80)⟩,⟨(R Z1706 u105 105),Z5463,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R Z2638 u52 52),Z6420,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3609,(R Z7361 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z160,Z3876,Z7706,Z160⟩,⟨(R Z1101 u30 30),Z4857,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1934,(R Z5626 u109 109),Z1934,Z1934⟩,⟨(R u57 Z2942 57),Z6773,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4236,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5137 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2068 120),(R Z5818 u109 109),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3235 u64 64),Z6954,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z589 80),Z4443,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1569,(R (R Z5288 u109 109) u117 117),Z1569,Z1569⟩,⟨(R Z2451 u109 109),Z6124,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3452,Z7160,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z856 65),Z4707,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,Z5501,Z1757,Z1757⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6492,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3645,Z7506,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z7546,(R u65 Z22 65)⟩,⟨Z922,Z4772,Z922,Z922⟩,⟨Z1818,(R Z5530 u93 93),Z1818,Z1818⟩,⟨Z2772,(R Z6588 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4026,(R (R Z7755 u28 28) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5058 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1971,Z5661,Z1971,Z1971⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6829 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4343,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R Z5185 u84 84),Z1373,Z1373⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),Z5846,(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,⟨Z3318,(R Z6996 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),Z4512,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5420 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6240,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3525,Z7272,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R Z7591 u28 28),(R u1 Z39 1)⟩,⟨Z982,(R Z4809 u117 117),Z982,Z982⟩,⟨(R u116 Z1854 116),(R Z5567 u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2842,Z6664,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z305 7),(R Z4143 u84 84),(R Z7833 u108 108),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R (R Z5094 u84 84) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z5697,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3124,(R Z6859 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z514,(R Z4376 u93 93),Z514,Z514⟩,⟨Z1427,(R Z5229 u93 93),Z1427,Z1427⟩,⟨Z2318,Z5980,Z2318,Z2318⟩,⟨Z3355,Z7095,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z790 80),(R Z4643 u109 109),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u1 Z1663 1),Z5447,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,(R Z6364 u28 28),Z2605,Z2605⟩,⟨Z3572,Z7334,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z87,Z3858,(R Z7633 u28 28),Z87⟩,⟨(R (R Z1075 u93 93) u117 117),Z4836,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1898,Z5592,Z1898,Z1898⟩,⟨(R u120 Z2914 120),Z6736,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4199 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),(R Z5116 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2045,Z5736,Z2045,Z2045⟩,⟨(R u126 Z3207 126),Z6911,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4408 u93 93) u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5256,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2417,Z6056,Z2417,Z2417⟩,⟨Z3425,(R Z7131 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z819 1),Z4672,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1734 u42 42),(R (R Z5484 u109 109) u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 Z2646 116),(R Z6436 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3614,(R Z7384 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z164,Z3880,Z7718,Z164⟩,⟨Z1113,(R Z4881 u109 109),Z1113,Z1113⟩,⟨Z1945,(R Z5631 u109 109),Z1945,Z1945⟩,⟨(R (R u57 Z2948 57) u58 58),Z6798,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4248,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5144 u84 84) u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2073 120),(R Z5823 u109 109),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3258,(R Z6961 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u14 Z603 14),Z4450,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1584,Z5293,Z1584,Z1584⟩,⟨(R (R Z2477 u16 16) u64 64),Z6148,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3458,Z7174,Z3458,Z3458⟩⟩,⟨⟨(R u26 Z875 26),(R Z4720 u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1766,Z5508,Z1766,Z1766⟩,⟨(R u116 Z2706 116),Z6512,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3663,Z7513,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,(R Z7518 u108 108),(R u1 Z7 1)⟩,⟨(R u26 Z884 26),(R Z4755 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1788,(R Z5515 u93 93),Z1788,Z1788⟩,⟨Z2725,(R Z6536 u28 28),Z2725,Z2725⟩⟩,⟨⟨(R Z190 u84 84),(R Z3918 u93 93),(R Z7735 u28 28),(R Z190 u84 84)⟩,⟨Z1119,Z4887,Z1119,Z1119⟩,⟨Z1952,(R Z5639 u117 117),Z1952,Z1952⟩,⟨(R u121 Z2960 121),Z6806,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4316 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1352,(R (R Z5167 u84 84) u109 109),Z1352,Z1352⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122),(R Z5830 u109 109),(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122)⟩,⟨(R u126 Z3291 126),Z6976,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u93 93) u109 109),Z4472,(R (R (R Z649 u78 78) u93 93) u109 109),(R (R (R Z649 u78 78) u93 93) u109 109)⟩,⟨Z1597,(R Z5299 u117 117),Z1597,Z1597⟩,⟨Z2488,Z6180,Z2488,Z2488⟩,⟨Z3501,(R Z7205 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R Z7557 u108 108),(R u65 Z28 65)⟩,⟨Z943,(R Z4780 u117 117),Z943,Z943⟩,⟨Z1825,(R Z5537 u93 93),Z1825,Z1825⟩,⟨(R u62 Z2790 62),Z6612,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,(R Z4122 u84 84),Z7776,Z270⟩,⟨(R u7 Z1146 7),(R (R Z5065 u84 84) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1976,(R (R Z5683 u109 109) u117 117),Z1976,Z1976⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6839 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4350,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z5211,Z1379,Z1379⟩,⟨Z2262,(R Z5858 u117 117),Z2262,Z2262⟩,⟨Z3323,Z7010,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z725 7),Z4536,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1638 80),(R (R Z5427 u93 93) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2560,Z6260,Z2560,Z2560⟩,⟨Z3545,Z7282,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,Z7599,(R u1 Z44 1)⟩,⟨Z1023,(R (R Z4818 u93 93) u109 109),Z1023,Z1023⟩,⟨(R Z1866 u108 108),(R Z5575 u93 93),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2857 120),(R Z6692 u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4162 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1187,(R Z5100 u84 84),Z1187,Z1187⟩,⟨(R u71 Z2016 71),(R Z5704 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6870 u108 108),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4391 u93 93) u109 109),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5236,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2356 62),Z6000,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3375,Z7101,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z803 80),(R Z4648 u109 109),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u1 Z1678 1),Z5453,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2630,Z6392,Z2630,Z2630⟩,⟨Z3591,(R Z7339 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,Z7654,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z4843,Z1082,Z1082⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5600 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6744 u108 108),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4212,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1228 120),(R Z5127 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2055 u56 56),Z5742,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3228,Z6926,Z3228,Z3228⟩⟩,⟨⟨Z575,(R Z4418 u93 93),Z575,Z575⟩,⟨Z1557,Z5263,Z1557,Z1557⟩,⟨(R u107 Z2432 107),Z6080,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3437,Z7151,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z843 65),Z4687,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1746 106),(R Z5490 u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2658,Z6460,Z2658,Z2658⟩,⟨Z3619,Z7494,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R Z7526 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4761 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1793 107),(R Z5520 u93 93),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2735,(R (R Z6556 u28 28) u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3999,(R Z7743 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,Z4892,Z1125,Z1125⟩,⟨Z1961,(R Z5648 u117 117),Z1961,Z1961⟩,⟨(R u57 Z3019 57),Z6812,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,Z4324,Z387,Z387⟩,⟨Z1360,(R Z5172 u84 84),Z1360,Z1360⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),(R Z5837 u109 109),(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6983,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u14 Z661 14),Z4488,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R Z1602 u93 93),Z5305,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2501 u108 108),(R Z6196 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3509,(R Z7228 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R Z7578 u28 28),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z4800,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1833,(R (R Z5559 u93 93) u109 109),Z1833,Z1833⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6632,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4132 u84 84),Z7786,(R Z294 u78 78)⟩,⟨(R u71 Z1161 71),(R (R Z5069 u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z5688,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6843 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4356 u117 117),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1388,(R Z5218 u117 117),Z1388,Z1388⟩,⟨Z2299,Z5868,Z2299,Z2299⟩,⟨Z3333,Z7024,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4624 u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1644 80),Z5432,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6276,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3551,(R Z7310 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,Z7613,(R u65 Z65 65)⟩,⟨Z1044,(R (R Z4822 u93 93) u117 117),Z1044,Z1044⟩,⟨Z1879,(R Z5580 u93 93),Z1879,Z1879⟩,⟨Z2868,Z6719,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4174 u84 84) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1199,(R (R Z5108 u84 84) u93 93),Z1199,Z1199⟩,⟨(R u71 Z2022 71),(R Z5727 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3195 126),Z6877,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4399 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1461,Z5245,Z1461,Z1461⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6020,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3384,Z7112,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R Z807 u78 78) 80),Z4656,(R u80 (R Z807 u78 78) 80),(R u80 (R Z807 u78 78) 80)⟩,⟨(R u65 Z1698 65),Z5459,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),(R Z6411 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3596,(R Z7356 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3873,(R (R Z7693 u28 28) u108 108),Z141⟩,⟨Z1089,Z4848,Z1089,Z1089⟩,⟨Z1927,(R Z5604 u117 117),Z1927,Z1927⟩,⟨(R u57 Z2939 57),Z6758,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4230,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5133 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u120 Z2062 120),(R Z5749 u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3232 u64 64),Z6950,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z583 80),Z4423,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1564,(R Z5285 u109 109),Z1564,Z1564⟩,⟨Z2437,Z6100,Z2437,Z2437⟩,⟨Z3446,Z7155,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),Z4701,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1753 106),Z5497,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u116 Z2694 116),Z6476,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3641,Z7501,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,Z7539,(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R Z4766 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z1805 107),(R Z5526 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2743,Z6576,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4006,(R (R Z7750 u28 28) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z4899 u117 117),Z1129,Z1129⟩,⟨Z1966,Z5656,Z1966,Z1966⟩,⟨(R u57 Z3031 57),(R Z6819 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4328,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,(R (R Z5179 u84 84) u117 117),Z1368,Z1368⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),Z5842,(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6993 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4506,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1606,Z5312,Z1606,Z1606⟩,⟨(R u57 Z2515 57),Z6216,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,(R (R Z7253 u28 28) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,(R Z7588 u28 28),(R u1 Z36 1)⟩,⟨Z971,Z4806,Z971,Z971⟩,⟨Z1848,(R (R Z5564 u93 93) u109 109),Z1848,Z1848⟩,⟨Z2825,Z6652,Z2825,Z2825⟩⟩,⟨⟨(R Z298 u78 78),(R Z4139 u84 84),(R Z7808 u108 108),(R Z298 u78 78)⟩,⟨(R u71 Z1169 71),(R Z5089 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z5693,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z3106 116),Z6856,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4370 u93 93),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1392,(R Z5224 u93 93),Z1392,Z1392⟩,⟨Z2310,Z5964,Z2310,Z2310⟩,⟨Z3351,Z7062,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),(R Z4632 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1652 80),Z5441,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2590 116),Z6352,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3568,Z7326,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,Z7620,(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R Z4830 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1894,Z5587,Z1894,Z1894⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6725,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4195,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R (R Z5113 u84 84) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2031,Z5732,Z2031,Z2031⟩,⟨(R u126 Z3201 126),(R Z6897 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z550,(R (R Z4405 u93 93) u117 117),Z550,Z550⟩,⟨(R Z1471 u30 30),Z5252,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2401,Z6047,Z2401,Z2401⟩,⟨Z3390,Z7122,Z3390,Z3390⟩⟩,⟨⟨Z811,Z4668,Z811,Z811⟩,⟨Z1712,(R Z5481 u109 109),Z1712,Z1712⟩,⟨(R u116 Z2642 116),Z6424,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3610,Z7364,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z161,Z3877,Z7707,Z161⟩,⟨Z1103,(R Z4876 u109 109),Z1103,Z1103⟩,⟨Z1937,(R Z5627 u109 109),Z1937,Z1937⟩,⟨(R u57 Z2944 57),Z6794,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4238 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R (R Z5140 u84 84) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2070 120),(R (R Z5819 u109 109) u117 117),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3247,(R Z6955 u108 108),Z3247,Z3247⟩⟩,⟨⟨(R Z596 u108 108),Z4446,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1574,(R Z5290 u109 109),Z1574,Z1574⟩,⟨Z2454,Z6128,Z2454,Z2454⟩,⟨Z3454,(R Z7163 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z859,(R Z4715 u117 117),Z859,Z859⟩,⟨(R u106 Z1758 106),Z5502,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u116 Z2700 116),(R Z6496 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3647,(R Z7508 u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,Z7547,(R u65 Z23 65)⟩,⟨Z926,Z4773,Z926,Z926⟩,⟨Z1819,(R Z5531 u93 93),Z1819,Z1819⟩,⟨(R u62 Z2777 62),Z6592,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z247,Z4030,(R Z7756 u28 28),Z247⟩,⟨(R u7 Z1139 7),(R (R Z5059 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1972,Z5662,Z1972,Z1972⟩,⟨(R u121 Z3048 121),Z6831,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4344,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1374,(R (R Z5188 u84 84) u117 117),Z1374,Z1374⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z5848 u117 117),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3319,(R (R Z6997 u28 28) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),(R Z4524 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,(R (R Z5423 u93 93) u109 109),Z1633,Z1633⟩,⟨(R u121 Z2542 121),Z6244,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3527,Z7273,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R Z7592 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z4812,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u116 Z1856 116),(R (R Z5568 u93 93) u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2848 u56 56),Z6672,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4144 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z5095 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),(R Z5698 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6863,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4377 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1430,(R (R Z5231 u93 93) u117 117),Z1430,Z1430⟩,⟨Z2319,Z5984,Z2319,Z2319⟩,⟨Z3357,Z7096,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z791 80),(R Z4644 u109 109),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u1 Z1666 1),Z5448,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u122 122),Z6368,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3574,Z7335,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,Z7637,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z4837,Z1076,Z1076⟩,⟨(R Z1919 u109 109),Z5593,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6738 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4200 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1217 120),(R (R Z5119 u84 84) u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2048,Z5737,Z2048,Z2048⟩,⟨(R u126 Z3208 126),Z6918,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4413 u93 93),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1553,Z5257,Z1553,Z1553⟩,⟨(R Z2423 u43 43),Z6060,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3427,(R (R Z7133 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z823 1),Z4675,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,(R Z5486 u109 109),Z1735,Z1735⟩,⟨(R u116 Z2647 116),Z6440,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3615,Z7385,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z165,Z3881,(R Z7719 u108 108),Z165⟩,⟨Z1114,(R Z4882 u109 109),Z1114,Z1114⟩,⟨Z1948,Z5632,Z1948,Z1948⟩,⟨(R u121 Z2954 121),Z6799,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4249,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5146 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2075 120),(R (R Z5824 u109 109) u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3259,Z6965,Z3259,Z3259⟩⟩,⟨⟨(R u14 Z606 14),(R Z4455 u117 117),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1585,(R Z5294 u117 117),Z1585,Z1585⟩,⟨(R (R Z2478 u16 16) u64 64),Z6152,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3489,Z7176,Z3489,Z3489⟩⟩,⟨⟨Z877,Z4730,Z877,Z877⟩,⟨Z1768,(R Z5509 u93 93),Z1768,Z1768⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6516,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3665,Z7514,Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43347 ok43347)
